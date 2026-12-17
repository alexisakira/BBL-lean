"""
Reproduce every number quoted in

    "The Estimated Benhabib--Bisin--Luo Model Has No Stationary Wealth Distribution"

All inputs are transcribed from Benhabib, Bisin, and Luo (2019, AER) and its
Online Appendix. Wealth and earnings are in thousands of dollars, as in BBL.
The script needs only NumPy. Run it with:  python BBL_comment_numbers.py
"""

import numpy as np

# =============================================================================
# 1. Inputs from BBL (2019)
# =============================================================================

# BBL Table 1: annual earnings ($ thousands) by earnings decile (rows, 0-10 to
# 90-100) and age bracket (columns, 25-30, 31-36, ..., 55-60).
EARNINGS = np.array([
    [  9.760,  11.55,  12.06,  12.81,  11.74,   8.222],
    [ 19.95,   24.01,  25.2,   26.42,  24.66,  19.08 ],
    [ 26.85,   32.58,  34.96,  36.46,  33.56,  26.78 ],
    [ 33.05,   40.33,  43.95,  45.55,  42.23,  34.39 ],
    [ 39.02,   47.70,  52.42,  54.37,  51.18,  42.96 ],
    [ 45.05,   54.84,  60.70,  63.09,  60.34,  51.91 ],
    [ 51.40,   65.10,  69.42,  72.89,  70.63,  61.65 ],
    [ 59.16,   73.06,  80.37,  85.09,  82.78,  74.35 ],
    [ 70.33,   87.21,  97.51, 103.5,  101.4,   93.42 ],
    [100.3,   138.1,  169.5,  182.4,  183.4,  180.4  ],
])
TOP_DECILE = EARNINGS[-1]
FIFTH_PROFILE = EARNINGS[4]           # constant-earnings case, per BBL's README
MEAN_PROFILE = EARNINGS.mean(axis=0)  # "average earnings path" in BBL's article

# Estimated parameters (sigma = 2 is fixed by BBL). r = annual net returns.
BASELINE = dict(name="Baseline (Table 4)", sigma=2.0, mu=0.5993, A=0.0006,
                r=np.array([0.0011, 0.0094, 0.0258, 0.0560, 0.0841]))
ALT_MOBILITY = dict(name="Alternative mobility matrix (Table 12)", sigma=2.0,
                    mu=0.5653, A=0.0004,
                    r=np.array([0.0010, 0.0087, 0.0253, 0.0532, 0.0850]))
CONSTANT_W = dict(name="Constant earnings (Online Appendix C, Table 2)",
                  sigma=2.0, mu=0.5300, A=0.0055,
                  r=np.array([0.0083, 0.0146, 0.0240, 0.0489, 0.0740]))

# Online Appendix C.1: baseline transition matrix of r (row = current state).
P_R = np.array([
    [0.0338, 0.5013, 0.2600, 0.1349, 0.0700],
    [0.2876, 0.2676, 0.2876, 0.1129, 0.0443],
    [0.1158, 0.3163, 0.1360, 0.3163, 0.1158],
    [0.0446, 0.1136, 0.2894, 0.2630, 0.2894],
    [0.2448, 0.2448, 0.2448, 0.2448, 0.0208],
])
P_R = P_R / P_R.sum(axis=1, keepdims=True)  # printed rows are rounded

CONSUMPTION_FLOOR = 0.001  # in the replication code ($1)

# =============================================================================
# 2. The two versions of the life-cycle problem
# =============================================================================
# A "type" is summarized by the gross return R per period, the discount factor
# beta per period, and the earnings vector y = (y_0, ..., y_{T-1}), by age t.

def annual_model(r, profile):
    """Annual model in the article: T = 36 years, beta = 0.97, R = 1 + r."""
    return 1 + r, 0.97, np.repeat(profile, 6)

def six_period_model(r, profile):
    """Replication code: 6 periods of 6 years, beta = 1/(1 + 0.03*6),
    R = 1 + 6r (simple annualization), annual earnings paid once per period."""
    return 1 + 6 * r, 1 / (1 + 0.03 * 6), np.asarray(profile, dtype=float)

def six_period_compound(r, profile):
    """Same as six_period_model but with compound annualization R = (1 + r)^6."""
    return (1 + r) ** 6, 1 / (1 + 0.03 * 6), np.asarray(profile, dtype=float)

# =============================================================================
# 3. Objects defined in the comment
# =============================================================================

def Y(R, y):
    """Compounded lifetime earnings, eq. (KY): sum over t = 0..T-1 of R^(T-1-t) y_t."""
    T = len(y)
    t = np.arange(T)  # ages 0, ..., T-1
    return np.sum(R ** (T - 1 - t) * y)

def K(R, beta, T, sigma, A, d):
    """Constant in the bequest bounds, eq. (KY), with q_t = d R^(T-1-t)."""
    t = np.arange(T)  # ages 0, ..., T-1
    q = d * R ** (T - 1 - t)
    return A ** (-1 / sigma) * np.sum(beta ** (-(T - 1 - t) / sigma) * q ** (1 - 1 / sigma))

def L(R, T, K_, theta):
    """Right-hand side of the sufficient condition, eq. (L)."""
    return (1 - theta) * K_ * (theta * K_ / (R ** T - 1)) ** (theta / (1 - theta))

def f(a, R, T, Y_, K_, theta):
    """(R^T - 1) a + Y - K a^theta. Wealth a grows in this state when f(a) > 0."""
    return (R ** T - 1) * a + Y_ - K_ * a ** theta

def argmin_f(R, T, K_, theta):
    """f is strictly convex; this is its minimizer."""
    return (theta * K_ / (R ** T - 1)) ** (1 / (1 - theta))

def Mbar_z(R, T, Y_, K_, theta):
    """Mbar(z) = sup{a > 0 : f(a) <= 0}, eq. (Mbar); 0 if the set is empty.
    Found by bisection on the increasing branch of f."""
    lo = argmin_f(R, T, K_, theta)
    if f(lo, R, T, Y_, K_, theta) > 0:
        return 0.0
    hi = 2 * lo
    while f(hi, R, T, Y_, K_, theta) <= 0:
        hi *= 2
    for _ in range(200):
        mid = (lo + hi) / 2
        if f(mid, R, T, Y_, K_, theta) <= 0:
            lo = mid
        else:
            hi = mid
    return lo

def primitives(params, r, profile, model, timing):
    """Return R, beta, y, T, Y, K, theta for one type.
    timing = "article" (d = 1) or "appendix" (d = R)."""
    R, beta, y = model(r, profile)
    T = len(y)
    d = 1.0 if timing == "article" else R
    theta = params["mu"] / params["sigma"]
    return R, beta, y, T, Y(R, y), K(R, beta, T, params["sigma"], params["A"], d), theta

def Mbar(params, model, timing):
    """Mbar = max over all types (5 returns x 10 earnings deciles)."""
    values = []
    for r in params["r"]:
        for profile in EARNINGS:
            R, beta, y, T, Y_, K_, theta = primitives(params, r, profile, model, timing)
            values.append(Mbar_z(R, T, Y_, K_, theta))
    return max(values)

def condition(params, profile, model, timing):
    """Y(z*) and L(z*) at the highest return state z*."""
    r_star = params["r"].max()
    R, beta, y, T, Y_, K_, theta = primitives(params, r_star, profile, model, timing)
    return Y_, L(R, T, K_, theta)

# =============================================================================
# 4. Numbers in the comment
# =============================================================================

def fmt(x):
    return f"{x:,.0f}"

print("=" * 72)
print("Table 1: sufficient condition Y(z*) > L(z*) at the baseline estimates")
print("z* = highest return state and top earnings decile")
print("=" * 72)
print(f"{'Model':34s}{'Y(z*)':>10s}{'L(z*)':>10s}{'Mbar ($M)':>12s}")
rows = [("Annual, d=1 (article)", annual_model, "article"),
        ("Annual, d=R (appendix timing)", annual_model, "appendix"),
        ("Six-period, R=1+6r (code)", six_period_model, "appendix")]
for label, model, timing in rows:
    Y_, L_ = condition(BASELINE, TOP_DECILE, model, timing)
    M = Mbar(BASELINE, model, timing) / 1000  # thousands -> millions
    print(f"{label:34s}{fmt(Y_):>10s}{fmt(L_):>10s}{fmt(M):>12s}")
print("Paper: 27,972 / 20,779 / 4,908;  27,972 / 22,012 / 4,912;  2,928 / 1,731 / 349")

print()
print("=" * 72)
print("Footnote: robustness to rounding of A, mu, and the highest return")
print("=" * 72)
# Vary each parameter by half a unit of its last reported digit and use the
# least favorable value of each: smallest R (hence smallest R^T - 1 and Y),
# largest K (smallest A, and the R that maximizes K), largest theta.
A_lo = BASELINE["A"] - 0.00005
mu_hi = BASELINE["mu"] + 0.00005
r_band = (BASELINE["r"].max() - 0.00005, BASELINE["r"].max() + 0.00005)
worst = dict(BASELINE, A=A_lo, mu=mu_hi)
for label, model, timing in rows:
    R_lo, _, _, T, Y_lo, _, theta = primitives(worst, r_band[0], TOP_DECILE, model, timing)
    K_hi = max(primitives(worst, r, TOP_DECILE, model, timing)[5] for r in r_band)
    a_star = max(1.0, argmin_f(R_lo, T, K_hi, theta))  # minimize over a >= 1
    print(f"{label:34s} min over a>=1: {fmt(f(a_star, R_lo, T, Y_lo, K_hi, theta)):>7s}"
          f"   Y - K (for a<1): {fmt(Y_lo - K_hi):>7s}")
print("Paper: lower bound exceeds 4,400 (annual, d=R) and 1,000 (six-period);"
      " Y - K > 0")

print()
print("=" * 72)
print("Footnote: annualization of returns in the six-period model")
print("=" * 72)
Y_, L_ = condition(BASELINE, TOP_DECILE, six_period_compound, "appendix")
print(f"Compound annualization R=(1+r)^6: Y(z*) = {fmt(Y_)} > L(z*) = {fmt(L_)}")
# Let the six-period gross return in the top state lie anywhere between the
# simple and compound conversions, and also allow for rounding as above.
beta, T = 1 / (1 + 0.03 * 6), 6
theta = mu_hi / 2
y = TOP_DECILE
R_lo = 1 + 6 * r_band[0]          # smallest possible R
R_hi = (1 + r_band[1]) ** 6       # largest possible R
K_hi = max(K(R, beta, T, 2.0, A_lo, R) for R in (R_lo, R_hi))  # K increases in R
a_star = max(1.0, argmin_f(R_lo, T, K_hi, theta))
print(f"Any R between simple and compound, with rounding: min over a>=1 = "
      f"{fmt(f(a_star, R_lo, T, Y(R_lo, y), K_hi, theta))},  Y - K = {fmt(Y(R_lo, y) - K_hi)}")
print("Paper: 3,774 > 1,777; lower bound at least 591")

print()
print("=" * 72)
print("Footnote: consumption floor in the code (six-period model, baseline)")
print("=" * 72)
# Upper bound on consumption from the proof of Lemma 2.1, evaluated at the
# smallest possible bequest b = y_T, minimized over all types and periods.
smallest = np.inf
theta = BASELINE["mu"] / BASELINE["sigma"]
for r in BASELINE["r"]:
    for profile in EARNINGS:
        R, beta, y = six_period_model(r, profile)
        T = len(y)
        t = np.arange(T)  # ages 0, ..., T-1
        q = R * R ** (T - 1 - t)  # d = R in the code
        # c_t <= (A beta^(T-1-t) q_t)^(-1/sigma) b^theta, at the smallest bequest b = y_{T-1}
        bound = (BASELINE["A"] * beta ** (T - 1 - t) * q) ** (-1 / BASELINE["sigma"]) * y[-1] ** theta
        smallest = min(smallest, bound.min())
print(f"Smallest consumption bound: {smallest:.3f}  >  floor {CONSUMPTION_FLOOR}")

print()
print("=" * 72)
print("Growth factors per generation (Theorems 1 and 2), baseline return chain")
print("=" * 72)
eigvals, eigvecs = np.linalg.eig(P_R.T)
varpi = np.real(eigvecs[:, np.argmin(np.abs(eigvals - 1))])
varpi = varpi / varpi.sum()  # stationary distribution of r
r = BASELINE["r"]
mean_r = varpi @ r
sd_r = np.sqrt(varpi @ (r - mean_r) ** 2)
print(f"Check of transcription: E(r) = {100*mean_r:.2f}%, sd(r) = {100*sd_r:.2f}%"
      "  (BBL Table 4 reports 3.06% and 2.69%)")
for label, R, T in [("Annual model", 1 + r, 36), ("Six-period, R=1+6r", 1 + 6 * r, 6)]:
    G = R ** T                                    # G(z) = R(z)^T, as in Appendix A
    individual = np.exp(varpi @ np.log(G))        # eq. (rate)
    lam = max(abs(np.linalg.eigvals(P_R @ np.diag(G))))  # spectral radius of PD, D = diag(G)
    print(f"{label:20s} individual {individual:.2f}   aggregate lambda {lam:.2f}"
          f"   relative wealth {individual/lam:.3f}")
print("Paper: 2.92 vs 5.18 (0.564); 2.61 vs 4.00 (0.651)")
print("(Earnings evolve independently of r, and R^T depends only on r, so the")
print(" spectral radius of the full PD equals that of the 5-state return block.)")

print()
print("=" * 72)
print("Other estimates: Y(z*) > L(z*) at the highest return state")
print("=" * 72)
cases = [(ALT_MOBILITY, TOP_DECILE, "top decile"),
         (CONSTANT_W, FIFTH_PROFILE, "fifth profile"),
         (CONSTANT_W, MEAN_PROFILE, "mean of ten profiles")]
for params, profile, earn_label in cases:
    print(f"{params['name']} ({earn_label}):")
    for label, model, timing in rows:
        Y_, L_ = condition(params, profile, model, timing)
        print(f"   {label:34s} {fmt(Y_):>7s} > {fmt(L_):>7s}   {Y_ > L_}")
print("Paper: 28,519 > 25,214 and 7,485 > 3,557 (annual, d=R);")
print("       2,962 > 2,081 and 840 > 309 (six-period); also hold with d=1")
print("       mean profile (footnote): 9,113 > 3,557 and 1,027 > 309")
