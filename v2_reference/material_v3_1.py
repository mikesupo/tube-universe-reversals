"""TU-R002 v1.4 candidate allocator material_v3_1 (reporting-only revision of material_v3:
identical w, mu, bath for every input; info['level_bound'] is now rounded UPWARD so the displayed float
is a rigorous enclosure of the exact rational bound; ledger_residual remains a display value).
Original docstring of material_v3 follows.
TU-R002 v1.2 candidate allocator material_v3 (separately versioned; relay_engine.material and
material_v2 are NOT modified).  Concept author: Michael S. Moniz.  Candidate: Claude (Anthropic), 31 Oct 2026.
Responds to ChatGPT's TU-R002 v1.1 review (termination blocker, level-accuracy blocker, ledger wording).

Input contract: binary64 a_i > 0, v = Vbath/beta > 0, e >= 0, lower bounds b_i >= 0 (others 0).
Each call returns (w, mu, bath, info) and guarantees, in exact rational arithmetic on the frozen floats:
  G1  rejects iff sum(b) > M exactly (no tolerance); raises ValueError if e < 0 or v <= 0 or any a_i <= 0.
  G2  w_i >= lower_i exactly.
  G3  sum(w) <= M exactly.
  G4  bath = correctly rounded value of the exact M - sum(w): so bath >= 0 and
      |bath + sum(w) - M| <= half an ulp of bath (one rounding, now true because the difference is exact).
  G5  accuracy: |mu - mu*| <= level_tol*max(1,|mu|) and |w_i - w*_i| <= alloc_tol*max(1,max|w|),
      certified per call by the exact residual bound, or met by construction on the exact path
      (mu = nearest float to mu*, w_i = largest float <= w*_i).
Paths: 'exhausted' (sum(b) == M exactly: w = floors, mu* = 0 because g(0) = sum(b) when e >= 0),
       'fast' (tolerance-free active set or bisection; accepted only if G3 and the G5 certificate pass),
       'exact' (rational breakpoint water-fill, used whenever 'fast' cannot be certified). No step caps
       that can be exhausted on valid inputs: the exact path always terminates (finitely many breakpoints).
"""
import math
from fractions import Fraction as Fr
import numpy as np

def _F(x): return Fr(float(x))

def _round_up_nonneg(q):
    f = float(q)
    return math.nextafter(f, math.inf) if Fr(f) < q else f

def _round_down(q):
    f = float(q)
    return math.nextafter(f, -math.inf) if Fr(f) > q else f

def _g_exact(m, A, L, V, E):
    return V * m + sum(max(l, ai * (m - E)) for l, ai in zip(L, A))

def exact_waterfill(A, L, V, M, E):
    """Exact (mu*, w*) for the water-fill problem; requires V > 0, E >= 0, sum(L) <= M."""
    lo = Fr(0)
    if _g_exact(lo, A, L, V, E) >= M:            # equals sum(L) <= M, so equality: mu* = 0
        return lo, [max(l, ai * (lo - E)) for l, ai in zip(L, A)]
    x0, x1 = lo, None
    for bp in sorted(set(E + l / ai for l, ai in zip(L, A))):
        if bp <= x0: continue
        if _g_exact(bp, A, L, V, E) >= M: x1 = bp; break
        x0 = bp
    if x1 is None:
        x1 = x0 + (M - _g_exact(x0, A, L, V, E)) / V + 1
    g0, g1 = _g_exact(x0, A, L, V, E), _g_exact(x1, A, L, V, E)
    mu = x0 + (M - g0) * (x1 - x0) / (g1 - g0)      # g is affine on [x0, x1]
    return mu, [max(l, ai * (mu - E)) for l, ai in zip(L, A)]

def material_v3_1(a, b, p, max_iter=12, level_tol=1e-13, alloc_tol=1e-13):
    a = np.asarray(a, dtype=float); lower = np.r_[np.asarray(b, dtype=float), 0., 0., 0.]
    M, e = float(p.M), float(p.eform); v = p.Vbath / p.beta
    if not (v > 0 and e >= 0 and np.all(a > 0) and np.all(lower >= 0)):
        raise ValueError('input outside contract (need a>0, v>0, e>=0, b>=0)')
    A = [_F(x) for x in a]; L = [_F(x) for x in lower]; V = _F(v); MM = _F(M); E = _F(e)
    SL = sum(L)
    if SL > MM: raise ValueError('bound inventory exceeds finite mass (exact check, no tolerance)')
    def finish(w, mu, path, level_bound):
        S = sum(_F(x) for x in w); bath = float(MM - S)
        return w, float(mu), bath, dict(path=path, level_bound=_round_up_nonneg(Fr(level_bound)),
                                        ledger_residual=float(_F(bath) + S - MM))
    if SL == MM:                                      # exactly exhausted inventory
        return finish(lower.copy(), 0.0, 'exhausted', 0)
    # ---- fast path: tolerance-free active set, bisection if it does not settle ----
    fixed = np.zeros(5, dtype=bool); mu = None
    for _ in range(max_iter):
        free = ~fixed
        mu = (M - lower[fixed].sum() + e * a[free].sum()) / (v + a[free].sum())
        if mu <= e: mu = (M - lower.sum()) / v; break
        new = lower > a * (mu - e)
        if np.array_equal(new, fixed): break
        fixed = new
    else:
        gf = lambda m: v * m + np.maximum(lower, a * (m - e)).sum()
        lo, hi = 0.0, max(M / v, 0.0) + 1.0
        for _ in range(2200):
            mid = 0.5 * (lo + hi)
            if mid in (lo, hi): break
            lo, hi = (mid, hi) if gf(mid) < M else (lo, mid)
        mu = lo
    w = np.maximum(lower, a * (mu - e))
    MU = _F(mu); W = [_F(x) for x in w]
    if sum(W) <= MM:
        lb = abs(_g_exact(MU, A, L, V, E) - MM) / V
        scale_w = max(1.0, float(np.max(np.abs(w))))
        comp_ok = all(abs(W[i] - max(L[i], A[i] * (MU - E))) + A[i] * lb <= Fr(alloc_tol) * _F(scale_w)
                      for i in range(5))
        if lb <= Fr(level_tol) * _F(max(1.0, abs(mu))) and comp_ok:
            return finish(w, mu, 'fast', lb)
    # ---- exact path ----
    mus, ws = exact_waterfill(A, L, V, MM, E)
    w = np.array([_round_down(q) for q in ws])        # >= floors (floats) and sum <= sum(ws) <= M
    return finish(w, float(mus), 'exact', abs(Fr(float(mus)) - mus))
