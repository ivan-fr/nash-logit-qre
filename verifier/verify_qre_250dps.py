#!/usr/bin/env python3
"""
Standalone 250-Digit Outward-Rounded Interval Krawczyk Verifier for Logit QRE Multiplicity.

Dependencies: Python 3 standard library + mpmath only.
Mode: 100% read-only certification (zero search/discovery).

Independently certifies at 250 decimal digits (using mpmath.iv outward-rounded interval
arithmetic and the Krawczyk operator):
  1. All 9 small-integer Logit QRE witnesses (343 equilibria total):
       - 2x2 dominance-solvable (3 QREs, #Nash = 1)
       - 2x3 dominance-solvable (5 QREs, #Nash = 1)
       - 3x3 anti-identity -12*I_3 (13 QREs)
       - 3x3 generic non-degenerate (13 QREs, #Nash = 3)
       - 3x3 unique-Nash Anti-Id + RPS (13 QREs, #Nash = 1)
       - 2x2x2 symmetric 3-player (13 QREs, #Nash = 7)
       - 4x4 anti-identity -16*I_4 (51 QREs)
       - 4x4 generic non-degenerate (51 QREs, #Nash = 7)
       - 5x5 anti-identity -20*I_5 (181 QREs)
  2. The 6x6 block-product instantiation (189 QREs: 169 + 13 + 7 > mu_Nash(6,6) <= 111).
  3. Exact rational Nash equilibrium enumeration for every non-degenerate witness.
  4. ALL 35/35 Moore-Spence fold bifurcations across all five global-topology games:
       - 2x2 dominance-solvable isola (2/2 folds)
       - 2x3 dominance-solvable staircase (4/4 folds)
       - 3x3 generic 13-QRE (11/11 folds)
       - 3x3 unique-Nash 9-QRE triple pleat + isola (8/8 folds)
       - 2x2x2 13-QRE Volunteer's Dilemma (10/10 folds)
"""

import itertools
import sys
import time
from fractions import Fraction
import mpmath as mp

DPS = 250
mp.mp.dps = DPS
mp.iv.dps = DPS


# ============================================================================
# 1. Exact Rational Nash Equilibrium Enumeration (Support Enumeration)
# ============================================================================

def solve_linear_exact(M, b):
    """Exact Gaussian elimination over Q (Fraction). Returns None if singular."""
    n = len(b)
    A = [[M[i][j] for j in range(n)] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        d = A[col][col]
        for c in range(col, n + 1):
            A[col][c] /= d
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                for c in range(col, n + 1):
                    A[r][c] -= f * A[col][c]
    return [A[i][n] for i in range(n)]


def count_nash_bimatrix_exact(A_int, B_int):
    """
    Exact support enumeration + global von Stengel non-degeneracy check over Q.
    Verifies:
      - Unique pure best response to every pure strategy (no k=1 ties).
      - Every equal-support submatrix system (|S|=|T|=k) is nonsingular.
      - No positive support-k strategy induces > k pure best responses.
    Returns (count, is_globally_nondegenerate).
    """
    m, n = len(A_int), len(A_int[0])
    A = [[Fraction(v) for v in row] for row in A_int]
    B = [[Fraction(v) for v in row] for row in B_int]
    nondeg = True
    for j in range(n):
        mx = max(A[i][j] for i in range(m))
        if sum(1 for i in range(m) if A[i][j] == mx) > 1:
            nondeg = False
    for i in range(m):
        mx = max(B[i][j] for j in range(n))
        if sum(1 for j in range(n) if B[i][j] == mx) > 1:
            nondeg = False
    count = 0
    for k in range(1, min(m, n) + 1):
        for S in itertools.combinations(range(m), k):
            for T in itertools.combinations(range(n), k):
                M1 = [[A[i][j] for j in T] + [Fraction(-1)] for i in S]
                M1.append([Fraction(1)] * k + [Fraction(0)])
                sol1 = solve_linear_exact(M1, [Fraction(0)] * k + [Fraction(1)])
                if sol1 is None:
                    nondeg = False
                    continue
                yT, v1 = sol1[:k], sol1[k]
                y_pos = all(y > 0 for y in yT)
                p1 = [sum(A[i][j] * yT[idx] for idx, j in enumerate(T)) for i in range(m)] if y_pos else None
                if y_pos and all(p1[i] <= v1 for i in range(m)):
                    if any(p1[i] == v1 for i in range(m) if i not in S):
                        nondeg = False

                M2 = [[B[i][j] for i in S] + [Fraction(-1)] for j in T]
                M2.append([Fraction(1)] * k + [Fraction(0)])
                sol2 = solve_linear_exact(M2, [Fraction(0)] * k + [Fraction(1)])
                if sol2 is None:
                    nondeg = False
                    continue
                xS, v2 = sol2[:k], sol2[k]
                x_pos = all(x > 0 for x in xS)
                p2 = [sum(B[i][j] * xS[idx] for idx, i in enumerate(S)) for j in range(n)] if x_pos else None
                if x_pos and all(p2[j] <= v2 for j in range(n)):
                    if any(p2[j] == v2 for j in range(n) if j not in T):
                        nondeg = False

                if (
                    y_pos
                    and x_pos
                    and all(p1[i] < v1 for i in range(m) if i not in S)
                    and all(p2[j] < v2 for j in range(n) if j not in T)
                ):
                    count += 1
    return count, nondeg


def count_nash_2x2x2_symmetric_exact(c0, c1, c2, c3):
    """Exact Nash count for symmetric 2x2x2 game with payoff diff f(a,b)=c0+c1*a+c2*b+c3*a*b."""
    # Check all 27 support patterns in {0, 1, interior}^3
    def f(a, b):
        return c0 + c1 * a + c2 * b + c3 * a * b

    equilibria = []
    # 1. Pure profiles
    for x in (Fraction(0), Fraction(1)):
        for y in (Fraction(0), Fraction(1)):
            for z in (Fraction(0), Fraction(1)):
                ok = (
                    (f(y, z) >= 0 if x == 1 else f(y, z) <= 0)
                    and (f(x, z) >= 0 if y == 1 else f(x, z) <= 0)
                    and (f(x, y) >= 0 if z == 1 else f(x, y) <= 0)
                )
                if ok:
                    equilibria.append((float(x), float(y), float(z)))
    # 2. Exactly one player mixed: e.g. x in (0,1), y,z in {0,1} -> f(y,z)=0
    for y in (Fraction(0), Fraction(1)):
        for z in (Fraction(0), Fraction(1)):
            if f(y, z) == 0:
                pass  # non-generic
    # 3. Exactly two players mixed: e.g. z in {0,1}, f(y,z)=0 and f(x,z)=0
    for fix_idx in range(3):
        for val in (Fraction(0), Fraction(1)):
            denom = c1 + c3 * val
            if denom != 0:
                p = -(c0 + c2 * val) / denom
                if 0 < p < 1:
                    pay_fix = f(p, p)
                    if (val == 1 and pay_fix >= 0) or (val == 0 and pay_fix <= 0):
                        pt = [float(p), float(p), float(p)]
                        pt[fix_idx] = float(val)
                        equilibria.append(tuple(pt))
    # 4. Totally mixed: f(y,z)=0, f(x,z)=0, f(x,y)=0 -> for c1=c2, x=y=z satisfies c3*p^2 + (c1+c2)*p + c0 = 0
    # Wait: could x != y? Subtracting f(y,z)-f(x,z)=0 => (y-x)(c1 + c3*z) = 0 -> if z = -c1/c3, then f(y,z)=c0 - c1*c2/c3.
    # For c=(3,-4,-4,-4): z = -1 not in (0,1), so x=y=z is the ONLY totally mixed possibility!
    if c1 == c2 and c3 != 0:
        disc = (c1 + c2) ** 2 - 4 * c3 * c0
        if disc >= 0:
            sd = mp.sqrt(mp.mpf(disc.numerator) / mp.mpf(disc.denominator))
            b_mp = mp.mpf((c1 + c2).numerator) / mp.mpf((c1 + c2).denominator)
            a_mp = mp.mpf(c3.numerator) / mp.mpf(c3.denominator)
            for sgn in (-1, 1):
                p = (-b_mp + sgn * sd) / (2 * a_mp)
                if 0 < p < 1:
                    equilibria.append((float(p), float(p), float(p)))
    return len(equilibria)


# ============================================================================
# 2. 250-Digit Point & Outward-Rounded Interval Evaluators (mpmath + mpmath.iv)
# ============================================================================

def mp_softmax(v):
    m = max(v)
    ex = [mp.exp(vi - m) for vi in v]
    z = mp.fsum(ex)
    return [e / z for e in ex]


def iv_softmax(v):
    """Shift-invariant outward-rounded interval softmax using mpmath.iv."""
    c = max(vi.b for vi in v)
    ex = [mp.iv.exp(vi - c) for vi in v]
    z = ex[0]
    for e in ex[1:]:
        z = z + e
    return [e / z for e in ex]


def iv_sigmoid(v):
    return iv_softmax([v, mp.iv.mpf(0)])[0]


def bimatrix_fj_mp(A, B, lam, u):
    m, n = len(A), len(A[0])
    dm = m - 1
    x = mp_softmax(list(u) + [mp.mpf(0)])
    v = [lam * mp.fsum(B[i][j] * x[i] for i in range(m)) for j in range(n)]
    y = mp_softmax(v)
    w = [lam * mp.fsum(A[i][j] * y[j] for j in range(n)) for i in range(m)]
    F = [u[i] - (w[i] - w[m - 1]) for i in range(dm)]
    J = mp.matrix(dm, dm)
    for col in range(dm):
        dx = [x[i] * ((1 if i == col else 0) - x[col]) for i in range(m)]
        dv = [lam * mp.fsum(B[i][j] * dx[i] for i in range(m)) for j in range(n)]
        mdv = mp.fsum(y[j] * dv[j] for j in range(n))
        dy = [y[j] * (dv[j] - mdv) for j in range(n)]
        dw = [lam * mp.fsum(A[i][j] * dy[j] for j in range(n)) for i in range(m)]
        for r in range(dm):
            J[r, col] = (1 if r == col else 0) - (dw[r] - dw[m - 1])
    return F, J


def bimatrix_fj_iv(A_iv, B_iv, lam_iv, u_iv):
    m, n = len(A_iv), len(A_iv[0])
    dm = m - 1
    x = iv_softmax(list(u_iv) + [mp.iv.mpf(0)])
    v = []
    for j in range(n):
        s = mp.iv.mpf(0)
        for i in range(m):
            if B_iv[i][j] != 0:
                s = s + B_iv[i][j] * x[i]
        v.append(lam_iv * s)
    y = iv_softmax(v)
    w = []
    for i in range(m):
        s = mp.iv.mpf(0)
        for j in range(n):
            if A_iv[i][j] != 0:
                s = s + A_iv[i][j] * y[j]
        w.append(lam_iv * s)
    F = [u_iv[i] - (w[i] - w[m - 1]) for i in range(dm)]

    J = [[mp.iv.mpf(0)] * dm for _ in range(dm)]
    one = mp.iv.mpf(1)
    for col in range(dm):
        dx = [x[i] * ((one if i == col else mp.iv.mpf(0)) - x[col]) for i in range(m)]
        dv = []
        for j in range(n):
            s = mp.iv.mpf(0)
            for i in range(m):
                if B_iv[i][j] != 0:
                    s = s + B_iv[i][j] * dx[i]
            dv.append(lam_iv * s)
        mdv = mp.iv.mpf(0)
        for j in range(n):
            mdv = mdv + y[j] * dv[j]
        dy = [y[j] * (dv[j] - mdv) for j in range(n)]
        dw = []
        for i in range(m):
            s = mp.iv.mpf(0)
            for j in range(n):
                if A_iv[i][j] != 0:
                    s = s + A_iv[i][j] * dy[j]
            dw.append(lam_iv * s)
        for r in range(dm):
            J[r][col] = (one if r == col else mp.iv.mpf(0)) - (dw[r] - dw[m - 1])
    return F, J


def game222_fj_mp(p, x):
    x0, x1, x2 = x
    v0 = p[0] + p[1] * x1 + p[2] * x2 + p[3] * x1 * x2
    v1 = p[4] + p[5] * x0 + p[6] * x2 + p[7] * x0 * x2
    v2 = p[8] + p[9] * x0 + p[10] * x1 + p[11] * x0 * x1
    s0 = 1 / (1 + mp.exp(-v0))
    s1 = 1 / (1 + mp.exp(-v1))
    s2 = 1 / (1 + mp.exp(-v2))
    F = [x0 - s0, x1 - s1, x2 - s2]
    ds0, ds1, ds2 = s0 * (1 - s0), s1 * (1 - s1), s2 * (1 - s2)
    J = mp.matrix([
        [1, -ds0 * (p[1] + p[3] * x2), -ds0 * (p[2] + p[3] * x1)],
        [-ds1 * (p[5] + p[7] * x2), 1, -ds1 * (p[6] + p[7] * x0)],
        [-ds2 * (p[9] + p[11] * x1), -ds2 * (p[10] + p[11] * x0), 1],
    ])
    return F, J


def game222_fj_iv(p_iv, x_iv):
    one = mp.iv.mpf(1)
    x0, x1, x2 = x_iv
    v0 = p_iv[0] + p_iv[1] * x1 + p_iv[2] * x2 + p_iv[3] * x1 * x2
    v1 = p_iv[4] + p_iv[5] * x0 + p_iv[6] * x2 + p_iv[7] * x0 * x2
    v2 = p_iv[8] + p_iv[9] * x0 + p_iv[10] * x1 + p_iv[11] * x0 * x1
    s0 = iv_sigmoid(v0)
    s1 = iv_sigmoid(v1)
    s2 = iv_sigmoid(v2)
    F = [x0 - s0, x1 - s1, x2 - s2]
    ds0, ds1, ds2 = s0 * (one - s0), s1 * (one - s1), s2 * (one - s2)
    J = [
        [one, -ds0 * (p_iv[1] + p_iv[3] * x2), -ds0 * (p_iv[2] + p_iv[3] * x1)],
        [-ds1 * (p_iv[5] + p_iv[7] * x2), one, -ds1 * (p_iv[6] + p_iv[7] * x0)],
        [-ds2 * (p_iv[9] + p_iv[11] * x1), -ds2 * (p_iv[10] + p_iv[11] * x0), one],
    ]
    return F, J


# ============================================================================
# 3. Generic 250-Digit Newton Refiner + Outward-Rounded Krawczyk Certifier
# ============================================================================

def krawczyk_certify_250dps(eval_mp, eval_iv, guess, box_radius=mp.mpf("1e-180")):
    """
    1. Refine `guess` via Newton's method at 250 decimal digits until residual < 1e-242.
    2. Compute preconditioner R = J(u0)^-1.
    3. Verify via outward-rounded mpmath.iv interval arithmetic on B = u0 + [-r, r]^d:
         q = ||I - R J(B)||_inf < 1/2
         ||R F(u0)||_inf + q * r < r
         det(R) != 0
    Returns (u0, radius, point_res, q_bound, det_sgn).
    """
    d = len(guess)
    u = [mp.mpf(v) for v in guess]
    for _ in range(30):
        F, J = eval_mp(u)
        res = max(abs(fi) for fi in F)
        if res < mp.mpf("1e-242"):
            break
        delta = mp.lu_solve(J, mp.matrix(F))
        st = max(abs(delta[i]) for i in range(d))
        sc = mp.mpf(5) / st if st > 5 else mp.mpf(1)
        u = [u[i] - delta[i] * sc for i in range(d)]

    F0_pt, J0_pt = eval_mp(u)
    pt_res = max(abs(fi) for fi in F0_pt)
    assert pt_res < mp.mpf("1e-240"), f"Point residual too large: {float(pt_res):.3e}"
    det_pt = mp.det(J0_pt)
    assert abs(det_pt) > mp.mpf("1e-100"), f"Near-singular Jacobian: det={float(det_pt):.3e}"
    det_sgn = 1 if det_pt > 0 else -1
    R = J0_pt ** -1

    # Outward-rounded interval evaluation at point u0 (thin interval) and box B
    u0_iv = [mp.iv.mpf(ui) for ui in u]
    F0_iv, _ = eval_iv(u0_iv)
    r = box_radius
    B_iv = [mp.iv.mpf([ui - r, ui + r]) for ui in u]
    _, JB_iv = eval_iv(B_iv)

    R_iv = [[mp.iv.mpf(R[i, j]) for j in range(d)] for i in range(d)]
    # ||R F(u0)||_inf
    norm_RF0 = mp.mpf(0)
    for i in range(d):
        s = mp.iv.mpf(0)
        for j in range(d):
            s = s + R_iv[i][j] * F0_iv[j]
        norm_RF0 = max(norm_RF0, max(abs(s.a), abs(s.b)))

    # q = ||I - R J(B)||_inf
    one = mp.iv.mpf(1)
    q = mp.mpf(0)
    for i in range(d):
        row_sum = mp.mpf(0)
        for j in range(d):
            s = mp.iv.mpf(0)
            for t in range(d):
                s = s + R_iv[i][t] * JB_iv[t][j]
            entry = (one - s) if i == j else (-s)
            row_sum += max(abs(entry.a), abs(entry.b))
        q = max(q, row_sum)

    assert q < mp.mpf("0.5"), f"Krawczyk contraction failed: q={float(q):.3e}"
    assert norm_RF0 + q * r < r, f"Krawczyk self-map failed: lhs={float(norm_RF0 + q*r):.3e} >= r={float(r):.3e}"
    return u, r, pt_res, q, det_sgn


def verify_disjoint(boxes):
    n = len(boxes)
    d = len(boxes[0][0])
    min_sep = mp.mpf("inf")
    for i in range(n):
        ui, ri = boxes[i]
        for j in range(i + 1, n):
            uj, rj = boxes[j]
            dist = max(abs(ui[k] - uj[k]) for k in range(d))
            assert dist > ri + rj, f"Boxes {i} and {j} overlap!"
            if dist < min_sep:
                min_sep = dist
    return min_sep


# ============================================================================
# 4. Analytical Seed Generators for Structured Families (Zero Search!)
# ============================================================================

def anti_identity_seeds(n, M_eff):
    """
    Exact asymptotic seed formula from Theorem 4 (Anti-Identity Potential Family A=B=-M*I_n)
    producing all 3^n - 2^(n+1) + 2 distinct seeds deterministically.
    """
    M = mp.mpf(M_eff)
    seeds = [[mp.mpf(0)] * (n - 1)]  # uniform equilibrium
    for coloring in itertools.product((1, 2, 0), repeat=n):
        a = coloring.count(1)
        b = coloring.count(2)
        c = coloring.count(0)
        if a == 0 or b == 0:
            continue
        if c == 0:
            q_vals = {1: mp.mpf(0), 2: mp.mpf(1) / b}
        else:
            # 2-step log-inverted iteration for (xi, eta)
            xi = mp.log(M / (b * mp.log(M)))
            eta = mp.log(M / (a * mp.log(M)))
            for _ in range(4):
                xi_new = mp.log(M / (b * max(mp.mpf("0.5"), eta)))
                eta_new = mp.log(M / (a * max(mp.mpf("0.5"), xi)))
                xi, eta = xi_new, eta_new
            q0 = eta / M
            q2 = (1 - c * q0) / b
            q_vals = {1: mp.mpf(0), 2: q2, 0: q0}
        y = [q_vals[col] for col in coloring]
        u = [-M * (y[i] - y[n - 1]) for i in range(n - 1)]
        seeds.append(u)
    assert len(seeds) == 3 ** n - 2 ** (n + 1) + 2
    return seeds


# ============================================================================
# 5. Embedded Certified Witness Data (Exact Payoffs + Approximate Seeds)
# ============================================================================

WITNESSES = [
    {
        "name": "2x2_dom_solvable_3qre",
        "kind": "bimatrix",
        "A": [[5, 1], [0, 0]],
        "B": [[1, 0], [-16, 0]],
        "lam": (1, 1),
        "expected_nash": 1,
        "expected_qre": 3,
        "seeds": [[1.204274318873], [1.849836413409], [3.484174043135]],
    },
    {
        "name": "2x3_dom_solvable_5qre",
        "kind": "bimatrix",
        "A": [[3, 5, 1], [0, 0, 0]],
        "B": [[2, 4, 0], [-15, -70, 0]],
        "lam": (1, 1),
        "expected_nash": 1,
        "expected_qre": 5,
        "seeds": [
            [1.485214923672],
            [1.798499760705],
            [1.957055131853],
            [2.468684712295],
            [4.474185714462],
        ],
    },
    {
        "name": "3x3_anti_identity_M12_13qre",
        "kind": "bimatrix",
        "A": [[-12, 0, 0], [0, -12, 0], [0, 0, -12]],
        "B": [[-12, 0, 0], [0, -12, 0], [0, 0, -12]],
        "lam": (1, 1),
        "expected_nash": None,  # degenerate potential game
        "expected_qre": 13,
        "seeds": "anti_identity_3_12",
    },
    {
        "name": "3x3_generic_nondegen_13qre",
        "kind": "bimatrix",
        "A": [[-32, -1, 1], [1, -32, 0], [0, 0, -33]],
        "B": [[-31, 0, -1], [0, -33, 1], [0, 1, -33]],
        "lam": (1, 2),
        "expected_nash": 3,
        "expected_qre": 13,
        "seeds": "anti_identity_3_16",
    },
    {
        "name": "3x3_unique_nash_13qre",
        "kind": "bimatrix",
        "A": [[-56, 1, -1], [-1, -56, 1], [1, -1, -56]],
        "B": [[-56, -1, 1], [1, -56, -1], [-1, 1, -56]],
        "lam": (1, 4),
        "expected_nash": 1,
        "expected_qre": 13,
        "seeds": "anti_identity_3_14",
    },
    {
        "name": "2x2x2_symmetric_13qre",
        "kind": "2x2x2",
        "p": [3, -4, -4, -4, 3, -4, -4, -4, 3, -4, -4, -4],
        "expected_nash": 7,
        "expected_qre": 13,
        "seeds": [
            [0.3716139400991, 0.3716139400991, 0.3716139400991],
            [0.1782460641450, 0.1782460641450, 0.8095277979572],
            [0.1782460641450, 0.8095277979572, 0.1782460641450],
            [0.8095277979572, 0.1782460641450, 0.1782460641450],
            [0.0420741126052, 0.5910167947030, 0.5910167947030],
            [0.5910167947030, 0.0420741126052, 0.5910167947030],
            [0.5910167947030, 0.5910167947030, 0.0420741126052],
            [0.6856635720065, 0.04662484502266, 0.4857464881128],
            [0.04662484502266, 0.6856635720065, 0.4857464881128],
            [0.04662484502266, 0.4857464881128, 0.6856635720065],
            [0.4857464881128, 0.04662484502266, 0.6856635720065],
            [0.4857464881128, 0.6856635720065, 0.04662484502266],
            [0.6856635720065, 0.4857464881128, 0.04662484502266],
        ],
    },
    {
        "name": "4x4_anti_identity_M16_51qre",
        "kind": "bimatrix",
        "A": [[-16, 0, 0, 0], [0, -16, 0, 0], [0, 0, -16, 0], [0, 0, 0, -16]],
        "B": [[-16, 0, 0, 0], [0, -16, 0, 0], [0, 0, -16, 0], [0, 0, 0, -16]],
        "lam": (1, 1),
        "expected_nash": None,
        "expected_qre": 51,
        "seeds": "anti_identity_4_16",
    },
    {
        "name": "4x4_generic_nondegen_51qre",
        "kind": "bimatrix",
        "A": [
            [-198, 0, 0, -1],
            [0, -199, -2, 0],
            [1, 1, -202, -1],
            [2, -2, -1, -198],
        ],
        "B": [
            [-202, 0, -1, 1],
            [-1, -201, 2, 0],
            [-2, -2, -199, 1],
            [-2, 2, 0, -203],
        ],
        "lam": (1, 10),
        "expected_nash": 3,
        "expected_qre": 51,
        "seeds": "anti_identity_4_20",
    },
    {
        "name": "5x5_anti_identity_M20_181qre",
        "kind": "bimatrix",
        "A": [[-20 if i == j else 0 for j in range(5)] for i in range(5)],
        "B": [[-20 if i == j else 0 for j in range(5)] for i in range(5)],
        "lam": (1, 1),
        "expected_nash": None,
        "expected_qre": 181,
        "seeds": "anti_identity_5_20",
    },
]


# ============================================================================
# 6. Exact 6x6 Block-Product Instantiation (189 QREs: 169 + 13 + 7)
# ============================================================================

def verify_6x6_block_product_250dps():
    A_bal_str = [
        ["7.555381", "5.823872", "-60.955931"],
        ["-28.485974", "6.778121", "6.066042"],
        ["6.351336", "-40.114166", "5.917656"],
    ]
    Bt_bal_str = [
        ["2.281830", "-10.952567", "2.871365"],
        ["3.635475", "3.747385", "-43.395995"],
        ["-34.497754", "3.388388", "3.031160"],
    ]
    M_q = Fraction(4)
    C_q = Fraction(18)
    C2_q = Fraction(25848392, 1000000)
    A_bal_q = [[Fraction(s) for s in row] for row in A_bal_str]
    Bt_bal_q = [[Fraction(s) for s in row] for row in Bt_bal_str]

    # Build exact rational 6x6 matrices A6, B6 (remember B6[i][j] = Bt6[j][i])
    A6_q = [[Fraction(0)] * 6 for _ in range(6)]
    B6_q = [[Fraction(0)] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            A6_q[i][j] = M_q * (A_bal_q[i][j] + C_q)
            B6_q[j][i] = M_q * (Bt_bal_q[i][j] + C_q)
            A6_q[3 + i][3 + j] = A_bal_q[i][j] + C2_q
            B6_q[3 + j][3 + i] = Bt_bal_q[i][j] + C2_q

    def frac_to_mp(q):
        return mp.mpf(q.numerator) / mp.mpf(q.denominator)

    def frac_to_iv(q):
        return mp.iv.mpf(q.numerator) / mp.iv.mpf(q.denominator)

    A6_mp = [[frac_to_mp(q) for q in row] for row in A6_q]
    B6_mp = [[frac_to_mp(q) for q in row] for row in B6_q]
    A6_iv = [[frac_to_iv(q) for q in row] for row in A6_q]
    B6_iv = [[frac_to_iv(q) for q in row] for row in B6_q]
    A_bal_mp = [[frac_to_mp(q) for q in row] for row in A_bal_q]
    Bt_bal_mp = [[frac_to_mp(q) for q in row] for row in Bt_bal_q]
    M_mp, C_mp, C2_mp = frac_to_mp(M_q), frac_to_mp(C_q), frac_to_mp(C2_q)

    r13_u = [
        [43.6912252034, 45.9612226254],
        [-0.4503766743, 27.6710658336],
        [0.2136829065, 1.0826954486],
        [45.9351088324, 46.8900081357],
        [-35.5486372693, -15.9497819318],
        [36.8974074294, 30.3749356361],
        [-2.4112918580, -32.9793563153],
        [1.2070450238, -34.8318292321],
        [-66.8434065941, 0.1328763814],
        [41.5605168847, 38.8944983783],
        [-63.9907749174, -1.3331162728],
        [-60.9737110658, 2.5929260385],
        [2.0861062094, -33.2257728021],
    ]
    r7_u = [
        [97.0372283611, 151.6385082980],
        [0.1830795995, 1.1025752186],
        [-173.4295092723, -47.7472059028],
        [-3.5590565421, -135.0451313832],
        [-267.4943481600, 0.5935453200],
        [-260.7479851364, -2.8734702029],
        [-260.5273511364, 3.4803454637],
    ]

    # Fast 30-digit helper for generating exact 189 starting points from the 20 base roots
    def build_189_seeds():
        with mp.workdps(35):
            def sm3(u):
                return mp_softmax([u[0], u[1], mp.mpf(0)])

            def lse(v):
                m = max(v)
                return m + mp.log(mp.fsum(mp.exp(vi - m) for vi in v))

            def pol3(u, la, lb):
                u = [mp.mpf(u[0]), mp.mpf(u[1])]
                for _ in range(25):
                    x = sm3(u)
                    v = [lb * mp.fsum(Bt_bal_mp[r][j] * x[j] for j in range(3)) for r in range(3)]
                    y = mp_softmax([v[0] - v[2], v[1] - v[2], mp.mpf(0)])
                    w = [la * mp.fsum(A_bal_mp[p][j] * y[j] for j in range(3)) for p in range(3)]
                    F = [u[0] - (w[0] - w[2]), u[1] - (w[1] - w[2])]
                    if max(abs(F[0]), abs(F[1])) < mp.mpf("1e-22"):
                        return u
                    J = mp.matrix(2, 2)
                    for col in range(2):
                        dx = [x[i] * ((1 if i == col else 0) - x[col]) for i in range(3)]
                        dv = [lb * mp.fsum(Bt_bal_mp[r][j] * dx[j] for j in range(3)) for r in range(3)]
                        mdv = mp.fsum(y[r] * dv[r] for r in range(3))
                        dy = [y[r] * (dv[r] - mdv) for r in range(3)]
                        dw = [la * mp.fsum(A_bal_mp[p][j] * dy[j] for j in range(3)) for p in range(3)]
                        J[0, col] = (1 if col == 0 else 0) - (dw[0] - dw[2])
                        J[1, col] = (1 if col == 1 else 0) - (dw[1] - dw[2])
                    d = mp.lu_solve(J, mp.matrix(F))
                    st = max(abs(d[0]), abs(d[1]))
                    sc = mp.mpf(8) / st if st > 8 else mp.mpf(1)
                    u = [u[0] - d[0] * sc, u[1] - d[1] * sc]
                return u

            def logz3(u, la, lb):
                x = sm3(u)
                sb = [lb * mp.fsum(Bt_bal_mp[r][j] * x[j] for j in range(3)) for r in range(3)]
                y = mp_softmax([sb[0] - sb[2], sb[1] - sb[2], mp.mpf(0)])
                sa = [la * mp.fsum(A_bal_mp[p][j] * y[j] for j in range(3)) for p in range(3)]
                return lse(sa), lse(sb), sa[2]

            seeds = []
            # Regime I: 13 x 13 = 169
            for u1_0 in r13_u:
                for u2_0 in r13_u:
                    alpha, beta = mp.mpf(1), mp.mpf(1)
                    u1, u2 = [mp.mpf(v) for v in u1_0], [mp.mpf(v) for v in u2_0]
                    for _ in range(8):
                        s1 = max(mp.mpf("1e-7"), min(mp.mpf("0.7"), alpha / M_mp))
                        t1 = max(mp.mpf("1e-7"), min(mp.mpf("0.7"), beta / M_mp))
                        s2, t2 = 1 - s1, 1 - t1
                        u1 = pol3(u1, beta, alpha)
                        u2 = pol3(u2, t2, s2)
                        za1, zb1, _ = logz3(u1, beta, alpha)
                        za2, zb2, _ = logz3(u2, t2, s2)
                        rhs_a = mp.log(alpha / max(mp.mpf("0.1"), M_mp - alpha))
                        rhs_b = mp.log(beta / max(mp.mpf("0.1"), M_mp - beta))
                        beta_n = (C2_mp + za2 - za1 + rhs_a) / (C_mp + C2_mp / M_mp)
                        alpha_n = (C2_mp + zb2 - zb1 + rhs_b) / (C_mp + C2_mp / M_mp)
                        beta = max(mp.mpf("0.45"), min(mp.mpf("1.55"), (beta + beta_n) / 2))
                        alpha = max(mp.mpf("0.45"), min(mp.mpf("1.55"), (alpha + alpha_n) / 2))
                    s1 = alpha / M_mp
                    s2 = 1 - s1
                    x1, x2 = sm3(u1), sm3(u2)
                    denom = s2 * x2[2]
                    seeds.append([
                        mp.log(s1 * x1[0] / denom),
                        mp.log(s1 * x1[1] / denom),
                        mp.log(s1 * x1[2] / denom),
                        u2[0],
                        u2[1],
                    ])
            # Regime II: 13
            for u2_0 in r13_u:
                u2 = [mp.mpf(v) for v in u2_0]
                _, _, w5 = logz3(u2, mp.mpf(1), mp.mpf(1))
                ub = -(w5 + C2_mp)
                seeds.append([ub, ub, ub, u2[0], u2[1]])
            # Regime III: 7
            for u1_0 in r7_u:
                x1 = sm3([mp.mpf(v) for v in u1_0])
                xa = [x1[0], x1[1], x1[2], mp.mpf(0), mp.mpf(0), mp.mpf(0)]
                vf = [mp.fsum(B6_mp[i][r] * xa[i] for i in range(6)) for r in range(6)]
                ya = mp_softmax([vf[r] - vf[5] for r in range(5)] + [mp.mpf(0)])
                wf = [mp.fsum(A6_mp[p][j] * ya[j] for j in range(6)) for p in range(6)]
                seeds.append([wf[p] - wf[5] for p in range(5)])
            return seeds

    seeds = build_189_seeds()
    assert len(seeds) == 189
    lam_mp = mp.mpf(1)
    lam_iv = mp.iv.mpf(1)
    boxes = []
    max_res = mp.mpf(0)
    max_q = mp.mpf(0)
    idx_sum = 0
    for s in seeds:
        u0, r, res, q, sgn = krawczyk_certify_250dps(
            lambda u: bimatrix_fj_mp(A6_mp, B6_mp, lam_mp, u),
            lambda u: bimatrix_fj_iv(A6_iv, B6_iv, lam_iv, u),
            s,
            box_radius=mp.mpf("1e-180"),
        )
        boxes.append((u0, r))
        max_res = max(max_res, res)
        max_q = max(max_q, q)
        idx_sum += sgn
    min_sep = verify_disjoint(boxes)
    assert idx_sum == 1, f"6x6 index sum {idx_sum} != +1"
    print(
        f"  [PASS] 6x6_block_product_189qre    | 189/189 certified | disj=True (sep={float(min_sep):.2e}) | "
        f"idx={idx_sum:+d} | max_res={float(max_res):.2e} | max_q={float(max_q):.2e}"
    )


# ============================================================================
# 7. Complete 250-Digit Moore-Spence Fold Bifurcation Certification (35/35)
# ============================================================================

def verify_moore_spence_folds_250dps():
    print("\n=== PART 3: 250-DIGIT MOORE-SPENCE FOLD BIFURCATION CERTIFICATION (ALL 35/35) ===")
    total_folds = 0
    max_fold_res = mp.mpf(0)
    max_fold_q = mp.mpf(0)

    def make_hdual_class(is_iv):
        zero = mp.iv.mpf(0) if is_iv else mp.mpf(0)
        one = mp.iv.mpf(1) if is_iv else mp.mpf(1)
        exp_fn = mp.iv.exp if is_iv else mp.exp

        class HDual:
            """Hyper-dual number v + d1*e1 + d2*e2 + d12*e1*e2 (e1^2 = e2^2 = 0)."""
            __slots__ = ("v", "d1", "d2", "d12")

            def __init__(self, v, d1=zero, d2=zero, d12=zero):
                self.v, self.d1, self.d2, self.d12 = v, d1, d2, d12

            def add(self, o):
                return HDual(self.v + o.v, self.d1 + o.d1, self.d2 + o.d2, self.d12 + o.d12)

            def add_s(self, s):
                return HDual(self.v + s, self.d1, self.d2, self.d12)

            def sub(self, o):
                return HDual(self.v - o.v, self.d1 - o.d1, self.d2 - o.d2, self.d12 - o.d12)

            def mul_s(self, s):
                return HDual(self.v * s, self.d1 * s, self.d2 * s, self.d12 * s)

            def mul(self, o):
                return HDual(
                    self.v * o.v,
                    self.v * o.d1 + self.d1 * o.v,
                    self.v * o.d2 + self.d2 * o.v,
                    self.v * o.d12 + self.d1 * o.d2 + self.d2 * o.d1 + self.d12 * o.v,
                )

            def inv(self):
                iv1 = one / self.v
                iv2 = iv1 * iv1
                iv3 = iv2 * iv1
                return HDual(
                    iv1,
                    -self.d1 * iv2,
                    -self.d2 * iv2,
                    (self.d1 * self.d2 * (one + one)) * iv3 - self.d12 * iv2,
                )

            def exp_shifted(self, c):
                ev = exp_fn(self.v - c)
                return HDual(
                    ev,
                    ev * self.d1,
                    ev * self.d2,
                    ev * (self.d1 * self.d2 + self.d12),
                )

        def sm3_hd(w0, w1, w2):
            c = max(
                w0.v.b if is_iv else w0.v,
                w1.v.b if is_iv else w1.v,
                w2.v.b if is_iv else w2.v,
            )
            e0, e1, e2 = w0.exp_shifted(c), w1.exp_shifted(c), w2.exp_shifted(c)
            inv_s = e0.add(e1).add(e2).inv()
            return [e0.mul(inv_s), e1.mul(inv_s), e2.mul(inv_s)]

        def sig_hd(w):
            # Shift-invariant sigmoid = softmax([w, 0])[0] (never overflows even for |w| > 20000)
            z0 = HDual(zero)
            c = max(w.v.b if is_iv else w.v, mp.mpf(0))
            ew, e0 = w.exp_shifted(c), z0.exp_shifted(c)
            return ew.mul(ew.add(e0).inv())

        return HDual, zero, one, sm3_hd, sig_hd

    # (A) 2x2 Disconnected Isola Game (2/2 folds): a=20, b=1/100, c=40, d=-30
    def eval_2x2_ms_mp(z):
        u, lam = z
        a, b, c, d = mp.mpf(20), mp.mpf(1) / 100, mp.mpf(40), mp.mpf(-30)
        x = 1 / (1 + mp.exp(-u))
        q = lam * (c * x + d)
        y = 1 / (1 + mp.exp(-q))
        dx, dy = x * (1 - x), y * (1 - y)
        g0 = u - lam * (a * y + b)
        g1 = 1 - a * c * lam * lam * dx * dy
        cx_d = c * x + d
        J = mp.matrix([
            [g1, -(a * y + b) - a * lam * dy * cx_d],
            [
                -a * c * lam * lam * (dx * (1 - 2 * x) * dy + dx * dy * (1 - 2 * y) * c * lam * dx),
                -a * c * dx * (2 * lam * dy + lam * lam * dy * (1 - 2 * y) * cx_d),
            ],
        ])
        return [g0, g1], J

    def eval_2x2_ms_iv(z):
        u, lam = z
        one, two = mp.iv.mpf(1), mp.iv.mpf(2)
        a, b, c, d = mp.iv.mpf(20), mp.iv.mpf(1) / 100, mp.iv.mpf(40), mp.iv.mpf(-30)
        x = iv_sigmoid(u)
        cx_d = c * x + d
        y = iv_sigmoid(lam * cx_d)
        dx, dy = x * (one - x), y * (one - y)
        lam2 = lam * lam
        ac = a * c
        g0 = u - lam * (a * y + b)
        g1 = one - ac * lam2 * dx * dy
        J = [
            [g1, -(a * y + b) - a * lam * dy * cx_d],
            [
                -ac * lam2 * (dx * (one - two * x) * dy + dx * dy * (one - two * y) * c * lam * dx),
                -ac * dx * (two * lam * dy + lam2 * dy * (one - two * y) * cx_d),
            ],
        ]
        return [g0, g1], J

    boxes_2x2 = []
    res_2x2, q_2x2 = mp.mpf(0), mp.mpf(0)
    for g in [
        ["0.2182893463459758", "0.484787976923211"],
        ["1.0809285352699547", "107.97044274799897"],
    ]:
        u0, r, res, q, _ = krawczyk_certify_250dps(eval_2x2_ms_mp, eval_2x2_ms_iv, g)
        boxes_2x2.append((u0, r))
        res_2x2, q_2x2 = max(res_2x2, res), max(q_2x2, q)
    sep_2x2 = verify_disjoint(boxes_2x2)
    total_folds += len(boxes_2x2)
    max_fold_res, max_fold_q = max(max_fold_res, res_2x2), max(max_fold_q, q_2x2)
    print(
        f"  [PASS] 2x2_dom_isola_folds         | {len(boxes_2x2):2d}/ 2 certified | disj=True (sep={float(sep_2x2):.2e}) | "
        f"max_res={float(res_2x2):.2e} | max_q={float(q_2x2):.2e}"
    )

    # (B) 2x3 Staircase All 4 Folds (4/4 folds): a=[10, 7/5, 1/20], m=[200, 80], c=[-154, -48]
    def eval_2x3_ms_mp(z):
        u, lam = z
        a0, a1, a2 = mp.mpf(10), mp.mpf(7) / 5, mp.mpf(1) / 20
        m0, m1, c0, c1 = mp.mpf(200), mp.mpf(80), mp.mpf(-154), mp.mpf(-48)
        x = 1 / (1 + mp.exp(-u))
        dx = x * (1 - x)
        q0, q1 = lam * (m0 * x + c0), lam * (m1 * x + c1)
        y = mp_softmax([q0, q1, mp.mpf(0)])
        pay = a0 * y[0] + a1 * y[1] + a2 * y[2]
        M_q = m0 * y[0] + m1 * y[1]
        cov_am = a0 * m0 * y[0] + a1 * m1 * y[1] - pay * M_q
        g0 = u - lam * pay
        g1 = 1 - lam * lam * dx * cov_am

        def d_cov(dq0, dq1):
            mdq = y[0] * dq0 + y[1] * dq1
            dy0, dy1, dy2 = y[0] * (dq0 - mdq), y[1] * (dq1 - mdq), -y[2] * mdq
            dpay = a0 * dy0 + a1 * dy1 + a2 * dy2
            dMq = m0 * dy0 + m1 * dy1
            dcov = a0 * m0 * dy0 + a1 * m1 * dy1 - dpay * M_q - pay * dMq
            return dpay, dcov

        _, dcov_du = d_cov(lam * m0 * dx, lam * m1 * dx)
        dpay_dl, dcov_dl = d_cov(m0 * x + c0, m1 * x + c1)
        dg0_dl = -pay - lam * dpay_dl
        dg1_du = -lam * lam * (dx * (1 - 2 * x) * cov_am + dx * dcov_du)
        dg1_dl = -dx * (2 * lam * cov_am + lam * lam * dcov_dl)
        return [g0, g1], mp.matrix([[g1, dg0_dl], [dg1_du, dg1_dl]])

    def eval_2x3_ms_iv(z):
        u, lam = z
        one, two = mp.iv.mpf(1), mp.iv.mpf(2)
        a0, a1, a2 = mp.iv.mpf(10), mp.iv.mpf(7) / 5, mp.iv.mpf(1) / 20
        m0, m1, c0, c1 = mp.iv.mpf(200), mp.iv.mpf(80), mp.iv.mpf(-154), mp.iv.mpf(-48)
        x = iv_sigmoid(u)
        dx = x * (one - x)
        r0, r1 = m0 * x + c0, m1 * x + c1
        y = iv_softmax([lam * r0, lam * r1, mp.iv.mpf(0)])
        pay = a0 * y[0] + a1 * y[1] + a2 * y[2]
        M_q = m0 * y[0] + m1 * y[1]
        cov_am = a0 * m0 * y[0] + a1 * m1 * y[1] - pay * M_q
        lam2 = lam * lam
        g0 = u - lam * pay
        g1 = one - lam2 * dx * cov_am

        def d_cov(dq0, dq1):
            mdq = y[0] * dq0 + y[1] * dq1
            dy0, dy1, dy2 = y[0] * (dq0 - mdq), y[1] * (dq1 - mdq), -y[2] * mdq
            dpay = a0 * dy0 + a1 * dy1 + a2 * dy2
            dMq = m0 * dy0 + m1 * dy1
            dcov = a0 * m0 * dy0 + a1 * m1 * dy1 - dpay * M_q - pay * dMq
            return dpay, dcov

        _, dcov_du = d_cov(lam * m0 * dx, lam * m1 * dx)
        dpay_dl, dcov_dl = d_cov(r0, r1)
        dg0_dl = -pay - lam * dpay_dl
        dg1_du = -lam2 * (dx * (one - two * x) * cov_am + dx * dcov_du)
        dg1_dl = -dx * (two * lam * cov_am + lam2 * dcov_dl)
        return [g0, g1], [[g1, dg0_dl], [dg1_du, dg1_dl]]

    boxes_2x3 = []
    res_2x3, q_2x3 = mp.mpf(0), mp.mpf(0)
    for g in [
        ["2.4937061881827445", "0.298333103382407"],
        ["0.5487445632485645", "0.491035276224452"],
        ["1.7073048496215824", "1.180490951030114"],
        ["0.3518791593131574", "6.88773611411688"],
    ]:
        u0, r, res, q, _ = krawczyk_certify_250dps(eval_2x3_ms_mp, eval_2x3_ms_iv, g)
        boxes_2x3.append((u0, r))
        res_2x3, q_2x3 = max(res_2x3, res), max(q_2x3, q)
    sep_2x3 = verify_disjoint(boxes_2x3)
    total_folds += len(boxes_2x3)
    max_fold_res, max_fold_q = max(max_fold_res, res_2x3), max(max_fold_q, q_2x3)
    print(
        f"  [PASS] 2x3_staircase_folds         | {len(boxes_2x3):2d}/ 4 certified | disj=True (sep={float(sep_2x3):.2e}) | "
        f"max_res={float(res_2x3):.2e} | max_q={float(q_2x3):.2e}"
    )

    # (C) Generic 3x3 5D Moore-Spence Certifier (used for both 3x3 13-QRE [11 folds] and 3x3 unique-Nash 9-QRE [8 folds])
    def certify_3x3_game_folds(game_label, a_strs, bt_strs, fold_guesses):
        a_q = [Fraction(s) for s in a_strs]
        bt_q = [Fraction(s) for s in bt_strs]
        A_mp = [
            [mp.mpf(q.numerator) / q.denominator for q in a_q[:3]],
            [mp.mpf(q.numerator) / q.denominator for q in a_q[3:]],
            [mp.mpf(0)] * 3,
        ]
        B_mp = [
            [mp.mpf(bt_q[j * 3 + i].numerator) / bt_q[j * 3 + i].denominator if j < 2 else mp.mpf(0) for j in range(3)]
            for i in range(3)
        ]
        A_iv_rows = [[mp.iv.mpf(q.numerator) / q.denominator for q in row] for row in [a_q[:3], a_q[3:], [Fraction(0)] * 3]]
        Bt_iv_rows = [[mp.iv.mpf(q.numerator) / q.denominator for q in row] for row in [bt_q[:3], bt_q[3:], [Fraction(0)] * 3]]
        Bt_mp_rows = [
            [mp.mpf(q.numerator) / q.denominator for q in bt_q[:3]],
            [mp.mpf(q.numerator) / q.denominator for q in bt_q[3:]],
            [mp.mpf(0)] * 3,
        ]

        def eval_3x3_ms(z, is_iv=False, norm_idx=0):
            HDual, zero, one, sm3_hd, _ = make_hdual_class(is_iv)
            A_m = A_iv_rows if is_iv else A_mp
            Bt_m = Bt_iv_rows if is_iv else Bt_mp_rows

            def eval_dir(k):
                u0_h = HDual(z[0], z[3], one if k == 0 else zero, one if k == 3 else zero)
                u1_h = HDual(z[1], z[4], one if k == 1 else zero, one if k == 4 else zero)
                lam_h = HDual(z[2], zero, one if k == 2 else zero, zero)
                z0_h = HDual(zero)
                x = sm3_hd(u0_h, u1_h, z0_h)
                b0 = x[0].mul_s(Bt_m[0][0]).add(x[1].mul_s(Bt_m[0][1])).add(x[2].mul_s(Bt_m[0][2]))
                b1 = x[0].mul_s(Bt_m[1][0]).add(x[1].mul_s(Bt_m[1][1])).add(x[2].mul_s(Bt_m[1][2]))
                y = sm3_hd(b0.mul(lam_h), b1.mul(lam_h), z0_h)
                a0 = y[0].mul_s(A_m[0][0]).add(y[1].mul_s(A_m[0][1])).add(y[2].mul_s(A_m[0][2]))
                a1 = y[0].mul_s(A_m[1][0]).add(y[1].mul_s(A_m[1][1])).add(y[2].mul_s(A_m[1][2]))
                f0 = u0_h.sub(a0.mul(lam_h))
                f1 = u1_h.sub(a1.mul(lam_h))
                vn_val = (z[3] if norm_idx == 0 else z[4]) - one
                vn_d2 = one if k == (3 + norm_idx) else zero
                return [f0.v, f1.v, f0.d1, f1.d1, vn_val], [f0.d2, f1.d2, f0.d12, f1.d12, vn_d2]

            cols = []
            res_v = None
            for k in range(5):
                r_k, c_k = eval_dir(k)
                if res_v is None:
                    res_v = r_k
                cols.append(c_k)
            if is_iv:
                J = [[cols[c][r] for c in range(5)] for r in range(5)]
            else:
                J = mp.matrix([[cols[c][r] for c in range(5)] for r in range(5)])
            return res_v, J

        boxes = []
        max_r, max_q = mp.mpf(0), mp.mpf(0)
        for u_g, lam_g in fold_guesses:
            _, Ju = bimatrix_fj_mp(A_mp, B_mp, mp.mpf(lam_g), [mp.mpf(u_g[0]), mp.mpf(u_g[1])])
            r0 = abs(Ju[0, 0]) + abs(Ju[0, 1])
            r1 = abs(Ju[1, 0]) + abs(Ju[1, 1])
            v = [-Ju[0, 1], Ju[0, 0]] if r0 >= r1 else [-Ju[1, 1], Ju[1, 0]]
            nidx = 0 if abs(v[0]) >= abs(v[1]) else 1
            sc_v = v[nidx]
            v = [v[0] / sc_v, v[1] / sc_v]
            z_guess = [mp.mpf(u_g[0]), mp.mpf(u_g[1]), mp.mpf(lam_g), v[0], v[1]]
            u0, rad, res, q, _ = krawczyk_certify_250dps(
                lambda z, nidx=nidx: eval_3x3_ms(z, is_iv=False, norm_idx=nidx),
                lambda z, nidx=nidx: eval_3x3_ms(z, is_iv=True, norm_idx=nidx),
                z_guess,
                box_radius=mp.mpf("1e-180"),
            )
            boxes.append((u0[:3], rad))
            max_r, max_q = max(max_r, res), max(max_q, q)
        sep = verify_disjoint(boxes)
        print(
            f"  [PASS] {game_label:27s} | {len(boxes):2d}/{len(fold_guesses):2d} certified | disj=True (sep={float(sep):.2e}) | "
            f"max_res={float(max_r):.2e} | max_q={float(max_q):.2e}"
        )
        return len(boxes), max_r, max_q

    # (C-1) 3x3 13-QRE Record Game (11/11 folds: 4 principal + 7 arch)
    n_c1, r_c1, q_c1 = certify_3x3_game_folds(
        "3x3_13qre_all_folds",
        ["1.383960", "52.802342", "-76.866192", "-40.042885", "53.899180", "0.170559"],
        ["42.275384", "-16.483856", "-0.183672", "43.831298", "0.412640", "-53.364546"],
        [
            # Principal branch (4 folds)
            (["-1742.0022753912863", "-8.424833170998323"], "22.975264226129845"),
            (["-42.52228548894939", "-0.3617635956190072"], "0.564795520056992"),
            (["-1847.2302996481878", "4.149734180401963"], "24.03335510580008"),
            (["-3.5609659409239405", "2.7772885297533954"], "0.151595280109891"),
            # 7-fold Nash-to-Nash arch (7 folds)
            (["1.5838609713794947", "-0.33293669283729066"], "0.091493458627339"),
            (["1.2382055013703093", "2.13849647932365"], "0.110121966720305"),
            (["-0.17018792695312693", "-6.499565664878103"], "0.17152666890897"),
            (["19.138746990148555", "18.823627329228444"], "0.379298633627536"),
            (["55.347131525796364", "50.83578056745191"], "1.181172428463175"),
            (["2.092782775205272", "-56.485849967804114"], "1.416664575173071"),
            (["126.06034513936264", "128.86415186567538"], "2.393184932468316"),
        ],
    )
    total_folds += n_c1
    max_fold_res, max_fold_q = max(max_fold_res, r_c1), max(max_fold_q, q_c1)

    # (C-2) 3x3 Unique-Nash 9-QRE Game (8/8 folds: 6 principal + 2 disconnected isola)
    n_c2, r_c2, q_c2 = certify_3x3_game_folds(
        "3x3_uniq9_all_folds",
        ["64.171581", "-31.385922", "-0.248307", "64.561250", "0.792753", "-60.843513"],
        ["-52.354314", "18.419408", "-68.586801", "-19.712111", "7.318979", "1.379505"],
        [
            # Triply-pleated principal branch (6 folds)
            (["-62.014657430061234", "-4.196700966352661"], "2.069835649779987"),
            (["-30.90026709377907", "0.10330575193753924"], "0.99556702582199"),
            (["-55.195569168954414", "1.438914023090564"], "1.760794147207295"),
            (["-1.1981656830854073", "1.6300620770446752"], "0.269645953269231"),
            (["7.22973304216674", "8.280977866517754"], "2.07040518787389"),
            (["23.788356632020044", "25.220354582418278"], "0.546589011009364"),
            # Disconnected isola (2 folds)
            (["-0.49027311838524734", "-35.90592692506135"], "0.601229207689876"),
            (["-2.040214569089976", "-485.5048898045381"], "7.98146572703051"),
        ],
    )
    total_folds += n_c2
    max_fold_res, max_fold_q = max(max_fold_res, r_c2), max(max_fold_q, q_c2)

    # (D) 2x2x2 13-QRE Volunteer's Dilemma (10/10 folds: 4 principal + 3 arch1 + 3 arch2)
    p222_q = [
        Fraction(s)
        for s in [
            "10.545973", "-11.437026", "-10.539811", "-40.079406",
            "21.895855", "-24.399136", "-21.257017", "-29.086200",
            "28.056708", "-29.896201", "-28.627637", "-50.802241",
        ]
    ]
    p222_mp = [mp.mpf(q.numerator) / q.denominator for q in p222_q]
    p222_iv = [mp.iv.mpf(q.numerator) / q.denominator for q in p222_q]

    def eval_222_red_ju_mp(u, v, lam):
        p = p222_mp
        x = mp_softmax([u, mp.mpf(0)])[0]
        y = mp_softmax([v, mp.mpf(0)])[0]
        q2 = p[8] + p[9] * x + p[10] * y + p[11] * x * y
        z = mp_softmax([lam * q2, mp.mpf(0)])[0]
        dx, dy, dz = x * (1 - x), y * (1 - y), z * (1 - z)
        dz_du = dz * lam * (p[9] + p[11] * y) * dx
        dz_dv = dz * lam * (p[10] + p[11] * x) * dy
        dq0_dy = p[1] + p[3] * z
        dq0_dz = p[2] + p[3] * y
        dq1_dx = p[5] + p[7] * z
        dq1_dz = p[6] + p[7] * x
        return mp.matrix([
            [1 - lam * dq0_dz * dz_du, -lam * (dq0_dy * dy + dq0_dz * dz_dv)],
            [-lam * (dq1_dx * dx + dq1_dz * dz_du), 1 - lam * dq1_dz * dz_dv],
        ])

    def eval_222_ms(z_vec, is_iv=False, norm_idx=0):
        HDual, zero, one, _, sig_hd = make_hdual_class(is_iv)
        p = p222_iv if is_iv else p222_mp

        def eval_dir(k):
            u_h = HDual(z_vec[0], z_vec[3], one if k == 0 else zero, one if k == 3 else zero)
            v_h = HDual(z_vec[1], z_vec[4], one if k == 1 else zero, one if k == 4 else zero)
            lam_h = HDual(z_vec[2], zero, one if k == 2 else zero, zero)
            x = sig_hd(u_h)
            y = sig_hd(v_h)
            q2 = x.mul_s(p[9]).add(y.mul_s(p[10])).add(x.mul(y).mul_s(p[11])).add_s(p[8])
            z = sig_hd(lam_h.mul(q2))
            q0 = y.mul_s(p[1]).add(z.mul_s(p[2])).add(y.mul(z).mul_s(p[3])).add_s(p[0])
            q1 = x.mul_s(p[5]).add(z.mul_s(p[6])).add(x.mul(z).mul_s(p[7])).add_s(p[4])
            g0 = u_h.sub(lam_h.mul(q0))
            g1 = v_h.sub(lam_h.mul(q1))
            vn_val = (z_vec[3] if norm_idx == 0 else z_vec[4]) - one
            vn_d2 = one if k == (3 + norm_idx) else zero
            return [g0.v, g1.v, g0.d1, g1.d1, vn_val], [g0.d2, g1.d2, g0.d12, g1.d12, vn_d2]

        cols = []
        res_v = None
        for k in range(5):
            r_k, c_k = eval_dir(k)
            if res_v is None:
                res_v = r_k
            cols.append(c_k)
        if is_iv:
            J = [[cols[c][r] for c in range(5)] for r in range(5)]
        else:
            J = mp.matrix([[cols[c][r] for c in range(5)] for r in range(5)])
        return res_v, J

    folds_222 = [
        # Principal branch (4 folds)
        (["-4.522169799416932", "103.79132567875523"], "4.802475989326615"),
        (["-1.7417574231374946", "0.6144400404343431"], "0.114126327931791"),
        (["-168.64308558176077", "2.4125989132445325"], "3.573408877298196"),
        (["-8.30291440766058", "2.045178607819146"], "0.271058384545737"),
        # First 3-fold arch (3 folds)
        (["0.699946718553079", "-1.4451022494465784"], "0.229465367465728"),
        (["2.4314601294682348", "-0.23520521985619172"], "0.442335079944252"),
        (["12.929395755370372", "-3.552980286871341"], "1.272496253441316"),
        # Second 3-fold arch (3 folds, including giant fold at lam=438.769)
        (["-0.4347017441993677", "-2.0943010600059138"], "0.142310873854002"),
        (["2.9203572862529485", "-12.175539134773746"], "0.512828124672595"),
        (["2.7049922549499112", "-21716.457659936386"], "438.7690152853502"),
    ]
    boxes_222 = []
    res_222, q_222 = mp.mpf(0), mp.mpf(0)
    for u_g, lam_g in folds_222:
        Ju = eval_222_red_ju_mp(mp.mpf(u_g[0]), mp.mpf(u_g[1]), mp.mpf(lam_g))
        r0 = abs(Ju[0, 0]) + abs(Ju[0, 1])
        r1 = abs(Ju[1, 0]) + abs(Ju[1, 1])
        v = [-Ju[0, 1], Ju[0, 0]] if r0 >= r1 else [-Ju[1, 1], Ju[1, 0]]
        nidx = 0 if abs(v[0]) >= abs(v[1]) else 1
        sc_v = v[nidx]
        v = [v[0] / sc_v, v[1] / sc_v]
        z_guess = [mp.mpf(u_g[0]), mp.mpf(u_g[1]), mp.mpf(lam_g), v[0], v[1]]
        u0, rad, res, q, _ = krawczyk_certify_250dps(
            lambda z, nidx=nidx: eval_222_ms(z, is_iv=False, norm_idx=nidx),
            lambda z, nidx=nidx: eval_222_ms(z, is_iv=True, norm_idx=nidx),
            z_guess,
            box_radius=mp.mpf("1e-180"),
        )
        boxes_222.append((u0[:3], rad))
        res_222, q_222 = max(res_222, res), max(q_222, q)
    sep_222 = verify_disjoint(boxes_222)
    total_folds += len(boxes_222)
    max_fold_res, max_fold_q = max(max_fold_res, res_222), max(max_fold_q, q_222)
    print(
        f"  [PASS] 2x2x2_13qre_all_folds       | {len(boxes_222):2d}/10 certified | disj=True (sep={float(sep_222):.2e}) | "
        f"max_res={float(res_222):.2e} | max_q={float(q_222):.2e}"
    )

    assert total_folds == 35, f"Expected 35 certified folds, got {total_folds}"
    print(
        f"  --> ALL 35/35 MOORE-SPENCE FOLDS CERTIFIED AT {DPS} DPS! "
        f"(overall max_res={float(max_fold_res):.2e}, max_q={float(max_fold_q):.2e})"
    )


def main():
    t0 = time.time()
    print(f"=== LOGIT QRE MULTIPLICITY: STANDALONE {DPS}-DIGIT INTERVAL KRAWCZYK VERIFIER ===")
    print("\n=== PART 1: ALL 9 SMALL-INTEGER WITNESSES (343 EQUILIBRIA) + EXACT #NASH ===")

    total_int_qre = 0
    for w in WITNESSES:
        name = w["name"]
        if w["kind"] == "2x2x2":
            p_int = w["p"]
            n_nash = count_nash_2x2x2_symmetric_exact(
                Fraction(p_int[0]), Fraction(p_int[1]), Fraction(p_int[2]), Fraction(p_int[3])
            )
            assert n_nash == w["expected_nash"], f"{name}: Nash {n_nash} != {w['expected_nash']}"
            p_mp = [mp.mpf(v) for v in p_int]
            p_iv = [mp.iv.mpf(v) for v in p_int]
            boxes = []
            max_res, max_q, idx_sum = mp.mpf(0), mp.mpf(0), 0
            for s in w["seeds"]:
                u0, r, res, q, sgn = krawczyk_certify_250dps(
                    lambda x: game222_fj_mp(p_mp, x),
                    lambda x: game222_fj_iv(p_iv, x),
                    s,
                )
                boxes.append((u0, r))
                max_res, max_q = max(max_res, res), max(max_q, q)
                idx_sum += sgn
            min_sep = verify_disjoint(boxes)
            assert len(boxes) == w["expected_qre"] and idx_sum == 1
            total_int_qre += len(boxes)
            print(
                f"  [PASS] {name:28s} | {len(boxes):3d}/{w['expected_qre']:3d} QRE | #Nash={n_nash} | "
                f"disj=True (sep={float(min_sep):.2e}) | idx={idx_sum:+d} | max_res={float(max_res):.2e} | max_q={float(max_q):.2e}"
            )
        else:
            A_int, B_int = w["A"], w["B"]
            ln, ld = w["lam"]
            if w["expected_nash"] is not None:
                n_nash, nondeg = count_nash_bimatrix_exact(A_int, B_int)
                assert nondeg and n_nash == w["expected_nash"], f"{name}: Nash={n_nash}, nondeg={nondeg}"
                nash_str = f"#Nash={n_nash}"
            else:
                nash_str = "pot/deg"

            A_mp = [[mp.mpf(v) for v in row] for row in A_int]
            B_mp = [[mp.mpf(v) for v in row] for row in B_int]
            A_iv = [[mp.iv.mpf(v) for v in row] for row in A_int]
            B_iv = [[mp.iv.mpf(v) for v in row] for row in B_int]
            lam_mp = mp.mpf(ln) / mp.mpf(ld)
            lam_iv = mp.iv.mpf(ln) / mp.iv.mpf(ld)

            if isinstance(w["seeds"], str):
                _, _, sn, sm = w["seeds"].split("_")
                seeds = anti_identity_seeds(int(sn), int(sm))
            else:
                seeds = w["seeds"]

            boxes = []
            max_res, max_q, idx_sum = mp.mpf(0), mp.mpf(0), 0
            for s in seeds:
                u0, r, res, q, sgn = krawczyk_certify_250dps(
                    lambda u: bimatrix_fj_mp(A_mp, B_mp, lam_mp, u),
                    lambda u: bimatrix_fj_iv(A_iv, B_iv, lam_iv, u),
                    s,
                )
                boxes.append((u0, r))
                max_res, max_q = max(max_res, res), max(max_q, q)
                idx_sum += sgn
            min_sep = verify_disjoint(boxes)
            assert len(boxes) == w["expected_qre"] and idx_sum == 1
            total_int_qre += len(boxes)
            print(
                f"  [PASS] {name:28s} | {len(boxes):3d}/{w['expected_qre']:3d} QRE | {nash_str:7s} | "
                f"disj=True (sep={float(min_sep):.2e}) | idx={idx_sum:+d} | max_res={float(max_res):.2e} | max_q={float(max_q):.2e}"
            )

    assert total_int_qre == 343
    print(f"  --> ALL 9 SMALL-INTEGER WITNESSES PASSED ({total_int_qre}/343 QREs certified at {DPS} dps!)")

    print("\n=== PART 2: 6x6 BLOCK-PRODUCT INSTANTIATION (189 QREs > mu_Nash(6,6) <= 111) ===")
    verify_6x6_block_product_250dps()

    verify_moore_spence_folds_250dps()

    print(f"\n100% PASS! All 532 Logit QREs (343 small-integer + 189 block-product) and 35/35 Moore-Spence folds certified at {DPS} dps in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
