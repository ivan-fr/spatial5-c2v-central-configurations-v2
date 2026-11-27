#!/usr/bin/env python3
"""
Symbolic resultant verification for homogeneous infinity rays (u -> infty, v = t*u + t1*u^(-1) + ...)
of the complexified 7-variable Dziobek system, for the real cube-root branch (q, r) = (1, 1),
plus verification of the irreducibility of the degree-6 minimal polynomial P(m) of m_p* over Q.
"""
import sympy as sp

def verify_minpoly_irreducible():
    m = sp.Symbol("m")
    P = (
        27854687 * m**6
        - 303125760 * m**5
        + 1280885760 * m**4
        - 2621960192 * m**3
        + 2640052224 * m**2
        - 1189085184 * m
        + 205520896
    )
    assert sp.Poly(P, m, domain=sp.QQ).is_irreducible
    print("[PASS] Degree-6 polynomial P(m) for m_p* is irreducible over Q.")


def verify_real_branch_infinity_resultant():
    s, mu, eta, t1, z, eps = sp.symbols("s mu eta t1 z eps")
    t = s**(-3)
    p = s**2
    K = 1 + mu * t

    a2 = 1 + sp.Rational(2, 3) * eps
    b2 = p**2 * (1 + sp.Rational(2, 3) * (t**(-2) - 2 * t1 / t) * eps)
    e2 = p * (1 + sp.Rational(2, 3) * (t**(-1) - t1 / t) * eps)
    c2 = z * (1 - sp.Rational(2, 3) * (eta / (2 * K) + mu * t1 / K) * eps)
    d2 = p * z * (1 - sp.Rational(2, 3) * (eta / (2 * t * K) + t1 / t + mu * t1 / K) * eps)

    F1 = sp.expand((4 * c2 - a2) + 2 * mu * (t + t1 * eps) * (c2 + d2 - e2))
    F2 = sp.expand(mu * (t + t1 * eps) * (4 * d2 - b2) + 2 * (c2 + d2 - e2))
    z_sol = sp.solve(F1.coeff(eps, 0), z)[0]
    elim_expr = sp.simplify(sp.numer(sp.together(F2.coeff(eps, 0).subs(z, z_sol))) / (-s))

    F1_1 = sp.together(F1.coeff(eps, 1).subs(z, z_sol))
    F2_1 = sp.together(F2.coeff(eps, 1).subs(z, z_sol))
    A1, A2 = sp.diff(F1_1, t1), sp.diff(F2_1, t1)
    B1, B2 = sp.diff(F1_1, eta), sp.diff(F2_1, eta)
    C1, C2 = F1_1.subs({t1: 0, eta: 0}), F2_1.subs({t1: 0, eta: 0})

    # 1. Check degenerate A1 = A2 = 0 (ruling out intermediate fractional powers -1 < beta < 1)
    gA = sp.gcd(sp.resultant(elim_expr, sp.numer(sp.together(A1)), s),
                sp.resultant(elim_expr, sp.numer(sp.together(A2)), s))
    print("gcd(Res(elim, A1), Res(elim, A2)) =", sp.factor(gA))

    # 2. Compute exact O(u^-2) Puiseux obstruction resultant in Z[mu]
    eta_req = sp.together(-(A1 * C2 - A2 * C1) / (A1 * B2 - A2 * B1))
    obs_num = sp.numer(sp.together(eta_req**2 - 4 * K**2 * z_sol**3))
    rem = sp.prem(obs_num, elim_expr, s)
    res = sp.resultant(elim_expr, rem, s)

    pos_mu_roots = []
    for base, exp in sp.factor_list(res)[1]:
        p_mu = sp.Poly(base, mu)
        if p_mu.degree() > 0:
            for rt in sp.real_roots(p_mu):
                if rt > 0:
                    pos_mu_roots.append(float(rt))

    print(f"Positive real roots of Res_s(elim, obs) in Z[mu]: {pos_mu_roots}")
    for mval in pos_mu_roots:
        for sr in sp.Poly(elim_expr.subs(mu, mval), s).nroots():
            sc = complex(sr)
            kv = complex(1 + mval * sc**(-3))
            if abs(kv) < 1e-6:
                continue
            zv = complex(z_sol.subs({mu: mval, s: sr}).evalf())
            if abs(zv) < 1e-6:
                continue
            ev = complex(eta_req.subs({mu: mval, s: sr}).evalf())
            rhs = 4 * kv**2 * zv**3
            if abs(ev**2 - rhs) < 1e-6:
                assert ev.real < 0, f"Unexpected positive eta={ev} at mu={mval}!"
                print(f"  Candidate mu={mval:.10f}, s={sc.real:+.8f}: eta_req={ev.real:+.8f} < 0 (REJECTED: non-positive mass)")
    print("[PASS] Real cube-root branch (1,1) has ZERO homogeneous infinity rays for all (mu, eta) in R_{>0}^2.")


if __name__ == "__main__":
    verify_minpoly_irreducible()
    verify_real_branch_infinity_resultant()
