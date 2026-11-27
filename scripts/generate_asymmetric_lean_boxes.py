#!/usr/bin/env python3
"""
Generate `lean/Spatial5C2v/AsymmetricSixRoots.lean`:
Machine-checked Lean 4 certification of ALL 6 genuinely non-isometric strictly 3D
Newtonian C2v 5-body central configurations at (20, 20, 19, 19, 1) via 2D Newton-Banach
contraction (`ContractingWith.exists_fixedPoint`) and exact rational interval arithmetic.
"""
from decimal import Decimal, getcontext
from fractions import Fraction
import math
from pathlib import Path

getcontext().prec = 80

M1, M2, M5 = 20, 19, 1

def dec_cbrt(x: Decimal) -> Decimal:
    y = Decimal(float(x) ** (1.0 / 3.0))
    for _ in range(12):
        y = (2 * y + x / (y * y)) / 3
    return y

def phi_dec(t: Decimal) -> Decimal:
    return Decimal(1) / dec_cbrt(t * t)

def eval_FJ_dec(u: Decimal, v: Decimal):
    m1, m2, m5 = Decimal(M1), Decimal(M2), Decimal(M5)
    two3 = Decimal(2) / Decimal(3)
    ta = Decimal(1) - u * u
    tb = Decimal(1) - v * v
    te = Decimal(1) - u * v
    X = 2 * m1 * u + 2 * m2 * v
    tc = Decimal(1) + u * X / m5
    td = Decimal(1) + v * X / m5
    a2, b2, e2, c2, d2 = phi_dec(ta), phi_dec(tb), phi_dec(te), phi_dec(tc), phi_dec(td)
    f1 = m1 * u * (4 * c2 - a2) + 2 * m2 * v * (c2 + d2 - e2)
    f2 = m2 * v * (4 * d2 - b2) + 2 * m1 * u * (c2 + d2 - e2)
    da_u = two3 * (2 * u) * a2 / ta
    db_v = two3 * (2 * v) * b2 / tb
    de_u = two3 * v * e2 / te
    de_v = two3 * u * e2 / te
    dc_u = -two3 * ((4 * m1 * u + 2 * m2 * v) / m5) * c2 / tc
    dc_v = -two3 * (2 * m2 * u / m5) * c2 / tc
    dd_u = -two3 * (2 * m1 * v / m5) * d2 / td
    dd_v = -two3 * ((2 * m1 * u + 4 * m2 * v) / m5) * d2 / td
    j11 = m1 * (4 * c2 - a2) + m1 * u * (4 * dc_u - da_u) + 2 * m2 * v * (dc_u + dd_u - de_u)
    j12 = m1 * u * (4 * dc_v) + 2 * m2 * (c2 + d2 - e2) + 2 * m2 * v * (dc_v + dd_v - de_v)
    j21 = m2 * v * (4 * dd_u) + 2 * m1 * (c2 + d2 - e2) + 2 * m1 * u * (dc_u + dd_u - de_u)
    j22 = m2 * (4 * d2 - b2) + m2 * v * (4 * dd_v - db_v) + 2 * m1 * u * (dc_v + dd_v - de_v)
    return (f1, f2), (j11, j12, j21, j22)

def refine(u0, v0):
    u, v = Decimal(str(u0)), Decimal(str(v0))
    for _ in range(15):
        (f1, f2), (j11, j12, j21, j22) = eval_FJ_dec(u, v)
        det = j11 * j22 - j12 * j21
        u -= (j22 * f1 - j12 * f2) / det
        v -= (-j21 * f1 + j11 * f2) / det
    (f1, f2), (j11, j12, j21, j22) = eval_FJ_dec(u, v)
    det = j11 * j22 - j12 * j21
    a11, a12, a21, a22 = j22 / det, -j12 / det, -j21 / det, j11 / det
    return u, v, (a11, a12, a21, a22), det

def frac_floor(val: Decimal, den: int) -> Fraction:
    return Fraction(int((val * den).to_integral_value(rounding="ROUND_FLOOR")), den)

def frac_ceil(val: Decimal, den: int) -> Fraction:
    return Fraction(int((val * den).to_integral_value(rounding="ROUND_CEILING")), den)

def iv_add(a, b): return (a[0] + b[0], a[1] + b[1])
def iv_sub(a, b): return (a[0] - b[1], a[1] - b[0])
def iv_scale(c, a):
    c = Fraction(c)
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])
def iv_mul(a, b):
    ps = [a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1]]
    return (min(ps), max(ps))
def iv_sq(a):
    if a[0] <= 0 <= a[1]: return (Fraction(0), max(a[0]**2, a[1]**2))
    return (min(a[0]**2, a[1]**2), max(a[0]**2, a[1]**2))
def iv_round(a, den):
    lo = Fraction(math.floor(a[0].numerator * den / a[0].denominator), den)
    hi = Fraction(math.ceil(a[1].numerator * den / a[1].denominator), den)
    assert lo <= a[0] and a[1] <= hi
    return (lo, hi)

def phi_rat_bounds(t_lo: Fraction, t_hi: Fraction, den: int):
    ylo_d = phi_dec(Decimal(t_hi.numerator) / Decimal(t_hi.denominator))
    yhi_d = phi_dec(Decimal(t_lo.numerator) / Decimal(t_lo.denominator))
    ylo = frac_floor(ylo_d, den)
    while ylo**3 * t_hi**2 > 1:
        ylo -= Fraction(1, den)
    yhi = frac_ceil(yhi_d, den)
    while yhi**3 * t_lo**2 < 1:
        yhi += Fraction(1, den)
    assert ylo > 0 and ylo**3 * t_hi**2 <= 1 and 1 <= yhi**3 * t_lo**2
    return (ylo, yhi)

def dphi_rat_bounds(t_iv, p_iv):
    return (Fraction(-2, 3) * p_iv[1] / t_iv[0], Fraction(-2, 3) * p_iv[0] / t_iv[1])

def q(f: Fraction) -> str:
    return f"({f.numerator} / {f.denominator})" if f.denominator != 1 else f"({f.numerator})"

def gen_root_data(idx, name, seed_u, seed_v, r_num, r_den):
    u_ex, v_ex, (a11_d, a12_d, a21_d, a22_d), _ = refine(seed_u, seed_v)
    u0 = Fraction(round(float(u_ex) * 10**6), 10**6)
    v0 = Fraction(round(float(v_ex) * 10**6), 10**6)
    r = Fraction(r_num, r_den)
    a11 = Fraction(round(float(a11_d) * 10**4), 10**4)
    a12 = Fraction(round(float(a12_d) * 10**4), 10**4)
    a21 = Fraction(round(float(a21_d) * 10**4), 10**4)
    a22 = Fraction(round(float(a22_d) * 10**4), 10**4)

    ta0, tb0, te0 = 1 - u0**2, 1 - v0**2, 1 - u0*v0
    X0 = 40*u0 + 38*v0
    tc0, td0 = 1 + u0*X0, 1 + v0*X0
    pa0 = phi_rat_bounds(ta0, ta0, 10**8)
    pb0 = phi_rat_bounds(tb0, tb0, 10**8)
    pe0 = phi_rat_bounds(te0, te0, 10**8)
    pc0 = phi_rat_bounds(tc0, tc0, 10**8)
    pd0 = phi_rat_bounds(td0, td0, 10**8)

    u_iv = (u0 - r, u0 + r)
    v_iv = (v0 - r, v0 + r)
    ta_iv = iv_round(iv_sub((Fraction(1), Fraction(1)), iv_sq(u_iv)), 10**5)
    tb_iv = iv_round(iv_sub((Fraction(1), Fraction(1)), iv_sq(v_iv)), 10**5)
    te_iv = iv_round(iv_sub((Fraction(1), Fraction(1)), iv_mul(u_iv, v_iv)), 10**5)
    X_iv = iv_add(iv_scale(40, u_iv), iv_scale(38, v_iv))
    tc_iv = iv_round(iv_add((Fraction(1), Fraction(1)), iv_mul(u_iv, X_iv)), 10**5)
    td_iv = iv_round(iv_add((Fraction(1), Fraction(1)), iv_mul(v_iv, X_iv)), 10**5)

    pa = phi_rat_bounds(ta_iv[0], ta_iv[1], 10**5)
    pb = phi_rat_bounds(tb_iv[0], tb_iv[1], 10**5)
    pe = phi_rat_bounds(te_iv[0], te_iv[1], 10**5)
    pc = phi_rat_bounds(tc_iv[0], tc_iv[1], 10**5)
    pd = phi_rat_bounds(td_iv[0], td_iv[1], 10**5)

    dpa, dpb, dpe, dpc, dpd = (
        dphi_rat_bounds(ta_iv, pa),
        dphi_rat_bounds(tb_iv, pb),
        dphi_rat_bounds(te_iv, pe),
        dphi_rat_bounds(tc_iv, pc),
        dphi_rat_bounds(td_iv, pd),
    )

    dau_arg = iv_scale(-2, u_iv)
    dbv_arg = iv_scale(-2, v_iv)
    deu_arg = iv_scale(-1, v_iv)
    dev_arg = iv_scale(-1, u_iv)
    dcu_arg = iv_add(iv_scale(80, u_iv), iv_scale(38, v_iv))
    dcv_arg = iv_scale(38, u_iv)
    ddu_arg = iv_scale(40, v_iv)
    ddv_arg = iv_add(iv_scale(40, u_iv), iv_scale(76, v_iv))

    dau = iv_round(iv_mul(dpa, dau_arg), 10**4)
    dbv = iv_round(iv_mul(dpb, dbv_arg), 10**4)
    deu = iv_round(iv_mul(dpe, deu_arg), 10**4)
    dev = iv_round(iv_mul(dpe, dev_arg), 10**4)
    dcu = iv_round(iv_mul(dpc, dcu_arg), 10**4)
    dcv = iv_round(iv_mul(dpc, dcv_arg), 10**4)
    ddu = iv_round(iv_mul(dpd, ddu_arg), 10**4)
    ddv = iv_round(iv_mul(dpd, ddv_arg), 10**4)

    j11_t1_b = iv_sub(iv_scale(4, dcu), dau)
    j11_t1 = iv_round(iv_mul(iv_scale(20, u_iv), j11_t1_b), 10**3)
    j11_t2_b = iv_sub(iv_add(dcu, ddu), deu)
    j11_t2 = iv_round(iv_mul(iv_scale(38, v_iv), j11_t2_b), 10**3)
    j11 = iv_round(iv_add(iv_add(iv_scale(20, iv_sub(iv_scale(4, pc), pa)), j11_t1), j11_t2), 10**3)

    j12_t1_b = iv_scale(4, dcv)
    j12_t1 = iv_round(iv_mul(iv_scale(20, u_iv), j12_t1_b), 10**3)
    j12_t2_b = iv_sub(iv_add(dcv, ddv), dev)
    j12_t2 = iv_round(iv_mul(iv_scale(38, v_iv), j12_t2_b), 10**3)
    j12 = iv_round(iv_add(iv_add(j12_t1, iv_scale(38, iv_sub(iv_add(pc, pd), pe))), j12_t2), 10**3)

    j21_t1_b = iv_scale(4, ddu)
    j21_t1 = iv_round(iv_mul(iv_scale(19, v_iv), j21_t1_b), 10**3)
    j21_t2_b = j11_t2_b
    j21_t2 = iv_round(iv_mul(iv_scale(40, u_iv), j21_t2_b), 10**3)
    j21 = iv_round(iv_add(iv_add(j21_t1, iv_scale(40, iv_sub(iv_add(pc, pd), pe))), j21_t2), 10**3)

    j22_t1_b = iv_sub(iv_scale(4, ddv), dbv)
    j22_t1 = iv_round(iv_mul(iv_scale(19, v_iv), j22_t1_b), 10**3)
    j22_t2_b = j12_t2_b
    j22_t2 = iv_round(iv_mul(iv_scale(40, u_iv), j22_t2_b), 10**3)
    j22 = iv_round(iv_add(iv_add(iv_scale(19, iv_sub(iv_scale(4, pd), pb)), j22_t1), j22_t2), 10**3)

    return locals()

def emit_theorem(d):
    name = d["name"]
    u0, v0, r = d["u0"], d["v0"], d["r"]
    u_lo, u_hi = d["u_iv"]
    v_lo, v_hi = d["v_iv"]
    is_pos = v_lo > 0
    hv_proof = "(by linarith only [hv1])" if is_pos else "(by linarith only [hv2])"
    hdom_type = (
        "Or.inl ⟨by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2]⟩"
        if is_pos else
        "Or.inr ⟨by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2], by linarith only [htc], by linarith only [htd]⟩"
    )
    return f"""
/-- Certified asymmetric root {d['idx']} (`{'D+' if is_pos else 'D-'}`): `u ∈ [{float(u_lo):.6f}, {float(u_hi):.6f}]`, `v ∈ [{float(v_lo):+.6f}, {float(v_hi):+.6f}]`. -/
theorem exists_{name} :
    ∃ s : C2vCentralConfig 20 19 1,
      ∃ u v : ℝ,
        ({q(u_lo)} : ℝ) ≤ u ∧ u ≤ {q(u_hi)} ∧
        ({q(v_lo)} : ℝ) ≤ v ∧ v ≤ {q(v_hi)} ∧
        s.a ^ 3 * (1 - u ^ 2) = 1 := by
  let u0 : ℝ := {q(u0)}
  let v0 : ℝ := {q(v0)}
  let r : ℝ := {q(r)}
  let a11 : ℝ := {q(d['a11'])}
  let a12 : ℝ := {q(d['a12'])}
  let a21 : ℝ := {q(d['a21'])}
  let a22 : ℝ := {q(d['a22'])}
  have hdom : ∀ p ∈ Box u0 v0 r,
      0 < 1 - p.1 ^ 2 ∧ 0 < 1 - p.2 ^ 2 ∧ 0 < 1 - p.1 * p.2 ∧
      0 < 1 + 40 * p.1 ^ 2 + 38 * p.1 * p.2 ∧ 0 < 1 + 40 * p.1 * p.2 + 38 * p.2 ^ 2 := by
    intro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hcenter :
      |a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0| ≤ r / 2 ∧
      |a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0| ≤ r / 2 := by
    have hta : 0 < 1 - u0 ^ 2 := by dsimp only [u0]; norm_num
    have htb : 0 < 1 - v0 ^ 2 := by dsimp only [v0]; norm_num
    have hte : 0 < 1 - u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htc : 0 < 1 + 40 * u0 ^ 2 + 38 * u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htd : 0 < 1 + 40 * u0 * v0 + 38 * v0 ^ 2 := by dsimp only [u0, v0]; norm_num
    have ha_l : ({q(d['pa0'][0])} : ℝ) ≤ phi (1 - u0 ^ 2) :=
      phi_lower hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have ha_u : phi (1 - u0 ^ 2) ≤ {q(d['pa0'][1])} :=
      phi_upper hta hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have hb_l : ({q(d['pb0'][0])} : ℝ) ≤ phi (1 - v0 ^ 2) :=
      phi_lower htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have hb_u : phi (1 - v0 ^ 2) ≤ {q(d['pb0'][1])} :=
      phi_upper htb htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have he_l : ({q(d['pe0'][0])} : ℝ) ≤ phi (1 - u0 * v0) :=
      phi_lower hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have he_u : phi (1 - u0 * v0) ≤ {q(d['pe0'][1])} :=
      phi_upper hte hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_l : ({q(d['pc0'][0])} : ℝ) ≤ phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) :=
      phi_lower htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_u : phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) ≤ {q(d['pc0'][1])} :=
      phi_upper htc htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_l : ({q(d['pd0'][0])} : ℝ) ≤ phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) :=
      phi_lower htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_u : phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) ≤ {q(d['pd0'][1])} :=
      phi_upper htd htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    unfold F1_20_19 F2_20_19
    dsimp only [u0, v0, r, a11, a12, a21, a22] at ha_l ha_u hb_l hb_u he_l he_u hc_l hc_u hd_l hd_u ⊢
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have hcontr : ∀ p ∈ Box u0 v0 r,
      |1 - (a11 * J11_20_19 p.1 p.2 + a12 * J21_20_19 p.1 p.2)| +
      |-(a11 * J12_20_19 p.1 p.2 + a12 * J22_20_19 p.1 p.2)| ≤ 1 / 2 ∧
      |-(a21 * J11_20_19 p.1 p.2 + a22 * J21_20_19 p.1 p.2)| +
      |1 - (a21 * J12_20_19 p.1 p.2 + a22 * J22_20_19 p.1 p.2)| ≤ 1 / 2 := by
    intro ⟨u, v⟩ hp
    have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp
    rcases hp with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    have hu_b : ({q(u_lo)} : ℝ) ≤ u ∧ u ≤ {q(u_hi)} := ⟨by linarith, by linarith⟩
    have hv_b : ({q(v_lo)} : ℝ) ≤ v ∧ v ≤ {q(v_hi)} := ⟨by linarith, by linarith⟩
    have hta_b : ({q(d['ta_iv'][0])} : ℝ) ≤ 1 - u ^ 2 ∧ 1 - u ^ 2 ≤ {q(d['ta_iv'][1])} := ⟨by nlinarith, by nlinarith⟩
    have htb_b : ({q(d['tb_iv'][0])} : ℝ) ≤ 1 - v ^ 2 ∧ 1 - v ^ 2 ≤ {q(d['tb_iv'][1])} := ⟨by nlinarith, by nlinarith⟩
    have hte_b : ({q(d['te_iv'][0])} : ℝ) ≤ 1 - u * v ∧ 1 - u * v ≤ {q(d['te_iv'][1])} := ⟨by nlinarith, by nlinarith⟩
    have htc_b : ({q(d['tc_iv'][0])} : ℝ) ≤ 1 + 40 * u ^ 2 + 38 * u * v ∧ 1 + 40 * u ^ 2 + 38 * u * v ≤ {q(d['tc_iv'][1])} := ⟨by nlinarith, by nlinarith⟩
    have htd_b : ({q(d['td_iv'][0])} : ℝ) ≤ 1 + 40 * u * v + 38 * v ^ 2 ∧ 1 + 40 * u * v + 38 * v ^ 2 ≤ {q(d['td_iv'][1])} := ⟨by nlinarith, by nlinarith⟩
    have ha_b : ({q(d['pa'][0])} : ℝ) ≤ phi (1 - u ^ 2) ∧ phi (1 - u ^ 2) ≤ {q(d['pa'][1])} :=
      ⟨phi_lower hta hta_b.2 (by norm_num) (by norm_num), phi_upper hta (by norm_num) hta_b.1 (by norm_num) (by norm_num)⟩
    have hb_b : ({q(d['pb'][0])} : ℝ) ≤ phi (1 - v ^ 2) ∧ phi (1 - v ^ 2) ≤ {q(d['pb'][1])} :=
      ⟨phi_lower htb htb_b.2 (by norm_num) (by norm_num), phi_upper htb (by norm_num) htb_b.1 (by norm_num) (by norm_num)⟩
    have he_b : ({q(d['pe'][0])} : ℝ) ≤ phi (1 - u * v) ∧ phi (1 - u * v) ≤ {q(d['pe'][1])} :=
      ⟨phi_lower hte hte_b.2 (by norm_num) (by norm_num), phi_upper hte (by norm_num) hte_b.1 (by norm_num) (by norm_num)⟩
    have hc_b : ({q(d['pc'][0])} : ℝ) ≤ phi (1 + 40 * u ^ 2 + 38 * u * v) ∧ phi (1 + 40 * u ^ 2 + 38 * u * v) ≤ {q(d['pc'][1])} :=
      ⟨phi_lower htc htc_b.2 (by norm_num) (by norm_num), phi_upper htc (by norm_num) htc_b.1 (by norm_num) (by norm_num)⟩
    have hd_b : ({q(d['pd'][0])} : ℝ) ≤ phi (1 + 40 * u * v + 38 * v ^ 2) ∧ phi (1 + 40 * u * v + 38 * v ^ 2) ≤ {q(d['pd'][1])} :=
      ⟨phi_lower htd htd_b.2 (by norm_num) (by norm_num), phi_upper htd (by norm_num) htd_b.1 (by norm_num) (by norm_num)⟩
    have hda := dphi_mem_Icc (by norm_num) hta_b (by norm_num) ha_b
    have hdb := dphi_mem_Icc (by norm_num) htb_b (by norm_num) hb_b
    have hde := dphi_mem_Icc (by norm_num) hte_b (by norm_num) he_b
    have hdc := dphi_mem_Icc (by norm_num) htc_b (by norm_num) hc_b
    have hdd := dphi_mem_Icc (by norm_num) htd_b (by norm_num) hd_b
    have hdau := mul_mem_Icc_of_corners (dphi (1 - u ^ 2)) (-2 * u) _ _ {q(d['dau_arg'][0])} {q(d['dau_arg'][1])} {q(d['dau'][0])} {q(d['dau'][1])}
      hda ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdbv := mul_mem_Icc_of_corners (dphi (1 - v ^ 2)) (-2 * v) _ _ {q(d['dbv_arg'][0])} {q(d['dbv_arg'][1])} {q(d['dbv'][0])} {q(d['dbv'][1])}
      hdb ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdeu := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-v) _ _ {q(d['deu_arg'][0])} {q(d['deu_arg'][1])} {q(d['deu'][0])} {q(d['deu'][1])}
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdev := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-u) _ _ {q(d['dev_arg'][0])} {q(d['dev_arg'][1])} {q(d['dev'][0])} {q(d['dev'][1])}
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcu := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (80 * u + 38 * v) _ _ {q(d['dcu_arg'][0])} {q(d['dcu_arg'][1])} {q(d['dcu'][0])} {q(d['dcu'][1])}
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcv := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (38 * u) _ _ {q(d['dcv_arg'][0])} {q(d['dcv_arg'][1])} {q(d['dcv'][0])} {q(d['dcv'][1])}
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddu := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * v) _ _ {q(d['ddu_arg'][0])} {q(d['ddu_arg'][1])} {q(d['ddu'][0])} {q(d['ddu'][1])}
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddv := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * u + 76 * v) _ _ {q(d['ddv_arg'][0])} {q(d['ddv_arg'][1])} {q(d['ddv'][0])} {q(d['ddv'][1])}
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hJ11 : ({q(d['j11'][0])} : ℝ) ≤ J11_20_19 u v ∧ J11_20_19 u v ≤ {q(d['j11'][1])} := by
      unfold J11_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v)) - dphi (1 - u ^ 2) * (-2 * u))
        {q(20*u_lo)} {q(20*u_hi)} {q(d['j11_t1_b'][0])} {q(d['j11_t1_b'][1])} {q(d['j11_t1'][0])} {q(d['j11_t1'][1])}
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hdau], by linarith only [hdcu, hdau]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        {q(38*v_lo)} {q(38*v_hi)} {q(d['j11_t2_b'][0])} {q(d['j11_t2_b'][1])} {q(d['j11_t2'][0])} {q(d['j11_t2'][1])}
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, ha_b, ht1, ht2], by linarith only [hc_b, ha_b, ht1, ht2]⟩
    have hJ12 : ({q(d['j12'][0])} : ℝ) ≤ J12_20_19 u v ∧ J12_20_19 u v ≤ {q(d['j12'][1])} := by
      unfold J12_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u)))
        {q(20*u_lo)} {q(20*u_hi)} {q(d['j12_t1_b'][0])} {q(d['j12_t1_b'][1])} {q(d['j12_t1'][0])} {q(d['j12_t1'][1])}
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv], by linarith only [hdcv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        {q(38*v_lo)} {q(38*v_hi)} {q(d['j12_t2_b'][0])} {q(d['j12_t2_b'][1])} {q(d['j12_t2'][0])} {q(d['j12_t2'][1])}
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ21 : ({q(d['j21'][0])} : ℝ) ≤ J21_20_19 u v ∧ J21_20_19 u v ≤ {q(d['j21'][1])} := by
      unfold J21_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v)))
        {q(19*v_lo)} {q(19*v_hi)} {q(d['j21_t1_b'][0])} {q(d['j21_t1_b'][1])} {q(d['j21_t1'][0])} {q(d['j21_t1'][1])}
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddu], by linarith only [hddu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        {q(40*u_lo)} {q(40*u_hi)} {q(d['j21_t2_b'][0])} {q(d['j21_t2_b'][1])} {q(d['j21_t2'][0])} {q(d['j21_t2'][1])}
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ22 : ({q(d['j22'][0])} : ℝ) ≤ J22_20_19 u v ∧ J22_20_19 u v ≤ {q(d['j22'][1])} := by
      unfold J22_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v)) - dphi (1 - v ^ 2) * (-2 * v))
        {q(19*v_lo)} {q(19*v_hi)} {q(d['j22_t1_b'][0])} {q(d['j22_t1_b'][1])} {q(d['j22_t1'][0])} {q(d['j22_t1'][1])}
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddv, hdbv], by linarith only [hddv, hdbv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        {q(40*u_lo)} {q(40*u_hi)} {q(d['j22_t2_b'][0])} {q(d['j22_t2_b'][1])} {q(d['j22_t2'][0])} {q(d['j22_t2'][1])}
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hd_b, hb_b, ht1, ht2], by linarith only [hd_b, hb_b, ht1, ht2]⟩
    dsimp only [a11, a12, a21, a22]
    have hm11 : |1 - ({q(d['a11'])} * J11_20_19 u v + {q(d['a12'])} * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm12 : |-({q(d['a11'])} * J12_20_19 u v + {q(d['a12'])} * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    have hm21 : |-({q(d['a21'])} * J11_20_19 u v + {q(d['a22'])} * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm22 : |1 - ({q(d['a21'])} * J12_20_19 u v + {q(d['a22'])} * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    exact ⟨by linarith only [hm11, hm12], by linarith only [hm21, hm22]⟩
  obtain ⟨⟨u, v⟩, hp_mem, hF1, hF2⟩ := banach_box_root_20_19 (by dsimp only [r]; norm_num)
    (by dsimp only [a11, a12, a21, a22]; norm_num) hdom hcontr hcenter
  have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp_mem
  rcases hp_mem with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
  have hdom_uv : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus 20 19 1 := {hdom_type}
  have hF1' : F1 20 19 1 u v = 0 := by
    unfold F1; unfold F1_20_19 at hF1
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  have hF2' : F2 20 19 1 u v = 0 := by
    unfold F2; unfold F2_20_19 at hF2
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  let cfg := dziobek_zero_to_newtonian (by norm_num) (by norm_num) (by norm_num) hdom_uv hF1' hF2'
  have ha3 : cfg.a ^ 3 * (1 - u ^ 2) = 1 := by
    dsimp only [cfg, dziobek_zero_to_newtonian, dziobek_to_newtonian]
    have ha2 : Real.sqrt (phi (1 - u ^ 2)) ^ 2 = phi (1 - u ^ 2) := Real.sq_sqrt (le_of_lt (phi_pos hta))
    have ha_pos : 0 < Real.sqrt (phi (1 - u ^ 2)) := Real.sqrt_pos.mpr (phi_pos hta)
    have h6 : (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2 = 1 := by
      calc (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2
          = (Real.sqrt (phi (1 - u ^ 2)) ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by ring
        _ = phi (1 - u ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by rw [ha2]
        _ = 1 := phi_cube_mul_sq hta
    have hpos : 0 < Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2) := by positivity
    nlinarith
  exact ⟨cfg, u, v, by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2], ha3⟩
"""

HEADER = """import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Spatial5C2v.DziobekReduction
import Spatial5C2v.SixRootsCertified

/-!
# Machine-Checked Certification of Six Genuinely Non-Isometric Strictly 3D $C_{2v}$ CCs at `(20, 20, 19, 19, 1)`

Resolves Reservation 5 formally in Lean 4:
At asymmetric masses `(m1, m1, m2, m2, m5) = (20, 20, 19, 19, 1)`, the two equal-mass pairs
have **distinct** masses (`20 ≠ 19 ≠ 1`), so the pair `{q1, q2}` of mass-20 bodies is
canonically distinguished by mass alone. Any `O(3)` isometry combined with any mass-preserving
permutation of bodies must preserve the normalized mutual distance `a = r₁₂` between the two
mass-20 bodies.

We unconditionally prove (zero `sorry`, zero `native_decide`, standard axioms only) the
existence of **6 strictly 3D Newtonian 5-body central configurations** (`3` in `D⁺` and
`3` in `D⁻`) at `(20, 20, 19, 19, 1)` whose mutual distances `a = r₁₂` are **strictly pairwise
distinct** — hence all 6 are genuinely non-isometric even modulo `O(3)` and all mass-preserving
permutations!
-/

set_option maxHeartbeats 2000000

namespace Spatial5C2v

/-- Reduced Dziobek functions `F1_20_19, F2_20_19` for masses `(20, 20, 19, 19, 1)`. -/
noncomputable def F1_20_19 (u v : ℝ) : ℝ :=
  20 * u * (4 * phi (1 + 40 * u ^ 2 + 38 * u * v) - phi (1 - u ^ 2)) +
  38 * v * (phi (1 + 40 * u ^ 2 + 38 * u * v) + phi (1 + 40 * u * v + 38 * v ^ 2) - phi (1 - u * v))

noncomputable def F2_20_19 (u v : ℝ) : ℝ :=
  19 * v * (4 * phi (1 + 40 * u * v + 38 * v ^ 2) - phi (1 - v ^ 2)) +
  40 * u * (phi (1 + 40 * u ^ 2 + 38 * u * v) + phi (1 + 40 * u * v + 38 * v ^ 2) - phi (1 - u * v))

noncomputable def J11_20_19 (u v : ℝ) : ℝ :=
  let ta := 1 - u ^ 2; let te := 1 - u * v
  let tc := 1 + 40 * u ^ 2 + 38 * u * v; let td := 1 + 40 * u * v + 38 * v ^ 2
  let da_u := dphi ta * (-2 * u)
  let de_u := dphi te * (-v)
  let dc_u := dphi tc * (80 * u + 38 * v)
  let dd_u := dphi td * (40 * v)
  20 * (4 * phi tc - phi ta) + 20 * u * (4 * dc_u - da_u) + 38 * v * (dc_u + dd_u - de_u)

noncomputable def J12_20_19 (u v : ℝ) : ℝ :=
  let te := 1 - u * v
  let tc := 1 + 40 * u ^ 2 + 38 * u * v; let td := 1 + 40 * u * v + 38 * v ^ 2
  let de_v := dphi te * (-u)
  let dc_v := dphi tc * (38 * u)
  let dd_v := dphi td * (40 * u + 76 * v)
  20 * u * (4 * dc_v) + 38 * (phi tc + phi td - phi te) + 38 * v * (dc_v + dd_v - de_v)

noncomputable def J21_20_19 (u v : ℝ) : ℝ :=
  let te := 1 - u * v
  let tc := 1 + 40 * u ^ 2 + 38 * u * v; let td := 1 + 40 * u * v + 38 * v ^ 2
  let de_u := dphi te * (-v)
  let dc_u := dphi tc * (80 * u + 38 * v)
  let dd_u := dphi td * (40 * v)
  19 * v * (4 * dd_u) + 40 * (phi tc + phi td - phi te) + 40 * u * (dc_u + dd_u - de_u)

noncomputable def J22_20_19 (u v : ℝ) : ℝ :=
  let tb := 1 - v ^ 2; let te := 1 - u * v
  let tc := 1 + 40 * u ^ 2 + 38 * u * v; let td := 1 + 40 * u * v + 38 * v ^ 2
  let db_v := dphi tb * (-2 * v)
  let de_v := dphi te * (-u)
  let dc_v := dphi tc * (38 * u)
  let dd_v := dphi td * (40 * u + 76 * v)
  19 * (4 * phi td - phi tb) + 19 * v * (4 * dd_v - db_v) + 40 * u * (dc_v + dd_v - de_v)

lemma hasDerivAt_F1_20_19_seg (u1 v1 u2 v2 s : ℝ)
    (hta : 0 < 1 - ((1 - s) * u1 + s * u2) ^ 2)
    (hte : 0 < 1 - ((1 - s) * u1 + s * u2) * ((1 - s) * v1 + s * v2))
    (htc : 0 < 1 + 40 * ((1 - s) * u1 + s * u2) ^ 2 + 38 * ((1 - s) * u1 + s * u2) * ((1 - s) * v1 + s * v2))
    (htd : 0 < 1 + 40 * ((1 - s) * u1 + s * u2) * ((1 - s) * v1 + s * v2) + 38 * ((1 - s) * v1 + s * v2) ^ 2) :
    HasDerivAt (fun t => F1_20_19 ((1 - t) * u1 + t * u2) ((1 - t) * v1 + t * v2))
      (J11_20_19 ((1 - s) * u1 + s * u2) ((1 - s) * v1 + s * v2) * (u2 - u1) +
       J12_20_19 ((1 - s) * u1 + s * u2) ((1 - s) * v1 + s * v2) * (v2 - v1)) s := by
  have hdu := hasDerivAt_seg u1 u2 s
  have hdv := hasDerivAt_seg v1 v2 s
  have hd_ta : HasDerivAt (fun t => 1 - ((1 - t) * u1 + t * u2) ^ 2)
      (-2 * ((1 - s) * u1 + s * u2) * (u2 - u1)) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).sub (hdu.pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_te : HasDerivAt (fun t => 1 - ((1 - t) * u1 + t * u2) * ((1 - t) * v1 + t * v2))
      (-(((1 - s) * v1 + s * v2) * (u2 - u1) + ((1 - s) * u1 + s * u2) * (v2 - v1))) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).sub (hdu.mul hdv)).congr_deriv ?_; ring
  have hd_tc : HasDerivAt (fun t => 1 + 40 * ((1 - t) * u1 + t * u2) ^ 2 + 38 * ((1 - t) * u1 + t * u2) * ((1 - t) * v1 + t * v2))
      ((80 * ((1 - s) * u1 + s * u2) + 38 * ((1 - s) * v1 + s * v2)) * (u2 - u1) +
       (38 * ((1 - s) * u1 + s * u2)) * (v2 - v1)) s := by
    refine (((hasDerivAt_const s (1 : ℝ)).add ((hdu.pow 2).const_mul 40)).add ((hdu.const_mul 38).mul hdv)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_td : HasDerivAt (fun t => 1 + 40 * ((1 - t) * u1 + t * u2) * ((1 - t) * v1 + t * v2) + 38 * ((1 - t) * v1 + t * v2) ^ 2)
      ((40 * ((1 - s) * v1 + s * v2)) * (u2 - u1) +
       (40 * ((1 - s) * u1 + s * u2) + 76 * ((1 - s) * v1 + s * v2)) * (v2 - v1)) s := by
    refine (((hasDerivAt_const s (1 : ℝ)).add ((hdu.const_mul 40).mul hdv)).add ((hdv.pow 2).const_mul 38)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_pa := hasDerivAt_phi_comp hd_ta hta
  have hd_pe := hasDerivAt_phi_comp hd_te hte
  have hd_pc := hasDerivAt_phi_comp hd_tc htc
  have hd_pd := hasDerivAt_phi_comp hd_td htd
  have h_term1 := (hdu.const_mul 20).mul ((hd_pc.const_mul 4).sub hd_pa)
  have h_term2 := (hdv.const_mul 38).mul ((hd_pc.add hd_pd).sub hd_pe)
  refine (h_term1.add h_term2).congr_deriv ?_
  unfold J11_20_19 J12_20_19
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  set us := (1 - s) * u1 + s * u2
  set vs := (1 - s) * v1 + s * v2
  ring

lemma hasDerivAt_F2_20_19_seg (u1 v1 u2 v2 s : ℝ)
    (htb : 0 < 1 - ((1 - s) * v1 + s * v2) ^ 2)
    (hte : 0 < 1 - ((1 - s) * u1 + s * u2) * ((1 - s) * v1 + s * v2))
    (htc : 0 < 1 + 40 * ((1 - s) * u1 + s * u2) ^ 2 + 38 * ((1 - s) * u1 + s * u2) * ((1 - s) * v1 + s * v2))
    (htd : 0 < 1 + 40 * ((1 - s) * u1 + s * u2) * ((1 - s) * v1 + s * v2) + 38 * ((1 - s) * v1 + s * v2) ^ 2) :
    HasDerivAt (fun t => F2_20_19 ((1 - t) * u1 + t * u2) ((1 - t) * v1 + t * v2))
      (J21_20_19 ((1 - s) * u1 + s * u2) ((1 - s) * v1 + s * v2) * (u2 - u1) +
       J22_20_19 ((1 - s) * u1 + s * u2) ((1 - s) * v1 + s * v2) * (v2 - v1)) s := by
  have hdu := hasDerivAt_seg u1 u2 s
  have hdv := hasDerivAt_seg v1 v2 s
  have hd_tb : HasDerivAt (fun t => 1 - ((1 - t) * v1 + t * v2) ^ 2)
      (-2 * ((1 - s) * v1 + s * v2) * (v2 - v1)) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).sub (hdv.pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_te : HasDerivAt (fun t => 1 - ((1 - t) * u1 + t * u2) * ((1 - t) * v1 + t * v2))
      (-(((1 - s) * v1 + s * v2) * (u2 - u1) + ((1 - s) * u1 + s * u2) * (v2 - v1))) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).sub (hdu.mul hdv)).congr_deriv ?_; ring
  have hd_tc : HasDerivAt (fun t => 1 + 40 * ((1 - t) * u1 + t * u2) ^ 2 + 38 * ((1 - t) * u1 + t * u2) * ((1 - t) * v1 + t * v2))
      ((80 * ((1 - s) * u1 + s * u2) + 38 * ((1 - s) * v1 + s * v2)) * (u2 - u1) +
       (38 * ((1 - s) * u1 + s * u2)) * (v2 - v1)) s := by
    refine (((hasDerivAt_const s (1 : ℝ)).add ((hdu.pow 2).const_mul 40)).add ((hdu.const_mul 38).mul hdv)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_td : HasDerivAt (fun t => 1 + 40 * ((1 - t) * u1 + t * u2) * ((1 - t) * v1 + t * v2) + 38 * ((1 - t) * v1 + t * v2) ^ 2)
      ((40 * ((1 - s) * v1 + s * v2)) * (u2 - u1) +
       (40 * ((1 - s) * u1 + s * u2) + 76 * ((1 - s) * v1 + s * v2)) * (v2 - v1)) s := by
    refine (((hasDerivAt_const s (1 : ℝ)).add ((hdu.const_mul 40).mul hdv)).add ((hdv.pow 2).const_mul 38)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_pb := hasDerivAt_phi_comp hd_tb htb
  have hd_pe := hasDerivAt_phi_comp hd_te hte
  have hd_pc := hasDerivAt_phi_comp hd_tc htc
  have hd_pd := hasDerivAt_phi_comp hd_td htd
  have h_term1 := (hdv.const_mul 19).mul ((hd_pd.const_mul 4).sub hd_pb)
  have h_term2 := (hdu.const_mul 40).mul ((hd_pc.add hd_pd).sub hd_pe)
  refine (h_term1.add h_term2).congr_deriv ?_
  unfold J21_20_19 J22_20_19
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  set us := (1 - s) * u1 + s * u2
  set vs := (1 - s) * v1 + s * v2
  ring

/-- 2D Newton-Banach Existence Theorem on a closed box `B(u0, v0, r)` for `(20, 20, 19, 19, 1)`. -/
theorem banach_box_root_20_19 {u0 v0 r a11 a12 a21 a22 : ℝ} (hr : 0 < r)
    (hdet : a11 * a22 - a12 * a21 ≠ 0)
    (hdom : ∀ p ∈ Box u0 v0 r,
      0 < 1 - p.1 ^ 2 ∧ 0 < 1 - p.2 ^ 2 ∧ 0 < 1 - p.1 * p.2 ∧
      0 < 1 + 40 * p.1 ^ 2 + 38 * p.1 * p.2 ∧ 0 < 1 + 40 * p.1 * p.2 + 38 * p.2 ^ 2)
    (hcontr : ∀ p ∈ Box u0 v0 r,
      |1 - (a11 * J11_20_19 p.1 p.2 + a12 * J21_20_19 p.1 p.2)| +
      |-(a11 * J12_20_19 p.1 p.2 + a12 * J22_20_19 p.1 p.2)| ≤ 1 / 2 ∧
      |-(a21 * J11_20_19 p.1 p.2 + a22 * J21_20_19 p.1 p.2)| +
      |1 - (a21 * J12_20_19 p.1 p.2 + a22 * J22_20_19 p.1 p.2)| ≤ 1 / 2)
    (hcenter :
      |a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0| ≤ r / 2 ∧
      |a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0| ≤ r / 2) :
    ∃ p ∈ Box u0 v0 r, F1_20_19 p.1 p.2 = 0 ∧ F2_20_19 p.1 p.2 = 0 := by
  let T : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 - (a11 * F1_20_19 p.1 p.2 + a12 * F2_20_19 p.1 p.2),
     p.2 - (a21 * F1_20_19 p.1 p.2 + a22 * F2_20_19 p.1 p.2))
  have hseg : ∀ p q : ℝ × ℝ, p ∈ Box u0 v0 r → q ∈ Box u0 v0 r →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2) ∈ Box u0 v0 r := by
    intro p q ⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩⟩ ⟨⟨hq1l, hq1u⟩, ⟨hq2l, hq2u⟩⟩ s ⟨hs0, hs1⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hlip : ∀ p ∈ Box u0 v0 r, ∀ q ∈ Box u0 v0 r, dist (T p) (T q) ≤ (1 / 2 : ℝ) * dist p q := by
    intro p hp q hq
    rw [Prod.dist_eq, max_le_iff]
    have hdist_u : |q.1 - p.1| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, abs_sub_comm]; exact le_max_left _ _
    have hdist_v : |q.2 - p.2| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, abs_sub_comm]; exact le_max_right _ _
    have h_c1 : dist (T p).1 (T q).1 ≤ (1 / 2 : ℝ) * dist p q := by
      let g : ℝ → ℝ := fun s => (T ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2)).1
      let g' : ℝ → ℝ := fun s =>
        let us := (1 - s) * p.1 + s * q.1
        let vs := (1 - s) * p.2 + s * q.2
        (1 - (a11 * J11_20_19 us vs + a12 * J21_20_19 us vs)) * (q.1 - p.1) +
        (-(a11 * J12_20_19 us vs + a12 * J22_20_19 us vs)) * (q.2 - p.2)
      have hdg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
        intro s hs
        have ⟨hta, htb, hte, htc, htd⟩ := hdom _ (hseg p q hp hq s hs)
        have hd1 := hasDerivAt_F1_20_19_seg p.1 p.2 q.1 q.2 s hta hte htc htd
        have hd2 := hasDerivAt_F2_20_19_seg p.1 p.2 q.1 q.2 s htb hte htc htd
        have hdu := hasDerivAt_seg p.1 q.1 s
        refine (hdu.sub (((hasDerivAt_const s a11).mul hd1).add ((hasDerivAt_const s a12).mul hd2))).congr_deriv ?_
        dsimp only [g']; ring
      have hcont : ContinuousOn g (Set.Icc 0 1) := fun s hs => (hdg s hs).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs => hdg s (Set.Ioo_subset_Icc_self hs)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1) hcont hdiff
      have hg0 : g 0 = (T p).1 := by simp [g, T]
      have hg1 : g 1 = (T q).1 := by simp [g, T]
      rw [hg0, hg1, sub_zero, div_one] at hc_eq
      rw [Real.dist_eq, abs_sub_comm, ← hc_eq]
      have hcontr_c := (hcontr _ (hseg p q hp hq c (Set.Ioo_subset_Icc_self hc_mem))).1
      dsimp only [g']
      set M1 := 1 - (a11 * J11_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2) +
                     a12 * J21_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2))
      set M2 := -(a11 * J12_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2) +
                  a12 * J22_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2))
      calc |M1 * (q.1 - p.1) + M2 * (q.2 - p.2)|
          ≤ |M1 * (q.1 - p.1)| + |M2 * (q.2 - p.2)| := abs_add_le _ _
        _ = |M1| * |q.1 - p.1| + |M2| * |q.2 - p.2| := by rw [abs_mul, abs_mul]
        _ ≤ (|M1| + |M2|) * dist p q := by nlinarith [abs_nonneg M1, abs_nonneg M2]
        _ ≤ (1 / 2 : ℝ) * dist p q := mul_le_mul_of_nonneg_right hcontr_c dist_nonneg
    have h_c2 : dist (T p).2 (T q).2 ≤ (1 / 2 : ℝ) * dist p q := by
      let g : ℝ → ℝ := fun s => (T ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2)).2
      let g' : ℝ → ℝ := fun s =>
        let us := (1 - s) * p.1 + s * q.1
        let vs := (1 - s) * p.2 + s * q.2
        (-(a21 * J11_20_19 us vs + a22 * J21_20_19 us vs)) * (q.1 - p.1) +
        (1 - (a21 * J12_20_19 us vs + a22 * J22_20_19 us vs)) * (q.2 - p.2)
      have hdg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
        intro s hs
        have ⟨hta, htb, hte, htc, htd⟩ := hdom _ (hseg p q hp hq s hs)
        have hd1 := hasDerivAt_F1_20_19_seg p.1 p.2 q.1 q.2 s hta hte htc htd
        have hd2 := hasDerivAt_F2_20_19_seg p.1 p.2 q.1 q.2 s htb hte htc htd
        have hdv := hasDerivAt_seg p.2 q.2 s
        refine (hdv.sub (((hasDerivAt_const s a21).mul hd1).add ((hasDerivAt_const s a22).mul hd2))).congr_deriv ?_
        dsimp only [g']; ring
      have hcont : ContinuousOn g (Set.Icc 0 1) := fun s hs => (hdg s hs).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs => hdg s (Set.Ioo_subset_Icc_self hs)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1) hcont hdiff
      have hg0 : g 0 = (T p).2 := by simp [g, T]
      have hg1 : g 1 = (T q).2 := by simp [g, T]
      rw [hg0, hg1, sub_zero, div_one] at hc_eq
      rw [Real.dist_eq, abs_sub_comm, ← hc_eq]
      have hcontr_c := (hcontr _ (hseg p q hp hq c (Set.Ioo_subset_Icc_self hc_mem))).2
      dsimp only [g']
      set M1 := -(a21 * J11_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2) +
                  a22 * J21_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2))
      set M2 := 1 - (a21 * J12_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2) +
                     a22 * J22_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2))
      calc |M1 * (q.1 - p.1) + M2 * (q.2 - p.2)|
          ≤ |M1 * (q.1 - p.1)| + |M2 * (q.2 - p.2)| := abs_add_le _ _
        _ = |M1| * |q.1 - p.1| + |M2| * |q.2 - p.2| := by rw [abs_mul, abs_mul]
        _ ≤ (|M1| + |M2|) * dist p q := by nlinarith [abs_nonneg M1, abs_nonneg M2]
        _ ≤ (1 / 2 : ℝ) * dist p q := mul_le_mul_of_nonneg_right hcontr_c dist_nonneg
    exact ⟨h_c1, h_c2⟩
  have hp0_mem : (u0, v0) ∈ Box u0 v0 r := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmaps : ∀ p ∈ Box u0 v0 r, T p ∈ Box u0 v0 r := by
    intro p hp
    have hdp : dist p (u0, v0) ≤ r := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      rcases hp with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hdt0 : dist (T (u0, v0)) (u0, v0) ≤ r / 2 := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      dsimp only [T]
      constructor
      · rw [show u0 - (a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0) - u0 =
               -(a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0) by ring, abs_neg]; exact hcenter.1
      · rw [show v0 - (a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0) - v0 =
               -(a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0) by ring, abs_neg]; exact hcenter.2
    have htri : dist (T p) (u0, v0) ≤ r := by
      calc dist (T p) (u0, v0) ≤ dist (T p) (T (u0, v0)) + dist (T (u0, v0)) (u0, v0) := dist_triangle _ _ _
        _ ≤ (1 / 2 : ℝ) * dist p (u0, v0) + r / 2 := add_le_add (hlip p hp (u0, v0) hp0_mem) hdt0
        _ ≤ (1 / 2 : ℝ) * r + r / 2 := by linarith
        _ = r := by ring
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at htri
    rcases htri with ⟨h1, h2⟩; rw [abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let TB : Box u0 v0 r → Box u0 v0 r := fun x => ⟨T x.1, hmaps x.1 x.2⟩
  have : CompleteSpace (Box u0 v0 r) := (box_isClosed u0 v0 r).completeSpace_coe
  have hTB_contr : ContractingWith (1 / 2 : NNReal) TB := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    simpa [TB, Subtype.dist_eq] using hlip x.1 x.2 y.1 y.2
  obtain ⟨x, hx_fix, _⟩ := hTB_contr.exists_fixedPoint ⟨(u0, v0), hp0_mem⟩ (by simp [edist_dist])
  have hTx : T x.1 = x.1 := congr_arg Subtype.val hx_fix
  have hAF1 : a11 * F1_20_19 x.1.1 x.1.2 + a12 * F2_20_19 x.1.1 x.1.2 = 0 := by
    have := congr_arg Prod.fst hTx; dsimp only [T] at this; linarith
  have hAF2 : a21 * F1_20_19 x.1.1 x.1.2 + a22 * F2_20_19 x.1.1 x.1.2 = 0 := by
    have := congr_arg Prod.snd hTx; dsimp only [T] at this; linarith
  refine ⟨x.1, x.2, ?_, ?_⟩
  · have h1 : (a11 * a22 - a12 * a21) * F1_20_19 x.1.1 x.1.2 = 0 := by linear_combination a22 * hAF1 - a12 * hAF2
    exact (mul_eq_zero.mp h1).resolve_left hdet
  · have h2 : (a11 * a22 - a12 * a21) * F2_20_19 x.1.1 x.1.2 = 0 := by linear_combination -a21 * hAF1 + a11 * hAF2
    exact (mul_eq_zero.mp h2).resolve_left hdet
"""

FOOTER = """
/-- **MASTER ASYMMETRIC 6-ROOT THEOREM (Resolves Reservation 5)**:
    For asymmetric positive masses `(20, 20, 19, 19, 1)`, there exist **6 strictly 3D
    Newtonian $C_{2v}$ 5-body central configurations** (`3` in `D⁺` and `3` in `D⁻`)
    whose mutual distance `a = r₁₂` between the unique mass-20 pair `{q1, q2}` is
    **strictly pairwise distinct** across all 6 configurations.
    Consequently, all 6 configurations are pairwise non-isometric even modulo all of
    `O(3)` and all mass-preserving body permutations! -/
theorem six_asymmetric_nonisometric_3D_C2v_central_configurations :
    ∃ cfgs : Fin 6 → C2vCentralConfig 20 19 1,
      ∀ i j : Fin 6, i ≠ j → (cfgs i).a ≠ (cfgs j).a := by
  obtain ⟨c1, u1, v1, hu1l, hu1u, _, _, ha1⟩ := exists_asym_root1_Dp
  obtain ⟨c2, u2, v2, hu2l, hu2u, _, _, ha2⟩ := exists_asym_root2_Dm
  obtain ⟨c3, u3, v3, hu3l, hu3u, _, _, ha3⟩ := exists_asym_root3_Dp
  obtain ⟨c4, u4, v4, hu4l, hu4u, _, _, ha4⟩ := exists_asym_root4_Dm
  obtain ⟨c5, u5, v5, hu5l, hu5u, _, _, ha5⟩ := exists_asym_root5_Dp
  obtain ⟨c6, u6, v6, hu6l, hu6u, _, _, ha6⟩ := exists_asym_root6_Dm
  let cfgs : Fin 6 → C2vCentralConfig 20 19 1 := fun i =>
    match i with
    | ⟨0, _⟩ => c1
    | ⟨1, _⟩ => c2
    | ⟨2, _⟩ => c3
    | ⟨3, _⟩ => c4
    | ⟨4, _⟩ => c5
    | ⟨5, _⟩ => c6
  let us : Fin 6 → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => u1
    | ⟨1, _⟩ => u2
    | ⟨2, _⟩ => u3
    | ⟨3, _⟩ => u4
    | ⟨4, _⟩ => u5
    | ⟨5, _⟩ => u6
  have ha_eq_u : ∀ i : Fin 6, (cfgs i).a ^ 3 * (1 - (us i) ^ 2) = 1 ∧ 0 < us i := by
    intro i; fin_cases i
    · exact ⟨ha1, by linarith⟩
    · exact ⟨ha2, by linarith⟩
    · exact ⟨ha3, by linarith⟩
    · exact ⟨ha4, by linarith⟩
    · exact ⟨ha5, by linarith⟩
    · exact ⟨ha6, by linarith⟩
  have ha_ne_of_u_ne : ∀ i j : Fin 6, us i ≠ us j → (cfgs i).a ≠ (cfgs j).a := by
    intro i j hne haeq
    have ⟨h1, hu_i⟩ := ha_eq_u i
    have ⟨h2, hu_j⟩ := ha_eq_u j
    rw [haeq] at h1
    have ha3_ne : (cfgs j).a ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt (cfgs j).ha)
    have hu2_eq : 1 - (us i) ^ 2 = 1 - (us j) ^ 2 := mul_left_cancel₀ ha3_ne (by linarith)
    have : (us i - us j) * (us i + us j) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact hne (sub_eq_zero.mp h0)
    · linarith
  refine ⟨cfgs, ?_⟩
  intro i j hij
  apply ha_ne_of_u_ne i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (dsimp only [us]; linarith)

end Spatial5C2v
"""

if __name__ == "__main__":
    seeds = [
        (1, "asym_root1_Dp", 0.0895923733, +0.3276674196, 1, 20000),
        (2, "asym_root2_Dm", 0.1076221328, -0.2544316924, 1, 20000),
        (3, "asym_root3_Dp", 0.1733903044, +0.2318059314, 1, 20000),
        (4, "asym_root4_Dm", 0.2386732291, -0.1138788072, 1, 20000),
        (5, "asym_root5_Dp", 0.3394912471, +0.0731385689, 1, 20000),
        (6, "asym_root6_Dm", 0.6731264703, -0.7078457368, 1, 40000),
    ]
    parts = [HEADER]
    for s in seeds:
        d = gen_root_data(*s)
        parts.append(emit_theorem(d))
    parts.append(FOOTER)
    out_path = Path(__file__).resolve().parent.parent / "lean" / "Spatial5C2v" / "AsymmetricSixRoots.lean"
    out_path.write_text("\n".join(parts))
    print(f"Wrote {out_path} ({len(out_path.read_text().splitlines())} lines)")
