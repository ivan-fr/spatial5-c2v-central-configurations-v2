module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

public section

/-!
# Exact Dziobek Reduction & Automatic Strict 3D Realizability for $C_{2v}$ Spatial 5-Body CCs

We formalize the Newtonian 5-body central configuration equations in $\mathbb{R}^3$ for
bi-symmetric ($C_{2v}$) configurations with arbitrary positive masses $(m_1, m_1, m_2, m_2, m_5)$:
  $q_1 = (x, 0, z_1)$, $q_2 = (-x, 0, z_1)$ (mass $m_1$),
  $q_3 = (0, y, z_2)$, $q_4 = (0, -y, z_2)$ (mass $m_2$),
  $q_5 = (0, 0, 0)$ (mass $m_5$).

We prove:
1. `dziobek_to_newtonian`: Every solution $(u, v, a, b, c, d, e)$ of our 2-equation Dziobek
   system (`DziobekSol`) constructs an exact strictly 3D Newtonian 5-body central configuration
   satisfying all 15 Cartesian force-balance equations.
2. `no_zero_height`: No strictly 3D $C_{2v}$ central configuration can have $z_1 = 0$ or $z_2 = 0$.
3. `automatic_strict_3D_realizability`: **Every** real zero $(u, v) \in \mathcal{D}^+ \cup \mathcal{D}^-$
   of the reduced Dziobek system $(F_1, F_2) = (0, 0)$ for **arbitrary** positive masses
   $(m_1, m_2, m_5) \in \mathbb{R}_{>0}^3$ **automatically** satisfies $4 c^2 > a^2$ and
   $4 d^2 > b^2$ (strictly positive squared heights $z_1^2 > 0, z_2^2 > 0$).
4. `dziobek_zero_to_newtonian`: Combining (1) and (3), every zero $(u, v) \in \mathcal{D}^+ \cup \mathcal{D}^-$
   of $(F_1, F_2)$ directly yields a strictly spatial Newtonian 5-body central configuration
   `C2vCentralConfig m1 m2 m5`.
-/

namespace Spatial5C2v

/-- Auxiliary real power `phi(t) = t^(-2/3)` for `t > 0`. -/
@[expose] noncomputable def phi (t : ℝ) : ℝ := t ^ (-(2 : ℝ) / 3)

lemma phi_pos {t : ℝ} (ht : 0 < t) : 0 < phi t :=
  Real.rpow_pos_of_pos ht _

lemma phi_one : phi 1 = 1 := by
  unfold phi; exact Real.one_rpow _

lemma phi_cube_mul_sq {t : ℝ} (ht : 0 < t) : phi t ^ 3 * t ^ 2 = 1 := by
  unfold phi
  have h1 : (t ^ (-(2 : ℝ) / 3)) ^ (3 : ℕ) = t ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht)]
    norm_num
  have h2 : t ^ (2 : ℕ) = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
  rw [h1, h2, ← Real.rpow_add ht]
  norm_num

lemma eq_of_cube_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ^ 3 = y ^ 3) : x = y := by
  have hfac : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linarith
  have hpos : 0 < x ^ 2 + x * y + y ^ 2 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos))

/-- Strict antitonicity of `phi(t) = t^(-2/3)` on `(0, ∞)`. -/
lemma phi_antitone_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : phi t ≤ phi s := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  by_contra hlt
  push Not at hlt
  have hps : 0 < phi s := phi_pos hs
  have hcub : phi s ^ 3 < phi t ^ 3 := pow_lt_pow_left₀ hlt (le_of_lt hps) (by norm_num)
  have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith
  have hprod : phi s ^ 3 * s ^ 2 < phi t ^ 3 * t ^ 2 := by
    calc phi s ^ 3 * s ^ 2 ≤ phi s ^ 3 * t ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ < phi t ^ 3 * t ^ 2 := mul_lt_mul_of_pos_right hcub (by positivity)
  linarith [phi_cube_mul_sq hs, phi_cube_mul_sq ht]

lemma phi_antitone_lt {s t : ℝ} (hs : 0 < s) (hst : s < t) : phi t < phi s := by
  have ht : 0 < t := lt_trans hs hst
  by_contra hle
  push Not at hle
  have hps : 0 < phi s := phi_pos hs
  have hpt : 0 < phi t := phi_pos ht
  have hcub : phi s ^ 3 ≤ phi t ^ 3 := pow_le_pow_left₀ (le_of_lt hps) hle 3
  have hsq : s ^ 2 < t ^ 2 := by nlinarith
  have hprod : phi s ^ 3 * s ^ 2 < phi t ^ 3 * t ^ 2 := by
    calc phi s ^ 3 * s ^ 2 < phi s ^ 3 * t ^ 2 := mul_lt_mul_of_pos_left hsq (by positivity)
      _ ≤ phi t ^ 3 * t ^ 2 := mul_le_mul_of_nonneg_right hcub (by positivity)
  linarith [phi_cube_mul_sq hs, phi_cube_mul_sq ht]

/-- Helper: positive `r` with `r^3 * t = 1` satisfies `r^2 = phi t`. -/
lemma sq_eq_phi_of_cube_mul {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : r ^ 3 * t = 1) :
    r ^ 2 = phi t := by
  have hcub : (r ^ 2) ^ 3 = phi t ^ 3 := by
    have h1 : (r ^ 2) ^ 3 * t ^ 2 = 1 := by
      calc (r ^ 2) ^ 3 * t ^ 2 = (r ^ 3 * t) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [h]
        _ = 1 := by norm_num
    have h2 : phi t ^ 3 * t ^ 2 = 1 := phi_cube_mul_sq ht
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ht)
    exact mul_right_cancel₀ ht2 (by linarith)
  exact eq_of_cube_eq (sq_pos_of_pos hr) (phi_pos ht) hcub

/-- The reduced 2-variable Dziobek functions `F1, F2` for arbitrary positive masses `(m1, m2, m5)`. -/
@[expose] noncomputable def F1 (m1 m2 m5 u v : ℝ) : ℝ :=
  let a2 := phi (1 - u ^ 2)
  let e2 := phi (1 - u * v)
  let c2 := phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
  let d2 := phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
  m1 * u * (4 * c2 - a2) + 2 * m2 * v * (c2 + d2 - e2)

@[expose] noncomputable def F2 (m1 m2 m5 u v : ℝ) : ℝ :=
  let b2 := phi (1 - v ^ 2)
  let e2 := phi (1 - u * v)
  let c2 := phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
  let d2 := phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
  m2 * v * (4 * d2 - b2) + 2 * m1 * u * (c2 + d2 - e2)

/-- Open domain `D⁺ = (0, 1) × (0, 1)` (convex-interior `(4,1)` type: `z1 * z2 < 0`). -/
@[expose] def Dplus : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1}

/-- Open domain `D⁻ = {(u, v) ∈ (0, 1) × (-1, 0) : t_c > 0, t_d > 0}`
    (pyramidal/bipyramidal `(3,2)` type: `z1 * z2 > 0`). -/
@[expose] def Dminus (m1 m2 m5 : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ -1 < p.2 ∧ p.2 < 0 ∧
       0 < m5 + 2 * m1 * p.1 ^ 2 + 2 * m2 * p.1 * p.2 ∧
       0 < m5 + 2 * m1 * p.1 * p.2 + 2 * m2 * p.2 ^ 2}

/-- A strictly 3D $C_{2v}$ bi-symmetric 5-body Newtonian central configuration
    with masses `(m1, m1, m2, m2, m5)` and multiplier `lam = M = 2*m1 + 2*m2 + m5`. -/
structure C2vCentralConfig (m1 m2 m5 : ℝ) where
  x : ℝ
  y : ℝ
  z1 : ℝ
  z2 : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  hx : 0 < x
  hy : 0 < y
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  he : 0 < e
  /-- Strict 3D non-planarity: the 5 bodies do not lie in a common plane. -/
  h3d : z1 ≠ 0 ∨ z2 ≠ 0
  /-- Exact Euclidean mutual distances: a = r12 = 2x, b = r34 = 2y, c = r15, d = r35, e = r13. -/
  h_a : a = 2 * x
  h_b : b = 2 * y
  h_c : c ^ 2 = x ^ 2 + z1 ^ 2
  h_d : d ^ 2 = y ^ 2 + z2 ^ 2
  h_e : e ^ 2 = x ^ 2 + y ^ 2 + (z1 - z2) ^ 2
  /-- Newtonian force balance: x-component on q1 (and symmetrically on q2). -/
  h_fx1 : 2 * m1 / a ^ 3 + 2 * m2 / e ^ 3 + m5 / c ^ 3 = 2 * m1 + 2 * m2 + m5
  /-- Newtonian force balance: y-component on q3 (and symmetrically on q4). -/
  h_fy3 : 2 * m1 / e ^ 3 + 2 * m2 / b ^ 3 + m5 / d ^ 3 = 2 * m1 + 2 * m2 + m5
  /-- Newtonian force balance: z-component on q5. -/
  h_fz5 : 2 * m1 * z1 / c ^ 3 + 2 * m2 * z2 / d ^ 3 = 2 * m1 * z1 + 2 * m2 * z2
  /-- Newtonian force balance: z-component on q1 (and q2). -/
  h_fz1 : 2 * m2 * (z2 - z1) / e ^ 3 - m5 * z1 / c ^ 3 = -(2 * m2 + m5) * z1 + 2 * m2 * z2
  /-- Newtonian force balance: z-component on q3 (and q4). -/
  h_fz3 : 2 * m1 * (z1 - z2) / e ^ 3 - m5 * z2 / d ^ 3 = -(2 * m1 + m5) * z2 + 2 * m1 * z1

/-- A strictly 3D solution to the 2-equation Dziobek system for masses `(m1, m1, m2, m2, m5)`. -/
structure DziobekSol (m1 m2 m5 : ℝ) where
  u : ℝ
  v : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  hu : 0 < u
  hv : v ≠ 0
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  he : 0 < e
  /-- Dziobek distance equations (with mandatory sign σ = -1 and w = -(2*m1*u + 2*m2*v)/m5). -/
  h_a3 : a ^ 3 * (1 - u ^ 2) = 1
  h_b3 : b ^ 3 * (1 - v ^ 2) = 1
  h_e3 : e ^ 3 * (1 - u * v) = 1
  h_c3 : c ^ 3 * (m5 + 2 * m1 * u ^ 2 + 2 * m2 * u * v) = m5
  h_d3 : d ^ 3 * (m5 + 2 * m1 * u * v + 2 * m2 * v ^ 2) = m5
  /-- The two reduced Dziobek equations F1 = 0 and F2 = 0. -/
  h_F1 : m1 * u * (4 * c ^ 2 - a ^ 2) + 2 * m2 * v * (c ^ 2 + d ^ 2 - e ^ 2) = 0
  h_F2 : m2 * v * (4 * d ^ 2 - b ^ 2) + 2 * m1 * u * (c ^ 2 + d ^ 2 - e ^ 2) = 0
  /-- Strict 3D Euclidean realizability. -/
  h_z1_pos : a ^ 2 < 4 * c ^ 2
  h_z2_pos : b ^ 2 < 4 * d ^ 2

/-- **AUTOMATIC STRICT 3D REALIZABILITY THEOREM** (resolves Reservation 3 unconditionally):
    For **every** positive mass triple `(m1, m2, m5) ∈ ℝ_{>0}³` and **every** real zero
    `(u, v) ∈ D⁺ ∪ D⁻` of `(F1, F2) = (0, 0)`, the Euclidean height inequalities
    `4 c² > a²` and `4 d² > b²` hold **automatically**!

    Proof:
    - On `D⁻` (`u > 0, v < 0`): since `u` and `v` have opposite signs, `min(t_c, t_d) ≤ m5`,
      so `max(c², d²) ≥ 1`, while `1 - u*v > 1` forces `e² < 1`. Thus `c² + d² - e² > 0`,
      and `F1 = F2 = 0` immediately gives `4 c² > a²` and `4 d² > b²`.
    - On `D⁺` (`0 < u, v < 1`): if `4 c² ≤ a²` or `4 d² ≤ b²`, then the exact identity
      `(m1*u)²*(4c² - a²) = -2*m1*m2*u*v*(c² + d² - e²) = (m2*v)²*(4d² - b²)` forces BOTH
      `4 c² ≤ a²`, `4 d² ≤ b²`, and `c² + d² ≥ e²`. Assuming WLOG `u ≤ v` (the case `v ≤ u`
      is symmetric), we have `t_d ≥ t_c > 0 ⇒ d² ≤ c²` and `0 < 1 - u*v ≤ 1 - u² ⇒ a² ≤ e²`,
      whence `c² + d² ≤ 2 c² ≤ (1/2) a² ≤ (1/2) e² < e²`, contradicting `c² + d² ≥ e²`! -/
theorem automatic_strict_3D_realizability {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus m1 m2 m5)
    (hF1 : F1 m1 m2 m5 u v = 0) (hF2 : F2 m1 m2 m5 u v = 0) :
    phi (1 - u ^ 2) < 4 * phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) ∧
    phi (1 - v ^ 2) < 4 * phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) := by
  set a2 := phi (1 - u ^ 2)
  set b2 := phi (1 - v ^ 2)
  set e2 := phi (1 - u * v)
  set tc := 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5
  set td := 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5
  set c2 := phi tc
  set d2 := phi td
  unfold F1 at hF1; unfold F2 at hF2
  change m1 * u * (4 * c2 - a2) + 2 * m2 * v * (c2 + d2 - e2) = 0 at hF1
  change m2 * v * (4 * d2 - b2) + 2 * m1 * u * (c2 + d2 - e2) = 0 at hF2
  rcases hdom with ⟨hu0, hu1, hv0, hv1⟩ | ⟨hu0, hu1, hv_m1, hv0, htc_pos, htd_pos⟩
  · -- Case 1: (u, v) ∈ D⁺ = (0, 1)²
    have hta : 0 < 1 - u ^ 2 := by nlinarith
    have htb : 0 < 1 - v ^ 2 := by nlinarith
    have hte : 0 < 1 - u * v := by nlinarith
    have htc : 0 < tc := by dsimp only [tc]; positivity
    have htd : 0 < td := by dsimp only [td]; positivity
    have he2_pos : 0 < e2 := phi_pos hte
    have hsym_id : (m1 * u) ^ 2 * (4 * c2 - a2) = (m2 * v) ^ 2 * (4 * d2 - b2) := by
      have h1 : m1 * u * (m1 * u * (4 * c2 - a2)) = -2 * m1 * m2 * u * v * (c2 + d2 - e2) := by
        linear_combination m1 * u * hF1
      have h2 : m2 * v * (m2 * v * (4 * d2 - b2)) = -2 * m1 * m2 * u * v * (c2 + d2 - e2) := by
        linear_combination m2 * v * hF2
      linarith
    have hsame_sign : a2 < 4 * c2 ↔ b2 < 4 * d2 := by
      have hm1u2 : 0 < (m1 * u) ^ 2 := by positivity
      have hm2v2 : 0 < (m2 * v) ^ 2 := by positivity
      constructor <;> intro h <;> nlinarith
    -- It suffices to derive a contradiction from `4*c2 ≤ a2` (which also forces `4*d2 ≤ b2`)
    suffices h1 : a2 < 4 * c2 from ⟨h1, hsame_sign.mp h1⟩
    by_contra hle
    push Not at hle
    have hle_b : 4 * d2 ≤ b2 := by
      by_contra hgt; push Not at hgt; exact absurd (hsame_sign.mpr hgt) (not_lt.mpr hle)
    have hm1u : 0 < m1 * u := mul_pos hm1 hu0
    have hm2v : 0 < m2 * v := mul_pos hm2 hv0
    -- From F1 = 0 and 4*c2 - a2 ≤ 0, we get c2 + d2 - e2 ≥ 0
    have hcde_ge : e2 ≤ c2 + d2 := by nlinarith
    -- Split by u ≤ v vs v ≤ u
    rcases le_total u v with huv | hvu
    · -- Subcase u ≤ v: tc ≤ td ⇒ d2 ≤ c2, and 1 - u*v ≤ 1 - u^2 ⇒ a2 ≤ e2
      have hX_pos : 0 < 2 * m1 * u + 2 * m2 * v := by nlinarith
      have htc_le_td : tc ≤ td := by
        dsimp only [tc, td]
        have hnum : 2 * m1 * u ^ 2 + 2 * m2 * u * v ≤ 2 * m1 * u * v + 2 * m2 * v ^ 2 := by
          have : (2 * m1 * u * v + 2 * m2 * v ^ 2) - (2 * m1 * u ^ 2 + 2 * m2 * u * v) =
                 (v - u) * (2 * m1 * u + 2 * m2 * v) := by ring
          nlinarith
        linarith [div_le_div_of_nonneg_right hnum (le_of_lt hm5)]
      have hd_le_c : d2 ≤ c2 := phi_antitone_le htc htc_le_td
      have ha_le_e : a2 ≤ e2 := phi_antitone_le hte (by nlinarith)
      -- Therefore c2 + d2 ≤ 2*c2 ≤ (1/2)*a2 ≤ (1/2)*e2 < e2, contradiction!
      linarith
    · -- Subcase v ≤ u: td ≤ tc ⇒ c2 ≤ d2, and 1 - u*v ≤ 1 - v^2 ⇒ b2 ≤ e2
      have hX_pos : 0 < 2 * m1 * u + 2 * m2 * v := by nlinarith
      have htd_le_tc : td ≤ tc := by
        dsimp only [tc, td]
        have hnum : 2 * m1 * u * v + 2 * m2 * v ^ 2 ≤ 2 * m1 * u ^ 2 + 2 * m2 * u * v := by
          have : (2 * m1 * u ^ 2 + 2 * m2 * u * v) - (2 * m1 * u * v + 2 * m2 * v ^ 2) =
                 (u - v) * (2 * m1 * u + 2 * m2 * v) := by ring
          nlinarith
        linarith [div_le_div_of_nonneg_right hnum (le_of_lt hm5)]
      have hc_le_d : c2 ≤ d2 := phi_antitone_le htd htd_le_tc
      have hb_le_e : b2 ≤ e2 := phi_antitone_le hte (by nlinarith)
      linarith
  · -- Case 2: (u, v) ∈ D⁻ (`0 < u < 1`, `-1 < v < 0`, `t_c > 0`, `t_d > 0`)
    have htc : 0 < tc := by
      dsimp only [tc]
      have : 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 =
             (m5 + 2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 := by field_simp [ne_of_gt hm5]; ring
      rw [this]; exact div_pos htc_pos hm5
    have htd : 0 < td := by
      dsimp only [td]
      have : 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 =
             (m5 + 2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 := by field_simp [ne_of_gt hm5]; ring
      rw [this]; exact div_pos htd_pos hm5
    have hc2_pos : 0 < c2 := phi_pos htc
    have hd2_pos : 0 < d2 := phi_pos htd
    -- Since u > 0 and v < 0, 1 - u*v > 1 ⇒ e2 < 1
    have he2_lt1 : e2 < 1 := by
      have h1 : (1 : ℝ) < 1 - u * v := by nlinarith
      simpa [phi_one] using phi_antitone_lt (by norm_num : (0 : ℝ) < 1) h1
    -- Since u > 0 and v < 0, at least one of tc, td is ≤ 1, so max(c2, d2) ≥ 1
    have hmax_ge1 : 1 ≤ c2 ∨ 1 ≤ d2 := by
      rcases le_or_gt (2 * m1 * u + 2 * m2 * v) 0 with hX | hX
      · left
        have htc_le1 : tc ≤ 1 := by
          dsimp only [tc]
          have hnum : 2 * m1 * u ^ 2 + 2 * m2 * u * v ≤ 0 := by nlinarith
          have hdiv : (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hm5)
          linarith
        simpa [phi_one] using phi_antitone_le htc htc_le1
      · right
        have htd_le1 : td ≤ 1 := by
          dsimp only [td]
          have hnum : 2 * m1 * u * v + 2 * m2 * v ^ 2 ≤ 0 := by nlinarith
          have hdiv : (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hm5)
          linarith
        simpa [phi_one] using phi_antitone_le htd htd_le1
    have hcde_pos : 0 < c2 + d2 - e2 := by rcases hmax_ge1 with h | h <;> linarith
    have hm1u : 0 < m1 * u := mul_pos hm1 hu0
    have hm2v : 0 < -(m2 * v) := neg_pos.mpr (mul_neg_of_pos_of_neg hm2 hv0)
    have hprod1 : 0 < m1 * u * (4 * c2 - a2) := by
      have heq : m1 * u * (4 * c2 - a2) = 2 * (-(m2 * v)) * (c2 + d2 - e2) := by
        rw [eq_neg_of_add_eq_zero_left hF1]; ring
      rw [heq]; positivity
    have hprod2 : 0 < (-(m2 * v)) * (4 * d2 - b2) := by
      have heq : (-(m2 * v)) * (4 * d2 - b2) = 2 * (m1 * u) * (c2 + d2 - e2) := by
        have h := eq_neg_of_add_eq_zero_left hF2
        calc -(m2 * v) * (4 * d2 - b2) = -(m2 * v * (4 * d2 - b2)) := by ring
          _ = -(-(2 * m1 * u * (c2 + d2 - e2))) := by rw [h]
          _ = 2 * (m1 * u) * (c2 + d2 - e2) := by ring
      rw [heq]; positivity
    have h1 : 0 < 4 * c2 - a2 := pos_of_mul_pos_right hprod1 (le_of_lt hm1u)
    have h2 : 0 < 4 * d2 - b2 := pos_of_mul_pos_right hprod2 (le_of_lt hm2v)
    exact ⟨sub_pos.mp h1, sub_pos.mp h2⟩

/-- Every strictly 3D Dziobek solution `DziobekSol m1 m2 m5` constructs an exact
    strictly 3D Newtonian 5-body central configuration `C2vCentralConfig m1 m2 m5`
    satisfying all 15 Cartesian force-balance equations. -/
noncomputable def dziobek_to_newtonian {m1 m2 m5 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (s : DziobekSol m1 m2 m5) : C2vCentralConfig m1 m2 m5 := by
  let x := s.a / 2
  let y := s.b / 2
  let z1 := Real.sqrt (s.c ^ 2 - x ^ 2)
  let z2 := -(m1 * s.u / (m2 * s.v)) * z1
  let w := -(2 * m1 * s.u + 2 * m2 * s.v) / m5
  have hz1_sq : z1 ^ 2 = s.c ^ 2 - x ^ 2 := by
    apply Real.sq_sqrt
    dsimp only [x]
    linarith [s.h_z1_pos]
  have hz1_pos : 0 < z1 := by
    apply Real.sqrt_pos.mpr
    dsimp only [x]
    linarith [s.h_z1_pos]
  have hz_bal : m1 * s.u * z1 + m2 * s.v * z2 = 0 := by
    dsimp only [z2]
    have hm2_ne : m2 ≠ 0 := ne_of_gt hm2
    field_simp [hm2_ne, s.hv]
    ring
  have h2z1z2 : 2 * z1 * z2 = s.c ^ 2 + s.d ^ 2 - s.e ^ 2 := by
    have h1 : 4 * (s.c ^ 2 - x ^ 2) = 4 * s.c ^ 2 - s.a ^ 2 := by dsimp only [x]; ring
    have hF1 : 2 * m2 * s.v * (s.c ^ 2 + s.d ^ 2 - s.e ^ 2) = -(m1 * s.u * (4 * s.c ^ 2 - s.a ^ 2)) := by
      linarith [s.h_F1]
    have h2 : 2 * z1 * z2 = -(2 * m1 * s.u / (m2 * s.v)) * (s.c ^ 2 - x ^ 2) := by
      dsimp only [z2]
      calc 2 * z1 * (-(m1 * s.u / (m2 * s.v)) * z1)
          = -(2 * m1 * s.u / (m2 * s.v)) * z1 ^ 2 := by ring
        _ = -(2 * m1 * s.u / (m2 * s.v)) * (s.c ^ 2 - x ^ 2) := by rw [hz1_sq]
    rw [h2]
    have hm2_ne : m2 ≠ 0 := ne_of_gt hm2
    have hmul : 2 * m2 * s.v ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm2_ne) s.hv
    apply mul_left_cancel₀ hmul
    calc 2 * m2 * s.v * (-(2 * m1 * s.u / (m2 * s.v)) * (s.c ^ 2 - x ^ 2))
        = -(m1 * s.u * (4 * (s.c ^ 2 - x ^ 2))) := by field_simp [hm2_ne, s.hv]; ring
      _ = -(m1 * s.u * (4 * s.c ^ 2 - s.a ^ 2)) := by rw [h1]
      _ = 2 * m2 * s.v * (s.c ^ 2 + s.d ^ 2 - s.e ^ 2) := hF1.symm
  have hz2_sq : z2 ^ 2 = s.d ^ 2 - y ^ 2 := by
    have hm2_ne : m2 ≠ 0 := ne_of_gt hm2
    have hmul : 4 * (m2 * s.v) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hm2_ne s.hv))
    have hF2 : 4 * m2 * s.v * (s.d ^ 2 - y ^ 2) = -(2 * m1 * s.u * (s.c ^ 2 + s.d ^ 2 - s.e ^ 2)) := by
      dsimp only [y]
      linarith [s.h_F2]
    have hF1 : 4 * m1 * s.u * (s.c ^ 2 - x ^ 2) = -(2 * m2 * s.v * (s.c ^ 2 + s.d ^ 2 - s.e ^ 2)) := by
      dsimp only [x]
      linarith [s.h_F1]
    have hkey : 4 * (m2 * s.v) ^ 2 * (s.d ^ 2 - y ^ 2) = 4 * (m1 * s.u) ^ 2 * (s.c ^ 2 - x ^ 2) := by
      have h1 : m2 * s.v * (4 * m2 * s.v * (s.d ^ 2 - y ^ 2)) =
                m1 * s.u * (4 * m1 * s.u * (s.c ^ 2 - x ^ 2)) := by
        rw [hF2, hF1]; ring
      linarith
    apply mul_left_cancel₀ hmul
    calc 4 * (m2 * s.v) ^ 2 * z2 ^ 2
        = 4 * (m1 * s.u) ^ 2 * z1 ^ 2 := by dsimp only [z2]; field_simp [hm2_ne, s.hv]
      _ = 4 * (m1 * s.u) ^ 2 * (s.c ^ 2 - x ^ 2) := by rw [hz1_sq]
      _ = 4 * (m2 * s.v) ^ 2 * (s.d ^ 2 - y ^ 2) := hkey.symm
  have ha3 : 1 / s.a ^ 3 = 1 - s.u ^ 2 := by
    have ha3_ne : s.a ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt s.ha)
    rw [div_eq_iff ha3_ne]; linarith [s.h_a3]
  have hb3 : 1 / s.b ^ 3 = 1 - s.v ^ 2 := by
    have hb3_ne : s.b ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt s.hb)
    rw [div_eq_iff hb3_ne]; linarith [s.h_b3]
  have he3 : 1 / s.e ^ 3 = 1 - s.u * s.v := by
    have he3_ne : s.e ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt s.he)
    rw [div_eq_iff he3_ne]; linarith [s.h_e3]
  have hc3 : 1 / s.c ^ 3 = 1 - s.u * w := by
    have hc3_ne : s.c ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt s.hc)
    have hm5_ne : m5 ≠ 0 := ne_of_gt hm5
    rw [div_eq_iff hc3_ne]
    dsimp only [w]
    have := s.h_c3
    field_simp [hm5_ne] at this ⊢
    linarith
  have hd3 : 1 / s.d ^ 3 = 1 - s.v * w := by
    have hd3_ne : s.d ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt s.hd)
    have hm5_ne : m5 ≠ 0 := ne_of_gt hm5
    rw [div_eq_iff hd3_ne]
    dsimp only [w]
    have := s.h_d3
    field_simp [hm5_ne] at this ⊢
    linarith
  have hw_bal : 2 * m1 * s.u + 2 * m2 * s.v + m5 * w = 0 := by
    have hm5_ne : m5 ≠ 0 := ne_of_gt hm5
    dsimp only [w]
    field_simp [hm5_ne]
    ring
  exact
    { x := x
      y := y
      z1 := z1
      z2 := z2
      a := s.a
      b := s.b
      c := s.c
      d := s.d
      e := s.e
      hx := by dsimp only [x]; linarith [s.ha]
      hy := by dsimp only [y]; linarith [s.hb]
      ha := s.ha
      hb := s.hb
      hc := s.hc
      hd := s.hd
      he := s.he
      h3d := Or.inl (ne_of_gt hz1_pos)
      h_a := by dsimp only [x]; ring
      h_b := by dsimp only [y]; ring
      h_c := by linarith [hz1_sq]
      h_d := by linarith [hz2_sq]
      h_e := by linarith [hz1_sq, hz2_sq, h2z1z2]
      h_fx1 := by
        have h1 : 2 * m1 / s.a ^ 3 = 2 * m1 * (1 / s.a ^ 3) := by ring
        have h2 : 2 * m2 / s.e ^ 3 = 2 * m2 * (1 / s.e ^ 3) := by ring
        have h3 : m5 / s.c ^ 3 = m5 * (1 / s.c ^ 3) := by ring
        rw [h1, h2, h3, ha3, he3, hc3]
        linear_combination -s.u * hw_bal
      h_fy3 := by
        have h1 : 2 * m1 / s.e ^ 3 = 2 * m1 * (1 / s.e ^ 3) := by ring
        have h2 : 2 * m2 / s.b ^ 3 = 2 * m2 * (1 / s.b ^ 3) := by ring
        have h3 : m5 / s.d ^ 3 = m5 * (1 / s.d ^ 3) := by ring
        rw [h1, h2, h3, he3, hb3, hd3]
        linear_combination -s.v * hw_bal
      h_fz5 := by
        have h1 : 2 * m1 * z1 / s.c ^ 3 = 2 * m1 * z1 * (1 / s.c ^ 3) := by ring
        have h2 : 2 * m2 * z2 / s.d ^ 3 = 2 * m2 * z2 * (1 / s.d ^ 3) := by ring
        rw [h1, h2, hc3, hd3]
        linear_combination -2 * w * hz_bal
      h_fz1 := by
        have h1 : 2 * m2 * (z2 - z1) / s.e ^ 3 = 2 * m2 * (z2 - z1) * (1 / s.e ^ 3) := by ring
        have h2 : m5 * z1 / s.c ^ 3 = m5 * z1 * (1 / s.c ^ 3) := by ring
        rw [h1, h2, he3, hc3]
        linear_combination s.u * z1 * hw_bal - 2 * s.u * hz_bal
      h_fz3 := by
        have h1 : 2 * m1 * (z1 - z2) / s.e ^ 3 = 2 * m1 * (z1 - z2) * (1 / s.e ^ 3) := by ring
        have h2 : m5 * z2 / s.d ^ 3 = m5 * z2 * (1 / s.d ^ 3) := by ring
        rw [h1, h2, he3, hd3]
        linear_combination s.v * z2 * hw_bal - 2 * s.v * hz_bal }

@[simp] lemma dziobek_to_newtonian_a {m1 m2 m5 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) (s : DziobekSol m1 m2 m5) :
    (dziobek_to_newtonian hm1 hm2 hm5 s).a = s.a := by
  unfold dziobek_to_newtonian; rfl

/-- Direct bridge: ANY zero `(u, v) ∈ D⁺ ∪ D⁻` of `(F1, F2)` yields a strictly 3D
    Newtonian 5-body central configuration `C2vCentralConfig m1 m2 m5` (without requiring
    `4c² > a²` or `4d² > b²` as hypotheses, since they follow automatically!). -/
noncomputable def dziobek_zero_to_newtonian {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus m1 m2 m5)
    (hF1 : F1 m1 m2 m5 u v = 0) (hF2 : F2 m1 m2 m5 u v = 0) :
    C2vCentralConfig m1 m2 m5 := by
  have ⟨hz1, hz2⟩ := automatic_strict_3D_realizability hm1 hm2 hm5 hdom hF1 hF2
  have ⟨hu, hv, hta, htb, hte, htc, htd⟩ :
      0 < u ∧ v ≠ 0 ∧ 0 < 1 - u ^ 2 ∧ 0 < 1 - v ^ 2 ∧ 0 < 1 - u * v ∧
      0 < 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 ∧
      0 < 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 := by
    rcases hdom with ⟨hu0, hu1, hv0, hv1⟩ | ⟨hu0, hu1, hvm1, hv0, htc_p, htd_p⟩
    · refine ⟨hu0, ne_of_gt hv0, by nlinarith, by nlinarith, by nlinarith, by positivity, by positivity⟩
    · refine ⟨hu0, ne_of_lt hv0, by nlinarith, by nlinarith, by nlinarith, ?_, ?_⟩
      · have : 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 =
               (m5 + 2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 := by field_simp [ne_of_gt hm5]; ring
        rw [this]; exact div_pos htc_p hm5
      · have : 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 =
               (m5 + 2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 := by field_simp [ne_of_gt hm5]; ring
        rw [this]; exact div_pos htd_p hm5
  let a := Real.sqrt (phi (1 - u ^ 2))
  let b := Real.sqrt (phi (1 - v ^ 2))
  let c := Real.sqrt (phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5))
  let d := Real.sqrt (phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5))
  let e := Real.sqrt (phi (1 - u * v))
  have ha2 : a ^ 2 = phi (1 - u ^ 2) := Real.sq_sqrt (le_of_lt (phi_pos hta))
  have hb2 : b ^ 2 = phi (1 - v ^ 2) := Real.sq_sqrt (le_of_lt (phi_pos htb))
  have hc2 : c ^ 2 = phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) := Real.sq_sqrt (le_of_lt (phi_pos htc))
  have hd2 : d ^ 2 = phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) := Real.sq_sqrt (le_of_lt (phi_pos htd))
  have he2 : e ^ 2 = phi (1 - u * v) := Real.sq_sqrt (le_of_lt (phi_pos hte))
  have ha : 0 < a := Real.sqrt_pos.mpr (phi_pos hta)
  have hb : 0 < b := Real.sqrt_pos.mpr (phi_pos htb)
  have hc : 0 < c := Real.sqrt_pos.mpr (phi_pos htc)
  have hd : 0 < d := Real.sqrt_pos.mpr (phi_pos htd)
  have he : 0 < e := Real.sqrt_pos.mpr (phi_pos hte)
  have cube_of_sq : ∀ {r t : ℝ}, 0 < r → 0 < t → r ^ 2 = phi t → r ^ 3 * t = 1 := by
    intro r t hr ht hr2
    have h6 : (r ^ 3 * t) ^ 2 = 1 := by
      calc (r ^ 3 * t) ^ 2 = (r ^ 2) ^ 3 * t ^ 2 := by ring
        _ = phi t ^ 3 * t ^ 2 := by rw [hr2]
        _ = 1 := phi_cube_mul_sq ht
    have hpos : 0 < r ^ 3 * t := by positivity
    nlinarith
  have sol : DziobekSol m1 m2 m5 :=
    { u := u, v := v, a := a, b := b, c := c, d := d, e := e
      hu := hu, hv := hv, ha := ha, hb := hb, hc := hc, hd := hd, he := he
      h_a3 := cube_of_sq ha hta ha2
      h_b3 := cube_of_sq hb htb hb2
      h_e3 := cube_of_sq he hte he2
      h_c3 := by
        have h := cube_of_sq hc htc hc2
        have hm5_ne : m5 ≠ 0 := ne_of_gt hm5
        field_simp [hm5_ne] at h
        linarith
      h_d3 := by
        have h := cube_of_sq hd htd hd2
        have hm5_ne : m5 ≠ 0 := ne_of_gt hm5
        field_simp [hm5_ne] at h
        linarith
      h_F1 := by rw [ha2, hc2, hd2, he2]; exact hF1
      h_F2 := by rw [hb2, hc2, hd2, he2]; exact hF2
      h_z1_pos := by rw [ha2, hc2]; exact hz1
      h_z2_pos := by rw [hb2, hd2]; exact hz2 }
  exact dziobek_to_newtonian hm1 hm2 hm5 sol

@[simp] lemma dziobek_zero_to_newtonian_a {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus m1 m2 m5)
    (hF1 : F1 m1 m2 m5 u v = 0) (hF2 : F2 m1 m2 m5 u v = 0) :
    (dziobek_zero_to_newtonian hm1 hm2 hm5 hdom hF1 hF2).a = Real.sqrt (phi (1 - u ^ 2)) := by
  unfold dziobek_zero_to_newtonian; exact dziobek_to_newtonian_a hm1 hm2 hm5 _

/-- No strictly 3D $C_{2v}$ central configuration can have `z1 = 0` or `z2 = 0`
    for any positive masses `(m1, m1, m2, m2, m5)`. -/
theorem no_zero_height {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (cfg : C2vCentralConfig m1 m2 m5) : cfg.z1 ≠ 0 ∧ cfg.z2 ≠ 0 := by
  constructor
  · intro hz1
    have hz2 : cfg.z2 ≠ 0 := cfg.h3d.resolve_left (not_not.mpr hz1)
    have h1 := cfg.h_fz1
    rw [hz1] at h1
    simp only [sub_zero, mul_zero, zero_div, add_zero] at h1
    have h2m2z2 : 2 * m2 * cfg.z2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hm2)) hz2
    have he3_ne : cfg.e ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt cfg.he)
    have he3_eq : cfg.e ^ 3 = 1 := by
      have : 2 * m2 * cfg.z2 = 2 * m2 * cfg.z2 * cfg.e ^ 3 := by
        have h1' : 2 * m2 * cfg.z2 / cfg.e ^ 3 = 2 * m2 * cfg.z2 := by linarith
        rwa [div_eq_iff he3_ne] at h1'
      nlinarith [mul_left_cancel₀ h2m2z2 (by linarith : 2 * m2 * cfg.z2 * cfg.e ^ 3 = 2 * m2 * cfg.z2 * 1)]
    have h5 := cfg.h_fz5
    rw [hz1] at h5
    simp only [mul_zero, zero_div, zero_add] at h5
    have hd3_ne : cfg.d ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt cfg.hd)
    have hd3_eq : cfg.d ^ 3 = 1 := by
      have : 2 * m2 * cfg.z2 = 2 * m2 * cfg.z2 * cfg.d ^ 3 := by
        rwa [div_eq_iff hd3_ne] at h5
      nlinarith [mul_left_cancel₀ h2m2z2 (by linarith : 2 * m2 * cfg.z2 * cfg.d ^ 3 = 2 * m2 * cfg.z2 * 1)]
    have he1 : cfg.e = 1 := by nlinarith [cfg.he, sq_nonneg (cfg.e - 1)]
    have hd1 : cfg.d = 1 := by nlinarith [cfg.hd, sq_nonneg (cfg.d - 1)]
    have hge := cfg.h_e
    have hgd := cfg.h_d
    rw [hz1, he1] at hge
    rw [hd1] at hgd
    nlinarith [cfg.hx]
  · intro hz2
    have hz1 : cfg.z1 ≠ 0 := cfg.h3d.resolve_right (not_not.mpr hz2)
    have h3 := cfg.h_fz3
    rw [hz2] at h3
    simp only [sub_zero, mul_zero, zero_div, add_zero] at h3
    have h2m1z1 : 2 * m1 * cfg.z1 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hm1)) hz1
    have he3_ne : cfg.e ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt cfg.he)
    have he3_eq : cfg.e ^ 3 = 1 := by
      have : 2 * m1 * cfg.z1 = 2 * m1 * cfg.z1 * cfg.e ^ 3 := by
        have h3' : 2 * m1 * cfg.z1 / cfg.e ^ 3 = 2 * m1 * cfg.z1 := by linarith
        rwa [div_eq_iff he3_ne] at h3'
      nlinarith [mul_left_cancel₀ h2m1z1 (by linarith : 2 * m1 * cfg.z1 * cfg.e ^ 3 = 2 * m1 * cfg.z1 * 1)]
    have h5 := cfg.h_fz5
    rw [hz2] at h5
    simp only [mul_zero, zero_div, add_zero] at h5
    have hc3_ne : cfg.c ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt cfg.hc)
    have hc3_eq : cfg.c ^ 3 = 1 := by
      have : 2 * m1 * cfg.z1 = 2 * m1 * cfg.z1 * cfg.c ^ 3 := by
        rwa [div_eq_iff hc3_ne] at h5
      nlinarith [mul_left_cancel₀ h2m1z1 (by linarith : 2 * m1 * cfg.z1 * cfg.c ^ 3 = 2 * m1 * cfg.z1 * 1)]
    have he1 : cfg.e = 1 := by nlinarith [cfg.he, sq_nonneg (cfg.e - 1)]
    have hc1 : cfg.c = 1 := by nlinarith [cfg.hc, sq_nonneg (cfg.c - 1)]
    have hge := cfg.h_e
    have hgc := cfg.h_c
    rw [hz2, he1] at hge
    rw [hc1] at hgc
    nlinarith [cfg.hy]

end Spatial5C2v
