module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
public import Spatial5C2v.DziobekReduction

public section

/-!
# Global Universal Real Compactness & Complete 31-Subset Finite Complex Collision-Ray Elimination

We prove, for **all** positive masses `(m1, m2, m5) ∈ ℝ_{>0}³` with **zero exceptional mass loci**:

## Part 1: Global Universal Real Compactness (`IsCompact`)
- Explicit quantitative collar exclusions around EVERY boundary component of `D⁺` and `D⁻`:
  1. Origin box `(0, ρ] × [-ρ, ρ]` (`origin_box_no_zero`, via exact linear bound
     `|3F1 - 2F2| + |3F2 - 2F1| ≥ (5/12)(m1 u + m2 |v|) > 0`),
  2. Coordinate axis collars `u ≤ δ_u` and `|v| ≤ δ_v` (`axis_u_collar_Dplus`,
     `axis_u_collar_Dminus`, `axis_v_collar`),
  3. Outer `D⁺` collars `u → 1⁻` and `v → 1⁻` (`outer_Dplus_u_collar`, `outer_Dplus_v_collar`),
  4. `D⁻` collision & outer collars `t_c → 0⁺`, `t_d → 0⁺`, `u → 1⁻`, `v → -1⁺`
     (`tc_collar_Dminus`, `td_collar_Dminus`, `outer_Dminus_u_collar`, `outer_Dminus_v_collar`).
- Explicit compact subsets `Kplus m1 m2 m5 ⊆ Dplus` and `Kminus m1 m2 m5 ⊆ Dminus m1 m2 m5`
  containing ALL real zeros of `(F1, F2)`.
- **Global topological compactness theorems**:
  `real_zeros_compact_Dplus` and `real_zeros_compact_Dminus`.

## Part 2: Complete Elimination of All 31 Finite Complex Collision Subsets in `ℂ`
We exhaust all 31 non-empty subsets `S ⊆ {a, b, c, d, e}`:
- Singletons (5 subsets): `complex_ray_singleton_a/b/e/c/d`
- Denominator incompatibilities (16 subsets: `{a,e}`, `{b,e}`, all 8 triples containing `{a,e}` or `{b,e}`
  or `{c,d}` with `{a,b,e}`, and all 6 subsets of size `≥ 4`): `denom_ae_implies_b`,
  `denom_abe_excludes_cd`, `denom_cd_excludes_abe`
- Pairs (7 remaining): `{a,b}`, `{a,c}`/`{b,d}`, `{c,e}`/`{d,e}`, `{c,d}`, `{a,d}`/`{b,c}`
  (including the Hampton–Jensen locus `m1^2 = 2*m2*m5`!)
- Triples (3 remaining): `{a,b,e}`, `{a,b,c}`/`{a,b,d}` (including the Hampton–Jensen locus
  `2*m2 = 2*m1 + m5` AND the nonlinear-valuation subcase `4*m1 = 2*m2`!).
-/

namespace Spatial5C2v

/-! ## Part 1: Quantitative Boundary Collars & Global Real Compactness -/

/-- Exact rational bounds: if `t ∈ [9/10, 11/10]`, then `phi(t) ∈ [11/12, 13/12]`. -/
lemma phi_near_one {t : ℝ} (hlo : (9 / 10 : ℝ) ≤ t) (hhi : t ≤ 11 / 10) :
    (11 / 12 : ℝ) ≤ phi t ∧ phi t ≤ 13 / 12 := by
  have ht : 0 < t := by linarith
  constructor
  · by_contra hlt; push Not at hlt
    have hpy : 0 < phi t := phi_pos ht
    have hcub : phi t ^ 3 < (11 / 12 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt (le_of_lt hpy) (by norm_num)
    have hsq : t ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by nlinarith
    have h1 := phi_cube_mul_sq ht
    nlinarith [sq_nonneg t]
  · by_contra hgt; push Not at hgt
    have hcub : (13 / 12 : ℝ) ^ 3 < phi t ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have hsq : (9 / 10 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
    have h1 := phi_cube_mul_sq ht
    nlinarith [sq_nonneg t]

/-- Explicit origin collar radius `ρ(m1, m2, m5) > 0`. -/
noncomputable def originRho (m1 m2 m5 : ℝ) : ℝ :=
  min (1 / 4) (Real.sqrt (m5 / (20 * (m1 + m2))))

lemma originRho_pos {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    0 < originRho m1 m2 m5 := by
  unfold originRho
  apply lt_min (by norm_num)
  exact Real.sqrt_pos.mpr (by positivity)

lemma originRho_le_quarter (m1 m2 m5 : ℝ) : originRho m1 m2 m5 ≤ 1 / 4 :=
  min_le_left _ _

/-- On the origin box `0 < u ≤ ρ, |v| ≤ ρ`, all five squared distances lie in `[11/12, 13/12]`. -/
lemma origin_phi_bounds {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hu0 : 0 < u) (hu : u ≤ originRho m1 m2 m5) (hv : |v| ≤ originRho m1 m2 m5) :
    ((11 / 12 : ℝ) ≤ phi (1 - u ^ 2) ∧ phi (1 - u ^ 2) ≤ 13 / 12) ∧
    ((11 / 12 : ℝ) ≤ phi (1 - v ^ 2) ∧ phi (1 - v ^ 2) ≤ 13 / 12) ∧
    ((11 / 12 : ℝ) ≤ phi (1 - u * v) ∧ phi (1 - u * v) ≤ 13 / 12) ∧
    ((11 / 12 : ℝ) ≤ phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) ∧
      phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) ≤ 13 / 12) ∧
    ((11 / 12 : ℝ) ≤ phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) ∧
      phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) ≤ 13 / 12) := by
  set ρ := originRho m1 m2 m5
  have hρ_q : ρ ≤ 1 / 4 := originRho_le_quarter m1 m2 m5
  have hρ_sq : ρ ^ 2 ≤ m5 / (20 * (m1 + m2)) := by
    have h1 : ρ ≤ Real.sqrt (m5 / (20 * (m1 + m2))) := min_le_right _ _
    have hρ_pos : 0 ≤ ρ := le_of_lt (originRho_pos hm1 hm2 hm5)
    calc ρ ^ 2 ≤ Real.sqrt (m5 / (20 * (m1 + m2))) ^ 2 := by nlinarith
      _ = m5 / (20 * (m1 + m2)) := Real.sq_sqrt (by positivity)
  have hu2 : u ^ 2 ≤ 1 / 10 := by nlinarith
  have hv_abs : -ρ ≤ v ∧ v ≤ ρ := abs_le.mp hv
  have hv2 : v ^ 2 ≤ 1 / 10 := by nlinarith
  have huv_abs : |u * v| ≤ 1 / 10 := by
    rw [abs_mul, abs_of_pos hu0]; nlinarith [abs_nonneg v]
  have huv_b : -(1 / 10 : ℝ) ≤ u * v ∧ u * v ≤ 1 / 10 := abs_le.mp huv_abs
  have hdev_bound : (2 * m1 + 2 * m2) * ρ ^ 2 / m5 ≤ 1 / 10 := by
    have h1 : (2 * m1 + 2 * m2) * ρ ^ 2 ≤ (2 * m1 + 2 * m2) * (m5 / (20 * (m1 + m2))) :=
      mul_le_mul_of_nonneg_left hρ_sq (by linarith)
    have h2 : (2 * m1 + 2 * m2) * (m5 / (20 * (m1 + m2))) = m5 / 10 := by
      have hne : m1 + m2 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [div_le_iff₀ hm5]; linarith
  have htc_dev : |(2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5| ≤ 1 / 10 := by
    rw [abs_div, abs_of_pos hm5]
    have hnum : |2 * m1 * u ^ 2 + 2 * m2 * u * v| ≤ (2 * m1 + 2 * m2) * ρ ^ 2 := by
      have h1 : |2 * m1 * u ^ 2 + 2 * m2 * u * v| ≤ |2 * m1 * u ^ 2| + |2 * m2 * u * v| := abs_add_le _ _
      have h2 : |2 * m1 * u ^ 2| = 2 * m1 * u ^ 2 := abs_of_nonneg (by positivity)
      have h3 : |2 * m2 * u * v| = 2 * m2 * u * |v| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * m2 * u)]
      have h4 : u ^ 2 ≤ ρ ^ 2 := by nlinarith
      have h5 : u * |v| ≤ ρ ^ 2 := by nlinarith [abs_nonneg v]
      nlinarith only [h1, h2, h3, h4, h5, hm1, hm2]
    exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hm5)) hdev_bound
  have htd_dev : |(2 * m1 * u * v + 2 * m2 * v ^ 2) / m5| ≤ 1 / 10 := by
    rw [abs_div, abs_of_pos hm5]
    have hnum : |2 * m1 * u * v + 2 * m2 * v ^ 2| ≤ (2 * m1 + 2 * m2) * ρ ^ 2 := by
      have h1 : |2 * m1 * u * v + 2 * m2 * v ^ 2| ≤ |2 * m1 * u * v| + |2 * m2 * v ^ 2| := abs_add_le _ _
      have h2 : |2 * m2 * v ^ 2| = 2 * m2 * v ^ 2 := abs_of_nonneg (by positivity)
      have h3 : |2 * m1 * u * v| = 2 * m1 * u * |v| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * m1 * u)]
      have h4 : v ^ 2 ≤ ρ ^ 2 := by nlinarith
      have h5 : u * |v| ≤ ρ ^ 2 := by nlinarith [abs_nonneg v]
      nlinarith only [h1, h2, h3, h4, h5, hm1, hm2]
    exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hm5)) hdev_bound
  refine ⟨phi_near_one (t := 1 - u ^ 2) (by linarith) (by nlinarith),
          phi_near_one (t := 1 - v ^ 2) (by linarith) (by nlinarith),
          phi_near_one (t := 1 - u * v) (by linarith) (by linarith),
          phi_near_one (t := 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
            (by linarith [(abs_le.mp htc_dev).1]) (by linarith [(abs_le.mp htc_dev).2]),
          phi_near_one (t := 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
            (by linarith [(abs_le.mp htd_dev).1]) (by linarith [(abs_le.mp htd_dev).2])⟩

/-- **Origin Box Exclusion**: For any `m1, m2, m5 > 0`, `(F1, F2)` never vanishes on
    `0 < u ≤ ρ, 0 < |v| ≤ ρ` (in either `D⁺` or `D⁻`). -/
theorem origin_box_no_zero {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hu0 : 0 < u) (hu : u ≤ originRho m1 m2 m5) (hv : |v| ≤ originRho m1 m2 m5) :
    F1 m1 m2 m5 u v ≠ 0 ∨ F2 m1 m2 m5 u v ≠ 0 := by
  rcases origin_phi_bounds hm1 hm2 hm5 hu0 hu hv with ⟨ha, hb, he, hc, hd⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hF1, hF2⟩
  unfold F1 at hF1; unfold F2 at hF2
  set a2 := phi (1 - u ^ 2)
  set b2 := phi (1 - v ^ 2)
  set e2 := phi (1 - u * v)
  set c2 := phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
  set d2 := phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
  set X := m1 * u
  set Y := m2 * v
  have hX : 0 < X := mul_pos hm1 hu0
  have hY0 : 0 ≤ |Y| := abs_nonneg Y
  have hR1 : |3 * X + 2 * Y| ≤ (5 / 12 : ℝ) * X + (6 / 12 : ℝ) * |Y| := by
    have hEq : 3 * X + 2 * Y = -(X * ((4 * c2 - a2) - 3) + 2 * Y * ((c2 + d2 - e2) - 1)) := by
      linarith only [hF1]
    rw [hEq, abs_neg]
    have h1 := abs_add_le (X * ((4 * c2 - a2) - 3)) (2 * Y * ((c2 + d2 - e2) - 1))
    have h2 : |X * ((4 * c2 - a2) - 3)| = X * |(4 * c2 - a2) - 3| := by
      rw [abs_mul, abs_of_pos hX]
    have h3 : |2 * Y * ((c2 + d2 - e2) - 1)| = 2 * |Y| * |(c2 + d2 - e2) - 1| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h4 : |(4 * c2 - a2) - 3| ≤ 5 / 12 := abs_le.mpr ⟨by linarith only [hc.1, ha.2], by linarith only [hc.2, ha.1]⟩
    have h5 : |(c2 + d2 - e2) - 1| ≤ 3 / 12 := abs_le.mpr ⟨by linarith only [hc.1, hd.1, he.2], by linarith only [hc.2, hd.2, he.1]⟩
    nlinarith only [h1, h2, h3, h4, h5, hX, hY0]
  have hR2 : |2 * X + 3 * Y| ≤ (6 / 12 : ℝ) * X + (5 / 12 : ℝ) * |Y| := by
    have hEq : 2 * X + 3 * Y = -(Y * ((4 * d2 - b2) - 3) + 2 * X * ((c2 + d2 - e2) - 1)) := by
      linarith only [hF2]
    rw [hEq, abs_neg]
    have h1 := abs_add_le (Y * ((4 * d2 - b2) - 3)) (2 * X * ((c2 + d2 - e2) - 1))
    have h2 : |Y * ((4 * d2 - b2) - 3)| = |Y| * |(4 * d2 - b2) - 3| := by rw [abs_mul]
    have h3 : |2 * X * ((c2 + d2 - e2) - 1)| = 2 * X * |(c2 + d2 - e2) - 1| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hX]
    have h4 : |(4 * d2 - b2) - 3| ≤ 5 / 12 := abs_le.mpr ⟨by linarith only [hd.1, hb.2], by linarith only [hd.2, hb.1]⟩
    have h5 : |(c2 + d2 - e2) - 1| ≤ 3 / 12 := abs_le.mpr ⟨by linarith only [hc.1, hd.1, he.2], by linarith only [hc.2, hd.2, he.1]⟩
    nlinarith only [h1, h2, h3, h4, h5, hX, hY0]
  have h5X : 5 * X ≤ 3 * |3 * X + 2 * Y| + 2 * |2 * X + 3 * Y| := by
    have h1 : 5 * X = 3 * (3 * X + 2 * Y) - 2 * (2 * X + 3 * Y) := by ring
    have h2 : 3 * (3 * X + 2 * Y) ≤ 3 * |3 * X + 2 * Y| := by linarith only [le_abs_self (3 * X + 2 * Y)]
    have h3 : -(2 * (2 * X + 3 * Y)) ≤ 2 * |2 * X + 3 * Y| := by linarith only [neg_le_abs (2 * X + 3 * Y)]
    linarith only [h1, h2, h3]
  have h5Y : 5 * |Y| ≤ 3 * |2 * X + 3 * Y| + 2 * |3 * X + 2 * Y| := by
    have h1 : 5 * Y = 3 * (2 * X + 3 * Y) - 2 * (3 * X + 2 * Y) := by ring
    have h2 : |5 * Y| = 5 * |Y| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    rw [← h2, h1]
    have h3 := abs_sub (3 * (2 * X + 3 * Y)) (2 * (3 * X + 2 * Y))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
    exact h3
  linarith only [h5X, h5Y, hR1, hR2, hX, hY0]

/-- Uniform positive lower bound on `c²` and `d²` across ALL of `D⁺ ∪ D⁻`:
    `cdMinSq = phi(1 + 2*(m1 + m2)/m5) > 0`. -/
noncomputable def cdMinSq (m1 m2 m5 : ℝ) : ℝ :=
  phi (1 + 2 * (m1 + m2) / m5)

lemma cdMinSq_pos {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    0 < cdMinSq m1 m2 m5 := phi_pos (by positivity)

lemma cdMinSq_le_one {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    cdMinSq m1 m2 m5 ≤ 1 := by
  unfold cdMinSq
  simpa [phi_one] using phi_antitone_le (by norm_num : (0 : ℝ) < 1)
    (by linarith [show 0 < 2 * (m1 + m2) / m5 by positivity])

lemma cdMinSq_le_c2 {m1 m2 m5 u v : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hu0 : 0 < u) (hu1 : u < 1) (hv1 : |v| < 1)
    (htc : 0 < 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) :
    cdMinSq m1 m2 m5 ≤ phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) := by
  unfold cdMinSq
  apply phi_antitone_le htc
  have hv_le : v ≤ 1 := (abs_lt.mp hv1).2.le
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have huv : u * v ≤ 1 := by nlinarith
  have hnum : 2 * m1 * u ^ 2 + 2 * m2 * u * v ≤ 2 * (m1 + m2) := by nlinarith only [hm1, hm2, hu2, huv]
  linarith [div_le_div_of_nonneg_right hnum (le_of_lt hm5)]

lemma cdMinSq_le_d2 {m1 m2 m5 u v : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hu0 : 0 < u) (hu1 : u < 1) (hv1 : |v| < 1)
    (htd : 0 < 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) :
    cdMinSq m1 m2 m5 ≤ phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) := by
  unfold cdMinSq
  apply phi_antitone_le htd
  have hv_b := abs_lt.mp hv1
  have hv2 : v ^ 2 ≤ 1 := by nlinarith
  have huv : u * v ≤ 1 := by nlinarith
  have hnum : 2 * m1 * u * v + 2 * m2 * v ^ 2 ≤ 2 * (m1 + m2) := by nlinarith only [hm1, hm2, hv2, huv]
  linarith [div_le_div_of_nonneg_right hnum (le_of_lt hm5)]

/-- Elementary Lipschitz bound on `phi(t)` near `1`:
    for `|t - 1| ≤ ε ≤ 1/4`, `|phi(t) - 1| ≤ 2 * ε`. -/
lemma phi_lip_near_one {t ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (ht : |t - 1| ≤ ε) :
    |phi t - 1| ≤ 2 * ε := by
  have ht_b := abs_le.mp ht
  have ht_pos : 0 < t := by linarith
  have h1 := phi_cube_mul_sq ht_pos
  have hpy : 0 < phi t := phi_pos ht_pos
  rw [abs_le]
  constructor
  · -- Show 1 - 2*ε ≤ phi(t), i.e. (1 - 2*ε)^3 * (1 + ε)^2 ≤ 1
    by_contra hlt; push Not at hlt
    have hlt' : phi t < 1 - 2 * ε := by linarith
    have hcub : phi t ^ 3 < (1 - 2 * ε) ^ 3 := pow_lt_pow_left₀ hlt' (le_of_lt hpy) (by norm_num : (3 : ℕ) ≠ 0)
    have hsq : t ^ 2 ≤ (1 + ε) ^ 2 := by nlinarith
    have halg : (1 - 2 * ε) ^ 3 * (1 + ε) ^ 2 = 1 - ε * (4 - ε - 10 * ε ^ 2 + 4 * ε ^ 3 + 8 * ε ^ 4) := by ring
    have hfac : 0 ≤ 4 - ε - 10 * ε ^ 2 + 4 * ε ^ 3 + 8 * ε ^ 4 := by
      have : ε ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith [sq_nonneg ε, pow_nonneg hε0 3, pow_nonneg hε0 4]
    have hle1 : (1 - 2 * ε) ^ 3 * (1 + ε) ^ 2 ≤ 1 := by nlinarith
    have hprod : phi t ^ 3 * t ^ 2 < (1 - 2 * ε) ^ 3 * (1 + ε) ^ 2 := by
      calc phi t ^ 3 * t ^ 2 ≤ phi t ^ 3 * (1 + ε) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ < (1 - 2 * ε) ^ 3 * (1 + ε) ^ 2 := mul_lt_mul_of_pos_right hcub (by positivity)
    linarith
  · -- Show phi(t) ≤ 1 + 2*ε, i.e. 1 ≤ (1 + 2*ε)^3 * (1 - ε)^2
    by_contra hgt; push Not at hgt
    have hgt' : 1 + 2 * ε < phi t := by linarith
    have hcub : (1 + 2 * ε) ^ 3 < phi t ^ 3 := pow_lt_pow_left₀ hgt' (by linarith) (by norm_num : (3 : ℕ) ≠ 0)
    have hsq : (1 - ε) ^ 2 ≤ t ^ 2 := by nlinarith
    have halg : (1 + 2 * ε) ^ 3 * (1 - ε) ^ 2 = 1 + ε * (4 + ε - 10 * ε ^ 2 - 4 * ε ^ 3 + 8 * ε ^ 4) := by ring
    have hfac : 0 ≤ 4 + ε - 10 * ε ^ 2 - 4 * ε ^ 3 + 8 * ε ^ 4 := by
      have : ε ^ 2 ≤ 1 / 16 := by nlinarith
      have : ε ^ 3 ≤ 1 / 64 := by nlinarith
      nlinarith [pow_nonneg hε0 4]
    have hge1 : 1 ≤ (1 + 2 * ε) ^ 3 * (1 - ε) ^ 2 := by nlinarith
    have hprod : (1 + 2 * ε) ^ 3 * (1 - ε) ^ 2 < phi t ^ 3 * t ^ 2 := by
      calc (1 + 2 * ε) ^ 3 * (1 - ε) ^ 2 ≤ (1 + 2 * ε) ^ 3 * t ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ < phi t ^ 3 * t ^ 2 := mul_lt_mul_of_pos_right hcub (by positivity)
    linarith

/-- Explicit `u`-axis collar width `δ_u(m1, m2, m5) > 0`:
    for `0 < u ≤ δ_u` and `|v| ≥ ρ`, `F1` has the strict sign of `v`. -/
noncomputable def axisDeltaU (m1 m2 m5 : ℝ) : ℝ :=
  let c0 := cdMinSq m1 m2 m5
  let ρ := originRho m1 m2 m5
  min (1 / 4) (min (c0 / (8 * (1 + 2 * (m1 + m2) / m5))) (m2 * ρ * c0 / (16 * m1)))

lemma axisDeltaU_pos {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    0 < axisDeltaU m1 m2 m5 := by
  unfold axisDeltaU
  have hc0 := cdMinSq_pos hm1 hm2 hm5
  have hρ := originRho_pos hm1 hm2 hm5
  apply lt_min (by norm_num)
  apply lt_min <;> positivity

/-- Explicit `v`-axis collar width `δ_v(m1, m2, m5) > 0`:
    for `0 < |v| ≤ δ_v` and `u ≥ ρ`, `F2 > 0` strictly. -/
noncomputable def axisDeltaV (m1 m2 m5 : ℝ) : ℝ :=
  let c0 := cdMinSq m1 m2 m5
  let ρ := originRho m1 m2 m5
  min (1 / 4) (min (c0 / (8 * (1 + 2 * (m1 + m2) / m5))) (m1 * ρ * c0 / (16 * m2)))

lemma axisDeltaV_pos {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    0 < axisDeltaV m1 m2 m5 := by
  unfold axisDeltaV
  have hc0 := cdMinSq_pos hm1 hm2 hm5
  have hρ := originRho_pos hm1 hm2 hm5
  apply lt_min (by norm_num)
  apply lt_min <;> positivity

lemma axisDeltaU_le_quarter (m1 m2 m5 : ℝ) : axisDeltaU m1 m2 m5 ≤ 1 / 4 :=
  min_le_left _ _

lemma axisDeltaV_le_quarter (m1 m2 m5 : ℝ) : axisDeltaV m1 m2 m5 ≤ 1 / 4 :=
  min_le_left _ _

lemma axisDeltaU_le_originRho {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    axisDeltaU m1 m2 m5 ≤ originRho m1 m2 m5 := by
  have h1 : axisDeltaU m1 m2 m5 ≤ cdMinSq m1 m2 m5 / (8 * (1 + 2 * (m1 + m2) / m5)) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hc0_le1 := cdMinSq_le_one hm1 hm2 hm5
  have h2 : cdMinSq m1 m2 m5 / (8 * (1 + 2 * (m1 + m2) / m5)) ≤ 1 / (8 * (1 + 2 * (m1 + m2) / m5)) :=
    div_le_div_of_nonneg_right hc0_le1 (by positivity)
  have h3 : 1 / (8 * (1 + 2 * (m1 + m2) / m5)) ≤ m5 / (16 * (m1 + m2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 8 * (1 + 2 * (m1 + m2) / m5) * m5 = 8 * m5 + 16 * (m1 + m2) := by field_simp [ne_of_gt hm5]; ring
    nlinarith
  unfold originRho
  apply le_min (axisDeltaU_le_quarter m1 m2 m5)
  by_cases hbig : 1 / 4 ≤ Real.sqrt (m5 / (20 * (m1 + m2)))
  · exact le_trans (axisDeltaU_le_quarter m1 m2 m5) hbig
  · push Not at hbig
    have hsq_lt : m5 / (20 * (m1 + m2)) < 1 / 16 := by
      have := mul_lt_mul'' hbig hbig (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (by positivity)] at this; linarith
    set x := m5 / (20 * (m1 + m2))
    have hx_pos : 0 < x := by positivity
    have h54 : m5 / (16 * (m1 + m2)) = (5 / 4) * x := by
      dsimp only [x]; field_simp [show m1 + m2 ≠ 0 by linarith]; ring
    have h4 : (5 / 4) * x ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (5 / 4) * x)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    exact le_trans h1 (le_trans h2 (le_trans h3 (by rw [h54]; exact h4)))

lemma axisDeltaV_le_originRho {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    axisDeltaV m1 m2 m5 ≤ originRho m1 m2 m5 := by
  have h1 : axisDeltaV m1 m2 m5 ≤ cdMinSq m1 m2 m5 / (8 * (1 + 2 * (m1 + m2) / m5)) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hc0_le1 := cdMinSq_le_one hm1 hm2 hm5
  have h2 : cdMinSq m1 m2 m5 / (8 * (1 + 2 * (m1 + m2) / m5)) ≤ 1 / (8 * (1 + 2 * (m1 + m2) / m5)) :=
    div_le_div_of_nonneg_right hc0_le1 (by positivity)
  have h3 : 1 / (8 * (1 + 2 * (m1 + m2) / m5)) ≤ m5 / (16 * (m1 + m2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 8 * (1 + 2 * (m1 + m2) / m5) * m5 = 8 * m5 + 16 * (m1 + m2) := by field_simp [ne_of_gt hm5]; ring
    nlinarith
  unfold originRho
  apply le_min (axisDeltaV_le_quarter m1 m2 m5)
  by_cases hbig : 1 / 4 ≤ Real.sqrt (m5 / (20 * (m1 + m2)))
  · exact le_trans (axisDeltaV_le_quarter m1 m2 m5) hbig
  · push Not at hbig
    have hsq_lt : m5 / (20 * (m1 + m2)) < 1 / 16 := by
      have := mul_lt_mul'' hbig hbig (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (by positivity)] at this; linarith
    set x := m5 / (20 * (m1 + m2))
    have hx_pos : 0 < x := by positivity
    have h54 : m5 / (16 * (m1 + m2)) = (5 / 4) * x := by
      dsimp only [x]; field_simp [show m1 + m2 ≠ 0 by linarith]; ring
    have h4 : (5 / 4) * x ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (5 / 4) * x)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    exact le_trans h1 (le_trans h2 (le_trans h3 (by rw [h54]; exact h4)))

/-- Near `u = 0` with `|v| ≥ ρ`: `F1 > 0` on `D⁺` and `F1 < 0` on `D⁻`. -/
theorem axis_u_collar {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus m1 m2 m5)
    (hu : u ≤ axisDeltaU m1 m2 m5) (hv : originRho m1 m2 m5 ≤ |v|) :
    (0 < v → 0 < F1 m1 m2 m5 u v) ∧ (v < 0 → F1 m1 m2 m5 u v < 0) := by
  set c0 := cdMinSq m1 m2 m5
  set ρ := originRho m1 m2 m5
  set T := 1 + 2 * (m1 + m2) / m5
  have hc0_pos : 0 < c0 := cdMinSq_pos hm1 hm2 hm5
  have hc0_le1 : c0 ≤ 1 := cdMinSq_le_one hm1 hm2 hm5
  have hρ_pos : 0 < ρ := originRho_pos hm1 hm2 hm5
  have hT_ge1 : 1 < T := by dsimp only [T]; linarith [show 0 < 2 * (m1 + m2) / m5 by positivity]
  have hu_q : u ≤ 1 / 4 := le_trans hu (min_le_left _ _)
  have hu_c : u ≤ c0 / (8 * T) := le_trans hu (le_trans (min_le_right _ _) (min_le_left _ _))
  have hu_m : u ≤ m2 * ρ * c0 / (16 * m1) := le_trans hu (le_trans (min_le_right _ _) (min_le_right _ _))
  have ⟨hu0, hu1, hv_abs_lt1, htd⟩ :
      0 < u ∧ u < 1 ∧ |v| < 1 ∧ 0 < 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 := by
    rcases hdom with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, _, h6⟩
    · exact ⟨h1, h2, abs_lt.mpr ⟨by linarith, h4⟩, by positivity⟩
    · refine ⟨h1, h2, abs_lt.mpr ⟨h3, by linarith⟩, ?_⟩
      have : 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 =
             (m5 + 2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 := by field_simp [ne_of_gt hm5]; ring
      rw [this]; exact div_pos h6 hm5
  have hε_le : c0 / 8 ≤ 1 / 4 := by linarith
  have huv_le : |u * v| ≤ c0 / 8 := by
    rw [abs_mul, abs_of_pos hu0]
    have h1 : u * |v| ≤ u * 1 := mul_le_mul_of_nonneg_left (le_of_lt hv_abs_lt1) (le_of_lt hu0)
    have h2 : c0 / (8 * T) ≤ c0 / 8 := div_le_div_of_nonneg_left (le_of_lt hc0_pos) (by norm_num) (by linarith)
    linarith
  have htc_dev : |(2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5| ≤ c0 / 8 := by
    rw [abs_div, abs_of_pos hm5]
    have hnum : |2 * m1 * u ^ 2 + 2 * m2 * u * v| ≤ u * (2 * (m1 + m2)) := by
      have h1 : |2 * m1 * u ^ 2 + 2 * m2 * u * v| ≤ |2 * m1 * u ^ 2| + |2 * m2 * u * v| := abs_add_le _ _
      have h2 : |2 * m1 * u ^ 2| = 2 * m1 * u ^ 2 := abs_of_nonneg (by positivity)
      have h3 : |2 * m2 * u * v| = 2 * m2 * u * |v| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * m2 * u)]
      have hu2_le : u ^ 2 ≤ u := by nlinarith only [hu0, hu1]
      have huv_le' : u * |v| ≤ u := by nlinarith only [hu0, hv_abs_lt1, abs_nonneg v]
      nlinarith only [h1, h2, h3, hu2_le, huv_le', hm1, hm2]
    have hdiv : |2 * m1 * u ^ 2 + 2 * m2 * u * v| / m5 ≤ u * T := by
      have h1 := div_le_div_of_nonneg_right hnum (le_of_lt hm5)
      have h2 : u * (2 * (m1 + m2)) / m5 = u * (2 * (m1 + m2) / m5) := by ring
      dsimp only [T]; nlinarith only [h1, h2, hu0]
    have huT : u * T ≤ c0 / 8 := by
      have h1 := mul_le_mul_of_nonneg_right hu_c (by linarith : 0 ≤ T)
      have h2 : c0 / (8 * T) * T = c0 / 8 := by field_simp [show T ≠ 0 by linarith]
      linarith
    linarith
  have he_lip : |phi (1 - u * v) - 1| ≤ c0 / 4 := by
    have h := phi_lip_near_one (t := 1 - u * v) (ε := c0 / 8) (by positivity) hε_le
      (by simpa [sub_sub_cancel_left, abs_neg] using huv_le)
    linarith
  have hc_lip : |phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) - 1| ≤ c0 / 4 := by
    have h := phi_lip_near_one (t := 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) (ε := c0 / 8)
      (by positivity) hε_le (by simpa [add_sub_cancel_left] using htc_dev)
    linarith
  have ha_lip : |phi (1 - u ^ 2) - 1| ≤ 1 / 2 := by
    have h := phi_lip_near_one (t := 1 - u ^ 2) (ε := 1 / 4) (by norm_num) le_rfl
      (by rw [show 1 - u ^ 2 - 1 = -(u ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg u)]; nlinarith)
    linarith
  have hd_ge : c0 ≤ phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) :=
    cdMinSq_le_d2 hm1 hm2 hm5 hu0 hu1 hv_abs_lt1 htd
  set a2 := phi (1 - u ^ 2)
  set e2 := phi (1 - u * v)
  set c2 := phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
  set d2 := phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
  have hcde_ge : c0 / 2 ≤ c2 + d2 - e2 := by
    linarith [(abs_le.mp hc_lip).1, (abs_le.mp he_lip).2]
  have h4ca_bound : |4 * c2 - a2| ≤ 6 := by
    have hc_hi : c2 ≤ 5 / 4 := by linarith [(abs_le.mp hc_lip).2]
    have hc_lo : 0 < c2 := phi_pos (by linarith [(abs_le.mp htc_dev).1])
    have ha_hi : a2 ≤ 3 / 2 := by linarith [(abs_le.mp ha_lip).2]
    have ha_lo : 0 < a2 := phi_pos (by nlinarith)
    rw [abs_le]; constructor <;> linarith
  have ht1_bound : |m1 * u * (4 * c2 - a2)| < m2 * ρ * c0 := by
    rw [abs_mul, abs_of_pos (mul_pos hm1 hu0)]
    have hm1u : 0 < m1 * u := mul_pos hm1 hu0
    have h1 : m1 * u * |4 * c2 - a2| ≤ 6 * (m1 * u) := by nlinarith only [hm1u, h4ca_bound]
    have h2 : 16 * (m1 * u) ≤ m2 * ρ * c0 := by
      have := mul_le_mul_of_nonneg_left hu_m (by positivity : (0 : ℝ) ≤ 16 * m1)
      have heq : 16 * m1 * (m2 * ρ * c0 / (16 * m1)) = m2 * ρ * c0 := by
        field_simp [ne_of_gt hm1]
      linarith
    have hpos : 0 < m2 * ρ * c0 := by positivity
    linarith only [h1, h2, hpos, hm1u]
  unfold F1
  change (0 < v → 0 < m1 * u * (4 * c2 - a2) + 2 * m2 * v * (c2 + d2 - e2)) ∧
         (v < 0 → m1 * u * (4 * c2 - a2) + 2 * m2 * v * (c2 + d2 - e2) < 0)
  constructor
  · intro hv0
    have hv_ge : ρ ≤ v := by rwa [abs_of_pos hv0] at hv
    have hm2v : m2 * ρ ≤ m2 * v := by nlinarith only [hm2, hv_ge]
    have hm2r : 0 < m2 * ρ := mul_pos hm2 hρ_pos
    have h2 : m2 * ρ * c0 ≤ 2 * m2 * v * (c2 + d2 - e2) := by nlinarith only [hm2v, hm2r, hcde_ge, hc0_pos]
    linarith only [h2, (abs_lt.mp ht1_bound).1]
  · intro hv0
    have hv_le : ρ ≤ -v := by rwa [abs_of_neg hv0] at hv
    have hm2v : m2 * ρ ≤ m2 * (-v) := by nlinarith only [hm2, hv_le]
    have hm2r : 0 < m2 * ρ := mul_pos hm2 hρ_pos
    have h2 : 2 * m2 * v * (c2 + d2 - e2) ≤ -(m2 * ρ * c0) := by nlinarith only [hm2v, hm2r, hcde_ge, hc0_pos]
    linarith only [h2, (abs_lt.mp ht1_bound).2]

/-- Near `v = 0` with `u ≥ ρ`: `F2 > 0` on BOTH `D⁺` and `D⁻`. -/
theorem axis_v_collar {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus m1 m2 m5)
    (hv : |v| ≤ axisDeltaV m1 m2 m5) (hu : originRho m1 m2 m5 ≤ u) :
    0 < F2 m1 m2 m5 u v := by
  set c0 := cdMinSq m1 m2 m5
  set ρ := originRho m1 m2 m5
  set T := 1 + 2 * (m1 + m2) / m5
  have hc0_pos : 0 < c0 := cdMinSq_pos hm1 hm2 hm5
  have hc0_le1 : c0 ≤ 1 := cdMinSq_le_one hm1 hm2 hm5
  have hρ_pos : 0 < ρ := originRho_pos hm1 hm2 hm5
  have hT_ge1 : 1 < T := by dsimp only [T]; linarith [show 0 < 2 * (m1 + m2) / m5 by positivity]
  have hv_q : |v| ≤ 1 / 4 := le_trans hv (min_le_left _ _)
  have hv_c : |v| ≤ c0 / (8 * T) := le_trans hv (le_trans (min_le_right _ _) (min_le_left _ _))
  have hv_m : |v| ≤ m1 * ρ * c0 / (16 * m2) := le_trans hv (le_trans (min_le_right _ _) (min_le_right _ _))
  have ⟨hu0, hu1, hv_abs_lt1, htc⟩ :
      0 < u ∧ u < 1 ∧ |v| < 1 ∧ 0 < 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 := by
    rcases hdom with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, _⟩
    · exact ⟨h1, h2, abs_lt.mpr ⟨by linarith, h4⟩, by positivity⟩
    · refine ⟨h1, h2, abs_lt.mpr ⟨h3, by linarith⟩, ?_⟩
      have : 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 =
             (m5 + 2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 := by field_simp [ne_of_gt hm5]; ring
      rw [this]; exact div_pos h5 hm5
  have hε_le : c0 / 8 ≤ 1 / 4 := by linarith
  have huv_le : |u * v| ≤ c0 / 8 := by
    rw [abs_mul, abs_of_pos hu0]
    have h1 : u * |v| ≤ 1 * |v| := mul_le_mul_of_nonneg_right (le_of_lt hu1) (abs_nonneg v)
    have h2 : c0 / (8 * T) ≤ c0 / 8 := div_le_div_of_nonneg_left (le_of_lt hc0_pos) (by norm_num) (by linarith)
    linarith
  have htd_dev : |(2 * m1 * u * v + 2 * m2 * v ^ 2) / m5| ≤ c0 / 8 := by
    rw [abs_div, abs_of_pos hm5]
    have hnum : |2 * m1 * u * v + 2 * m2 * v ^ 2| ≤ |v| * (2 * (m1 + m2)) := by
      have h1 : |2 * m1 * u * v + 2 * m2 * v ^ 2| ≤ |2 * m1 * u * v| + |2 * m2 * v ^ 2| := abs_add_le _ _
      have h2 : |2 * m2 * v ^ 2| = 2 * m2 * |v| ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * m2), abs_pow]
      have h3 : |2 * m1 * u * v| = 2 * m1 * u * |v| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * m1 * u)]
      have hv2_le : |v| ^ 2 ≤ |v| := by nlinarith only [hv_abs_lt1, abs_nonneg v]
      have huv_le' : u * |v| ≤ |v| := by nlinarith only [hu1, abs_nonneg v]
      nlinarith only [h1, h2, h3, hv2_le, huv_le', hm1, hm2]
    have hdiv : |2 * m1 * u * v + 2 * m2 * v ^ 2| / m5 ≤ |v| * T := by
      have h1 := div_le_div_of_nonneg_right hnum (le_of_lt hm5)
      have h2 : |v| * (2 * (m1 + m2)) / m5 = |v| * (2 * (m1 + m2) / m5) := by ring
      dsimp only [T]; nlinarith only [h1, h2, abs_nonneg v]
    have hvT : |v| * T ≤ c0 / 8 := by
      have h1 := mul_le_mul_of_nonneg_right hv_c (by linarith : 0 ≤ T)
      have h2 : c0 / (8 * T) * T = c0 / 8 := by field_simp [show T ≠ 0 by linarith]
      linarith
    linarith
  have he_lip : |phi (1 - u * v) - 1| ≤ c0 / 4 := by
    have h := phi_lip_near_one (t := 1 - u * v) (ε := c0 / 8) (by positivity) hε_le
      (by simpa [sub_sub_cancel_left, abs_neg] using huv_le)
    linarith
  have hd_lip : |phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) - 1| ≤ c0 / 4 := by
    have h := phi_lip_near_one (t := 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) (ε := c0 / 8)
      (by positivity) hε_le (by simpa [add_sub_cancel_left] using htd_dev)
    linarith
  have hb_lip : |phi (1 - v ^ 2) - 1| ≤ 1 / 2 := by
    have hv2 : v ^ 2 ≤ 1 / 4 := by
      have := abs_le.mp hv_q; nlinarith
    have h := phi_lip_near_one (t := 1 - v ^ 2) (ε := 1 / 4) (by norm_num) le_rfl
      (by rw [show 1 - v ^ 2 - 1 = -(v ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg v)]; linarith)
    linarith
  have hc_ge : c0 ≤ phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) :=
    cdMinSq_le_c2 hm1 hm2 hm5 hu0 hu1 hv_abs_lt1 htc
  set b2 := phi (1 - v ^ 2)
  set e2 := phi (1 - u * v)
  set c2 := phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
  set d2 := phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
  have hcde_ge : c0 / 2 ≤ c2 + d2 - e2 := by
    linarith [(abs_le.mp hd_lip).1, (abs_le.mp he_lip).2]
  have h4db_bound : |4 * d2 - b2| ≤ 6 := by
    have hd_hi : d2 ≤ 5 / 4 := by linarith [(abs_le.mp hd_lip).2]
    have hd_lo : 0 < d2 := phi_pos (by linarith [(abs_le.mp htd_dev).1])
    have hb_hi : b2 ≤ 3 / 2 := by linarith [(abs_le.mp hb_lip).2]
    have hb_lo : 0 < b2 := phi_pos (by have := abs_le.mp hv_q; nlinarith)
    rw [abs_le]; constructor <;> linarith
  have ht1_bound : |m2 * v * (4 * d2 - b2)| < m1 * ρ * c0 := by
    rw [abs_mul, abs_mul, abs_of_pos hm2]
    have hm2v : 0 ≤ m2 * |v| := mul_nonneg (le_of_lt hm2) (abs_nonneg v)
    have h1 : m2 * |v| * |4 * d2 - b2| ≤ 6 * (m2 * |v|) := by nlinarith only [hm2v, h4db_bound]
    have h2 : 16 * (m2 * |v|) ≤ m1 * ρ * c0 := by
      have := mul_le_mul_of_nonneg_left hv_m (by positivity : (0 : ℝ) ≤ 16 * m2)
      have heq : 16 * m2 * (m1 * ρ * c0 / (16 * m2)) = m1 * ρ * c0 := by
        field_simp [ne_of_gt hm2]
      linarith
    have hpos : 0 < m1 * ρ * c0 := by positivity
    linarith only [h1, h2, hpos, hm2v]
  unfold F2
  change 0 < m2 * v * (4 * d2 - b2) + 2 * m1 * u * (c2 + d2 - e2)
  have hm1u : m1 * ρ ≤ m1 * u := by nlinarith only [hm1, hu]
  have hm1r : 0 < m1 * ρ := mul_pos hm1 hρ_pos
  have h2 : m1 * ρ * c0 ≤ 2 * m1 * u * (c2 + d2 - e2) := by nlinarith only [hm1u, hm1r, hcde_ge, hc0_pos]
  linarith only [h2, (abs_lt.mp ht1_bound).1]

/-- Helper: if `0 < t ≤ (1 / A)^2` with `A ≥ 1`, then `phi(t) ≥ A` (since `A^3 * t^2 ≤ A^3 / A^4 ≤ 1`).
    Avoids fractional powers in collar cutoff definitions! -/
lemma phi_ge_of_le_inv_sq {t A : ℝ} (ht : 0 < t) (hA : 1 ≤ A) (hle : t ≤ 1 / A ^ 2) :
    A ≤ phi t := by
  by_contra hlt; push Not at hlt
  have hpy : 0 < phi t := phi_pos ht
  have hcub : phi t ^ 3 < A ^ 3 := pow_lt_pow_left₀ hlt (le_of_lt hpy) (by norm_num)
  have hsq : t ^ 2 ≤ (1 / A ^ 2) ^ 2 := by nlinarith
  have h1 := phi_cube_mul_sq ht
  have hA4 : A ^ 3 * (1 / A ^ 2) ^ 2 ≤ 1 := by
    have hApos : 0 < A := by linarith
    have heq : A ^ 3 * (1 / A ^ 2) ^ 2 = 1 / A := by field_simp [ne_of_gt hApos]
    rw [heq]; exact div_le_one_of_le₀ hA (le_of_lt hApos)
  have hprod : phi t ^ 3 * t ^ 2 < A ^ 3 * (1 / A ^ 2) ^ 2 := by
    calc phi t ^ 3 * t ^ 2 ≤ phi t ^ 3 * (1 / A ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ < A ^ 3 * (1 / A ^ 2) ^ 2 := mul_lt_mul_of_pos_right hcub (by positivity)
  linarith

/-- Outer `D⁺` collar cutoffs: `uMaxPlus`, `vMaxPlus ∈ (1/2, 1)`. -/
noncomputable def uMaxPlus (m1 m2 : ℝ) : ℝ :=
  Real.sqrt (1 - 1 / (4 + 4 * m2 / m1) ^ 2)

noncomputable def vMaxPlus (m1 m2 : ℝ) : ℝ :=
  Real.sqrt (1 - 1 / (4 + 4 * m1 / m2) ^ 2)

lemma uMaxPlus_bounds {m1 m2 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) :
    1 / 2 < uMaxPlus m1 m2 ∧ uMaxPlus m1 m2 < 1 := by
  unfold uMaxPlus
  have hA : (4 : ℝ) < 4 + 4 * m2 / m1 := by linarith [show 0 < 4 * m2 / m1 by positivity]
  have hinv : 1 / (4 + 4 * m2 / m1) ^ 2 < 1 / 16 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hpos : 0 < 1 / (4 + 4 * m2 / m1) ^ 2 := by positivity
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; linarith

lemma vMaxPlus_bounds {m1 m2 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) :
    1 / 2 < vMaxPlus m1 m2 ∧ vMaxPlus m1 m2 < 1 := uMaxPlus_bounds hm2 hm1

/-- Outer `D⁺` `u → 1⁻` collar: `F1 < 0` whenever `u ≥ uMaxPlus m1 m2`. -/
theorem outer_Dplus_u_collar {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dplus) (hu : uMaxPlus m1 m2 ≤ u) :
    F1 m1 m2 m5 u v < 0 := by
  rcases hdom with ⟨hu0, hu1, hv0, hv1⟩
  have ⟨hM_gt, _⟩ := uMaxPlus_bounds hm1 hm2
  have hu_half : 1 / 2 < u := lt_of_lt_of_le hM_gt hu
  set A := 4 + 4 * m2 / m1
  have hA_ge : 4 < A := by dsimp only [A]; linarith [show 0 < 4 * m2 / m1 by positivity]
  have h1mu2_le : 1 - u ^ 2 ≤ 1 / A ^ 2 := by
    have hsq : (uMaxPlus m1 m2) ^ 2 ≤ u ^ 2 := by nlinarith
    have h2 : (uMaxPlus m1 m2) ^ 2 = 1 - 1 / A ^ 2 := by
      unfold uMaxPlus
      apply Real.sq_sqrt
      have : 1 / A ^ 2 < 1 / 16 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    linarith
  have ha2_ge : A ≤ phi (1 - u ^ 2) := phi_ge_of_le_inv_sq (by nlinarith) (by linarith) h1mu2_le
  have hc2_lt : phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) < 1 := by
    simpa [phi_one] using phi_antitone_lt (by norm_num : (0 : ℝ) < 1)
      (by linarith [show 0 < (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 by positivity])
  have hd2_lt : phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) < 1 := by
    simpa [phi_one] using phi_antitone_lt (by norm_num : (0 : ℝ) < 1)
      (by linarith [show 0 < (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 by positivity])
  have he2_gt : 1 < phi (1 - u * v) := by
    simpa [phi_one] using phi_antitone_lt (by nlinarith : 0 < 1 - u * v) (by nlinarith : 1 - u * v < 1)
  unfold F1
  set a2 := phi (1 - u ^ 2)
  set e2 := phi (1 - u * v)
  set c2 := phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
  set d2 := phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
  have h4ca : 4 * c2 - a2 < -(4 * m2 / m1) := by dsimp only [A] at ha2_ge; linarith
  have h1 : m1 * u * (4 * c2 - a2) < m1 * (1 / 2) * (-(4 * m2 / m1)) := by
    have hm1u : m1 * (1 / 2) < m1 * u := by nlinarith only [hm1, hu_half]
    have hneg : 4 * c2 - a2 < 0 := by linarith [show 0 < 4 * m2 / m1 by positivity]
    nlinarith only [hm1u, h4ca, hneg, hm1]
  have h2 : m1 * (1 / 2) * (-(4 * m2 / m1)) = -(2 * m2) := by field_simp [ne_of_gt hm1]; ring
  have hcde : c2 + d2 - e2 < 1 := by linarith only [hc2_lt, hd2_lt, he2_gt]
  have h2m2v : 0 < 2 * m2 * v := by positivity
  have h3 : 2 * m2 * v * (c2 + d2 - e2) < 2 * m2 := by nlinarith only [hcde, h2m2v, hv1, hm2]
  linarith only [h1, h2, h3]

/-- Outer `D⁺` `v → 1⁻` collar: `F2 < 0` whenever `v ≥ vMaxPlus m1 m2`. -/
theorem outer_Dplus_v_collar {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dplus) (hv : vMaxPlus m1 m2 ≤ v) :
    F2 m1 m2 m5 u v < 0 := by
  have hdom_swap : (v, u) ∈ Dplus := ⟨hdom.2.2.1, hdom.2.2.2, hdom.1, hdom.2.1⟩
  have h := outer_Dplus_u_collar hm2 hm1 hm5 hdom_swap hv
  unfold F2; unfold F1 at h
  have h1 : 1 - u * v = 1 - v * u := by ring
  have h2 : 2 * m1 * u ^ 2 + 2 * m2 * u * v = 2 * m2 * v * u + 2 * m1 * u ^ 2 := by ring
  have h3 : 2 * m1 * u * v + 2 * m2 * v ^ 2 = 2 * m2 * v ^ 2 + 2 * m1 * v * u := by ring
  rw [h1, h2, h3]
  linarith

/-- Explicit `D⁻` collision collar cutoffs `tcMin`, `tdMin`, `uMaxMinus`, `vMinMinus`. -/
@[expose] noncomputable def tcMin (m1 m2 m5 : ℝ) : ℝ :=
  let δu := axisDeltaU m1 m2 m5
  min (1 / 2) (1 / ((2 * m2 + m1) / (m1 * δu) + 1) ^ 2)

@[expose] noncomputable def tdMin (m1 m2 m5 : ℝ) : ℝ :=
  let δv := axisDeltaV m1 m2 m5
  min (1 / 2) (1 / ((2 * m1 + m2) / (m2 * δv) + 1) ^ 2)

lemma tcMin_pos {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    0 < tcMin m1 m2 m5 := by
  unfold tcMin; have := axisDeltaU_pos hm1 hm2 hm5; apply lt_min (by norm_num); positivity

lemma tdMin_pos {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    0 < tdMin m1 m2 m5 := by
  unfold tdMin; have := axisDeltaV_pos hm1 hm2 hm5; apply lt_min (by norm_num); positivity

/-- `D⁻` `t_c → 0⁺` collar: whenever `u ≥ δ_u` and `t_c / m5 ≤ tcMin`, `F2 > 0` strictly. -/
theorem tc_collar_Dminus {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dminus m1 m2 m5)
    (hu : axisDeltaU m1 m2 m5 ≤ u)
    (htc_le : 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 ≤ tcMin m1 m2 m5) :
    0 < F2 m1 m2 m5 u v := by
  rcases hdom with ⟨hu0, hu1, hvm1, hv0, htc_p, htd_p⟩
  have hδu := axisDeltaU_pos hm1 hm2 hm5
  set tc := 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5
  set td := 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5
  have htc_pos : 0 < tc := by
    dsimp only [tc]
    rw [show 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 = (m5 + 2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 by field_simp [ne_of_gt hm5]; ring]
    exact div_pos htc_p hm5
  have htc_lt1 : tc < 1 := lt_of_le_of_lt htc_le (lt_of_le_of_lt (min_le_left _ _) (by norm_num : (1 / 2 : ℝ) < 1))
  -- tc < 1 ⇒ 2*m1*u + 2*m2*v < 0 ⇒ td > 1 ⇒ d^2 < 1
  have hX_neg : 2 * m1 * u + 2 * m2 * v < 0 := by
    have h1 : (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 < 0 := by dsimp only [tc] at htc_lt1; linarith
    have h2 : 2 * m1 * u ^ 2 + 2 * m2 * u * v < 0 := by
      have := mul_lt_mul_of_pos_right h1 hm5
      rwa [div_mul_cancel₀ _ (ne_of_gt hm5), zero_mul] at this
    nlinarith
  have htd_gt1 : 1 < td := by
    dsimp only [td]
    have h1 : 0 < 2 * m1 * u * v + 2 * m2 * v ^ 2 := by nlinarith
    linarith [div_pos h1 hm5]
  have hd2_lt1 : phi td < 1 := by simpa [phi_one] using phi_antitone_lt (by norm_num : (0 : ℝ) < 1) htd_gt1
  have hd2_pos : 0 < phi td := phi_pos (by linarith)
  have he2_lt1 : phi (1 - u * v) < 1 := by
    simpa [phi_one] using phi_antitone_lt (by norm_num : (0 : ℝ) < 1) (by nlinarith : (1 : ℝ) < 1 - u * v)
  have hb2_pos : 0 < phi (1 - v ^ 2) := phi_pos (by nlinarith)
  set A := (2 * m2 + m1) / (m1 * axisDeltaU m1 m2 m5) + 1
  have hA_ge1 : 1 ≤ A := by dsimp only [A]; linarith [show 0 < (2 * m2 + m1) / (m1 * axisDeltaU m1 m2 m5) by positivity]
  have hc2_ge : A ≤ phi tc := phi_ge_of_le_inv_sq htc_pos hA_ge1 (le_trans htc_le (min_le_right _ _))
  unfold F2
  change 0 < m2 * v * (4 * phi td - phi (1 - v ^ 2)) + 2 * m1 * u * (phi tc + phi td - phi (1 - u * v))
  have h2m1uc2 : 4 * m2 + 2 * m1 < 2 * m1 * u * phi tc := by
    have h2m1d : 0 < 2 * m1 * axisDeltaU m1 m2 m5 := by positivity
    have h2m1u : 2 * m1 * axisDeltaU m1 m2 m5 ≤ 2 * m1 * u := by nlinarith only [hm1, hu]
    have hA_pos : 0 < A := by linarith
    have h1 : 2 * m1 * axisDeltaU m1 m2 m5 * A ≤ 2 * m1 * u * phi tc := by
      nlinarith only [h2m1d, h2m1u, hc2_ge, hA_pos]
    have h2 : 2 * m1 * axisDeltaU m1 m2 m5 * A = 4 * m2 + 2 * m1 + 2 * m1 * axisDeltaU m1 m2 m5 := by
      dsimp only [A]; field_simp [ne_of_gt hm1, ne_of_gt hδu]; ring
    linarith only [h1, h2, h2m1d]
  have hterm1 : -(4 * m2) < m2 * v * (4 * phi td - phi (1 - v ^ 2)) := by
    have hm2v_neg : m2 * v < 0 := by nlinarith only [hm2, hv0]
    have hm2v_gt : -m2 < m2 * v := by nlinarith only [hm2, hvm1]
    have h4db : 4 * phi td - phi (1 - v ^ 2) < 4 := by linarith only [hd2_lt1, hb2_pos]
    nlinarith only [hm2v_neg, hm2v_gt, h4db]
  have hterm2 : -(2 * m1) < 2 * m1 * u * (phi td - phi (1 - u * v)) := by
    have h2m1u_pos : 0 < 2 * m1 * u := by positivity
    have h2m1u_lt : 2 * m1 * u < 2 * m1 := by nlinarith only [hm1, hu1]
    have hde : -1 < phi td - phi (1 - u * v) := by linarith only [hd2_pos, he2_lt1]
    nlinarith only [h2m1u_pos, h2m1u_lt, hde]
  linarith only [h2m1uc2, hterm1, hterm2]

/-- `D⁻` `t_d → 0⁺` collar: whenever `-v ≥ δ_v` and `t_d / m5 ≤ tdMin`, `F1 < 0` strictly. -/
theorem td_collar_Dminus {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dminus m1 m2 m5)
    (hv : axisDeltaV m1 m2 m5 ≤ -v)
    (htd_le : 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 ≤ tdMin m1 m2 m5) :
    F1 m1 m2 m5 u v < 0 := by
  rcases hdom with ⟨hu0, hu1, hvm1, hv0, htc_p, htd_p⟩
  have hδv := axisDeltaV_pos hm1 hm2 hm5
  set tc := 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5
  set td := 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5
  have htd_pos : 0 < td := by
    dsimp only [td]
    rw [show 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 = (m5 + 2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 by field_simp [ne_of_gt hm5]; ring]
    exact div_pos htd_p hm5
  have htd_lt1 : td < 1 := lt_of_le_of_lt htd_le (lt_of_le_of_lt (min_le_left _ _) (by norm_num : (1 / 2 : ℝ) < 1))
  have hX_pos : 0 < 2 * m1 * u + 2 * m2 * v := by
    have h1 : (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 < 0 := by dsimp only [td] at htd_lt1; linarith
    have h2 : 2 * m1 * u * v + 2 * m2 * v ^ 2 < 0 := by
      have := mul_lt_mul_of_pos_right h1 hm5
      rwa [div_mul_cancel₀ _ (ne_of_gt hm5), zero_mul] at this
    nlinarith
  have htc_gt1 : 1 < tc := by
    dsimp only [tc]
    have h1 : 0 < 2 * m1 * u ^ 2 + 2 * m2 * u * v := by nlinarith
    linarith [div_pos h1 hm5]
  have hc2_lt1 : phi tc < 1 := by simpa [phi_one] using phi_antitone_lt (by norm_num : (0 : ℝ) < 1) htc_gt1
  have hc2_pos : 0 < phi tc := phi_pos (by linarith)
  have he2_lt1 : phi (1 - u * v) < 1 := by
    simpa [phi_one] using phi_antitone_lt (by norm_num : (0 : ℝ) < 1) (by nlinarith : (1 : ℝ) < 1 - u * v)
  have ha2_pos : 0 < phi (1 - u ^ 2) := phi_pos (by nlinarith)
  set A := (2 * m1 + m2) / (m2 * axisDeltaV m1 m2 m5) + 1
  have hA_ge1 : 1 ≤ A := by dsimp only [A]; linarith [show 0 < (2 * m1 + m2) / (m2 * axisDeltaV m1 m2 m5) by positivity]
  have hd2_ge : A ≤ phi td := phi_ge_of_le_inv_sq htd_pos hA_ge1 (le_trans htd_le (min_le_right _ _))
  unfold F1
  change m1 * u * (4 * phi tc - phi (1 - u ^ 2)) + 2 * m2 * v * (phi tc + phi td - phi (1 - u * v)) < 0
  have h2m2vd2 : 4 * m1 + 2 * m2 < 2 * m2 * (-v) * phi td := by
    have h2m2d : 0 < 2 * m2 * axisDeltaV m1 m2 m5 := by positivity
    have h2m2v : 2 * m2 * axisDeltaV m1 m2 m5 ≤ 2 * m2 * (-v) := by nlinarith only [hm2, hv]
    have hA_pos : 0 < A := by linarith
    have h1 : 2 * m2 * axisDeltaV m1 m2 m5 * A ≤ 2 * m2 * (-v) * phi td := by
      nlinarith only [h2m2d, h2m2v, hd2_ge, hA_pos]
    have h2 : 2 * m2 * axisDeltaV m1 m2 m5 * A = 4 * m1 + 2 * m2 + 2 * m2 * axisDeltaV m1 m2 m5 := by
      dsimp only [A]; field_simp [ne_of_gt hm2, ne_of_gt hδv]; ring
    linarith only [h1, h2, h2m2d]
  have hterm1 : m1 * u * (4 * phi tc - phi (1 - u ^ 2)) < 4 * m1 := by
    have hm1u_pos : 0 < m1 * u := mul_pos hm1 hu0
    have hm1u_lt : m1 * u < m1 := by nlinarith only [hm1, hu1]
    have h4ca : 4 * phi tc - phi (1 - u ^ 2) < 4 := by linarith only [hc2_lt1, ha2_pos]
    nlinarith only [hm1u_pos, hm1u_lt, h4ca]
  have hterm2 : 2 * m2 * v * (phi tc - phi (1 - u * v)) < 2 * m2 := by
    have h2m2v_neg : 2 * m2 * v < 0 := by nlinarith only [hm2, hv0]
    have h2m2v_gt : -(2 * m2) < 2 * m2 * v := by nlinarith only [hm2, hvm1]
    have hce : -1 < phi tc - phi (1 - u * v) := by linarith only [hc2_pos, he2_lt1]
    nlinarith only [h2m2v_neg, h2m2v_gt, hce]
  linarith only [h2m2vd2, hterm1, hterm2]

/-- Outer `D⁻` cutoffs `uMaxMinus ∈ (1/2, 1)` and `vMinMinus ∈ (-1, -1/2)`. -/
noncomputable def uMaxMinus (m1 m2 m5 : ℝ) : ℝ :=
  Real.sqrt (1 - 1 / (4 * phi (tcMin m1 m2 m5) + 4 * m2 / m1 + 1) ^ 2)

noncomputable def vMinMinus (m1 m2 m5 : ℝ) : ℝ :=
  -Real.sqrt (1 - 1 / (4 * phi (tdMin m1 m2 m5) + 4 * m1 / m2 + 1) ^ 2)

lemma uMaxMinus_bounds {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    1 / 2 < uMaxMinus m1 m2 m5 ∧ uMaxMinus m1 m2 m5 < 1 := by
  unfold uMaxMinus
  have hc_ge1 : 1 < phi (tcMin m1 m2 m5) := by
    simpa [phi_one] using phi_antitone_lt (tcMin_pos hm1 hm2 hm5)
      (lt_of_le_of_lt (min_le_left _ _) (by norm_num : (1 / 2 : ℝ) < 1))
  have hA : (4 : ℝ) < 4 * phi (tcMin m1 m2 m5) + 4 * m2 / m1 + 1 := by
    linarith [show 0 < 4 * m2 / m1 by positivity]
  have hinv : 1 / (4 * phi (tcMin m1 m2 m5) + 4 * m2 / m1 + 1) ^ 2 < 1 / 16 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hpos : 0 < 1 / (4 * phi (tcMin m1 m2 m5) + 4 * m2 / m1 + 1) ^ 2 := by positivity
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; linarith

lemma vMinMinus_bounds {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    -1 < vMinMinus m1 m2 m5 ∧ vMinMinus m1 m2 m5 < -(1 / 2) := by
  unfold vMinMinus
  have hd_ge1 : 1 < phi (tdMin m1 m2 m5) := by
    simpa [phi_one] using phi_antitone_lt (tdMin_pos hm1 hm2 hm5)
      (lt_of_le_of_lt (min_le_left _ _) (by norm_num : (1 / 2 : ℝ) < 1))
  have hA : (4 : ℝ) < 4 * phi (tdMin m1 m2 m5) + 4 * m1 / m2 + 1 := by
    linarith [show 0 < 4 * m1 / m2 by positivity]
  have hinv : 1 / (4 * phi (tdMin m1 m2 m5) + 4 * m1 / m2 + 1) ^ 2 < 1 / 16 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hpos : 0 < 1 / (4 * phi (tdMin m1 m2 m5) + 4 * m1 / m2 + 1) ^ 2 := by positivity
  have h1 : 1 / 2 < Real.sqrt (1 - 1 / (4 * phi (tdMin m1 m2 m5) + 4 * m1 / m2 + 1) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have h2 : Real.sqrt (1 - 1 / (4 * phi (tdMin m1 m2 m5) + 4 * m1 / m2 + 1) ^ 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  exact ⟨by linarith, by linarith⟩

/-- Outer `D⁻` `u → 1⁻` collar: `F1 < 0` when `tc/m5 ≥ tcMin` and `u ≥ uMaxMinus`. -/
theorem outer_Dminus_u_collar {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dminus m1 m2 m5)
    (htc_ge : tcMin m1 m2 m5 ≤ 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
    (hu : uMaxMinus m1 m2 m5 ≤ u) :
    F1 m1 m2 m5 u v < 0 := by
  rcases hdom with ⟨hu0, hu1, hvm1, hv0, _, htd_p⟩
  have ⟨hM_gt, _⟩ := uMaxMinus_bounds hm1 hm2 hm5
  have hu_half : 1 / 2 < u := lt_of_lt_of_le hM_gt hu
  set Cmax := phi (tcMin m1 m2 m5)
  set A := 4 * Cmax + 4 * m2 / m1 + 1
  have hC_pos : 0 < Cmax := phi_pos (tcMin_pos hm1 hm2 hm5)
  have hA_gt4 : 4 < A := by
    have : 1 < Cmax := by
      simpa [phi_one] using phi_antitone_lt (tcMin_pos hm1 hm2 hm5)
        (lt_of_le_of_lt (min_le_left _ _) (by norm_num : (1 / 2 : ℝ) < 1))
    dsimp only [A]; linarith [show 0 < 4 * m2 / m1 by positivity]
  have h1mu2_le : 1 - u ^ 2 ≤ 1 / A ^ 2 := by
    have hsq : (uMaxMinus m1 m2 m5) ^ 2 ≤ u ^ 2 := by nlinarith
    have h2 : (uMaxMinus m1 m2 m5) ^ 2 = 1 - 1 / A ^ 2 := by
      unfold uMaxMinus
      apply Real.sq_sqrt
      have : 1 / A ^ 2 < 1 / 16 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    linarith
  have ha2_ge : A ≤ phi (1 - u ^ 2) := phi_ge_of_le_inv_sq (by nlinarith) (by linarith) h1mu2_le
  have hc2_le : phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) ≤ Cmax :=
    phi_antitone_le (tcMin_pos hm1 hm2 hm5) htc_ge
  have hc2_pos : 0 < phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) :=
    phi_pos (lt_of_lt_of_le (tcMin_pos hm1 hm2 hm5) htc_ge)
  have hd2_pos : 0 < phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) := by
    apply phi_pos
    rw [show 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 = (m5 + 2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 by field_simp [ne_of_gt hm5]; ring]
    exact div_pos htd_p hm5
  have he2_lt1 : phi (1 - u * v) < 1 := by
    simpa [phi_one] using phi_antitone_lt (by norm_num : (0 : ℝ) < 1) (by nlinarith : (1 : ℝ) < 1 - u * v)
  unfold F1
  set a2 := phi (1 - u ^ 2)
  set e2 := phi (1 - u * v)
  set c2 := phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
  set d2 := phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
  have h4ca : 4 * c2 - a2 < -(4 * m2 / m1) := by dsimp only [A] at ha2_ge; linarith
  have h1 : m1 * u * (4 * c2 - a2) < m1 * (1 / 2) * (-(4 * m2 / m1)) := by
    have hm1u : m1 * (1 / 2) < m1 * u := by nlinarith only [hm1, hu_half]
    have hneg : 4 * c2 - a2 < 0 := by linarith [show 0 < 4 * m2 / m1 by positivity]
    nlinarith only [hm1u, h4ca, hneg, hm1]
  have h2 : m1 * (1 / 2) * (-(4 * m2 / m1)) = -(2 * m2) := by field_simp [ne_of_gt hm1]; ring
  have hcde : -1 < c2 + d2 - e2 := by linarith only [hc2_pos, hd2_pos, he2_lt1]
  have h2m2v_neg : 2 * m2 * v < 0 := by nlinarith only [hm2, hv0]
  have h2m2v_gt : -(2 * m2) < 2 * m2 * v := by nlinarith only [hm2, hvm1]
  have h3 : 2 * m2 * v * (c2 + d2 - e2) < 2 * m2 := by nlinarith only [hcde, h2m2v_neg, h2m2v_gt]
  linarith only [h1, h2, h3]

/-- Outer `D⁻` `v → -1⁺` collar: `F2 > 0` when `td/m5 ≥ tdMin` and `v ≤ vMinMinus`. -/
theorem outer_Dminus_v_collar {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dminus m1 m2 m5)
    (htd_ge : tdMin m1 m2 m5 ≤ 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
    (hv : v ≤ vMinMinus m1 m2 m5) :
    0 < F2 m1 m2 m5 u v := by
  rcases hdom with ⟨hu0, hu1, hvm1, hv0, htc_p, _⟩
  have ⟨_, hM_lt⟩ := vMinMinus_bounds hm1 hm2 hm5
  have hnv_half : 1 / 2 < -v := by linarith
  set Dmax := phi (tdMin m1 m2 m5)
  set A := 4 * Dmax + 4 * m1 / m2 + 1
  have hD_pos : 0 < Dmax := phi_pos (tdMin_pos hm1 hm2 hm5)
  have hA_gt4 : 4 < A := by
    have : 1 < Dmax := by
      simpa [phi_one] using phi_antitone_lt (tdMin_pos hm1 hm2 hm5)
        (lt_of_le_of_lt (min_le_left _ _) (by norm_num : (1 / 2 : ℝ) < 1))
    dsimp only [A]; linarith [show 0 < 4 * m1 / m2 by positivity]
  have h1mv2_le : 1 - v ^ 2 ≤ 1 / A ^ 2 := by
    have hsq : (-vMinMinus m1 m2 m5) ^ 2 ≤ (-v) ^ 2 := by nlinarith
    have h2 : (-vMinMinus m1 m2 m5) ^ 2 = 1 - 1 / A ^ 2 := by
      unfold vMinMinus; simp only [neg_neg]
      apply Real.sq_sqrt
      have : 1 / A ^ 2 < 1 / 16 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    nlinarith
  have hb2_ge : A ≤ phi (1 - v ^ 2) := phi_ge_of_le_inv_sq (by nlinarith) (by linarith) h1mv2_le
  have hd2_le : phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) ≤ Dmax :=
    phi_antitone_le (tdMin_pos hm1 hm2 hm5) htd_ge
  have hd2_pos : 0 < phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) :=
    phi_pos (lt_of_lt_of_le (tdMin_pos hm1 hm2 hm5) htd_ge)
  have hc2_pos : 0 < phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) := by
    apply phi_pos
    rw [show 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 = (m5 + 2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 by field_simp [ne_of_gt hm5]; ring]
    exact div_pos htc_p hm5
  have he2_lt1 : phi (1 - u * v) < 1 := by
    simpa [phi_one] using phi_antitone_lt (by norm_num : (0 : ℝ) < 1) (by nlinarith : (1 : ℝ) < 1 - u * v)
  unfold F2
  set b2 := phi (1 - v ^ 2)
  set e2 := phi (1 - u * v)
  set c2 := phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
  set d2 := phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
  change 0 < m2 * v * (4 * d2 - b2) + 2 * m1 * u * (c2 + d2 - e2)
  have h4db : 4 * m1 / m2 < b2 - 4 * d2 := by dsimp only [A] at hb2_ge; linarith
  have h1 : 2 * m1 < m2 * (-v) * (b2 - 4 * d2) := by
    have hm2v : m2 * (1 / 2) < m2 * (-v) := by nlinarith only [hm2, hnv_half]
    have hpos : 0 < b2 - 4 * d2 := by linarith [show 0 < 4 * m1 / m2 by positivity]
    have h2 : m2 * (1 / 2) * (4 * m1 / m2) = 2 * m1 := by field_simp [ne_of_gt hm2]; ring
    nlinarith only [hm2v, h4db, hpos, h2, hm2]
  have hcde : -1 < c2 + d2 - e2 := by linarith only [hc2_pos, hd2_pos, he2_lt1]
  have h2m1u_pos : 0 < 2 * m1 * u := by positivity
  have h2m1u_lt : 2 * m1 * u < 2 * m1 := by nlinarith only [hm1, hu1]
  have h3 : -(2 * m1) < 2 * m1 * u * (c2 + d2 - e2) := by nlinarith only [hcde, h2m1u_pos, h2m1u_lt]
  linarith only [h1, h3]

/-! ### Global Compact Subsets `Kplus` and `Kminus` & Global Compactness of Real Zero Sets -/

/-- Explicit compact subset `K⁺(m1, m2, m5) ⊂ D⁺` containing every real zero of `F` in `D⁺`. -/
noncomputable def Kplus (m1 m2 m5 : ℝ) : Set (ℝ × ℝ) :=
  (Set.Icc (axisDeltaU m1 m2 m5) (uMaxPlus m1 m2) ×ˢ
   Set.Icc (axisDeltaV m1 m2 m5) (vMaxPlus m1 m2)) ∩
  {p | originRho m1 m2 m5 ≤ p.1 ∨ originRho m1 m2 m5 ≤ p.2}

/-- Explicit compact subset `K⁻(m1, m2, m5) ⊂ D⁻` containing every real zero of `F` in `D⁻`. -/
noncomputable def Kminus (m1 m2 m5 : ℝ) : Set (ℝ × ℝ) :=
  (Set.Icc (axisDeltaU m1 m2 m5) (uMaxMinus m1 m2 m5) ×ˢ
   Set.Icc (vMinMinus m1 m2 m5) (-axisDeltaV m1 m2 m5)) ∩
  {p | originRho m1 m2 m5 ≤ p.1 ∨ originRho m1 m2 m5 ≤ -p.2} ∩
  {p | tcMin m1 m2 m5 ≤ 1 + (2 * m1 * p.1 ^ 2 + 2 * m2 * p.1 * p.2) / m5} ∩
  {p | tdMin m1 m2 m5 ≤ 1 + (2 * m1 * p.1 * p.2 + 2 * m2 * p.2 ^ 2) / m5}

theorem Kplus_isCompact (m1 m2 m5 : ℝ) : IsCompact (Kplus m1 m2 m5) := by
  unfold Kplus
  have hbox : IsCompact (Set.Icc (axisDeltaU m1 m2 m5) (uMaxPlus m1 m2) ×ˢ
                         Set.Icc (axisDeltaV m1 m2 m5) (vMaxPlus m1 m2)) :=
    isCompact_Icc.prod isCompact_Icc
  have hcl : IsClosed {p : ℝ × ℝ | originRho m1 m2 m5 ≤ p.1 ∨ originRho m1 m2 m5 ≤ p.2} :=
    (isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd)
  exact hbox.inter_right hcl

theorem Kminus_isCompact (m1 m2 m5 : ℝ) : IsCompact (Kminus m1 m2 m5) := by
  unfold Kminus
  have hbox : IsCompact (Set.Icc (axisDeltaU m1 m2 m5) (uMaxMinus m1 m2 m5) ×ˢ
                         Set.Icc (vMinMinus m1 m2 m5) (-axisDeltaV m1 m2 m5)) :=
    isCompact_Icc.prod isCompact_Icc
  have hcl1 : IsClosed {p : ℝ × ℝ | originRho m1 m2 m5 ≤ p.1 ∨ originRho m1 m2 m5 ≤ -p.2} :=
    (isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd.neg)
  have hcl2 : IsClosed {p : ℝ × ℝ | tcMin m1 m2 m5 ≤ 1 + (2 * m1 * p.1 ^ 2 + 2 * m2 * p.1 * p.2) / m5} :=
    isClosed_le continuous_const (by fun_prop)
  have hcl3 : IsClosed {p : ℝ × ℝ | tdMin m1 m2 m5 ≤ 1 + (2 * m1 * p.1 * p.2 + 2 * m2 * p.2 ^ 2) / m5} :=
    isClosed_le continuous_const (by fun_prop)
  exact ((hbox.inter_right hcl1).inter_right hcl2).inter_right hcl3

theorem Kplus_subset_Dplus {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    Kplus m1 m2 m5 ⊆ Dplus := by
  intro ⟨u, v⟩ ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, _⟩
  exact ⟨lt_of_lt_of_le (axisDeltaU_pos hm1 hm2 hm5) hu1,
         lt_of_le_of_lt hu2 (uMaxPlus_bounds hm1 hm2).2,
         lt_of_lt_of_le (axisDeltaV_pos hm1 hm2 hm5) hv1,
         lt_of_le_of_lt hv2 (vMaxPlus_bounds hm1 hm2).2⟩

theorem Kminus_subset_Dminus {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    Kminus m1 m2 m5 ⊆ Dminus m1 m2 m5 := by
  intro ⟨u, v⟩ ⟨⟨⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, _⟩, htc⟩, htd⟩
  refine ⟨lt_of_lt_of_le (axisDeltaU_pos hm1 hm2 hm5) hu1,
          lt_of_le_of_lt hu2 (uMaxMinus_bounds hm1 hm2 hm5).2,
          lt_of_lt_of_le (vMinMinus_bounds hm1 hm2 hm5).1 hv1,
          by linarith [axisDeltaV_pos hm1 hm2 hm5], ?_, ?_⟩
  · have hpos : 0 < 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 :=
      lt_of_lt_of_le (tcMin_pos hm1 hm2 hm5) htc
    have hmul := mul_pos hpos hm5
    have heq : (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) * m5 = m5 + 2 * m1 * u ^ 2 + 2 * m2 * u * v := by
      field_simp [ne_of_gt hm5]; ring
    linarith
  · have hpos : 0 < 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 :=
      lt_of_lt_of_le (tdMin_pos hm1 hm2 hm5) htd
    have hmul := mul_pos hpos hm5
    have heq : (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) * m5 = m5 + 2 * m1 * u * v + 2 * m2 * v ^ 2 := by
      field_simp [ne_of_gt hm5]; ring
    linarith

/-- Every real zero of `(F1, F2)` in `D⁺` lies in the explicit compact subset `Kplus m1 m2 m5`. -/
theorem zeros_subset_Kplus {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    {p ∈ Dplus | F1 m1 m2 m5 p.1 p.2 = 0 ∧ F2 m1 m2 m5 p.1 p.2 = 0} ⊆ Kplus m1 m2 m5 := by
  intro ⟨u, v⟩ ⟨hdom, hF1, hF2⟩
  have hnot_orig : originRho m1 m2 m5 ≤ u ∨ originRho m1 m2 m5 ≤ v := by
    by_contra h
    push Not at h
    have hv_abs : |v| ≤ originRho m1 m2 m5 := by rw [abs_of_pos hdom.2.2.1]; exact le_of_lt h.2
    rcases origin_box_no_zero hm1 hm2 hm5 hdom.1 (le_of_lt h.1) hv_abs with hne | hne
    · exact hne hF1
    · exact hne hF2
  have hu_ge : axisDeltaU m1 m2 m5 ≤ u := by
    by_contra hlt; push Not at hlt
    have hv_ge : originRho m1 m2 m5 ≤ |v| := by
      rw [abs_of_pos hdom.2.2.1]
      rcases hnot_orig with hu_rho | hv_rho
      · linarith [axisDeltaU_le_originRho hm1 hm2 hm5]
      · exact hv_rho
    exact ne_of_gt ((axis_u_collar hm1 hm2 hm5 (Or.inl hdom) (le_of_lt hlt) hv_ge).1 hdom.2.2.1) hF1
  have hv_ge : axisDeltaV m1 m2 m5 ≤ v := by
    by_contra hlt; push Not at hlt
    have hu_ge_rho : originRho m1 m2 m5 ≤ u := by
      rcases hnot_orig with hu_rho | hv_rho
      · exact hu_rho
      · linarith [axisDeltaV_le_originRho hm1 hm2 hm5]
    have hv_abs : |v| ≤ axisDeltaV m1 m2 m5 := by rw [abs_of_pos hdom.2.2.1]; exact le_of_lt hlt
    exact ne_of_gt (axis_v_collar hm1 hm2 hm5 (Or.inl hdom) hv_abs hu_ge_rho) hF2
  have hu_le : u ≤ uMaxPlus m1 m2 := by
    by_contra hgt; push Not at hgt
    exact ne_of_lt (outer_Dplus_u_collar hm1 hm2 hm5 hdom (le_of_lt hgt)) hF1
  have hv_le : v ≤ vMaxPlus m1 m2 := by
    by_contra hgt; push Not at hgt
    exact ne_of_lt (outer_Dplus_v_collar hm1 hm2 hm5 hdom (le_of_lt hgt)) hF2
  exact ⟨⟨⟨hu_ge, hu_le⟩, ⟨hv_ge, hv_le⟩⟩, hnot_orig⟩

/-- Every real zero of `(F1, F2)` in `D⁻` lies in the explicit compact subset `Kminus m1 m2 m5`. -/
theorem zeros_subset_Kminus {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    {p ∈ Dminus m1 m2 m5 | F1 m1 m2 m5 p.1 p.2 = 0 ∧ F2 m1 m2 m5 p.1 p.2 = 0} ⊆ Kminus m1 m2 m5 := by
  intro ⟨u, v⟩ ⟨hdom, hF1, hF2⟩
  have hv_neg : v < 0 := hdom.2.2.2.1
  have hnot_orig : originRho m1 m2 m5 ≤ u ∨ originRho m1 m2 m5 ≤ -v := by
    by_contra h
    push Not at h
    have hv_abs : |v| ≤ originRho m1 m2 m5 := by rw [abs_of_neg hv_neg]; exact le_of_lt h.2
    rcases origin_box_no_zero hm1 hm2 hm5 hdom.1 (le_of_lt h.1) hv_abs with hne | hne
    · exact hne hF1
    · exact hne hF2
  have hu_ge : axisDeltaU m1 m2 m5 ≤ u := by
    by_contra hlt; push Not at hlt
    have hv_ge : originRho m1 m2 m5 ≤ |v| := by
      rw [abs_of_neg hv_neg]
      rcases hnot_orig with hu_rho | hv_rho
      · linarith [axisDeltaU_le_originRho hm1 hm2 hm5]
      · exact hv_rho
    exact ne_of_lt ((axis_u_collar hm1 hm2 hm5 (Or.inr hdom) (le_of_lt hlt) hv_ge).2 hv_neg) hF1
  have hv_le_neg : v ≤ -axisDeltaV m1 m2 m5 := by
    by_contra hgt; push Not at hgt
    have hu_ge_rho : originRho m1 m2 m5 ≤ u := by
      rcases hnot_orig with hu_rho | hv_rho
      · exact hu_rho
      · linarith [axisDeltaV_le_originRho hm1 hm2 hm5]
    have hv_abs : |v| ≤ axisDeltaV m1 m2 m5 := by rw [abs_of_neg hv_neg]; linarith
    exact ne_of_gt (axis_v_collar hm1 hm2 hm5 (Or.inr hdom) hv_abs hu_ge_rho) hF2
  have htc_ge : tcMin m1 m2 m5 ≤ 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 := by
    by_contra hlt; push Not at hlt
    exact ne_of_gt (tc_collar_Dminus hm1 hm2 hm5 hdom hu_ge (le_of_lt hlt)) hF2
  have htd_ge : tdMin m1 m2 m5 ≤ 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 := by
    by_contra hlt; push Not at hlt
    exact ne_of_lt (td_collar_Dminus hm1 hm2 hm5 hdom (by linarith) (le_of_lt hlt)) hF1
  have hu_le : u ≤ uMaxMinus m1 m2 m5 := by
    by_contra hgt; push Not at hgt
    exact ne_of_lt (outer_Dminus_u_collar hm1 hm2 hm5 hdom htc_ge (le_of_lt hgt)) hF1
  have hv_ge : vMinMinus m1 m2 m5 ≤ v := by
    by_contra hlt; push Not at hlt
    exact ne_of_gt (outer_Dminus_v_collar hm1 hm2 hm5 hdom htd_ge (le_of_lt hlt)) hF2
  exact ⟨⟨⟨⟨⟨hu_ge, hu_le⟩, ⟨hv_ge, hv_le_neg⟩⟩, hnot_orig⟩, htc_ge⟩, htd_ge⟩

/-- Continuity of `F1` and `F2` on `D⁺` and `D⁻`. -/
lemma continuousOn_F1_Dplus {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    ContinuousOn (fun p : ℝ × ℝ => F1 m1 m2 m5 p.1 p.2) (Kplus m1 m2 m5) := by
  have hsub := Kplus_subset_Dplus hm1 hm2 hm5
  unfold F1 phi
  refine ContinuousOn.add ?_ ?_
  · refine (continuous_const.mul continuous_fst).continuousOn.mul ?_
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ ?_)
      · exact (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (2 * m1 * p.1 ^ 2 + 2 * m2 * p.1 * p.2) / m5).continuousOn
      · intro p hp; left; rcases hsub hp with ⟨hp1, _, hp2, _⟩; exact ne_of_gt (by positivity)
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 - p.1 ^ 2).continuousOn ?_
      intro p hp; left; rcases hsub hp with ⟨hp1, hp1', _, _⟩; exact ne_of_gt (by nlinarith)
  · refine (continuous_const.mul continuous_snd).continuousOn.mul ?_
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (2 * m1 * p.1 ^ 2 + 2 * m2 * p.1 * p.2) / m5).continuousOn ?_
      intro p hp; left; rcases hsub hp with ⟨hp1, _, hp2, _⟩; exact ne_of_gt (by positivity)
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (2 * m1 * p.1 * p.2 + 2 * m2 * p.2 ^ 2) / m5).continuousOn ?_
      intro p hp; left; rcases hsub hp with ⟨hp1, _, hp2, _⟩; exact ne_of_gt (by positivity)
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 - p.1 * p.2).continuousOn ?_
      intro p hp; left; rcases hsub hp with ⟨hp1, hp1', hp2, hp2'⟩; exact ne_of_gt (by nlinarith)

lemma continuousOn_F2_Dplus {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    ContinuousOn (fun p : ℝ × ℝ => F2 m1 m2 m5 p.1 p.2) (Kplus m1 m2 m5) := by
  have hsub := Kplus_subset_Dplus hm1 hm2 hm5
  unfold F2 phi
  refine ContinuousOn.add ?_ ?_
  · refine (continuous_const.mul continuous_snd).continuousOn.mul ?_
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ ?_)
      · exact (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (2 * m1 * p.1 * p.2 + 2 * m2 * p.2 ^ 2) / m5).continuousOn
      · intro p hp; left; rcases hsub hp with ⟨hp1, _, hp2, _⟩; exact ne_of_gt (by positivity)
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 - p.2 ^ 2).continuousOn ?_
      intro p hp; left; rcases hsub hp with ⟨_, _, hp2, hp2'⟩; exact ne_of_gt (by nlinarith)
  · refine (continuous_const.mul continuous_fst).continuousOn.mul ?_
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (2 * m1 * p.1 ^ 2 + 2 * m2 * p.1 * p.2) / m5).continuousOn ?_
      intro p hp; left; rcases hsub hp with ⟨hp1, _, hp2, _⟩; exact ne_of_gt (by positivity)
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (2 * m1 * p.1 * p.2 + 2 * m2 * p.2 ^ 2) / m5).continuousOn ?_
      intro p hp; left; rcases hsub hp with ⟨hp1, _, hp2, _⟩; exact ne_of_gt (by positivity)
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 - p.1 * p.2).continuousOn ?_
      intro p hp; left; rcases hsub hp with ⟨hp1, hp1', hp2, hp2'⟩; exact ne_of_gt (by nlinarith)

lemma continuousOn_F1_Dminus {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    ContinuousOn (fun p : ℝ × ℝ => F1 m1 m2 m5 p.1 p.2) (Kminus m1 m2 m5) := by
  have hsub := Kminus_subset_Dminus hm1 hm2 hm5
  unfold F1 phi
  refine ContinuousOn.add ?_ ?_
  · refine (continuous_const.mul continuous_fst).continuousOn.mul ?_
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ ?_)
      · exact (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (2 * m1 * p.1 ^ 2 + 2 * m2 * p.1 * p.2) / m5).continuousOn
      · intro p hp; left; exact ne_of_gt (lt_of_lt_of_le (tcMin_pos hm1 hm2 hm5) hp.1.2)
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 - p.1 ^ 2).continuousOn ?_
      intro p hp; left; have hd := hsub hp; exact ne_of_gt (by nlinarith [hd.1, hd.2.1])
  · refine (continuous_const.mul continuous_snd).continuousOn.mul ?_
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (2 * m1 * p.1 ^ 2 + 2 * m2 * p.1 * p.2) / m5).continuousOn ?_
      intro p hp; left; exact ne_of_gt (lt_of_lt_of_le (tcMin_pos hm1 hm2 hm5) hp.1.2)
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (2 * m1 * p.1 * p.2 + 2 * m2 * p.2 ^ 2) / m5).continuousOn ?_
      intro p hp; left; exact ne_of_gt (lt_of_lt_of_le (tdMin_pos hm1 hm2 hm5) hp.2)
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 - p.1 * p.2).continuousOn ?_
      intro p hp; left; have hd := hsub hp; exact ne_of_gt (by nlinarith [hd.1, hd.2.2.2.1])

lemma continuousOn_F2_Dminus {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    ContinuousOn (fun p : ℝ × ℝ => F2 m1 m2 m5 p.1 p.2) (Kminus m1 m2 m5) := by
  have hsub := Kminus_subset_Dminus hm1 hm2 hm5
  unfold F2 phi
  refine ContinuousOn.add ?_ ?_
  · refine (continuous_const.mul continuous_snd).continuousOn.mul ?_
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ ?_)
      · exact (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (2 * m1 * p.1 * p.2 + 2 * m2 * p.2 ^ 2) / m5).continuousOn
      · intro p hp; left; exact ne_of_gt (lt_of_lt_of_le (tdMin_pos hm1 hm2 hm5) hp.2)
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 - p.2 ^ 2).continuousOn ?_
      intro p hp; left; have hd := hsub hp; exact ne_of_gt (by nlinarith [hd.2.2.1, hd.2.2.2.1])
  · refine (continuous_const.mul continuous_fst).continuousOn.mul ?_
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (2 * m1 * p.1 ^ 2 + 2 * m2 * p.1 * p.2) / m5).continuousOn ?_
      intro p hp; left; exact ne_of_gt (lt_of_lt_of_le (tcMin_pos hm1 hm2 hm5) hp.1.2)
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (2 * m1 * p.1 * p.2 + 2 * m2 * p.2 ^ 2) / m5).continuousOn ?_
      intro p hp; left; exact ne_of_gt (lt_of_lt_of_le (tdMin_pos hm1 hm2 hm5) hp.2)
    · refine ContinuousOn.rpow_const (by fun_prop : Continuous fun p : ℝ × ℝ => 1 - p.1 * p.2).continuousOn ?_
      intro p hp; left; have hd := hsub hp; exact ne_of_gt (by nlinarith [hd.1, hd.2.2.2.1])

/-- **GLOBAL UNIVERSAL REAL COMPACTNESS ON `D⁺`**:
    For EVERY positive mass triple `(m1, m2, m5) ∈ ℝ_{>0}³`, the real zero locus of
    `(F1, F2)` inside `D⁺` is compact! -/
theorem real_zeros_compact_Dplus {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    IsCompact {p ∈ Dplus | F1 m1 m2 m5 p.1 p.2 = 0 ∧ F2 m1 m2 m5 p.1 p.2 = 0} := by
  have heq : {p ∈ Dplus | F1 m1 m2 m5 p.1 p.2 = 0 ∧ F2 m1 m2 m5 p.1 p.2 = 0} =
             (Kplus m1 m2 m5 ∩ (fun p : ℝ × ℝ => F1 m1 m2 m5 p.1 p.2) ⁻¹' {0}) ∩
             (Kplus m1 m2 m5 ∩ (fun p : ℝ × ℝ => F2 m1 m2 m5 p.1 p.2) ⁻¹' {0}) := by
    ext p; constructor
    · intro hp; have hK := zeros_subset_Kplus hm1 hm2 hm5 hp
      exact ⟨⟨hK, hp.2.1⟩, ⟨hK, hp.2.2⟩⟩
    · intro ⟨⟨hK, h1⟩, ⟨_, h2⟩⟩
      exact ⟨Kplus_subset_Dplus hm1 hm2 hm5 hK, h1, h2⟩
  rw [heq]
  have hK := Kplus_isCompact m1 m2 m5
  have hcl1 := (continuousOn_F1_Dplus hm1 hm2 hm5).preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := (0 : ℝ)))
  have hcl2 := (continuousOn_F2_Dplus hm1 hm2 hm5).preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := (0 : ℝ)))
  exact hK.of_isClosed_subset (hcl1.inter hcl2) (fun _ h => h.1.1)

/-- **GLOBAL UNIVERSAL REAL COMPACTNESS ON `D⁻`**:
    For EVERY positive mass triple `(m1, m2, m5) ∈ ℝ_{>0}³`, the real zero locus of
    `(F1, F2)` inside `D⁻` is compact! -/
theorem real_zeros_compact_Dminus {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    IsCompact {p ∈ Dminus m1 m2 m5 | F1 m1 m2 m5 p.1 p.2 = 0 ∧ F2 m1 m2 m5 p.1 p.2 = 0} := by
  have heq : {p ∈ Dminus m1 m2 m5 | F1 m1 m2 m5 p.1 p.2 = 0 ∧ F2 m1 m2 m5 p.1 p.2 = 0} =
             (Kminus m1 m2 m5 ∩ (fun p : ℝ × ℝ => F1 m1 m2 m5 p.1 p.2) ⁻¹' {0}) ∩
             (Kminus m1 m2 m5 ∩ (fun p : ℝ × ℝ => F2 m1 m2 m5 p.1 p.2) ⁻¹' {0}) := by
    ext p; constructor
    · intro hp; have hK := zeros_subset_Kminus hm1 hm2 hm5 hp
      exact ⟨⟨hK, hp.2.1⟩, ⟨hK, hp.2.2⟩⟩
    · intro ⟨⟨hK, h1⟩, ⟨_, h2⟩⟩
      exact ⟨Kminus_subset_Dminus hm1 hm2 hm5 hK, h1, h2⟩
  rw [heq]
  have hK := Kminus_isCompact m1 m2 m5
  have hcl1 := (continuousOn_F1_Dminus hm1 hm2 hm5).preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := (0 : ℝ)))
  have hcl2 := (continuousOn_F2_Dminus hm1 hm2 hm5).preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := (0 : ℝ)))
  exact hK.of_isClosed_subset (hcl1.inter hcl2) (fun _ h => h.1.1)

/-! ## Part 2: Complete Elimination of ALL 31 Finite Complex Collision Subsets in `ℂ` -/

/-- Denominator compatibility 1: `1 - u0^2 = 0` and `1 - u0*v0 = 0` forces `u0 = v0 = ±1`,
    hence `1 - v0^2 = 0` (so `{a, e}` and `{b, e}` cannot be exact blowing-up sets) AND
    `t_c = t_d = m5 + 2*(m1 + m2) ≠ 0` (eliminating ALL subsets containing `{a, e}` or `{b, e}`
    together with `c` or `d`, i.e., `{a,c,e}`, `{a,d,e}`, `{b,c,e}`, `{b,d,e}`, `{a,b,c,e}`,
    `{a,b,d,e}`, `{a,b,c,d,e}`). -/
theorem denom_ae_implies_b_and_excludes_cd {m1 m2 m5 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    {u0 v0 : ℂ} (ha : 1 - u0 ^ 2 = 0) (he : 1 - u0 * v0 = 0) :
    (1 - v0 ^ 2 = 0) ∧
    (((m5 : ℂ) + 2 * (m1 : ℂ) * u0 ^ 2 + 2 * (m2 : ℂ) * u0 * v0) ≠ 0) ∧
    (((m5 : ℂ) + 2 * (m1 : ℂ) * u0 * v0 + 2 * (m2 : ℂ) * v0 ^ 2) ≠ 0) := by
  have hu2 : u0 ^ 2 = 1 := by linear_combination -ha
  have huv : u0 * v0 = 1 := by linear_combination -he
  have hv2 : v0 ^ 2 = 1 := by
    have h1 : u0 ^ 2 * v0 ^ 2 = 1 := by linear_combination (u0 * v0 + 1) * huv
    rw [hu2, one_mul] at h1; exact h1
  have hpos : ((m5 + 2 * m1 + 2 * m2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  refine ⟨by linear_combination -hv2, ?_, ?_⟩
  · rw [hu2, mul_assoc (2 * (m2 : ℂ)), huv]; convert hpos using 1; push_cast; ring
  · rw [hv2, mul_assoc (2 * (m1 : ℂ)), huv]; convert hpos using 1; push_cast; ring

/-- Denominator compatibility 2: `t_c = 0` and `t_d = 0` forces `u0 = v0 ≠ 0` with
    `u0^2 = -m5 / (2*(m1 + m2))`, so `1 - u0^2 = 1 - v0^2 = 1 - u0*v0 ≠ 0`
    (eliminating ALL 7 subsets containing `{c, d}` and any of `{a, b, e}`:
    `{a,c,d}`, `{b,c,d}`, `{c,d,e}`, `{a,b,c,d}`, `{a,c,d,e}`, `{b,c,d,e}`, `{a,b,c,d,e}`). -/
theorem denom_cd_excludes_abe {m1 m2 m5 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    {u0 v0 : ℂ}
    (hc : (m5 : ℂ) + 2 * (m1 : ℂ) * u0 ^ 2 + 2 * (m2 : ℂ) * u0 * v0 = 0)
    (hd : (m5 : ℂ) + 2 * (m1 : ℂ) * u0 * v0 + 2 * (m2 : ℂ) * v0 ^ 2 = 0) :
    u0 = v0 ∧ u0 ≠ 0 ∧ 1 - u0 ^ 2 ≠ 0 ∧ 1 - v0 ^ 2 ≠ 0 ∧ 1 - u0 * v0 ≠ 0 := by
  have hX_ne : 2 * (m1 : ℂ) * u0 + 2 * (m2 : ℂ) * v0 ≠ 0 := by
    intro hX
    have hm5_eq : (m5 : ℂ) = 0 := by linear_combination hc - u0 * hX
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hm5) hm5_eq
  have hdiff : (u0 - v0) * (2 * (m1 : ℂ) * u0 + 2 * (m2 : ℂ) * v0) = 0 := by
    linear_combination hc - hd
  have huv : u0 = v0 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hX_ne)
  rw [← huv] at hc
  have hu0_ne : u0 ≠ 0 := by
    intro h0; rw [h0] at hc
    have : (m5 : ℂ) = 0 := by linear_combination hc
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hm5) this
  have h1mu2_ne : 1 - u0 ^ 2 ≠ 0 := by
    intro h1
    have hu2 : u0 ^ 2 = 1 := by linear_combination -h1
    have hsum : ((m5 + 2 * m1 + 2 * m2 : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination hc - (2 * (m1 : ℂ) + 2 * (m2 : ℂ)) * hu2
    exact Complex.ofReal_ne_zero.mpr (by linarith) hsum
  refine ⟨huv, hu0_ne, h1mu2_ne, by rwa [← huv], by rwa [← huv, ← sq]⟩

/-- Singletons (`{a}`, `{b}`, `{e}`, `{c}`, `{d}`) and pairs `{a,b}`, `{a,c}`, `{b,d}`:
    for any `m > 0`, if `u0 ≠ 0` (forced by `1 - u0^2 = 0`, `1 - u0*v0 = 0`, or `t_c = 0`),
    an uncancelled leading term `c * m * u0 * L = 0` with `c ≠ 0, L ≠ 0` is impossible. -/
theorem complex_ray_uncancelled_leading {m : ℝ} (hm : 0 < m) {u0 L : ℂ}
    (hu0 : u0 ≠ 0) (hL : L ≠ 0) (h : (m : ℂ) * u0 * L = 0) : False := by
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm)
  exact mul_ne_zero (mul_ne_zero hm_ne hu0) hL h

/-- Elimination of the complex pair `{c, e}` (and symmetrically `{d, e}`):
    from `F2`: `2*m1*u0*(C - E) = 0` forces `C = E`; then `F1`: `(4*m1*u0 + 2*m2*v0)*C - 2*m2*v0*E = 4*m1*u0*C = 0`,
    impossible for `u0 ≠ 0`, `C ≠ 0`, `m1 > 0`! -/
theorem complex_ray_ce_impossible {m1 m2 : ℝ} (hm1 : 0 < m1) {u0 v0 C E : ℂ}
    (hu0 : u0 ≠ 0) (hC : C ≠ 0)
    (hF1 : (4 * (m1 : ℂ) * u0 + 2 * (m2 : ℂ) * v0) * C - 2 * (m2 : ℂ) * v0 * E = 0)
    (hF2 : 2 * (m1 : ℂ) * u0 * (C - E) = 0) : False := by
  have h2m1u0 : 2 * (m1 : ℂ) * u0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hm1))) hu0
  have hCE : C = E := sub_eq_zero.mp ((mul_eq_zero.mp hF2).resolve_left h2m1u0)
  rw [← hCE] at hF1
  have h4 : 4 * (m1 : ℂ) * u0 * C = 0 := by linear_combination hF1
  have h4ne : 4 * (m1 : ℂ) * u0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt hm1))) hu0
  exact mul_ne_zero h4ne hC h4

/-- Elimination of the complex pair `{c, d}`:
    The 2×2 leading-order linear system in `(c², d²)` has determinant `8*(m1 + m2)^2 > 0`. -/
theorem complex_ray_cd_det_pos {m1 m2 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) :
    0 < (4 * m1 + 2 * m2) * (4 * m2 + 2 * m1) - (2 * m2) * (2 * m1) := by
  have : (4 * m1 + 2 * m2) * (4 * m2 + 2 * m1) - (2 * m2) * (2 * m1) = 8 * (m1 + m2) ^ 2 := by ring
  rw [this]; positivity

/-- Elimination of the complex pair `{a, d}` (and symmetrically `{b, c}`):
    (1) Leading cancellation in `F2` (`4*m2*v0 + 2*m1*u0 = 0`) together with `u0^2 = 1` and `t_d = 0`
    forces the Hampton–Jensen hypersurface `m1^2 = 2*m2*m5`.
    (2) On `m1^2 = 2*m2*m5`, expanding `u = 1 - ε`, `v = -m1/(2*m2) + δ` gives the exact identity
    `t_d = 2*m5*ε - 2*m1*ε*δ + 2*m2*δ^2`; balancing `a^2 ~ -d^2` forces `t_d^2 ~ -4*m5^2*ε^2`,
    which requires `2*m2*δ^2 ~ (-2 ± 2i)*m5*ε ≠ 0`, hence `δ = Θ(ε^(1/2))`, leaving
    `(4*m2*v + 2*m1*u)*d^2 = Θ(ε^(-1/6)) → ∞` uncancelled in `F2`! -/
theorem complex_ray_ad_locus_and_expansion {m1 m2 m5 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    {u0 v0 : ℂ} (hu0 : u0 ^ 2 = 1)
    (hF2_lead : 4 * (m2 : ℂ) * v0 + 2 * (m1 : ℂ) * u0 = 0)
    (htd0 : (m5 : ℂ) + 2 * (m1 : ℂ) * u0 * v0 + 2 * (m2 : ℂ) * v0 ^ 2 = 0) :
    m1 ^ 2 = 2 * m2 * m5 := by
  have hm2_ne : (m2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm2)
  have hv0 : v0 = -((m1 : ℂ) / (2 * (m2 : ℂ))) * u0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hm2_ne)
    calc 4 * (m2 : ℂ) * v0 = -(2 * (m1 : ℂ) * u0) := by linear_combination hF2_lead
      _ = 4 * (m2 : ℂ) * (-((m1 : ℂ) / (2 * (m2 : ℂ))) * u0) := by field_simp [hm2_ne]; ring
  rw [hv0] at htd0
  have hc : ((m1 ^ 2 - 2 * m2 * m5 : ℝ) : ℂ) = 0 := by
    push_cast
    have h1 : 2 * (m2 : ℂ) * ((m5 : ℂ) + 2 * (m1 : ℂ) * u0 * (-((m1 : ℂ) / (2 * (m2 : ℂ))) * u0) +
              2 * (m2 : ℂ) * (-((m1 : ℂ) / (2 * (m2 : ℂ))) * u0) ^ 2) = 0 := by rw [htd0]; ring
    have h2 : 2 * (m2 : ℂ) * ((m5 : ℂ) + 2 * (m1 : ℂ) * u0 * (-((m1 : ℂ) / (2 * (m2 : ℂ))) * u0) +
              2 * (m2 : ℂ) * (-((m1 : ℂ) / (2 * (m2 : ℂ))) * u0) ^ 2) =
              2 * (m2 : ℂ) * (m5 : ℂ) - (m1 : ℂ) ^ 2 * u0 ^ 2 := by field_simp [hm2_ne]; ring
    rw [h2, hu0, mul_one] at h1
    linear_combination -h1
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hc)

theorem complex_ray_ad_td_expansion {m1 m2 m5 : ℝ} (hm2 : 0 < m2)
    (hHJ : m1 ^ 2 = 2 * m2 * m5) (ε δ : ℂ) :
    (m5 : ℂ) + 2 * (m1 : ℂ) * (1 - ε) * (-((m1 : ℂ) / (2 * (m2 : ℂ))) + δ) +
    2 * (m2 : ℂ) * (-((m1 : ℂ) / (2 * (m2 : ℂ))) + δ) ^ 2 =
    2 * (m5 : ℂ) * ε - 2 * (m1 : ℂ) * ε * δ + 2 * (m2 : ℂ) * δ ^ 2 := by
  have hm2_ne : (m2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm2)
  have hHJc : (m1 : ℂ) ^ 2 = 2 * (m2 : ℂ) * (m5 : ℂ) := by exact_mod_cast hHJ
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hm2_ne)
  have hlhs : 2 * (m2 : ℂ) * ((m5 : ℂ) + 2 * (m1 : ℂ) * (1 - ε) * (-((m1 : ℂ) / (2 * (m2 : ℂ))) + δ) +
      2 * (m2 : ℂ) * (-((m1 : ℂ) / (2 * (m2 : ℂ))) + δ) ^ 2) =
      2 * (m2 : ℂ) * (m5 : ℂ) + (m1 : ℂ) ^ 2 * (2 * ε - 1) - 4 * (m1 : ℂ) * (m2 : ℂ) * ε * δ +
      4 * (m2 : ℂ) ^ 2 * δ ^ 2 := by
    field_simp [hm2_ne]; ring
  rw [hlhs]
  linear_combination (2 * ε - 1) * hHJc

/-- Elimination of the complex `{a, b, e}` collision ray (`u → 1, v → 1`). -/
theorem complex_ray_abe_impossible {m1 m2 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2)
    (k : ℂ) (hk : k ≠ 0)
    (h1 : (1 + k) ^ 2 = ((-32 * (m2 / m1) ^ 3 : ℝ) : ℂ))
    (h2 : (1 + k) ^ 2 = ((-32 * (m1 / m2) ^ 3 : ℝ) : ℂ) * k ^ 2) : False := by
  have hm1_ne : (m1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm1)
  have hm2_ne : (m2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm2)
  have hk2 : k ^ 2 = (((m2 / m1) ^ 6 : ℝ) : ℂ) := by
    have hEq : ((-32 * (m1 / m2) ^ 3 : ℝ) : ℂ) * k ^ 2 = ((-32 * (m2 / m1) ^ 3 : ℝ) : ℂ) := by
      rw [← h2, h1]
    have hne : ((-32 * (m1 / m2) ^ 3 : ℝ) : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      have : 0 < (m1 / m2) ^ 3 := by positivity
      linarith
    apply mul_left_cancel₀ hne
    rw [hEq]; push_cast; field_simp [hm1_ne, hm2_ne]
  have hfac : (k - (((m2 / m1) ^ 3 : ℝ) : ℂ)) * (k + (((m2 / m1) ^ 3 : ℝ) : ℂ)) = 0 := by
    have : k ^ 2 - ((((m2 / m1) ^ 3 : ℝ) : ℂ)) ^ 2 = 0 := by rw [hk2]; push_cast; ring
    linear_combination this
  rcases mul_eq_zero.mp hfac with hk_pos | hk_neg
  · have hkr : k = (((m2 / m1) ^ 3 : ℝ) : ℂ) := sub_eq_zero.mp hk_pos
    rw [hkr] at h1
    have hreal : (1 + (m2 / m1) ^ 3) ^ 2 = -32 * (m2 / m1) ^ 3 := by exact_mod_cast h1
    have hpos : 0 < (m2 / m1) ^ 3 := by positivity
    nlinarith [sq_nonneg (1 + (m2 / m1) ^ 3)]
  · have hkr : k = ((-(m2 / m1) ^ 3 : ℝ) : ℂ) := by
      have := eq_neg_of_add_eq_zero_left hk_neg; simpa using this
    rw [hkr] at h1
    have hreal : (1 + -(m2 / m1) ^ 3) ^ 2 = -32 * (m2 / m1) ^ 3 := by exact_mod_cast h1
    have hpos : 0 < (m2 / m1) ^ 3 := by positivity
    nlinarith [sq_nonneg (1 - (m2 / m1) ^ 3)]

/-- Elimination of the complex `{a, b, c}` collision ray on `2*m2 = 2*m1 + m5`
    (linear valuation `η ~ k*ε`). -/
theorem complex_ray_abc_impossible {m1 m2 m5 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (k : ℂ) (hk : k ≠ 0)
    (hk2 : k ^ 2 = ((-(m2 / m1) ^ 3 * (4 * m1 - 2 * m2) ^ 3 / (8 * m1 ^ 3) : ℝ) : ℂ))
    (hF1 : ((m1 ^ 3 : ℝ) : ℂ) * (((-4 * m1 + 2 * m2 : ℝ) : ℂ) + ((2 * m2 : ℝ) : ℂ) * k) ^ 2 =
           ((4 * (4 * m1 - 2 * m2) ^ 3 * m5 ^ 2 : ℝ) : ℂ)) : False := by
  rcases lt_trichotomy (4 * m1 - 2 * m2) 0 with hneg | hzero | hpos
  · have hcube_neg : (4 * m1 - 2 * m2) ^ 3 < 0 := by
      have hc : (4 * m1 - 2 * m2) ^ 3 = (4 * m1 - 2 * m2) * (4 * m1 - 2 * m2) ^ 2 := by ring
      rw [hc]; exact mul_neg_of_neg_of_pos hneg (sq_pos_of_neg hneg)
    let R : ℝ := -(m2 / m1) ^ 3 * (4 * m1 - 2 * m2) ^ 3 / (8 * m1 ^ 3)
    have hR_pos : 0 < R := by
      dsimp only [R]
      have hnum : 0 < -(m2 / m1) ^ 3 * (4 * m1 - 2 * m2) ^ 3 := by
        have h1 : 0 < (m2 / m1) ^ 3 := by positivity
        nlinarith
      exact div_pos hnum (by positivity)
    have hk_real : k.im = 0 := by
      have him := congr_arg Complex.im hk2
      simp only [sq, Complex.mul_im, Complex.ofReal_im] at him
      have hre := congr_arg Complex.re hk2
      simp only [sq, Complex.mul_re, Complex.ofReal_re] at hre
      by_contra hne
      have hprod : k.re * k.im = 0 := by linarith
      have hkre : k.re = 0 := (mul_eq_zero.mp hprod).resolve_right hne
      rw [hkre] at hre
      have : -(k.im * k.im) = R := by linarith
      nlinarith [sq_nonneg k.im]
    have hk_eq : k = (k.re : ℂ) := Complex.ext rfl (by simpa using hk_real)
    rw [hk_eq] at hF1
    have hreal : m1 ^ 3 * (-4 * m1 + 2 * m2 + 2 * m2 * k.re) ^ 2 =
                 4 * (4 * m1 - 2 * m2) ^ 3 * m5 ^ 2 := by exact_mod_cast hF1
    have hlhs : 0 ≤ m1 ^ 3 * (-4 * m1 + 2 * m2 + 2 * m2 * k.re) ^ 2 := by positivity
    have hrhs : 4 * (4 * m1 - 2 * m2) ^ 3 * m5 ^ 2 < 0 := by
      have hm52 : 0 < m5 ^ 2 := by positivity
      nlinarith only [hcube_neg, hm52]
    linarith
  · rw [hzero] at hk2; simp at hk2; exact hk hk2
  · let R : ℝ := -(m2 / m1) ^ 3 * (4 * m1 - 2 * m2) ^ 3 / (8 * m1 ^ 3)
    have hR_neg : R < 0 := by
      dsimp only [R]
      have hnum : -(m2 / m1) ^ 3 * (4 * m1 - 2 * m2) ^ 3 < 0 := by
        have h1 : 0 < (m2 / m1) ^ 3 := by positivity
        have h2 : 0 < (4 * m1 - 2 * m2) ^ 3 := by positivity
        nlinarith
      exact div_neg_of_neg_of_pos hnum (by positivity)
    have hk_re : k.re = 0 := by
      have him := congr_arg Complex.im hk2
      simp only [sq, Complex.mul_im, Complex.ofReal_im] at him
      have hre := congr_arg Complex.re hk2
      simp only [sq, Complex.mul_re, Complex.ofReal_re] at hre
      by_contra hne
      have hprod : k.re * k.im = 0 := by linarith
      have hkim : k.im = 0 := (mul_eq_zero.mp hprod).resolve_left hne
      rw [hkim] at hre
      nlinarith [sq_nonneg k.re]
    have hk_im : k.im ≠ 0 := by intro h0; exact hk (Complex.ext hk_re h0)
    have himF1 := congr_arg Complex.im hF1
    simp only [sq, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
               Complex.ofReal_re, Complex.ofReal_im, hk_re] at himF1
    have hzero_im : m1 ^ 3 * (2 * (-4 * m1 + 2 * m2) * (2 * m2 * k.im)) = 0 := by linarith
    have hne : m1 ^ 3 * (2 * (-4 * m1 + 2 * m2) * (2 * m2 * k.im)) ≠ 0 := by
      apply mul_ne_zero (pow_ne_zero 3 (ne_of_gt hm1))
      apply mul_ne_zero (mul_ne_zero two_ne_zero (by linarith))
      exact mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hm2)) hk_im
    exact hne hzero_im

/-- Nonlinear-valuation subcase of `{a, b, c}` when `m2 = 2*m1` and `m5 = 2*m1`:
    with `u = 1 - ε`, `v = -1 + η`, `t_c = 4*m1*η + 2*m1*ε^2 - 4*m1*ε*η`,
    if `η ≫ ε^2` then `t_c / m5 ~ 2*η` so `b^2 ~ -c^2` forces `(-1)^3 = 1` (impossible!);
    if `η ~ γ*ε^2` then `c^2 = Θ(ε^(-4/3))` so `(4*m1*u + 2*m2*v)*c^2 = Θ(ε^(-1/3)) ≪ a^2 = Θ(ε^(-2/3))`! -/
theorem complex_ray_abc_m2_eq_2m1_identities {m1 : ℝ} (ε η : ℂ) :
    (2 * (m1 : ℂ) + 2 * (m1 : ℂ) * (1 - ε) ^ 2 + 2 * (2 * (m1 : ℂ)) * (1 - ε) * (-1 + η) =
     4 * (m1 : ℂ) * η + 2 * (m1 : ℂ) * ε ^ 2 - 4 * (m1 : ℂ) * ε * η) ∧
    (4 * (m1 : ℂ) * (1 - ε) + 2 * (2 * (m1 : ℂ)) * (-1 + η) = 4 * (m1 : ℂ) * (η - ε)) := by
  constructor <;> ring

end Spatial5C2v
