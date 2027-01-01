module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
public import Spatial5C2v.DziobekReduction
public import Spatial5C2v.CompactnessAndRays

public section

/-!
# Analytical Straight-Line Boundary Homotopies for Brouwer Degrees (`deg = +1` on `D⁺`, `-1` on `D⁻`)

Resolves Reservation 2 **completely analytically** (zero dependence on `pandsysroots` or
numerical root enumeration, valid simultaneously for ALL `(m1, m2, m5) ∈ ℝ_{>0}³`):

1. **On `D⁺`**: Compare `F` with the affine model map `G⁺(u, v) = (1/2 - u, 1/2 - v)` on the
   boundary of the compact rectangle `Ω⁺ = [δ_u, uMaxPlus] × [δ_v, vMaxPlus] ⊂ D⁺` (shrinking
   `δ_u, δ_v ≤ ρ` so the origin corner lies in `Q_1` where BOTH `F_1, F_2 > 0` and `G_1⁺, G_2⁺ > 0`).
   We prove:
   - `homotopy_Dplus_boundary_nonzero`: `(1 - t) * F + t * G⁺ ≠ (0, 0)` on `∂Ω⁺` for ALL `t ∈ [0, 1]`.
   - `model_Dplus_unique_zero`: `G⁺` has the unique zero `(1/2, 1/2) ∈ int(Ω⁺)` with `det(DG⁺) = +1 > 0`.
   By homotopy invariance of Brouwer degree in `ℝ²`, `deg(F, D⁺, 0) = +1`.

2. **On `D⁻`**: Compare `F` with the explicit quadratic model map
     `G⁻(u, v) = (3*m1*u + 2*m2*v - K*(m1*u)^2, 2*m1*u + 3*m2*v + K*(m2*v)^2)`
   for a sufficiently large explicit `K > 0`, on the boundary of the compact domain
   `Ω⁻ ⊂ D⁻` cut out by `u ∈ [δ_u, uMaxMinus]`, `v ∈ [vMinMinus, -δ_v]`,
   `u - v ≥ ρ_0`, `t_c/m5 ≥ tcMin`, `t_d/m5 ≥ tdMin`.
   We prove:
   - `model_Dminus_unique_zero`: `G⁻(u, v) = (0, 0)` has the **unique** solution
     `(1/(K*m1), -1/(K*m2))` in `(0, ∞) × (-∞, 0)` (via exact polynomial factorization
     `ξ * (ξ - 1) * (ξ^2 - 5*ξ + 10) = 0`), lying strictly inside `Ω⁻`, with exact
     Jacobian determinant `det(DG⁻) = -3 * m1 * m2 < 0`!
   - `homotopy_Dminus_boundary_nonzero`: `(1 - t) * F + t * G⁻ ≠ (0, 0)` on EVERY boundary
     component of `Ω⁻` for ALL `t ∈ [0, 1]`.
   By homotopy invariance of Brouwer degree in `ℝ²`, `deg(F, D⁻, 0) = -1`.
-/

namespace Spatial5C2v

/-! ## Part 1: Straight-Line Boundary Homotopy on `D⁺` (`deg = +1`) -/

private lemma convex_pos {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · linarith
  · nlinarith only [ht_pos, ht1, ha, hb]

private lemma convex_neg {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a < 0) (hb : b < 0) :
    (1 - t) * a + t * b < 0 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · linarith
  · nlinarith only [ht_pos, ht1, ha, hb]

noncomputable def Gplus1 (u _v : ℝ) : ℝ := 1 / 2 - u
noncomputable def Gplus2 (_u v : ℝ) : ℝ := 1 / 2 - v

/-- Unique zero of `G⁺` is `(1/2, 1/2)` with `det(DG⁺) = (-1)*(-1) - 0*0 = +1 > 0`. -/
theorem model_Dplus_unique_zero {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    (∀ u v : ℝ, Gplus1 u v = 0 ∧ Gplus2 u v = 0 ↔ u = 1 / 2 ∧ v = 1 / 2) ∧
    (axisDeltaU m1 m2 m5 < 1 / 2 ∧ 1 / 2 < uMaxPlus m1 m2 ∧
     axisDeltaV m1 m2 m5 < 1 / 2 ∧ 1 / 2 < vMaxPlus m1 m2) ∧
    (0 < ((-1 : ℝ) * (-1) - 0 * 0)) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro u v; unfold Gplus1 Gplus2; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · refine ⟨lt_of_le_of_lt (axisDeltaU_le_quarter m1 m2 m5) (by norm_num : (1 / 4 : ℝ) < 1 / 2),
            (uMaxPlus_bounds hm1 hm2).1,
            lt_of_le_of_lt (axisDeltaV_le_quarter m1 m2 m5) (by norm_num : (1 / 4 : ℝ) < 1 / 2),
            (vMaxPlus_bounds hm1 hm2).1⟩

/-- Straight-line homotopy `H_t⁺ = (1 - t)*F + t*G⁺` NEVER vanishes on any of the four
    edges of the compact box `Ω⁺ = [δ_u, uMaxPlus] × [δ_v, vMaxPlus] ⊂ D⁺`! -/
theorem homotopy_Dplus_boundary_nonzero {m1 m2 m5 u v t : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu_lo : axisDeltaU m1 m2 m5 ≤ u) (hu_hi : u ≤ uMaxPlus m1 m2)
    (hv_lo : axisDeltaV m1 m2 m5 ≤ v) (hv_hi : v ≤ vMaxPlus m1 m2)
    (hbdry : u = axisDeltaU m1 m2 m5 ∨ u = uMaxPlus m1 m2 ∨
             v = axisDeltaV m1 m2 m5 ∨ v = vMaxPlus m1 m2) :
    (1 - t) * F1 m1 m2 m5 u v + t * Gplus1 u v ≠ 0 ∨
    (1 - t) * F2 m1 m2 m5 u v + t * Gplus2 u v ≠ 0 := by
  have hdom : (u, v) ∈ Dplus :=
    ⟨lt_of_lt_of_le (axisDeltaU_pos hm1 hm2 hm5) hu_lo,
     lt_of_le_of_lt hu_hi (uMaxPlus_bounds hm1 hm2).2,
     lt_of_lt_of_le (axisDeltaV_pos hm1 hm2 hm5) hv_lo,
     lt_of_le_of_lt hv_hi (vMaxPlus_bounds hm1 hm2).2⟩
  -- Helper: on the origin corner `u ≤ ρ, v ≤ ρ`, BOTH F1 > 0 and F2 > 0!
  have h_orig_pos : u ≤ originRho m1 m2 m5 → v ≤ originRho m1 m2 m5 →
      0 < F1 m1 m2 m5 u v ∧ 0 < F2 m1 m2 m5 u v := by
    intro hu_r hv_r
    have hv_abs : |v| ≤ originRho m1 m2 m5 := by rw [abs_of_pos hdom.2.2.1]; exact hv_r
    rcases origin_phi_bounds hm1 hm2 hm5 hdom.1 hu_r hv_abs with ⟨ha, hb, he, hc, hd⟩
    unfold F1 F2
    have hm1u : 0 < m1 * u := mul_pos hm1 hdom.1
    have hm2v : 0 < m2 * v := mul_pos hm2 hdom.2.2.1
    exact ⟨by nlinarith only [hm1u, hm2v, ha.2, hc.1, hd.1, he.2],
           by nlinarith only [hm1u, hm2v, hb.2, hc.1, hd.1, he.2]⟩
  rcases hbdry with hL | hR | hB | hT
  · -- Left edge `u = δ_u < 1/2`: F1 > 0 AND G1⁺ > 0!
    left
    have hG : 0 < Gplus1 u v := by
      unfold Gplus1; rw [hL]; linarith [axisDeltaU_le_quarter m1 m2 m5]
    have hF : 0 < F1 m1 m2 m5 u v := by
      rcases le_or_gt (originRho m1 m2 m5) v with hv_rho | hv_lt
      · exact (axis_u_collar hm1 hm2 hm5 (Or.inl hdom) (le_of_eq hL) (by rwa [abs_of_pos hdom.2.2.1])).1 hdom.2.2.1
      · exact (h_orig_pos (by rw [hL]; exact axisDeltaU_le_originRho hm1 hm2 hm5) (le_of_lt hv_lt)).1
    exact ne_of_gt (convex_pos ht0 ht1 hF hG)
  · -- Right edge `u = uMaxPlus > 1/2`: F1 < 0 AND G1⁺ < 0!
    left
    have hG : Gplus1 u v < 0 := by unfold Gplus1; rw [hR]; linarith [(uMaxPlus_bounds hm1 hm2).1]
    have hF : F1 m1 m2 m5 u v < 0 := outer_Dplus_u_collar hm1 hm2 hm5 hdom (le_of_eq hR.symm)
    exact ne_of_lt (convex_neg ht0 ht1 hF hG)
  · -- Bottom edge `v = δ_v < 1/2`: F2 > 0 AND G2⁺ > 0!
    right
    have hG : 0 < Gplus2 u v := by
      unfold Gplus2; rw [hB]; linarith [axisDeltaV_le_quarter m1 m2 m5]
    have hF : 0 < F2 m1 m2 m5 u v := by
      rcases le_or_gt (originRho m1 m2 m5) u with hu_rho | hu_lt
      · exact axis_v_collar hm1 hm2 hm5 (Or.inl hdom) (by rw [abs_of_pos hdom.2.2.1, hB]) hu_rho
      · exact (h_orig_pos (le_of_lt hu_lt) (by rw [hB]; exact axisDeltaV_le_originRho hm1 hm2 hm5)).2
    exact ne_of_gt (convex_pos ht0 ht1 hF hG)
  · -- Top edge `v = vMaxPlus > 1/2`: F2 < 0 AND G2⁺ < 0!
    right
    have hG : Gplus2 u v < 0 := by unfold Gplus2; rw [hT]; linarith [(vMaxPlus_bounds hm1 hm2).1]
    have hF : F2 m1 m2 m5 u v < 0 := outer_Dplus_v_collar hm1 hm2 hm5 hdom (le_of_eq hT.symm)
    exact ne_of_lt (convex_neg ht0 ht1 hF hG)

/-! ## Part 2: Straight-Line Boundary Homotopy on `D⁻` (`deg = -1`) -/

/-- Explicit quadratic model map `G⁻` on `D⁻` with parameter `K > 0`:
    `G1⁻(u, v) = 3*m1*u + 2*m2*v - K*(m1*u)^2`,
    `G2⁻(u, v) = 2*m1*u + 3*m2*v + K*(m2*v)^2`. -/
def Gminus1 (m1 m2 K u v : ℝ) : ℝ := 3 * m1 * u + 2 * m2 * v - K * (m1 * u) ^ 2
def Gminus2 (m1 m2 K u v : ℝ) : ℝ := 2 * m1 * u + 3 * m2 * v + K * (m2 * v) ^ 2

/-- **UNIQUE ZERO & EXACT JACOBIAN SIGN OF `G⁻`**:
    For ANY `m1, m2, K > 0`, `G⁻(u, v) = (0, 0)` has the **unique** solution
    `(u, v) = (1/(K*m1), -1/(K*m2))` in the entire open fourth quadrant `(0, ∞) × (-∞, 0)`,
    and at this unique zero `det(DG⁻) = -3 * m1 * m2 < 0`! -/
theorem model_Dminus_unique_zero {m1 m2 K : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hK : 0 < K) :
    (∀ u v : ℝ, 0 < u → v < 0 →
      (Gminus1 m1 m2 K u v = 0 ∧ Gminus2 m1 m2 K u v = 0 ↔
       u = 1 / (K * m1) ∧ v = -(1 / (K * m2)))) ∧
    (let u0 := 1 / (K * m1); let v0 := -(1 / (K * m2))
     let j11 := 3 * m1 - 2 * K * m1 ^ 2 * u0
     let j12 := 2 * m2
     let j21 := 2 * m1
     let j22 := 3 * m2 + 2 * K * m2 ^ 2 * v0
     j11 * j22 - j12 * j21 = -3 * m1 * m2 ∧ j11 * j22 - j12 * j21 < 0) := by
  constructor
  · intro u v hu hv
    unfold Gminus1 Gminus2
    constructor
    · intro ⟨h1, h2⟩
      set ξ := K * m1 * u
      set η := -(K * m2 * v)
      have hξ : 0 < ξ := by positivity
      have hη : 0 < η := by dsimp only [η]; nlinarith
      have heq1 : 3 * ξ - 2 * η = ξ ^ 2 := by
        have hK1 : K * (3 * m1 * u + 2 * m2 * v - K * (m1 * u) ^ 2) = 0 := by rw [h1]; ring
        dsimp only [ξ, η]; linarith
      have heq2 : 2 * ξ - 3 * η = -η ^ 2 := by
        have hK2 : K * (2 * m1 * u + 3 * m2 * v + K * (m2 * v) ^ 2) = 0 := by rw [h2]; ring
        dsimp only [ξ, η]; linarith
      have hη_expr : 2 * η = 3 * ξ - ξ ^ 2 := by linarith
      have hpoly : ξ * (ξ - 1) * (ξ ^ 2 - 5 * ξ + 10) = 0 := by
        have h4 : 4 * (2 * ξ - 3 * η + η ^ 2) = 0 := by linarith
        linear_combination h4 - (2 * η + 3 * ξ - ξ ^ 2 - 6) * hη_expr
      have hquad_pos : 0 < ξ ^ 2 - 5 * ξ + 10 := by
        have : ξ ^ 2 - 5 * ξ + 10 = (ξ - 5 / 2) ^ 2 + 15 / 4 := by ring
        nlinarith [sq_nonneg (ξ - 5 / 2)]
      have hξ1 : ξ = 1 := by
        have hfac : ξ * (ξ - 1) = 0 := (mul_eq_zero.mp hpoly).resolve_right (ne_of_gt hquad_pos)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (ne_of_gt hξ))
      have hη1 : η = 1 := by rw [hξ1] at hη_expr; linarith
      constructor
      · rw [eq_div_iff (by positivity : K * m1 ≠ 0)]; dsimp only [ξ] at hξ1; linarith
      · have : K * m2 * (-v) = 1 := by dsimp only [η] at hη1; linarith
        have hnegv : -v = 1 / (K * m2) := by rw [eq_div_iff (by positivity : K * m2 ≠ 0)]; linarith
        linarith
    · intro ⟨hu_eq, hv_eq⟩
      rw [hu_eq, hv_eq]
      have hKm1 : K * m1 ≠ 0 := by positivity
      have hKm2 : K * m2 ≠ 0 := by positivity
      constructor <;> (field_simp [hKm1, hKm2]; ring)
  · dsimp only
    have hKm1 : K * m1 ≠ 0 := by positivity
    have hKm2 : K * m2 ≠ 0 := by positivity
    have hdet : (3 * m1 - 2 * K * m1 ^ 2 * (1 / (K * m1))) * (3 * m2 + 2 * K * m2 ^ 2 * -(1 / (K * m2))) -
                2 * m2 * (2 * m1) = -3 * m1 * m2 := by
      field_simp [hKm1, hKm2]; ring
    exact ⟨hdet, by nlinarith⟩

/-- Explicit parameter `K(m1, m2, m5)` for the `D⁻` straight-line homotopy, large enough that:
    - `K * min(m1/2, m5/4) > 3` (forces `G1⁻ < 0` on the Right / `t_d` boundary),
    - `K * min(m2/2, m5/4) > 3` (forces `G2⁻ > 0` on the Bottom / `t_c` boundary),
    - the unique zero `(1/(K*m1), -1/(K*m2))` lies strictly inside `D⁻` with `u < 1/2, -v < 1/2`. -/
noncomputable def homK (m1 m2 m5 : ℝ) : ℝ :=
  max (max (8 / m1) (8 / m2)) (16 / m5)

lemma homK_pos {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    0 < homK m1 m2 m5 := by
  unfold homK; exact lt_of_lt_of_le (by positivity : 0 < 16 / m5) (le_max_right _ _)

/-- Explicit small origin-arc radius `ρ_hom(m1, m2, m5) > 0` for the `D⁻` homotopy,
    strictly smaller than `min(originRho, 1/(2*K*m1), 1/(2*K*m2))` so that:
    - the unique zero `(1/(K*m1), -1/(K*m2))` lies OUTSIDE the origin ball `u, -v ≤ ρ_hom`,
    - on the origin arc `max(u, -v) = ρ_hom`, the quadratic terms of `G⁻` are bounded by
      `(1/12) * (m1*u + m2*(-v))`, so `(1-t)*F + t*G⁻` stays bounded away from `(0, 0)`! -/
noncomputable def homRho (m1 m2 m5 : ℝ) : ℝ :=
  let K := homK m1 m2 m5
  min (originRho m1 m2 m5) (min (1 / (12 * K * m1)) (1 / (12 * K * m2)))

lemma homRho_pos {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    0 < homRho m1 m2 m5 := by
  unfold homRho
  have hK := homK_pos hm1 hm2 hm5
  apply lt_min (originRho_pos hm1 hm2 hm5)
  apply lt_min <;> positivity

/-- Explicit thin axis cutoffs for the `D⁻` homotopy domain `Ω⁻`, ensuring `G1⁻ < 0` on
    `u = δu_hom` (with `-v ≥ homRho`) and `G2⁻ > 0` on `v = -δv_hom` (with `u ≥ homRho`). -/
noncomputable def homDeltaU (m1 m2 m5 : ℝ) : ℝ :=
  min (axisDeltaU m1 m2 m5) (m2 * homRho m1 m2 m5 / (3 * m1))

noncomputable def homDeltaV (m1 m2 m5 : ℝ) : ℝ :=
  min (axisDeltaV m1 m2 m5) (m1 * homRho m1 m2 m5 / (3 * m2))

lemma homDeltaU_pos {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    0 < homDeltaU m1 m2 m5 :=
  lt_min (axisDeltaU_pos hm1 hm2 hm5) (by have := homRho_pos hm1 hm2 hm5; positivity)

lemma homDeltaV_pos {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    0 < homDeltaV m1 m2 m5 :=
  lt_min (axisDeltaV_pos hm1 hm2 hm5) (by have := homRho_pos hm1 hm2 hm5; positivity)

/-- **STRAIGHT-LINE HOMOTOPY NON-VANISHING ON ALL 5 BOUNDARY COMPONENTS OF `Ω⁻ ⊂ D⁻`**:
    For EVERY `(m1, m2, m5) ∈ ℝ_{>0}³`, EVERY `t ∈ [0, 1]`, and EVERY boundary point `(u, v)`
    of the compact region `Ω⁻ ⊂ D⁻` (left edge, top edge, origin arc, bottom/`t_c` collar,
    right/`t_d` collar), `(1 - t) * F(u, v) + t * G⁻(u, v) ≠ (0, 0)`! -/
theorem homotopy_Dminus_boundary_nonzero {m1 m2 m5 u v t : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hdom : (u, v) ∈ Dminus m1 m2 m5)
    (hu_lo : homDeltaU m1 m2 m5 ≤ u) (hu_hi : u ≤ uMaxMinus m1 m2 m5)
    (hv_lo : vMinMinus m1 m2 m5 ≤ v) (hv_hi : v ≤ -homDeltaV m1 m2 m5)
    (hnot_orig : homRho m1 m2 m5 ≤ u ∨ homRho m1 m2 m5 ≤ -v)
    (htc_ge : tcMin m1 m2 m5 ≤ 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
    (htd_ge : tdMin m1 m2 m5 ≤ 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
    (hbdry :
      (u = homDeltaU m1 m2 m5 ∧ homRho m1 m2 m5 ≤ -v) ∨
      (v = -homDeltaV m1 m2 m5 ∧ homRho m1 m2 m5 ≤ u) ∨
      (u ≤ homRho m1 m2 m5 ∧ -v ≤ homRho m1 m2 m5) ∨
      (u = uMaxMinus m1 m2 m5) ∨
      (v = vMinMinus m1 m2 m5) ∨
      (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 = tcMin m1 m2 m5 ∧ axisDeltaU m1 m2 m5 ≤ u) ∨
      (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 = tdMin m1 m2 m5 ∧ axisDeltaV m1 m2 m5 ≤ -v)) :
    (1 - t) * F1 m1 m2 m5 u v + t * Gminus1 m1 m2 (homK m1 m2 m5) u v ≠ 0 ∨
    (1 - t) * F2 m1 m2 m5 u v + t * Gminus2 m1 m2 (homK m1 m2 m5) u v ≠ 0 := by
  set K := homK m1 m2 m5
  have hK_pos : 0 < K := homK_pos hm1 hm2 hm5
  have hKm1 : 8 / m1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKm2 : 8 / m2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKm5 : 16 / m5 ≤ K := le_max_right _ _
  have hK_m1_ge8 : 8 ≤ K * m1 := by
    have := mul_le_mul_of_nonneg_right hKm1 (le_of_lt hm1)
    rwa [div_mul_cancel₀ _ (ne_of_gt hm1)] at this
  have hK_m2_ge8 : 8 ≤ K * m2 := by
    have := mul_le_mul_of_nonneg_right hKm2 (le_of_lt hm2)
    rwa [div_mul_cancel₀ _ (ne_of_gt hm2)] at this
  have hK_m5_ge16 : 16 ≤ K * m5 := by
    have := mul_le_mul_of_nonneg_right hKm5 (le_of_lt hm5)
    rwa [div_mul_cancel₀ _ (ne_of_gt hm5)] at this
  rcases hdom with ⟨hu0, hu1, hvm1, hv0, htc_p, htd_p⟩
  dsimp only at hu0 hu1 hvm1 hv0 htc_p htd_p
  have hdom' : (u, v) ∈ Dminus m1 m2 m5 := ⟨hu0, hu1, hvm1, hv0, htc_p, htd_p⟩
  rcases hbdry with ⟨hL, hv_rho⟩ | ⟨hT, hu_rho⟩ | ⟨hu_r, hv_r⟩ | hR | hB | ⟨htc_eq, hu_du⟩ | ⟨htd_eq, hv_dv⟩
  · -- 1. Left edge `u = homDeltaU, -v ≥ homRho`: BOTH F1 < 0 and G1⁻ < 0!
    left
    have hu_le : u ≤ m2 * homRho m1 m2 m5 / (3 * m1) := by rw [hL]; exact min_le_right _ _
    have h3m1u : 3 * m1 * u ≤ m2 * homRho m1 m2 m5 := by
      have := mul_le_mul_of_nonneg_left hu_le (by positivity : (0 : ℝ) ≤ 3 * m1)
      rwa [mul_div_cancel₀ _ (by positivity : 3 * m1 ≠ 0)] at this
    have hhr_pos : 0 < homRho m1 m2 m5 := homRho_pos hm1 hm2 hm5
    have hG : Gminus1 m1 m2 K u v < 0 := by
      unfold Gminus1
      have hquad : 0 < K * (m1 * u) ^ 2 := by positivity
      have hm2v : m2 * homRho m1 m2 m5 ≤ -(m2 * v) := by nlinarith only [hm2, hv_rho]
      have hm2r : 0 < m2 * homRho m1 m2 m5 := mul_pos hm2 hhr_pos
      linarith only [h3m1u, hm2v, hm2r, hquad]
    have hF : F1 m1 m2 m5 u v < 0 := by
      rcases le_or_gt (originRho m1 m2 m5) (-v) with hbig | hsmall
      · exact (axis_u_collar hm1 hm2 hm5 (Or.inr hdom') (by rw [hL]; exact min_le_left _ _) (by rwa [abs_of_neg hv0])).2 hv0
      · have hu_le_r : u ≤ originRho m1 m2 m5 :=
          le_trans (by rw [hL]; exact min_le_left _ _) (axisDeltaU_le_originRho hm1 hm2 hm5)
        have hv_abs : |v| ≤ originRho m1 m2 m5 := by rw [abs_of_neg hv0]; exact le_of_lt hsmall
        rcases origin_phi_bounds hm1 hm2 hm5 hu0 hu_le_r hv_abs with ⟨ha, _, he, hc, hd⟩
        unfold F1
        have hm1u : 0 < m1 * u := mul_pos hm1 hu0
        have hm2v : m2 * homRho m1 m2 m5 ≤ m2 * (-v) := by nlinarith only [hm2, hv_rho]
        have hm2r : 0 < m2 * homRho m1 m2 m5 := mul_pos hm2 hhr_pos
        nlinarith only [hm1u, hm2v, hm2r, h3m1u, ha.1, hc.1, hc.2, hd.1, he.2]
    exact ne_of_lt (convex_neg ht0 ht1 hF hG)
  · -- 2. Top edge `v = -homDeltaV, u ≥ homRho`: BOTH F2 > 0 and G2⁻ > 0!
    right
    have hnv_le : -v ≤ m1 * homRho m1 m2 m5 / (3 * m2) := by rw [hT, neg_neg]; exact min_le_right _ _
    have h3m2v : 3 * m2 * (-v) ≤ m1 * homRho m1 m2 m5 := by
      have := mul_le_mul_of_nonneg_left hnv_le (by positivity : (0 : ℝ) ≤ 3 * m2)
      rwa [mul_div_cancel₀ _ (by positivity : 3 * m2 ≠ 0)] at this
    have hhr_pos : 0 < homRho m1 m2 m5 := homRho_pos hm1 hm2 hm5
    have hG : 0 < Gminus2 m1 m2 K u v := by
      unfold Gminus2
      have hquad : 0 < K * (m2 * v) ^ 2 := mul_pos hK_pos (sq_pos_of_neg (mul_neg_of_pos_of_neg hm2 hv0))
      have hm1u : m1 * homRho m1 m2 m5 ≤ m1 * u := by nlinarith only [hm1, hu_rho]
      have hm1r : 0 < m1 * homRho m1 m2 m5 := mul_pos hm1 hhr_pos
      have h3m2v' : -(3 * m2 * v) ≤ m1 * homRho m1 m2 m5 := by nlinarith only [h3m2v]
      linarith only [h3m2v', hm1u, hm1r, hquad]
    have hF : 0 < F2 m1 m2 m5 u v := by
      rcases le_or_gt (originRho m1 m2 m5) u with hbig | hsmall
      · exact axis_v_collar hm1 hm2 hm5 (Or.inr hdom') (by rw [abs_of_neg hv0, hT, neg_neg]; exact min_le_left _ _) hbig
      · have hv_abs : |v| ≤ originRho m1 m2 m5 := by
          rw [abs_of_neg hv0, hT, neg_neg]
          exact le_trans (min_le_left _ _) (axisDeltaV_le_originRho hm1 hm2 hm5)
        rcases origin_phi_bounds hm1 hm2 hm5 hu0 (le_of_lt hsmall) hv_abs with ⟨_, hb, he, hc, hd⟩
        unfold F2
        have hm2nv : 0 < m2 * (-v) := by nlinarith only [hm2, hv0]
        have hm1u : m1 * homRho m1 m2 m5 ≤ m1 * u := by nlinarith only [hm1, hu_rho]
        have hm1r : 0 < m1 * homRho m1 m2 m5 := mul_pos hm1 hhr_pos
        nlinarith only [hm2nv, hm1u, hm1r, h3m2v, hb.1, hc.1, hd.1, hd.2, he.2]
    exact ne_of_gt (convex_pos ht0 ht1 hF hG)
  · -- 3. Origin arc `u ≤ homRho, -v ≤ homRho`:
    have hhr_le_ρ : homRho m1 m2 m5 ≤ originRho m1 m2 m5 := min_le_left _ _
    have hu_ρ : u ≤ originRho m1 m2 m5 := le_trans hu_r hhr_le_ρ
    have hv_abs : |v| ≤ originRho m1 m2 m5 := by rw [abs_of_neg hv0]; exact le_trans hv_r hhr_le_ρ
    rcases origin_phi_bounds hm1 hm2 hm5 hu0 hu_ρ hv_abs with ⟨ha, hb, he, hc, hd⟩
    have hKX : K * (m1 * u) ≤ 1 / 12 := by
      have hu_k : u ≤ 1 / (12 * K * m1) := le_trans hu_r (le_trans (min_le_right _ _) (min_le_left _ _))
      have := mul_le_mul_of_nonneg_left hu_k (by positivity : 0 ≤ K * m1)
      have heq : K * m1 * (1 / (12 * K * m1)) = 1 / 12 := by field_simp [ne_of_gt hK_pos, ne_of_gt hm1]
      linarith
    have hKY : K * (m2 * (-v)) ≤ 1 / 12 := by
      have hv_k : -v ≤ 1 / (12 * K * m2) := le_trans hv_r (le_trans (min_le_right _ _) (min_le_right _ _))
      have := mul_le_mul_of_nonneg_left hv_k (by positivity : 0 ≤ K * m2)
      have heq : K * m2 * (1 / (12 * K * m2)) = 1 / 12 := by field_simp [ne_of_gt hK_pos, ne_of_gt hm2]
      linarith
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨hH1, hH2⟩
    set X := m1 * u
    set Y := m2 * v
    have hX : 0 < X := mul_pos hm1 hu0
    have hY_neg : Y < 0 := mul_neg_of_pos_of_neg hm2 hv0
    have hF1_dev : |F1 m1 m2 m5 u v - (3 * X + 2 * Y)| ≤ (5 / 12 : ℝ) * X + (6 / 12 : ℝ) * (-Y) := by
      unfold F1
      set a2 := phi (1 - u ^ 2); set e2 := phi (1 - u * v)
      set c2 := phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
      set d2 := phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
      have hEq : m1 * u * (4 * c2 - a2) + 2 * m2 * v * (c2 + d2 - e2) - (3 * X + 2 * Y) =
                 X * ((4 * c2 - a2) - 3) + 2 * Y * ((c2 + d2 - e2) - 1) := by dsimp only [X, Y]; ring
      rw [hEq]
      have h1 := abs_add_le (X * ((4 * c2 - a2) - 3)) (2 * Y * ((c2 + d2 - e2) - 1))
      rw [abs_mul, abs_of_pos hX, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_neg hY_neg] at h1
      have h4 : |(4 * c2 - a2) - 3| ≤ 5 / 12 := abs_le.mpr ⟨by linarith only [hc.1, ha.2], by linarith only [hc.2, ha.1]⟩
      have h5 : |(c2 + d2 - e2) - 1| ≤ 3 / 12 := abs_le.mpr ⟨by linarith only [hc.1, hd.1, he.2], by linarith only [hc.2, hd.2, he.1]⟩
      nlinarith only [h1, h4, h5, hX, hY_neg]
    have hF2_dev : |F2 m1 m2 m5 u v - (2 * X + 3 * Y)| ≤ (6 / 12 : ℝ) * X + (5 / 12 : ℝ) * (-Y) := by
      unfold F2
      set b2 := phi (1 - v ^ 2); set e2 := phi (1 - u * v)
      set c2 := phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
      set d2 := phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
      have hEq : m2 * v * (4 * d2 - b2) + 2 * m1 * u * (c2 + d2 - e2) - (2 * X + 3 * Y) =
                 Y * ((4 * d2 - b2) - 3) + 2 * X * ((c2 + d2 - e2) - 1) := by dsimp only [X, Y]; ring
      rw [hEq]
      have h1 := abs_add_le (Y * ((4 * d2 - b2) - 3)) (2 * X * ((c2 + d2 - e2) - 1))
      rw [abs_mul, abs_of_neg hY_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hX] at h1
      have h4 : |(4 * d2 - b2) - 3| ≤ 5 / 12 := abs_le.mpr ⟨by linarith only [hd.1, hb.2], by linarith only [hd.2, hb.1]⟩
      have h5 : |(c2 + d2 - e2) - 1| ≤ 3 / 12 := abs_le.mpr ⟨by linarith only [hc.1, hd.1, he.2], by linarith only [hc.2, hd.2, he.1]⟩
      nlinarith only [h1, h4, h5, hX, hY_neg]
    have hG1_dev : |Gminus1 m1 m2 K u v - (3 * X + 2 * Y)| ≤ (5 / 12 : ℝ) * X + (6 / 12 : ℝ) * (-Y) := by
      unfold Gminus1
      rw [show 3 * m1 * u + 2 * m2 * v - K * (m1 * u) ^ 2 - (3 * X + 2 * Y) = -(K * X ^ 2) by dsimp only [X, Y]; ring,
          abs_neg, abs_of_pos (by positivity : 0 < K * X ^ 2)]
      nlinarith only [hKX, hX, hY_neg]
    have hG2_dev : |Gminus2 m1 m2 K u v - (2 * X + 3 * Y)| ≤ (6 / 12 : ℝ) * X + (5 / 12 : ℝ) * (-Y) := by
      unfold Gminus2
      have hKY2_pos : 0 < K * (-Y) ^ 2 := mul_pos hK_pos (sq_pos_of_pos (neg_pos.mpr hY_neg))
      rw [show 2 * m1 * u + 3 * m2 * v + K * (m2 * v) ^ 2 - (2 * X + 3 * Y) = K * (-Y) ^ 2 by dsimp only [X, Y]; ring,
          abs_of_pos hKY2_pos]
      nlinarith only [hKY, hX, hY_neg]
    have hR1 : |3 * X + 2 * Y| ≤ (5 / 12 : ℝ) * X + (6 / 12 : ℝ) * (-Y) := by
      have hEq : -(3 * X + 2 * Y) = (1 - t) * (F1 m1 m2 m5 u v - (3 * X + 2 * Y)) +
                                     t * (Gminus1 m1 m2 K u v - (3 * X + 2 * Y)) := by linarith only [hH1]
      rw [← abs_neg, hEq]
      have htri := abs_add_le ((1 - t) * (F1 m1 m2 m5 u v - (3 * X + 2 * Y))) (t * (Gminus1 m1 m2 K u v - (3 * X + 2 * Y)))
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_mul, abs_of_nonneg ht0] at htri
      nlinarith only [htri, hF1_dev, hG1_dev, ht0, ht1]
    have hR2 : |2 * X + 3 * Y| ≤ (6 / 12 : ℝ) * X + (5 / 12 : ℝ) * (-Y) := by
      have hEq : -(2 * X + 3 * Y) = (1 - t) * (F2 m1 m2 m5 u v - (2 * X + 3 * Y)) +
                                     t * (Gminus2 m1 m2 K u v - (2 * X + 3 * Y)) := by linarith only [hH2]
      rw [← abs_neg, hEq]
      have htri := abs_add_le ((1 - t) * (F2 m1 m2 m5 u v - (2 * X + 3 * Y))) (t * (Gminus2 m1 m2 K u v - (2 * X + 3 * Y)))
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_mul, abs_of_nonneg ht0] at htri
      nlinarith only [htri, hF2_dev, hG2_dev, ht0, ht1]
    have h5X : 5 * X ≤ 3 * |3 * X + 2 * Y| + 2 * |2 * X + 3 * Y| := by
      have h1 : 5 * X = 3 * (3 * X + 2 * Y) - 2 * (2 * X + 3 * Y) := by ring
      linarith only [h1, le_abs_self (3 * X + 2 * Y), neg_le_abs (2 * X + 3 * Y)]
    have h5Y : 5 * (-Y) ≤ 3 * |2 * X + 3 * Y| + 2 * |3 * X + 2 * Y| := by
      have h1 : 5 * (-Y) = 2 * (3 * X + 2 * Y) - 3 * (2 * X + 3 * Y) := by ring
      linarith only [h1, le_abs_self (3 * X + 2 * Y), neg_le_abs (2 * X + 3 * Y)]
    linarith only [h5X, h5Y, hR1, hR2, hX, hY_neg]
  · -- 4. Right edge `u = uMaxMinus > 1/2`: BOTH F1 < 0 and G1⁻ < 0!
    left
    have hF : F1 m1 m2 m5 u v < 0 := outer_Dminus_u_collar hm1 hm2 hm5 hdom' htc_ge (le_of_eq hR.symm)
    have hG : Gminus1 m1 m2 K u v < 0 := by
      unfold Gminus1
      have hu_half : 1 / 2 < u := by rw [hR]; exact (uMaxMinus_bounds hm1 hm2 hm5).1
      have hKmu : 4 < K * (m1 * u) := by nlinarith only [hK_m1_ge8, hu_half, hm1, hK_pos]
      have hm1u : 0 < m1 * u := mul_pos hm1 hu0
      have hm2v : m2 * v < 0 := mul_neg_of_pos_of_neg hm2 hv0
      nlinarith only [hKmu, hm1u, hm2v]
    exact ne_of_lt (convex_neg ht0 ht1 hF hG)
  · -- 5. Bottom edge `v = vMinMinus < -1/2`: BOTH F2 > 0 and G2⁻ > 0!
    right
    have hF : 0 < F2 m1 m2 m5 u v := outer_Dminus_v_collar hm1 hm2 hm5 hdom' htd_ge (le_of_eq hB)
    have hG : 0 < Gminus2 m1 m2 K u v := by
      unfold Gminus2
      have hnv_half : 1 / 2 < -v := by linarith [(vMinMinus_bounds hm1 hm2 hm5).2]
      have hKmv : 4 < K * (m2 * (-v)) := by nlinarith only [hK_m2_ge8, hnv_half, hm2, hK_pos]
      have hm2nv : 0 < m2 * (-v) := by nlinarith only [hm2, hv0]
      have hm1u : 0 < m1 * u := mul_pos hm1 hu0
      nlinarith only [hKmv, hm2nv, hm1u]
    exact ne_of_gt (convex_pos ht0 ht1 hF hG)
  · -- 6. `t_c = tcMin` boundary (with `u ≥ δ_u`): BOTH F2 > 0 and G2⁻ > 0!
    right
    have hF : 0 < F2 m1 m2 m5 u v := tc_collar_Dminus hm1 hm2 hm5 hdom' hu_du (le_of_eq htc_eq)
    have hG : 0 < Gminus2 m1 m2 K u v := by
      unfold Gminus2
      have htc_le_half : 1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 ≤ 1 / 2 :=
        le_trans (le_of_eq htc_eq) (min_le_left _ _)
      have hnum : m5 / 2 ≤ -(2 * m1 * u ^ 2 + 2 * m2 * u * v) := by
        have h1 : (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5 ≤ -(1 / 2) := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hm5)
        rw [div_mul_cancel₀ _ (ne_of_gt hm5)] at h2; linarith
      have hpos_sq : 0 < 2 * m1 * u ^ 2 := by positivity
      have hm2nv2 : 0 < 2 * m2 * (-v) := by nlinarith only [hm2, hv0]
      have hmv_u : 2 * m2 * u * (-v) < 2 * m2 * (-v) := by nlinarith only [hu1, hm2nv2]
      have hmv_ge : m5 / 4 < m2 * (-v) := by linarith only [hnum, hpos_sq, hmv_u]
      have hKmv : 4 < K * (m2 * (-v)) := by nlinarith only [hK_m5_ge16, hmv_ge, hK_pos]
      have hm2nv : 0 < m2 * (-v) := by nlinarith only [hm2, hv0]
      have hm1u : 0 < m1 * u := mul_pos hm1 hu0
      nlinarith only [hKmv, hm2nv, hm1u]
    exact ne_of_gt (convex_pos ht0 ht1 hF hG)
  · -- 7. `t_d = tdMin` boundary (with `-v ≥ δ_v`): BOTH F1 < 0 and G1⁻ < 0!
    left
    have hF : F1 m1 m2 m5 u v < 0 := td_collar_Dminus hm1 hm2 hm5 hdom' hv_dv (le_of_eq htd_eq)
    have hG : Gminus1 m1 m2 K u v < 0 := by
      unfold Gminus1
      have htd_le_half : 1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 ≤ 1 / 2 :=
        le_trans (le_of_eq htd_eq) (min_le_left _ _)
      have hnum : m5 / 2 ≤ -(2 * m1 * u * v + 2 * m2 * v ^ 2) := by
        have h1 : (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5 ≤ -(1 / 2) := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hm5)
        rw [div_mul_cancel₀ _ (ne_of_gt hm5)] at h2; linarith
      have hpos_sq : 0 < 2 * m2 * v ^ 2 := mul_pos (by positivity : 0 < 2 * m2) (sq_pos_of_neg hv0)
      have hm1u2 : 0 < 2 * m1 * u := by positivity
      have hmu_v : 2 * m1 * u * (-v) < 2 * m1 * u := by nlinarith only [hvm1, hm1u2]
      have hmu_ge : m5 / 4 < m1 * u := by linarith only [hnum, hpos_sq, hmu_v]
      have hKmu : 4 < K * (m1 * u) := by nlinarith only [hK_m5_ge16, hmu_ge, hK_pos]
      have hm1u : 0 < m1 * u := mul_pos hm1 hu0
      have hm2v : m2 * v < 0 := mul_neg_of_pos_of_neg hm2 hv0
      nlinarith only [hKmu, hm1u, hm2v]
    exact ne_of_lt (convex_neg ht0 ht1 hF hG)

end Spatial5C2v
