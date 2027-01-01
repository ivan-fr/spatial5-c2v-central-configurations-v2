module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
public import Spatial5C2v.DziobekReduction
public import Spatial5C2v.SixRootsCertified
public import Spatial5C2v.AsymmetricSixRoots

public section

/-!
# Raw 15-Equation 3D Newtonian Central-Configuration Bridge

This module bridges the reduced 5-equation $C_{2v}$ structure `C2vCentralConfig` (and the
2-variable Dziobek system `(F1, F2) = (0, 0)`) directly to the **raw, unreduced 15-component
3D Newtonian 5-body central-configuration equations** in $(\mathbb{R}^3)^5$:
$$\sum_{j \ne i} m_j \frac{r_j - r_i}{\|r_j - r_i\|^3} + \lambda (r_i - r_{\mathrm{cm}}) = 0
  \qquad (\forall i \in \mathrm{Fin}\, 5,\; \forall c \in \mathrm{Fin}\, 3),$$
with raw Euclidean distance $\|p - q\| = \sqrt{\sum_{c=0}^2 (p_c - q_c)^2}$, raw center of mass
$r_{\mathrm{cm}} = \frac{1}{M}\sum_{i=0}^4 m_i r_i$, strict collision-freeness
($\|r_i - r_j\| > 0$ for all $i \ne j$), and genuine 3D non-coplanarity (no affine plane in
$\mathbb{R}^3$ contains all 5 bodies).

Main theorems proved unconditionally (zero `sorry`, zero `native_decide`, standard axioms only):
1. `raw_15D_iff_reduced_5eq`: Exact equivalence between the 15 raw 3D Newtonian equations and
   the 5 reduced $C_{2v}$ equations for any $C_{2v}$-symmetric 5-body configuration.
2. `c2v_to_raw_15D_central_config`: Every `C2vCentralConfig m1 m2 m5` (for $m_1, m_2, m_5 > 0$)
   satisfies all 15 raw 3D Newtonian equations (`IsCentralConfig3D`) and is strictly 3D
   non-coplanar (`IsNonCoplanar3D`).
3. `dziobek_zero_to_raw_15D`: Every real zero $(u, v) \in \mathcal{D}^+ \cup \mathcal{D}^-$ of
   $(F_1, F_2) = (0, 0)$ yields raw 3D positions $r : \mathrm{Fin}\, 5 \to \mathrm{Fin}\, 3 \to \mathbb{R}$
   satisfying all 15 raw Newtonian equations and strict 3D non-coplanarity.
4. `virial_identity_3D`: General 3D Newtonian virial identity $\lambda I(r) = U(r)$ for any
   5-body central configuration.
5. `six_asymmetric_raw_15D_central_configurations`: Direct instantiation at masses
   `(20, 20, 19, 19, 1)`, certifying 6 raw 3D position tuples $r^{(k)} \in (\mathbb{R}^3)^5$
   satisfying all 15 raw Newtonian equations, strict 3D non-coplanarity, and genuine pairwise
   non-similarity modulo all Euclidean similarities ($\mathbb{R}_{>0} \times O(3) \ltimes \mathbb{R}^3$)
   and all mass-preserving body permutations.
6. `six_symmetric_raw_15D_central_configurations`: Direct instantiation at `(5, 5, 5, 5, 1)`.
-/

namespace Spatial5C2v

/-! ## Section 1: Raw 3D Newtonian 5-Body Definitions -/

/-- Raw Euclidean distance `‖p - q‖` in `ℝ³`. -/
@[expose] noncomputable def dist3D (p q : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ c : Fin 3, (p c - q c) ^ 2)

/-- Total mass `M = ∑_{i : Fin 5} m_i`. -/
@[expose] def totalMass (m : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 5, m i

/-- Raw 3D center of mass `r_cm = (∑_i m_i r_i) / M`. -/
@[expose] noncomputable def centerOfMass3D (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ) (c : Fin 3) : ℝ :=
  (∑ i : Fin 5, m i * r i c) / totalMass m

/-- Raw 3D Newtonian gravitational acceleration on body `i`, component `c`:
    `F_i(r)_c = ∑_{j ≠ i} m_j (r_j - r_i)_c / ‖r_j - r_i‖³`. -/
@[expose] noncomputable def newtonAccel3D (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ)
    (i : Fin 5) (c : Fin 3) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, m j * (r j c - r i c) / dist3D (r j) (r i) ^ 3

/-- Raw 15-component 3D Newtonian 5-body central-configuration predicate:
    collision-free (`‖r_i - r_j‖ > 0` for all `i ≠ j`) and all 15 Cartesian force-balance
    equations `F_i(r)_c + λ (r_i - r_cm)_c = 0` hold for all `i : Fin 5`, `c : Fin 3`. -/
@[expose] def IsCentralConfig3D (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ) (lam : ℝ) : Prop :=
  (∀ i j : Fin 5, i ≠ j → 0 < dist3D (r i) (r j)) ∧
  (∀ (i : Fin 5) (c : Fin 3),
    newtonAccel3D m r i c + lam * (r i c - centerOfMass3D m r c) = 0)

/-- Strict 3D non-coplanarity: no affine plane `n · p = d` (`n ≠ 0`) contains all 5 bodies. -/
@[expose] def IsNonCoplanar3D (r : Fin 5 → Fin 3 → ℝ) : Prop :=
  ¬ ∃ (nx ny nz d : ℝ), (nx ≠ 0 ∨ ny ≠ 0 ∨ nz ≠ 0) ∧
    ∀ i : Fin 5, nx * r i 0 + ny * r i 1 + nz * r i 2 = d

/-- Moment of inertia `I(r) = ∑_i m_i ‖r_i - r_cm‖²`. -/
@[expose] noncomputable def momentOfInertia3D (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 5, m i * ∑ c : Fin 3, (r i c - centerOfMass3D m r c) ^ 2

/-- Newtonian gravitational potential `U(r) = (1/2) ∑_i ∑_{j ≠ i} m_i m_j / ‖r_i - r_j‖`. -/
@[expose] noncomputable def potential3D (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, m i * m j / dist3D (r i) (r j)

/-! ## Section 2: Elementary Distance, Lagrange, and Virial Identities -/

lemma dist3D_sq (p q : Fin 3 → ℝ) :
    dist3D p q ^ 2 = ∑ c : Fin 3, (p c - q c) ^ 2 := by
  unfold dist3D
  apply Real.sq_sqrt
  exact Finset.sum_nonneg (fun c _ => sq_nonneg _)

lemma dist3D_comm (p q : Fin 3 → ℝ) : dist3D p q = dist3D q p := by
  unfold dist3D
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  ring

lemma dist3D_self (p : Fin 3 → ℝ) : dist3D p p = 0 := by
  unfold dist3D
  simp

lemma dist3D_eq_of_sq {p q : Fin 3 → ℝ} {d : ℝ} (hd : 0 < d)
    (hsq : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 = d ^ 2) :
    dist3D p q = d := by
  unfold dist3D
  rw [Fin.sum_univ_three, hsq]
  exact Real.sqrt_sq (le_of_lt hd)

/-- Lagrange's moment-of-inertia identity in 3D:
    `2 M I(r) = ∑_i ∑_j m_i m_j ‖r_i - r_j‖²`. -/
theorem lagrange_inertia_identity (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ)
    (hM : totalMass m ≠ 0) :
    2 * totalMass m * momentOfInertia3D m r =
      ∑ i : Fin 5, ∑ j : Fin 5, m i * m j * dist3D (r i) (r j) ^ 2 := by
  have hcoord : ∀ c : Fin 3,
      2 * totalMass m * (∑ i : Fin 5, m i * (r i c - centerOfMass3D m r c) ^ 2) =
      ∑ i : Fin 5, ∑ j : Fin 5, m i * m j * (r i c - r j c) ^ 2 := by
    intro c
    unfold centerOfMass3D
    have hsum_mr : ∑ i : Fin 5, m i * r i c = totalMass m * ((∑ i : Fin 5, m i * r i c) / totalMass m) := by
      field_simp [hM]
    set xc := (∑ i : Fin 5, m i * r i c) / totalMass m
    have h1 : ∑ i : Fin 5, m i * (r i c - xc) ^ 2 =
        (∑ i : Fin 5, m i * r i c ^ 2) - totalMass m * xc ^ 2 := by
      have hexp : ∀ i : Fin 5, m i * (r i c - xc) ^ 2 =
          m i * r i c ^ 2 - 2 * xc * (m i * r i c) + xc ^ 2 * m i := fun i => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      unfold totalMass at hsum_mr ⊢
      rw [hsum_mr]; ring
    have h2 : ∑ i : Fin 5, ∑ j : Fin 5, m i * m j * (r i c - r j c) ^ 2 =
        2 * totalMass m * (∑ i : Fin 5, m i * r i c ^ 2) - 2 * (∑ i : Fin 5, m i * r i c) ^ 2 := by
      have hexp : ∀ i j : Fin 5, m i * m j * (r i c - r j c) ^ 2 =
          (m i * r i c ^ 2) * m j - 2 * (m i * r i c) * (m j * r j c) + m i * (m j * r j c ^ 2) :=
        fun i j => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have ha : ∑ i : Fin 5, ∑ j : Fin 5, (m i * r i c ^ 2) * m j =
          (∑ i : Fin 5, m i * r i c ^ 2) * totalMass m := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
      have hb : ∑ i : Fin 5, ∑ j : Fin 5, 2 * (m i * r i c) * (m j * r j c) =
          2 * (∑ i : Fin 5, m i * r i c) ^ 2 := by
        have : ∀ i : Fin 5, ∑ j : Fin 5, 2 * (m i * r i c) * (m j * r j c) =
            2 * (m i * r i c) * (∑ j : Fin 5, m j * r j c) := fun i => by rw [← Finset.mul_sum]
        simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      have hc : ∑ i : Fin 5, ∑ j : Fin 5, m i * (m j * r j c ^ 2) =
          totalMass m * (∑ j : Fin 5, m j * r j c ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
      rw [ha, hb, hc]; ring
    rw [h1, h2, hsum_mr]; ring
  unfold momentOfInertia3D
  calc 2 * totalMass m * ∑ i : Fin 5, m i * ∑ c : Fin 3, (r i c - centerOfMass3D m r c) ^ 2
      = 2 * totalMass m * ∑ i : Fin 5, ∑ c : Fin 3, m i * (r i c - centerOfMass3D m r c) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
    _ = 2 * totalMass m * ∑ c : Fin 3, ∑ i : Fin 5, m i * (r i c - centerOfMass3D m r c) ^ 2 := by
          rw [Finset.sum_comm]
    _ = ∑ c : Fin 3, 2 * totalMass m * ∑ i : Fin 5, m i * (r i c - centerOfMass3D m r c) ^ 2 := by
          rw [Finset.mul_sum]
    _ = ∑ c : Fin 3, ∑ i : Fin 5, ∑ j : Fin 5, m i * m j * (r i c - r j c) ^ 2 := by
          exact Finset.sum_congr rfl (fun c _ => hcoord c)
    _ = ∑ i : Fin 5, ∑ c : Fin 3, ∑ j : Fin 5, m i * m j * (r i c - r j c) ^ 2 := by
          rw [Finset.sum_comm]
    _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ c : Fin 3, m i * m j * (r i c - r j c) ^ 2 := by
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i : Fin 5, ∑ j : Fin 5, m i * m j * dist3D (r i) (r j) ^ 2 := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [dist3D_sq, Finset.mul_sum]

/-- Helper expanding `∑ j ∈ Finset.univ.erase i, f j` explicitly for each `i : Fin 5`. -/
private lemma sum_erase_fin5 (f : Fin 5 → ℝ) :
    (∑ j ∈ Finset.univ.erase (0 : Fin 5), f j = f 1 + f 2 + f 3 + f 4) ∧
    (∑ j ∈ Finset.univ.erase (1 : Fin 5), f j = f 0 + f 2 + f 3 + f 4) ∧
    (∑ j ∈ Finset.univ.erase (2 : Fin 5), f j = f 0 + f 1 + f 3 + f 4) ∧
    (∑ j ∈ Finset.univ.erase (3 : Fin 5), f j = f 0 + f 1 + f 2 + f 4) ∧
    (∑ j ∈ Finset.univ.erase (4 : Fin 5), f j = f 0 + f 1 + f 2 + f 3) := by
  have hall := Fin.sum_univ_five f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), hall]; ring
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ 1), hall]; ring
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ 2), hall]; ring
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ 3), hall]; ring
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ 4), hall]; ring

/-- Helper: swapping indices `(i, j) ↔ (j, i)` over all off-diagonal pairs in `Fin 5`. -/
private lemma sum_offDiag_swap (f : Fin 5 → Fin 5 → ℝ) :
    ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, f i j =
    ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, f j i := by
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  rw [(sum_erase_fin5 (f 0)).1, (sum_erase_fin5 (f 1)).2.1, (sum_erase_fin5 (f 2)).2.2.1,
      (sum_erase_fin5 (f 3)).2.2.2.1, (sum_erase_fin5 (f 4)).2.2.2.2]
  rw [(sum_erase_fin5 (fun j => f j 0)).1, (sum_erase_fin5 (fun j => f j 1)).2.1,
      (sum_erase_fin5 (fun j => f j 2)).2.2.1, (sum_erase_fin5 (fun j => f j 3)).2.2.2.1,
      (sum_erase_fin5 (fun j => f j 4)).2.2.2.2]
  ring

/-- General 3D Newtonian virial identity: every 5-body central configuration `(m, r, λ)`
    satisfies `λ * I(r) = U(r)`. -/
theorem virial_identity_3D (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ) (lam : ℝ)
    (hcc : IsCentralConfig3D m r lam) :
    lam * momentOfInertia3D m r = potential3D m r := by
  have hzero :
      ∑ i : Fin 5, m i * ∑ c : Fin 3, (r i c - centerOfMass3D m r c) *
        (newtonAccel3D m r i c + lam * (r i c - centerOfMass3D m r c)) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    have : ∑ c : Fin 3, (r i c - centerOfMass3D m r c) *
        (newtonAccel3D m r i c + lam * (r i c - centerOfMass3D m r c)) = 0 := by
      apply Finset.sum_eq_zero; intro c _
      rw [hcc.2 i c, mul_zero]
    rw [this, mul_zero]
  have hsplit :
      ∑ i : Fin 5, m i * ∑ c : Fin 3, (r i c - centerOfMass3D m r c) *
        (newtonAccel3D m r i c + lam * (r i c - centerOfMass3D m r c)) =
      (∑ i : Fin 5, m i * ∑ c : Fin 3, (r i c - centerOfMass3D m r c) * newtonAccel3D m r i c) +
      lam * momentOfInertia3D m r := by
    unfold momentOfInertia3D
    have hstep : ∀ i : Fin 5,
        m i * ∑ c : Fin 3, (r i c - centerOfMass3D m r c) *
          (newtonAccel3D m r i c + lam * (r i c - centerOfMass3D m r c)) =
        m i * (∑ c : Fin 3, (r i c - centerOfMass3D m r c) * newtonAccel3D m r i c) +
        lam * (m i * ∑ c : Fin 3, (r i c - centerOfMass3D m r c) ^ 2) := by
      intro i
      have : ∀ c : Fin 3, (r i c - centerOfMass3D m r c) *
          (newtonAccel3D m r i c + lam * (r i c - centerOfMass3D m r c)) =
          (r i c - centerOfMass3D m r c) * newtonAccel3D m r i c +
          lam * (r i c - centerOfMass3D m r c) ^ 2 := fun c => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Evaluate the force virial sum `T = ∑_i m_i ⟨r_i - r_cm, F_i(r)⟩ = -U(r)`
  have hT_eq :
      ∑ i : Fin 5, m i * ∑ c : Fin 3, (r i c - centerOfMass3D m r c) * newtonAccel3D m r i c =
      -potential3D m r := by
    -- First show the `r_cm` contribution vanishes by antisymmetry in `(i, j)`
    have hcm_zero : ∀ c : Fin 3,
        ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
          m i * m j * (r j c - r i c) / dist3D (r j) (r i) ^ 3 = 0 := by
      intro c
      have hswap := sum_offDiag_swap (fun i j => m i * m j * (r j c - r i c) / dist3D (r j) (r i) ^ 3)
      have hneg : ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
          m j * m i * (r i c - r j c) / dist3D (r i) (r j) ^ 3 =
          -(∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
            m i * m j * (r j c - r i c) / dist3D (r j) (r i) ^ 3) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [dist3D_comm (r i) (r j)]
        ring
      linarith
    -- Rewrite the virial sum as an off-diagonal double sum
    have hvir_rewrite :
        ∑ i : Fin 5, m i * ∑ c : Fin 3, (r i c - centerOfMass3D m r c) * newtonAccel3D m r i c =
        ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
          m i * m j * (∑ c : Fin 3, r i c * (r j c - r i c)) / dist3D (r j) (r i) ^ 3 := by
      have hsub : ∀ i : Fin 5,
          m i * ∑ c : Fin 3, (r i c - centerOfMass3D m r c) * newtonAccel3D m r i c =
          (∑ c : Fin 3, m i * r i c * newtonAccel3D m r i c) -
          (∑ c : Fin 3, centerOfMass3D m r c * (m i * newtonAccel3D m r i c)) := by
        intro i
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro c _; ring
      simp_rw [hsub, Finset.sum_sub_distrib]
      have hpart2 : ∑ i : Fin 5, ∑ c : Fin 3, centerOfMass3D m r c * (m i * newtonAccel3D m r i c) = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro c _
        rw [← Finset.mul_sum]
        have : ∑ i : Fin 5, m i * newtonAccel3D m r i c = 0 := by
          unfold newtonAccel3D
          simp_rw [Finset.mul_sum]
          have hrew : ∀ i : Fin 5, ∀ j ∈ Finset.univ.erase i,
              m i * (m j * (r j c - r i c) / dist3D (r j) (r i) ^ 3) =
              m i * m j * (r j c - r i c) / dist3D (r j) (r i) ^ 3 := fun _ _ _ => by ring
          calc ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, m i * (m j * (r j c - r i c) / dist3D (r j) (r i) ^ 3)
              = ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, m i * m j * (r j c - r i c) / dist3D (r j) (r i) ^ 3 :=
                Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (hrew i))
            _ = 0 := hcm_zero c
        rw [this, mul_zero]
      rw [hpart2, sub_zero]
      apply Finset.sum_congr rfl; intro i _
      unfold newtonAccel3D
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro c _
      ring
    rw [hvir_rewrite]
    -- Symmetrize `(i, j) ↔ (j, i)`
    have hswap := sum_offDiag_swap (fun i j =>
      m i * m j * (∑ c : Fin 3, r i c * (r j c - r i c)) / dist3D (r j) (r i) ^ 3)
    have hdouble :
        2 * (∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
          m i * m j * (∑ c : Fin 3, r i c * (r j c - r i c)) / dist3D (r j) (r i) ^ 3) =
        -(∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, m i * m j / dist3D (r i) (r j)) := by
      have hadd :
          (∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
            m i * m j * (∑ c : Fin 3, r i c * (r j c - r i c)) / dist3D (r j) (r i) ^ 3) +
          (∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
            m j * m i * (∑ c : Fin 3, r j c * (r i c - r j c)) / dist3D (r i) (r j) ^ 3) =
          -(∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, m i * m j / dist3D (r i) (r j)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro j hj
        have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
        have hd_pos : 0 < dist3D (r i) (r j) := hcc.1 i j hij
        have hd_ne : dist3D (r i) (r j) ≠ 0 := ne_of_gt hd_pos
        rw [dist3D_comm (r j) (r i)]
        have hdot : (∑ c : Fin 3, r i c * (r j c - r i c)) + (∑ c : Fin 3, r j c * (r i c - r j c)) =
            -(dist3D (r i) (r j) ^ 2) := by
          rw [dist3D_sq, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro c _; ring
        calc m i * m j * (∑ c : Fin 3, r i c * (r j c - r i c)) / dist3D (r i) (r j) ^ 3 +
              m j * m i * (∑ c : Fin 3, r j c * (r i c - r j c)) / dist3D (r i) (r j) ^ 3
            = m i * m j * ((∑ c : Fin 3, r i c * (r j c - r i c)) +
                (∑ c : Fin 3, r j c * (r i c - r j c))) / dist3D (r i) (r j) ^ 3 := by ring
          _ = m i * m j * (-(dist3D (r i) (r j) ^ 2)) / dist3D (r i) (r j) ^ 3 := by rw [hdot]
          _ = -(m i * m j / dist3D (r i) (r j)) := by field_simp [hd_ne]
      linarith
    unfold potential3D
    linarith
  linarith

/-! ## Section 3: Exact Bridge from $C_{2v}$ Parameterization to the 15 Raw Newtonian Equations -/

/-- The 5-body mass vector `(m1, m1, m2, m2, m5)` as `Fin 5 → ℝ`. -/
@[expose] def c2vMasses (m1 m2 m5 : ℝ) : Fin 5 → ℝ :=
  ![m1, m1, m2, m2, m5]

/-- The raw 3D positions of a $C_{2v}$-symmetric 5-body configuration:
    `q₀ = (x, 0, z1)`, `q₁ = (-x, 0, z1)`, `q₂ = (0, y, z2)`, `q₃ = (0, -y, z2)`, `q₄ = (0, 0, 0)`. -/
@[expose] def c2vCoords (x y z1 z2 : ℝ) : Fin 5 → Fin 3 → ℝ :=
  ![ ![x, 0, z1], ![-x, 0, z1], ![0, y, z2], ![0, -y, z2], ![0, 0, 0] ]

/-- Raw 3D position tuple `Fin 5 → Fin 3 → ℝ` associated to any `C2vCentralConfig`. -/
@[expose] def c2vPositions {m1 m2 m5 : ℝ} (cfg : C2vCentralConfig m1 m2 m5) : Fin 5 → Fin 3 → ℝ :=
  c2vCoords cfg.x cfg.y cfg.z1 cfg.z2

lemma totalMass_c2v (m1 m2 m5 : ℝ) :
    totalMass (c2vMasses m1 m2 m5) = 2 * m1 + 2 * m2 + m5 := by
  unfold totalMass c2vMasses
  rw [Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma centerOfMass3D_c2v (m1 m2 m5 x y z1 z2 : ℝ) :
    centerOfMass3D (c2vMasses m1 m2 m5) (c2vCoords x y z1 z2) 0 = 0 ∧
    centerOfMass3D (c2vMasses m1 m2 m5) (c2vCoords x y z1 z2) 1 = 0 ∧
    centerOfMass3D (c2vMasses m1 m2 m5) (c2vCoords x y z1 z2) 2 =
      (2 * m1 * z1 + 2 * m2 * z2) / (2 * m1 + 2 * m2 + m5) := by
  unfold centerOfMass3D
  rw [totalMass_c2v]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [Fin.sum_univ_five]
    simp only [c2vMasses, c2vCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Helper computing all pairwise Euclidean distances of `c2vCoords x y z1 z2` in terms of
    `(a, b, c, d, e)`. -/
lemma c2vCoords_distances {x y z1 z2 a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (h_a : a = 2 * x) (h_b : b = 2 * y)
    (h_c : c ^ 2 = x ^ 2 + z1 ^ 2) (h_d : d ^ 2 = y ^ 2 + z2 ^ 2)
    (h_e : e ^ 2 = x ^ 2 + y ^ 2 + (z1 - z2) ^ 2) :
    let r := c2vCoords x y z1 z2
    dist3D (r 0) (r 1) = a ∧ dist3D (r 1) (r 0) = a ∧
    dist3D (r 2) (r 3) = b ∧ dist3D (r 3) (r 2) = b ∧
    dist3D (r 0) (r 4) = c ∧ dist3D (r 4) (r 0) = c ∧
    dist3D (r 1) (r 4) = c ∧ dist3D (r 4) (r 1) = c ∧
    dist3D (r 2) (r 4) = d ∧ dist3D (r 4) (r 2) = d ∧
    dist3D (r 3) (r 4) = d ∧ dist3D (r 4) (r 3) = d ∧
    dist3D (r 0) (r 2) = e ∧ dist3D (r 2) (r 0) = e ∧
    dist3D (r 0) (r 3) = e ∧ dist3D (r 3) (r 0) = e ∧
    dist3D (r 1) (r 2) = e ∧ dist3D (r 2) (r 1) = e ∧
    dist3D (r 1) (r 3) = e ∧ dist3D (r 3) (r 1) = e := by
  intro r
  have d01 : dist3D (r 0) (r 1) = a := dist3D_eq_of_sq ha (by
    dsimp only [r, c2vCoords]; simp [Matrix.cons_val]; rw [h_a]; ring)
  have d23 : dist3D (r 2) (r 3) = b := dist3D_eq_of_sq hb (by
    dsimp only [r, c2vCoords]; simp [Matrix.cons_val]; rw [h_b]; ring)
  have d04 : dist3D (r 0) (r 4) = c := dist3D_eq_of_sq hc (by
    dsimp only [r, c2vCoords]; simp [Matrix.cons_val]; linarith)
  have d14 : dist3D (r 1) (r 4) = c := dist3D_eq_of_sq hc (by
    dsimp only [r, c2vCoords]; simp [Matrix.cons_val]; linarith)
  have d24 : dist3D (r 2) (r 4) = d := dist3D_eq_of_sq hd (by
    dsimp only [r, c2vCoords]; simp [Matrix.cons_val]; linarith)
  have d34 : dist3D (r 3) (r 4) = d := dist3D_eq_of_sq hd (by
    dsimp only [r, c2vCoords]; simp [Matrix.cons_val]; linarith)
  have d02 : dist3D (r 0) (r 2) = e := dist3D_eq_of_sq he (by
    dsimp only [r, c2vCoords]; simp [Matrix.cons_val]; linarith)
  have d03 : dist3D (r 0) (r 3) = e := dist3D_eq_of_sq he (by
    dsimp only [r, c2vCoords]; simp [Matrix.cons_val]; linarith)
  have d12 : dist3D (r 1) (r 2) = e := dist3D_eq_of_sq he (by
    dsimp only [r, c2vCoords]; simp [Matrix.cons_val]; linarith)
  have d13 : dist3D (r 1) (r 3) = e := dist3D_eq_of_sq he (by
    dsimp only [r, c2vCoords]; simp [Matrix.cons_val]; linarith)
  exact ⟨d01, by rw [dist3D_comm, d01],
         d23, by rw [dist3D_comm, d23],
         d04, by rw [dist3D_comm, d04],
         d14, by rw [dist3D_comm, d14],
         d24, by rw [dist3D_comm, d24],
         d34, by rw [dist3D_comm, d34],
         d02, by rw [dist3D_comm, d02],
         d03, by rw [dist3D_comm, d03],
         d12, by rw [dist3D_comm, d12],
         d13, by rw [dist3D_comm, d13]⟩

/-- **EXACT 15-EQUATION ↔ 5-EQUATION EQUIVALENCE THEOREM**:
    For any positive masses `(m1, m1, m2, m2, m5)` and any $C_{2v}$ configuration
    `r = c2vCoords x y z1 z2` with `x > 0, y > 0` and exact mutual distances `(a, b, c, d, e) > 0`,
    all 15 raw 3D Newtonian central-configuration equations (`IsCentralConfig3D`) with multiplier
    `λ = M = 2 m1 + 2 m2 + m5` hold **if and only if** the 5 reduced equations of
    `C2vCentralConfig` hold! -/
theorem raw_15D_iff_reduced_5eq {m1 m2 m5 x y z1 z2 a b c d e : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (h_a : a = 2 * x) (h_b : b = 2 * y)
    (h_c : c ^ 2 = x ^ 2 + z1 ^ 2) (h_d : d ^ 2 = y ^ 2 + z2 ^ 2)
    (h_e : e ^ 2 = x ^ 2 + y ^ 2 + (z1 - z2) ^ 2) :
    IsCentralConfig3D (c2vMasses m1 m2 m5) (c2vCoords x y z1 z2) (2 * m1 + 2 * m2 + m5) ↔
      (2 * m1 / a ^ 3 + 2 * m2 / e ^ 3 + m5 / c ^ 3 = 2 * m1 + 2 * m2 + m5) ∧
      (2 * m1 / e ^ 3 + 2 * m2 / b ^ 3 + m5 / d ^ 3 = 2 * m1 + 2 * m2 + m5) ∧
      (2 * m1 * z1 / c ^ 3 + 2 * m2 * z2 / d ^ 3 = 2 * m1 * z1 + 2 * m2 * z2) ∧
      (2 * m2 * (z2 - z1) / e ^ 3 - m5 * z1 / c ^ 3 = -(2 * m2 + m5) * z1 + 2 * m2 * z2) ∧
      (2 * m1 * (z1 - z2) / e ^ 3 - m5 * z2 / d ^ 3 = -(2 * m1 + m5) * z2 + 2 * m1 * z1) := by
  set m := c2vMasses m1 m2 m5
  set r := c2vCoords x y z1 z2
  set M := 2 * m1 + 2 * m2 + m5
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have ⟨d01, d10, d23, d32, d04, d40, d14, d41, d24, d42, d34, d43,
        d02, d20, d03, d30, d12, d21, d13, d31⟩ :=
    c2vCoords_distances ha hb hc hd he h_a h_b h_c h_d h_e
  have ⟨hcm0, hcm1, hcm2⟩ := centerOfMass3D_c2v m1 m2 m5 x y z1 z2
  have hnocoll : ∀ i j : Fin 5, i ≠ j → 0 < dist3D (r i) (r j) := by
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => exact absurd rfl hij
    | 0, 1 => rw [d01]; exact ha
    | 1, 0 => rw [d10]; exact ha
    | 2, 3 => rw [d23]; exact hb
    | 3, 2 => rw [d32]; exact hb
    | 0, 4 => rw [d04]; exact hc
    | 4, 0 => rw [d40]; exact hc
    | 1, 4 => rw [d14]; exact hc
    | 4, 1 => rw [d41]; exact hc
    | 2, 4 => rw [d24]; exact hd
    | 4, 2 => rw [d42]; exact hd
    | 3, 4 => rw [d34]; exact hd
    | 4, 3 => rw [d43]; exact hd
    | 0, 2 => rw [d02]; exact he
    | 2, 0 => rw [d20]; exact he
    | 0, 3 => rw [d03]; exact he
    | 3, 0 => rw [d30]; exact he
    | 1, 2 => rw [d12]; exact he
    | 2, 1 => rw [d21]; exact he
    | 1, 3 => rw [d13]; exact he
    | 3, 1 => rw [d31]; exact he
  -- Explicit formula for every one of the 15 raw Newtonian residuals
  have heq00 : newtonAccel3D m r 0 0 + M * (r 0 0 - centerOfMass3D m r 0) =
      x * (M - (2 * m1 / a ^ 3 + 2 * m2 / e ^ 3 + m5 / c ^ 3)) := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).1, d10, d20, d30, d40, hcm0]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have heq01 : newtonAccel3D m r 0 1 + M * (r 0 1 - centerOfMass3D m r 1) = 0 := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).1, d10, d20, d30, d40, hcm1]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have heq02 : newtonAccel3D m r 0 2 + M * (r 0 2 - centerOfMass3D m r 2) =
      (2 * m2 * (z2 - z1) / e ^ 3 - m5 * z1 / c ^ 3) - (-(2 * m2 + m5) * z1 + 2 * m2 * z2) := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).1, d10, d20, d30, d40, hcm2]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hM_mul : M * (z1 - (2 * m1 * z1 + 2 * m2 * z2) / M) = (2 * m2 + m5) * z1 - 2 * m2 * z2 := by
      dsimp only [M] at hM_ne ⊢
      field_simp [hM_ne]; ring
    rw [show 2 * m1 + 2 * m2 + m5 = M from rfl, hM_mul]
    ring
  have heq10 : newtonAccel3D m r 1 0 + M * (r 1 0 - centerOfMass3D m r 0) =
      -x * (M - (2 * m1 / a ^ 3 + 2 * m2 / e ^ 3 + m5 / c ^ 3)) := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).2.1, d01, d21, d31, d41, hcm0]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have heq11 : newtonAccel3D m r 1 1 + M * (r 1 1 - centerOfMass3D m r 1) = 0 := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).2.1, d01, d21, d31, d41, hcm1]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have heq12 : newtonAccel3D m r 1 2 + M * (r 1 2 - centerOfMass3D m r 2) =
      (2 * m2 * (z2 - z1) / e ^ 3 - m5 * z1 / c ^ 3) - (-(2 * m2 + m5) * z1 + 2 * m2 * z2) := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).2.1, d01, d21, d31, d41, hcm2]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hM_mul : M * (z1 - (2 * m1 * z1 + 2 * m2 * z2) / M) = (2 * m2 + m5) * z1 - 2 * m2 * z2 := by
      dsimp only [M] at hM_ne ⊢
      field_simp [hM_ne]; ring
    rw [show 2 * m1 + 2 * m2 + m5 = M from rfl, hM_mul]
    ring
  have heq20 : newtonAccel3D m r 2 0 + M * (r 2 0 - centerOfMass3D m r 0) = 0 := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).2.2.1, d02, d12, d32, d42, hcm0]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have heq21 : newtonAccel3D m r 2 1 + M * (r 2 1 - centerOfMass3D m r 1) =
      y * (M - (2 * m1 / e ^ 3 + 2 * m2 / b ^ 3 + m5 / d ^ 3)) := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).2.2.1, d02, d12, d32, d42, hcm1]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have heq22 : newtonAccel3D m r 2 2 + M * (r 2 2 - centerOfMass3D m r 2) =
      (2 * m1 * (z1 - z2) / e ^ 3 - m5 * z2 / d ^ 3) - (-(2 * m1 + m5) * z2 + 2 * m1 * z1) := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).2.2.1, d02, d12, d32, d42, hcm2]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hM_mul : M * (z2 - (2 * m1 * z1 + 2 * m2 * z2) / M) = (2 * m1 + m5) * z2 - 2 * m1 * z1 := by
      dsimp only [M] at hM_ne ⊢
      field_simp [hM_ne]; ring
    rw [show 2 * m1 + 2 * m2 + m5 = M from rfl, hM_mul]
    ring
  have heq30 : newtonAccel3D m r 3 0 + M * (r 3 0 - centerOfMass3D m r 0) = 0 := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).2.2.2.1, d03, d13, d23, d43, hcm0]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have heq31 : newtonAccel3D m r 3 1 + M * (r 3 1 - centerOfMass3D m r 1) =
      -y * (M - (2 * m1 / e ^ 3 + 2 * m2 / b ^ 3 + m5 / d ^ 3)) := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).2.2.2.1, d03, d13, d23, d43, hcm1]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have heq32 : newtonAccel3D m r 3 2 + M * (r 3 2 - centerOfMass3D m r 2) =
      (2 * m1 * (z1 - z2) / e ^ 3 - m5 * z2 / d ^ 3) - (-(2 * m1 + m5) * z2 + 2 * m1 * z1) := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).2.2.2.1, d03, d13, d23, d43, hcm2]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hM_mul : M * (z2 - (2 * m1 * z1 + 2 * m2 * z2) / M) = (2 * m1 + m5) * z2 - 2 * m1 * z1 := by
      dsimp only [M] at hM_ne ⊢
      field_simp [hM_ne]; ring
    rw [show 2 * m1 + 2 * m2 + m5 = M from rfl, hM_mul]
    ring
  have heq40 : newtonAccel3D m r 4 0 + M * (r 4 0 - centerOfMass3D m r 0) = 0 := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).2.2.2.2, d04, d14, d24, d34, hcm0]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have heq41 : newtonAccel3D m r 4 1 + M * (r 4 1 - centerOfMass3D m r 1) = 0 := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).2.2.2.2, d04, d14, d24, d34, hcm1]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have heq42 : newtonAccel3D m r 4 2 + M * (r 4 2 - centerOfMass3D m r 2) =
      (2 * m1 * z1 / c ^ 3 + 2 * m2 * z2 / d ^ 3) - (2 * m1 * z1 + 2 * m2 * z2) := by
    unfold newtonAccel3D
    rw [(sum_erase_fin5 _).2.2.2.2, d04, d14, d24, d34, hcm2]
    dsimp only [m, r, c2vMasses, c2vCoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hM_mul : M * (0 - (2 * m1 * z1 + 2 * m2 * z2) / M) = -(2 * m1 * z1 + 2 * m2 * z2) := by
      dsimp only [M] at hM_ne ⊢
      field_simp [hM_ne]; ring
    rw [show 2 * m1 + 2 * m2 + m5 = M from rfl, hM_mul]
    ring
  constructor
  · rintro ⟨_, h15⟩
    have h00 := h15 0 0; rw [heq00] at h00
    have h21 := h15 2 1; rw [heq21] at h21
    have h42 := h15 4 2; rw [heq42] at h42
    have h02 := h15 0 2; rw [heq02] at h02
    have h22 := h15 2 2; rw [heq22] at h22
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := (mul_eq_zero.mp h00).resolve_left (ne_of_gt hx); linarith
    · have := (mul_eq_zero.mp h21).resolve_left (ne_of_gt hy); linarith
    · linarith
    · linarith
    · linarith
  · rintro ⟨hfx1, hfy3, hfz5, hfz1, hfz3⟩
    refine ⟨hnocoll, ?_⟩
    intro i comp
    match i, comp with
    | 0, 0 => rw [heq00, hfx1]; ring
    | 0, 1 => exact heq01
    | 0, 2 => rw [heq02, hfz1]; ring
    | 1, 0 => rw [heq10, hfx1]; ring
    | 1, 1 => exact heq11
    | 1, 2 => rw [heq12, hfz1]; ring
    | 2, 0 => exact heq20
    | 2, 1 => rw [heq21, hfy3]; ring
    | 2, 2 => rw [heq22, hfz3]; ring
    | 3, 0 => exact heq30
    | 3, 1 => rw [heq31, hfy3]; ring
    | 3, 2 => rw [heq32, hfz3]; ring
    | 4, 0 => exact heq40
    | 4, 1 => exact heq41
    | 4, 2 => rw [heq42, hfz5]; ring

/-- Strict 3D non-coplanarity of `c2vCoords x y z1 z2` whenever `x > 0`, `y > 0`, and
    `z1 ≠ 0` or `z2 ≠ 0`. -/
theorem c2vCoords_nonCoplanar {x y z1 z2 : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h3d : z1 ≠ 0 ∨ z2 ≠ 0) : IsNonCoplanar3D (c2vCoords x y z1 z2) := by
  rintro ⟨nx, ny, nz, d, hne, hall⟩
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  have h3 := hall 3
  have h4 := hall 4
  dsimp only [c2vCoords] at h0 h1 h2 h3 h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  have hd0 : d = 0 := by linarith
  rw [hd0] at h0 h1 h2 h3
  have hnx : nx = 0 := by nlinarith
  have hny : ny = 0 := by nlinarith
  have hnz : nz = 0 := by
    rcases h3d with hz1 | hz2
    · have : nz * z1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hz1
    · have : nz * z2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hz2
  rcases hne with h | h | h
  · exact h hnx
  · exact h hny
  · exact h hnz

/-- **MAIN RAW 15-EQUATION BRIDGE THEOREM**:
    Every `C2vCentralConfig m1 m2 m5` (for arbitrary positive masses `m1, m2, m5 > 0`)
    directly gives a raw 5-body position tuple `r = c2vPositions cfg : Fin 5 → Fin 3 → ℝ`
    satisfying all 15 raw 3D Newtonian central-configuration equations (`IsCentralConfig3D`)
    with multiplier `λ = 2 m1 + 2 m2 + m5` and strict 3D non-coplanarity (`IsNonCoplanar3D`). -/
theorem c2v_to_raw_15D_central_config {m1 m2 m5 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (cfg : C2vCentralConfig m1 m2 m5) :
    IsCentralConfig3D (c2vMasses m1 m2 m5) (c2vPositions cfg) (2 * m1 + 2 * m2 + m5) ∧
    IsNonCoplanar3D (c2vPositions cfg) := by
  refine ⟨?_, c2vCoords_nonCoplanar cfg.hx cfg.hy cfg.h3d⟩
  exact (raw_15D_iff_reduced_5eq hm1 hm2 hm5 cfg.hx cfg.hy
    cfg.ha cfg.hb cfg.hc cfg.hd cfg.he cfg.h_a cfg.h_b cfg.h_c cfg.h_d cfg.h_e).mpr
    ⟨cfg.h_fx1, cfg.h_fy3, cfg.h_fz5, cfg.h_fz1, cfg.h_fz3⟩

/-- **DIRECT DZIOBEK ZERO → RAW 15-EQUATION 3D NEWTON BRIDGE**:
    Every real zero `(u, v) ∈ D⁺ ∪ D⁻` of `(F1, F2) = (0, 0)` for arbitrary positive masses
    `(m1, m2, m5) ∈ ℝ_{>0}³` yields raw 3D positions `r : Fin 5 → Fin 3 → ℝ` satisfying
    all 15 raw 3D Newtonian central-configuration equations and strict 3D non-coplanarity. -/
theorem dziobek_zero_to_raw_15D {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus m1 m2 m5)
    (hF1 : F1 m1 m2 m5 u v = 0) (hF2 : F2 m1 m2 m5 u v = 0) :
    ∃ r : Fin 5 → Fin 3 → ℝ,
      IsCentralConfig3D (c2vMasses m1 m2 m5) r (2 * m1 + 2 * m2 + m5) ∧
      IsNonCoplanar3D r := by
  let cfg := dziobek_zero_to_newtonian hm1 hm2 hm5 hdom hF1 hF2
  exact ⟨c2vPositions cfg, c2v_to_raw_15D_central_config hm1 hm2 hm5 cfg⟩

/-! ## Section 4: Direct Instantiation on the 6 Certified Asymmetric & Symmetric Configurations -/

/-- Helper: if two central configurations with the SAME positive mass vector `m` and the SAME
    positive multiplier `λ` are related by a similarity of scale `s > 0` and a mass-preserving
    permutation `σ`, then `s = 1` (by the virial + Lagrange identities). -/
theorem similarity_scale_eq_one {m : Fin 5 → ℝ} {r1 r2 : Fin 5 → Fin 3 → ℝ} {lam s : ℝ}
    (hm : ∀ i : Fin 5, 0 < m i) (hlam : 0 < lam) (hs : 0 < s)
    (hcc1 : IsCentralConfig3D m r1 lam) (hcc2 : IsCentralConfig3D m r2 lam)
    (σ : Equiv.Perm (Fin 5)) (hperm : ∀ i : Fin 5, m (σ i) = m i)
    (hsim : ∀ i j : Fin 5, dist3D (r1 (σ i)) (r1 (σ j)) = s * dist3D (r2 i) (r2 j)) :
    s = 1 := by
  have hM_pos : 0 < totalMass m := by
    unfold totalMass; rw [Fin.sum_univ_five]
    have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4
    linarith
  have hM_ne : totalMass m ≠ 0 := ne_of_gt hM_pos
  have hI_scale : momentOfInertia3D m r1 = s ^ 2 * momentOfInertia3D m r2 := by
    have hL1 := lagrange_inertia_identity m r1 hM_ne
    have hL2 := lagrange_inertia_identity m r2 hM_ne
    have hsum : ∑ i : Fin 5, ∑ j : Fin 5, m i * m j * dist3D (r1 i) (r1 j) ^ 2 =
        s ^ 2 * ∑ i : Fin 5, ∑ j : Fin 5, m i * m j * dist3D (r2 i) (r2 j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Equiv.sum_comp σ (fun i => ∑ j : Fin 5, m i * m j * dist3D (r1 i) (r1 j) ^ 2) |>.symm.trans ?_
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      refine Equiv.sum_comp σ (fun j => m (σ i) * m j * dist3D (r1 (σ i)) (r1 j) ^ 2) |>.symm.trans ?_
      apply Finset.sum_congr rfl; intro j _
      rw [hperm i, hperm j, hsim i j]
      ring
    have h2M : 2 * totalMass m ≠ 0 := mul_ne_zero two_ne_zero hM_ne
    apply mul_left_cancel₀ h2M
    calc 2 * totalMass m * momentOfInertia3D m r1
        = ∑ i : Fin 5, ∑ j : Fin 5, m i * m j * dist3D (r1 i) (r1 j) ^ 2 := hL1
      _ = s ^ 2 * ∑ i : Fin 5, ∑ j : Fin 5, m i * m j * dist3D (r2 i) (r2 j) ^ 2 := hsum
      _ = s ^ 2 * (2 * totalMass m * momentOfInertia3D m r2) := by rw [← hL2]
      _ = 2 * totalMass m * (s ^ 2 * momentOfInertia3D m r2) := by ring
  have hU_scale : s * potential3D m r1 = potential3D m r2 := by
    unfold potential3D
    have hsum : s * ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, m i * m j / dist3D (r1 i) (r1 j) =
        ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, m i * m j / dist3D (r2 i) (r2 j) := by
      rw [Finset.mul_sum]
      refine (Equiv.sum_comp σ (fun i => s * ∑ j ∈ Finset.univ.erase i,
          m i * m j / dist3D (r1 i) (r1 j))).symm.trans ?_
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => σ.symm j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        intro heq
        apply hj
        have := congr_arg σ heq
        simpa using this
      · intro j1 _ j2 _ h
        exact σ.symm.injective h
      · intro j hj
        refine ⟨σ j, ?_, by simp⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        exact fun h => hj (σ.injective h)
      · intro j hj
        have hij : σ.symm j ≠ i := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          intro heq; apply hj; have := congr_arg σ heq; simpa using this
        have hdj_pos : 0 < dist3D (r2 i) (r2 (σ.symm j)) := hcc2.1 i (σ.symm j) (Ne.symm hij)
        have hrew : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
        conv_lhs => rw [hrew, hperm i, hperm (σ.symm j), hsim i (σ.symm j)]
        have hs_ne : s ≠ 0 := ne_of_gt hs
        have hd_ne : dist3D (r2 i) (r2 (σ.symm j)) ≠ 0 := ne_of_gt hdj_pos
        field_simp [hs_ne, hd_ne]
    linarith
  have hI2_pos : 0 < momentOfInertia3D m r2 := by
    have hL2 := lagrange_inertia_identity m r2 hM_ne
    have hterm : 0 < m 0 * m 1 * dist3D (r2 0) (r2 1) ^ 2 := by
      have hm0 := hm 0; have hm1 := hm 1
      have hd01 := hcc2.1 0 1 (by decide)
      positivity
    have hge : m 0 * m 1 * dist3D (r2 0) (r2 1) ^ 2 ≤
        ∑ i : Fin 5, ∑ j : Fin 5, m i * m j * dist3D (r2 i) (r2 j) ^ 2 := by
      have hnonneg : ∀ i j : Fin 5, 0 ≤ m i * m j * dist3D (r2 i) (r2 j) ^ 2 := fun i j => by
        have := le_of_lt (hm i); have := le_of_lt (hm j); positivity
      have hinner : m 0 * m 1 * dist3D (r2 0) (r2 1) ^ 2 ≤
          ∑ j : Fin 5, m 0 * m j * dist3D (r2 0) (r2 j) ^ 2 :=
        Finset.single_le_sum (fun j _ => hnonneg 0 j) (Finset.mem_univ 1)
      have houter : (∑ j : Fin 5, m 0 * m j * dist3D (r2 0) (r2 j) ^ 2) ≤
          ∑ i : Fin 5, ∑ j : Fin 5, m i * m j * dist3D (r2 i) (r2 j) ^ 2 :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hnonneg i j)) (Finset.mem_univ 0)
      linarith
    nlinarith
  have hV1 := virial_identity_3D m r1 lam hcc1
  have hV2 := virial_identity_3D m r2 lam hcc2
  have hs3 : s ^ 3 = 1 := by
    have h1 : s ^ 3 * (lam * momentOfInertia3D m r2) = lam * momentOfInertia3D m r2 := by
      calc s ^ 3 * (lam * momentOfInertia3D m r2)
          = s * (lam * (s ^ 2 * momentOfInertia3D m r2)) := by ring
        _ = s * (lam * momentOfInertia3D m r1) := by rw [← hI_scale]
        _ = s * potential3D m r1 := by rw [hV1]
        _ = potential3D m r2 := hU_scale
        _ = lam * momentOfInertia3D m r2 := hV2.symm
    have hpos : 0 < lam * momentOfInertia3D m r2 := mul_pos hlam hI2_pos
    nlinarith
  exact eq_of_cube_eq hs (by norm_num) (by linarith)

/-- **HEADLINE RAW 15-EQUATION THEOREM AT `(20, 20, 19, 19, 1)`**:
    There exist **6 raw 3D 5-body position tuples** `rs : Fin 6 → (Fin 5 → Fin 3 → ℝ)` at
    masses `(20, 20, 19, 19, 1)` such that:
    1. Every `rs k` satisfies **all 15 raw 3D Newtonian central-configuration equations**
       `F_i(r)_c + 79 (r_i - r_cm)_c = 0` (`∀ i : Fin 5, ∀ c : Fin 3`) and is collision-free;
    2. Every `rs k` is **strictly 3D non-coplanar** (no affine plane contains all 5 bodies);
    3. All 6 configurations are **pairwise non-similar modulo all of
       `ℝ_{>0} × O(3) ⋉ ℝ³` and all mass-preserving permutations** of the 5 bodies! -/
theorem six_asymmetric_raw_15D_central_configurations :
    ∃ rs : Fin 6 → (Fin 5 → Fin 3 → ℝ),
      (∀ k : Fin 6, IsCentralConfig3D (c2vMasses 20 19 1) (rs k) 79) ∧
      (∀ k : Fin 6, IsNonCoplanar3D (rs k)) ∧
      (∀ k1 k2 : Fin 6, k1 ≠ k2 →
        ¬ ∃ (s : ℝ) (σ : Equiv.Perm (Fin 5)),
          0 < s ∧
          (∀ i : Fin 5, c2vMasses 20 19 1 (σ i) = c2vMasses 20 19 1 i) ∧
          (∀ i j : Fin 5, dist3D (rs k1 (σ i)) (rs k1 (σ j)) = s * dist3D (rs k2 i) (rs k2 j))) := by
  obtain ⟨cfgs, hdist⟩ := six_asymmetric_nonisometric_3D_C2v_central_configurations
  let rs : Fin 6 → (Fin 5 → Fin 3 → ℝ) := fun k => c2vPositions (cfgs k)
  have hraw : ∀ k : Fin 6,
      IsCentralConfig3D (c2vMasses 20 19 1) (rs k) 79 ∧ IsNonCoplanar3D (rs k) := by
    intro k
    have h := c2v_to_raw_15D_central_config (by norm_num : (0 : ℝ) < 20)
      (by norm_num : (0 : ℝ) < 19) (by norm_num : (0 : ℝ) < 1) (cfgs k)
    simpa [rs, show (2 : ℝ) * 20 + 2 * 19 + 1 = 79 by norm_num] using h
  refine ⟨rs, fun k => (hraw k).1, fun k => (hraw k).2, ?_⟩
  intro k1 k2 hne ⟨s, σ, hs_pos, hperm, hsim⟩
  have hm_pos : ∀ i : Fin 5, 0 < c2vMasses 20 19 1 i := by
    intro i; fin_cases i <;> simp [c2vMasses]
  have hs1 : s = 1 :=
    similarity_scale_eq_one hm_pos (by norm_num : (0 : ℝ) < 79) hs_pos
      (hraw k1).1 (hraw k2).1 σ hperm hsim
  -- Any mass-preserving permutation of `(20, 20, 19, 19, 1)` maps `{0, 1}` onto `{0, 1}`
  have hσ0 : σ 0 = 0 ∨ σ 0 = 1 := by
    have h0 := hperm 0
    simp only [c2vMasses, Matrix.cons_val_zero] at h0
    match h : σ 0 with
    | 0 => left; rfl
    | 1 => right; rfl
    | 2 => rw [h] at h0; simp [Matrix.cons_val] at h0
    | 3 => rw [h] at h0; simp [Matrix.cons_val] at h0
    | 4 => rw [h] at h0; simp [Matrix.cons_val] at h0
  have hσ1 : σ 1 = 0 ∨ σ 1 = 1 := by
    have h1 := hperm 1
    simp only [c2vMasses, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    match h : σ 1 with
    | 0 => left; rfl
    | 1 => right; rfl
    | 2 => rw [h] at h1; simp [Matrix.cons_val] at h1
    | 3 => rw [h] at h1; simp [Matrix.cons_val] at h1
    | 4 => rw [h] at h1; simp [Matrix.cons_val] at h1
  have hσ01_ne : σ 0 ≠ σ 1 := fun h => by
    have : (0 : Fin 5) = 1 := σ.injective h
    exact absurd this (by decide)
  have hd_pair : dist3D (rs k1 (σ 0)) (rs k1 (σ 1)) = dist3D (rs k1 0) (rs k1 1) := by
    rcases hσ0 with h0 | h0 <;> rcases hσ1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hσ01_ne
    · rw [h0, h1]
    · rw [h0, h1, dist3D_comm]
    · exact absurd (h0.trans h1.symm) hσ01_ne
  have ha_eq : ∀ k : Fin 6, dist3D (rs k 0) (rs k 1) = (cfgs k).a := fun k =>
    (c2vCoords_distances (cfgs k).ha (cfgs k).hb (cfgs k).hc (cfgs k).hd (cfgs k).he
      (cfgs k).h_a (cfgs k).h_b (cfgs k).h_c (cfgs k).h_d (cfgs k).h_e).1
  have h01 := hsim 0 1
  rw [hd_pair, ha_eq k1, ha_eq k2, hs1, one_mul] at h01
  exact hdist k1 k2 hne h01

/-- Direct instantiation of the raw 15-equation bridge on the 6 certified labeled $C_{2v}$
    central configurations at `(5, 5, 5, 5, 1)`. -/
theorem six_symmetric_raw_15D_central_configurations :
    ∃ rs : Fin 6 → (Fin 5 → Fin 3 → ℝ),
      (∀ k : Fin 6, IsCentralConfig3D (c2vMasses 5 5 1) (rs k) 21) ∧
      (∀ k : Fin 6, IsNonCoplanar3D (rs k)) ∧
      (∀ k1 k2 : Fin 6, k1 ≠ k2 → dist3D (rs k1 0) (rs k1 1) ≠ dist3D (rs k2 0) (rs k2 1)) := by
  obtain ⟨cfgs, hdist⟩ := six_distinct_3D_C2v_central_configurations
  let rs : Fin 6 → (Fin 5 → Fin 3 → ℝ) := fun k => c2vPositions (cfgs k)
  have hraw : ∀ k : Fin 6,
      IsCentralConfig3D (c2vMasses 5 5 1) (rs k) 21 ∧ IsNonCoplanar3D (rs k) := by
    intro k
    have h := c2v_to_raw_15D_central_config (by norm_num : (0 : ℝ) < 5)
      (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 1) (cfgs k)
    simpa [rs, show (2 : ℝ) * 5 + 2 * 5 + 1 = 21 by norm_num] using h
  refine ⟨rs, fun k => (hraw k).1, fun k => (hraw k).2, ?_⟩
  intro k1 k2 hne
  have ha_eq : ∀ k : Fin 6, dist3D (rs k 0) (rs k 1) = (cfgs k).a := fun k =>
    (c2vCoords_distances (cfgs k).ha (cfgs k).hb (cfgs k).hc (cfgs k).hd (cfgs k).he
      (cfgs k).h_a (cfgs k).h_b (cfgs k).h_c (cfgs k).h_d (cfgs k).h_e).1
  rw [ha_eq k1, ha_eq k2]
  exact hdist k1 k2 hne

end Spatial5C2v
