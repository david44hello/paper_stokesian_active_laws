-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import StokesianActiveLaws.Defs
public import StokesianActiveLaws.LinearAlgebraHelpers
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace StokesianActiveLaws

open scoped RealInnerProductSpace MatrixOrder Topology
open Matrix MeasureTheory Filter Asymptotics

/-!
# Theorem 1: Abstract Hilbert-Space Active-Suspension Bounds, Superfluidity Floor,
Stokes--Carnot Ceiling, and Dilute `25/9` Asymptotics

Partial formalization of Theorem 1 (Parts A--D) of v1; see `CLAIM_MAP.tsv` and each
theorem's doc comment for exact scope and hypotheses.
-/

/-! ## Private Hilbert-Space & Scalar Algebraic Helpers -/

private lemma inner_passiveRefFlow_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (u0 : H) {w : H} (hw : w ∈ W) :
    @inner ℝ H _ (passiveRefFlow W u0) w = 0 := by
  have hmem : passiveRefFlow W u0 ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal u0
  rw [real_inner_comm]
  exact hmem w hw

private lemma passiveRefFlow_sub_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {V_ns V_ref : Submodule ℝ H}
    [V_ns.HasOrthogonalProjection] [V_ref.HasOrthogonalProjection]
    (hle : V_ns ≤ V_ref) (u0 : H) :
    passiveRefFlow V_ns u0 - passiveRefFlow V_ref u0 ∈ V_ref := by
  have heq : passiveRefFlow V_ns u0 - passiveRefFlow V_ref u0 =
      (V_ref.starProjection u0 : H) - (V_ns.starProjection u0 : H) := by
    simp only [passiveRefFlow]; abel
  rw [heq]
  exact V_ref.sub_mem (Submodule.coe_mem _) (hle (Submodule.coe_mem _))

private lemma dissipation_add_of_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b : H} (h : @inner ℝ H _ a b = 0) :
    dissipation (a + b) = dissipation a + dissipation b := by
  simp only [dissipation, norm_add_sq_real, h]
  ring

private lemma passiveRefFlow_pythagoras {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {V_ns V_ref : Submodule ℝ H}
    [V_ns.HasOrthogonalProjection] [V_ref.HasOrthogonalProjection]
    (hle : V_ns ≤ V_ref) (u0 : H) :
    dissipation (passiveRefFlow V_ns u0) =
      dissipation (passiveRefFlow V_ref u0) +
      dissipation (passiveRefFlow V_ns u0 - passiveRefFlow V_ref u0) := by
  have horth : @inner ℝ H _ (passiveRefFlow V_ref u0)
      (passiveRefFlow V_ns u0 - passiveRefFlow V_ref u0) = 0 :=
    inner_passiveRefFlow_eq_zero V_ref u0 (passiveRefFlow_sub_mem hle u0)
  have hsum : passiveRefFlow V_ns u0 =
      passiveRefFlow V_ref u0 + (passiveRefFlow V_ns u0 - passiveRefFlow V_ref u0) := by abel
  conv_lhs => rw [hsum]
  exact dissipation_add_of_inner_eq_zero horth

private lemma passiveRefFlow_linear_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u0_map : (Fin 5 → ℝ) →ₗ[ℝ] H) (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] (E : Fin 5 → ℝ) :
    (∑ i : Fin 5, E i • passiveRefFlow W (u0_map (Pi.single i 1))) =
      passiveRefFlow W (u0_map E) := by
  have hE : E = ∑ i : Fin 5, E i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hmap : u0_map E = ∑ i : Fin 5, E i • u0_map (Pi.single i 1) := by
    conv_lhs => rw [hE]
    simp [map_sum, map_smul]
  simp only [passiveRefFlow, hmap, map_sum, map_smul, Finset.sum_sub_distrib, smul_sub]

private lemma quadForm_periodicViscosityMatrix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u0_map : (Fin 5 → ℝ) →ₗ[ℝ] H) (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] (V : ℝ) (E : Fin 5 → ℝ) :
    quadForm (periodicViscosityMatrix u0_map W V) E =
      (2 * V)⁻¹ * dissipation (passiveRefFlow W (u0_map E)) := by
  simp only [periodicViscosityMatrix, quadForm, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  change (2 * V)⁻¹ * quadForm (gramMatrix fun i : Fin 5 => passiveRefFlow W (u0_map (Pi.single i 1))) E = _
  rw [quadForm_gramMatrix, passiveRefFlow_linear_sum, dissipation]

private lemma integrable_fin5_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : Fin 5 → X → ℝ} (hf : ∀ i : Fin 5, Integrable (f i) μ) :
    Integrable (fun x => ∑ i : Fin 5, f i x) μ := by
  have heq : (fun x => ∑ i : Fin 5, f i x) =
      fun x => (((f 0 x + f 1 x) + f 2 x) + f 3 x) + f 4 x := by
    ext x; simp only [Fin.sum_univ_five]
  rw [heq]
  exact ((((hf 0).add (hf 1)).add (hf 2)).add (hf 3)).add (hf 4)

private lemma integral_fin5_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : Fin 5 → X → ℝ} (hf : ∀ i : Fin 5, Integrable (f i) μ) :
    (∫ x, ∑ i : Fin 5, f i x ∂μ) = ∑ i : Fin 5, ∫ x, f i x ∂μ := by
  have heq : (fun x => ∑ i : Fin 5, f i x) =
      fun x => (((f 0 x + f 1 x) + f 2 x) + f 3 x) + f 4 x := by
    ext x; simp only [Fin.sum_univ_five]
  have hadd : ∀ (a b : X → ℝ), Integrable a μ → Integrable b μ →
      (∫ x, (a x + b x) ∂μ) = (∫ x, a x ∂μ) + ∫ x, b x ∂μ := fun _ _ ha hb => integral_add ha hb
  have h01 : Integrable (fun x => f 0 x + f 1 x) μ := (hf 0).add (hf 1)
  have h012 : Integrable (fun x => f 0 x + f 1 x + f 2 x) μ := h01.add (hf 2)
  have h0123 : Integrable (fun x => f 0 x + f 1 x + f 2 x + f 3 x) μ := h012.add (hf 3)
  rw [heq, hadd _ _ h0123 (hf 4), hadd _ _ h012 (hf 3), hadd _ _ h01 (hf 2), hadd _ _ (hf 0) (hf 1),
    Fin.sum_univ_five]

private lemma scalar_carnot_algebra {Phi_ns Phi_ref Phi_act P_ext : ℝ}
    (href_nn : 0 ≤ Phi_ref) (_hact_nn : 0 ≤ Phi_act) (hgap : Phi_ref < Phi_ns)
    (hquad : ∀ lam : ℝ, 0 ≤ Phi_act - 2 * lam * (P_ext - Phi_ns) + lam ^ 2 * (Phi_ns - Phi_ref)) :
    let Phi_tot := 2 * P_ext - Phi_ns + Phi_act
    let P_in := Phi_tot - P_ext
    let P_out := -P_ext
    let Delta := Phi_ns - Phi_ref
    |P_ext - Phi_ns| ≤ Real.sqrt (Phi_act * Delta) ∧
    Phi_ref + (P_ext - Phi_ref) ^ 2 / Delta ≤ Phi_tot ∧
    (P_ext - Phi_ns) * (P_ext - Phi_ref) / Delta ≤ P_in ∧
    (P_ext ≤ 0 →
      superfluidityFloor Phi_ns Phi_ref ≤ Phi_act ∧
      superfluidityInputFloor Phi_ns Phi_ref ≤ P_in) ∧
    (0 < P_out → 0 < Phi_ref →
      0 < P_in ∧
      0 ≤ P_in - ((Real.sqrt Phi_ns + Real.sqrt Phi_ref) /
        (Real.sqrt Phi_ns - Real.sqrt Phi_ref)) * P_out ∧
      P_out / P_in ≤ stokesCarnotCeiling Phi_ns Phi_ref ∧
      (P_out / P_in = stokesCarnotCeiling Phi_ns Phi_ref ↔
        P_in - ((Real.sqrt Phi_ns + Real.sqrt Phi_ref) /
          (Real.sqrt Phi_ns - Real.sqrt Phi_ref)) * P_out = 0)) ∧
    (0 < P_out → Phi_ref = 0 → 0 < P_in ∧ P_out / P_in < 1) := by
  dsimp only
  have hDelta : 0 < Phi_ns - Phi_ref := sub_pos.mpr hgap
  have hns_pos : 0 < Phi_ns := lt_of_le_of_lt href_nn hgap
  have hcs_sq : (P_ext - Phi_ns) ^ 2 ≤ Phi_act * (Phi_ns - Phi_ref) := by
    have hmin := hquad ((P_ext - Phi_ns) / (Phi_ns - Phi_ref))
    have hcalc : Phi_act - 2 * ((P_ext - Phi_ns) / (Phi_ns - Phi_ref)) * (P_ext - Phi_ns) +
        ((P_ext - Phi_ns) / (Phi_ns - Phi_ref)) ^ 2 * (Phi_ns - Phi_ref) =
        (Phi_act * (Phi_ns - Phi_ref) - (P_ext - Phi_ns) ^ 2) / (Phi_ns - Phi_ref) := by
      field_simp [ne_of_gt hDelta]; ring
    rw [hcalc, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  have hcs : |P_ext - Phi_ns| ≤ Real.sqrt (Phi_act * (Phi_ns - Phi_ref)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs_sq
  have hparab : Phi_ref + (P_ext - Phi_ref) ^ 2 / (Phi_ns - Phi_ref) ≤
      2 * P_ext - Phi_ns + Phi_act := by
    have hdiff : (2 * P_ext - Phi_ns + Phi_act) -
        (Phi_ref + (P_ext - Phi_ref) ^ 2 / (Phi_ns - Phi_ref)) =
        (Phi_act * (Phi_ns - Phi_ref) - (P_ext - Phi_ns) ^ 2) / (Phi_ns - Phi_ref) := by
      field_simp [ne_of_gt hDelta]; ring
    have hnn : 0 ≤ (Phi_act * (Phi_ns - Phi_ref) - (P_ext - Phi_ns) ^ 2) / (Phi_ns - Phi_ref) :=
      div_nonneg (by linarith) (le_of_lt hDelta)
    linarith
  have hpin : (P_ext - Phi_ns) * (P_ext - Phi_ref) / (Phi_ns - Phi_ref) ≤
      2 * P_ext - Phi_ns + Phi_act - P_ext := by
    have hid : (P_ext - Phi_ns) * (P_ext - Phi_ref) / (Phi_ns - Phi_ref) =
        Phi_ref + (P_ext - Phi_ref) ^ 2 / (Phi_ns - Phi_ref) - P_ext := by
      field_simp [ne_of_gt hDelta]; ring
    linarith
  refine ⟨hcs, hparab, hpin, ?_, ?_, ?_⟩
  · intro hPext
    constructor
    · simp only [superfluidityFloor]
      rw [div_le_iff₀ hDelta]
      have h1 : Phi_ns ^ 2 ≤ (P_ext - Phi_ns) ^ 2 := by nlinarith
      linarith
    · simp only [superfluidityInputFloor]
      have h1 : Phi_ns * Phi_ref ≤ (P_ext - Phi_ns) * (P_ext - Phi_ref) := by nlinarith
      have h2 : Phi_ns * Phi_ref / (Phi_ns - Phi_ref) ≤
          (P_ext - Phi_ns) * (P_ext - Phi_ref) / (Phi_ns - Phi_ref) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hDelta)
      linarith
  · intro hPout hPhi_ref_pos
    have hs_pos : 0 < Real.sqrt Phi_ns := Real.sqrt_pos.mpr hns_pos
    have hr_pos : 0 < Real.sqrt Phi_ref := Real.sqrt_pos.mpr hPhi_ref_pos
    have hsr_lt : Real.sqrt Phi_ref < Real.sqrt Phi_ns := Real.sqrt_lt_sqrt href_nn hgap
    have hsr_sub : 0 < Real.sqrt Phi_ns - Real.sqrt Phi_ref := sub_pos.mpr hsr_lt
    have hsr_add : 0 < Real.sqrt Phi_ns + Real.sqrt Phi_ref := add_pos hs_pos hr_pos
    have hs_sq : Real.sqrt Phi_ns ^ 2 = Phi_ns := Real.sq_sqrt (le_of_lt hns_pos)
    have hr_sq : Real.sqrt Phi_ref ^ 2 = Phi_ref := Real.sq_sqrt (le_of_lt hPhi_ref_pos)
    have hquad_star := hquad (-optimalAlpha Phi_ns Phi_ref)
    have hdev_eq : 2 * P_ext - Phi_ns + Phi_act - P_ext -
        ((Real.sqrt Phi_ns + Real.sqrt Phi_ref) / (Real.sqrt Phi_ns - Real.sqrt Phi_ref)) * (-P_ext) =
        Phi_act - 2 * (-optimalAlpha Phi_ns Phi_ref) * (P_ext - Phi_ns) +
        (-optimalAlpha Phi_ns Phi_ref) ^ 2 * (Phi_ns - Phi_ref) := by
      simp only [optimalAlpha]
      have hsr_ne : Real.sqrt Phi_ns - Real.sqrt Phi_ref ≠ 0 := ne_of_gt hsr_sub
      field_simp [hsr_ne]
      nlinarith [hs_sq, hr_sq]
    have hdev_nn : 0 ≤ 2 * P_ext - Phi_ns + Phi_act - P_ext -
        ((Real.sqrt Phi_ns + Real.sqrt Phi_ref) / (Real.sqrt Phi_ns - Real.sqrt Phi_ref)) * (-P_ext) := by
      linarith
    have hratio_pos : 0 < (Real.sqrt Phi_ns + Real.sqrt Phi_ref) /
        (Real.sqrt Phi_ns - Real.sqrt Phi_ref) := div_pos hsr_add hsr_sub
    have hPin_pos : 0 < 2 * P_ext - Phi_ns + Phi_act - P_ext := by
      nlinarith [mul_pos hratio_pos hPout]
    have hceil : (-P_ext) / (2 * P_ext - Phi_ns + Phi_act - P_ext) ≤
        stokesCarnotCeiling Phi_ns Phi_ref := by
      simp only [stokesCarnotCeiling]
      rw [div_le_div_iff₀ hPin_pos hsr_add]
      have hmul := mul_le_mul_of_nonneg_right
        (show ((Real.sqrt Phi_ns + Real.sqrt Phi_ref) / (Real.sqrt Phi_ns - Real.sqrt Phi_ref)) *
          (-P_ext) ≤ 2 * P_ext - Phi_ns + Phi_act - P_ext by linarith) (le_of_lt hsr_sub)
      have hsimp : ((Real.sqrt Phi_ns + Real.sqrt Phi_ref) /
          (Real.sqrt Phi_ns - Real.sqrt Phi_ref)) * (-P_ext) *
          (Real.sqrt Phi_ns - Real.sqrt Phi_ref) =
          (-P_ext) * (Real.sqrt Phi_ns + Real.sqrt Phi_ref) := by
        field_simp [ne_of_gt hsr_sub]
      linarith
    have hiff : (-P_ext) / (2 * P_ext - Phi_ns + Phi_act - P_ext) =
        stokesCarnotCeiling Phi_ns Phi_ref ↔
        2 * P_ext - Phi_ns + Phi_act - P_ext -
          ((Real.sqrt Phi_ns + Real.sqrt Phi_ref) /
            (Real.sqrt Phi_ns - Real.sqrt Phi_ref)) * (-P_ext) = 0 := by
      simp only [stokesCarnotCeiling]
      rw [div_eq_div_iff (ne_of_gt hPin_pos) (ne_of_gt hsr_add)]
      constructor
      · intro heq
        have h1 : ((Real.sqrt Phi_ns + Real.sqrt Phi_ref) /
            (Real.sqrt Phi_ns - Real.sqrt Phi_ref)) * (-P_ext) =
            2 * P_ext - Phi_ns + Phi_act - P_ext := by
          rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hsr_sub)]
          linarith
        linarith
      · intro h0
        have h1 : 2 * P_ext - Phi_ns + Phi_act - P_ext =
            ((Real.sqrt Phi_ns + Real.sqrt Phi_ref) /
              (Real.sqrt Phi_ns - Real.sqrt Phi_ref)) * (-P_ext) := by linarith
        rw [h1]
        field_simp [ne_of_gt hsr_sub]
    exact ⟨hPin_pos, hdev_nn, hceil, hiff⟩
  · intro hPout href0
    have hpin0 : (P_ext - Phi_ns) * P_ext / Phi_ns ≤ 2 * P_ext - Phi_ns + Phi_act - P_ext := by
      simpa [href0] using hpin
    have hstrict : -P_ext < (P_ext - Phi_ns) * P_ext / Phi_ns := by
      rw [lt_div_iff₀ hns_pos]
      nlinarith
    have hPin_pos : 0 < 2 * P_ext - Phi_ns + Phi_act - P_ext := by linarith
    exact ⟨hPin_pos, (div_lt_one hPin_pos).mpr (by linarith)⟩

/-! ## Part (A): Passive Ordering, Kinematic Finite-Re Floor & No-Slip Floor -/

/-- Theorem 1(A) (Passive reference dissipation ordering): Abstract Hilbert-space orthogonal projection ordering 0 <= Phi_void <= Phi_ps <= Phi_ns for nested closed subspaces V_ns <= V_ps <= V_void. 3D Sobolev space construction and Stokes PDE Lax-Milgram existence are not formalized. -/
theorem thm1A_passive_ordering {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V_ns V_ps V_void : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ps.HasOrthogonalProjection] [V_void.HasOrthogonalProjection]
    (h1 : V_ns ≤ V_ps) (h2 : V_ps ≤ V_void) (u0 : H) :
    0 ≤ dissipation (passiveRefFlow V_void u0) ∧
    dissipation (passiveRefFlow V_void u0) ≤ dissipation (passiveRefFlow V_ps u0) ∧
    dissipation (passiveRefFlow V_ps u0) ≤ dissipation (passiveRefFlow V_ns u0) := by
  have hp1 := passiveRefFlow_pythagoras h1 u0
  have hp2 := passiveRefFlow_pythagoras h2 u0
  have hnn : ∀ v : H, 0 ≤ dissipation v := fun v => sq_nonneg ‖v‖
  refine ⟨hnn _, ?_, ?_⟩
  · linarith [hnn (passiveRefFlow V_ps u0 - passiveRefFlow V_void u0)]
  · linarith [hnn (passiveRefFlow V_ns u0 - passiveRefFlow V_ps u0)]

/-- Theorem 1(A) (Kinematic finite-Re dissipation floor): Abstract Hilbert-space Pythagorean floor Phi(u) >= Phi(u_ref) with strict equality iff u = u_ref for u - u0 in W. 3D Navier-Stokes PDE energy balance is not formalized. -/
theorem thm1A_kinematic_floor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Submodule ℝ H) [W.HasOrthogonalProjection] (u0 u : H) (hu : u - u0 ∈ W) :
    dissipation u = dissipation (passiveRefFlow W u0) + dissipation (u - passiveRefFlow W u0) ∧
    dissipation (passiveRefFlow W u0) ≤ dissipation u ∧
    (dissipation u = dissipation (passiveRefFlow W u0) ↔ u = passiveRefFlow W u0) := by
  have hmem : u - passiveRefFlow W u0 ∈ W := by
    have heq : u - passiveRefFlow W u0 = (u - u0) + (W.starProjection u0 : H) := by
      simp only [passiveRefFlow]; abel
    rw [heq]
    exact W.add_mem hu (Submodule.coe_mem _)
  have horth : @inner ℝ H _ (passiveRefFlow W u0) (u - passiveRefFlow W u0) = 0 :=
    inner_passiveRefFlow_eq_zero W u0 hmem
  have hpyth : dissipation u =
      dissipation (passiveRefFlow W u0) + dissipation (u - passiveRefFlow W u0) := by
    have hsum : u = passiveRefFlow W u0 + (u - passiveRefFlow W u0) := by abel
    conv_lhs => rw [hsum]
    exact dissipation_add_of_inner_eq_zero horth
  refine ⟨hpyth, by linarith [show 0 ≤ dissipation (u - passiveRefFlow W u0) from sq_nonneg _], ?_⟩
  rw [hpyth]
  constructor
  · intro heq
    have h0 : ‖u - passiveRefFlow W u0‖ ^ 2 = 0 := by
      change dissipation (u - passiveRefFlow W u0) = 0; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · intro heq; simp [heq, dissipation]

/-- Theorem 1(A) (Periodic 5x5 viscosity matrix ordering): Abstract Hilbert-space PSD ordering 0 <= M_void <= M_ps <= M_ns for periodic 5x5 viscosity Gram matrices (V > 0). 3D periodic Stokes PDE derivation is not formalized. -/
theorem thm1A_periodic_matrix_ordering {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u0_map : (Fin 5 → ℝ) →ₗ[ℝ] H) (V_ns V_ps V_void : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ps.HasOrthogonalProjection] [V_void.HasOrthogonalProjection]
    (h1 : V_ns ≤ V_ps) (h2 : V_ps ≤ V_void) {V : ℝ} (hV : 0 < V) :
    let M_void := periodicViscosityMatrix u0_map V_void V
    let M_ps := periodicViscosityMatrix u0_map V_ps V
    let M_ns := periodicViscosityMatrix u0_map V_ns V
    M_void.PosSemidef ∧ (M_ps - M_void).PosSemidef ∧ (M_ns - M_ps).PosSemidef := by
  dsimp only
  have hHerm : ∀ (W : Submodule ℝ H) [W.HasOrthogonalProjection],
      (periodicViscosityMatrix u0_map W V).IsHermitian := by
    intro W _
    have hG := (gramMatrix_posSemidef fun i : Fin 5 => passiveRefFlow W (u0_map (Pi.single i 1))).isHermitian
    rw [periodicViscosityMatrix, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hG.eq]
  have hinv_nn : 0 ≤ (2 * V)⁻¹ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm V_void, fun x => ?_⟩
    simp only [star_trivial]
    change 0 ≤ quadForm (periodicViscosityMatrix u0_map V_void V) x
    rw [quadForm_periodicViscosityMatrix]
    exact mul_nonneg hinv_nn (sq_nonneg _)
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hHerm V_ps).sub (hHerm V_void), fun x => ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    change 0 ≤ quadForm (periodicViscosityMatrix u0_map V_ps V) x -
      quadForm (periodicViscosityMatrix u0_map V_void V) x
    rw [quadForm_periodicViscosityMatrix, quadForm_periodicViscosityMatrix]
    have hord := (thm1A_passive_ordering V_ns V_ps V_void h1 h2 (u0_map x)).2.1
    nlinarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hHerm V_ns).sub (hHerm V_ps), fun x => ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    change 0 ≤ quadForm (periodicViscosityMatrix u0_map V_ns V) x -
      quadForm (periodicViscosityMatrix u0_map V_ps V) x
    rw [quadForm_periodicViscosityMatrix, quadForm_periodicViscosityMatrix]
    have hord := (thm1A_passive_ordering V_ns V_ps V_void h1 h2 (u0_map x)).2.2
    nlinarith

/-- Theorem 1(A) (Periodic no-slip viscosity floor mu0/(1-phi)): Measure-theoretic Cauchy-Schwarz floor 2*mu0*V*|E|^2/(1-phi) <= 2*mu0*int |e|^2 from mu0 > 0, V > 0, 0 <= phi < 1, fluid volume (1-phi)*V, componentwise integrability and square-integrability of e, and mean-strain constraint hmean. 3D periodic Stokes strain-rate derivation is not formalized. -/
theorem thm1A_periodic_noslip_floor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {μ₀ V φ : ℝ} (hμ₀ : 0 < μ₀) (hV : 0 < V) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hvol : μ Set.univ = ENNReal.ofReal ((1 - φ) * V))
    (e : X → Fin 5 → ℝ) (E : Fin 5 → ℝ)
    (hint : ∀ i : Fin 5, Integrable (fun x => e x i) μ)
    (hint2 : ∀ i : Fin 5, Integrable (fun x => (e x i) ^ 2) μ)
    (hmean : ∀ i : Fin 5, ∫ x, e x i ∂μ = V * E i) :
    2 * μ₀ * V / (1 - φ) * dotProduct E E ≤
      2 * μ₀ * ∫ x, dotProduct (e x) (e x) ∂μ := by
  have _ := hφ0
  have h1φ : 0 < 1 - φ := sub_pos.mpr hφ1
  have hpos : 0 < (1 - φ) * V := mul_pos h1φ hV
  have : IsFiniteMeasure μ := ⟨by rw [hvol]; exact ENNReal.ofReal_lt_top⟩
  have hμreal : μ.real Set.univ = (1 - φ) * V := by
    simp [Measure.real, hvol, ENNReal.toReal_ofReal (le_of_lt hpos)]
  have hcomp : ∀ i : Fin 5, V / (1 - φ) * (E i) ^ 2 ≤ ∫ x, (e x i) ^ 2 ∂μ := by
    intro i
    let c : ℝ := (1 - φ)⁻¹ * E i
    have hsq_nn : 0 ≤ ∫ x, ((e x i) ^ 2 - 2 * c * e x i + c ^ 2) ∂μ := by
      refine integral_nonneg fun x => ?_
      have : (e x i) ^ 2 - 2 * c * e x i + c ^ 2 = (e x i - c) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have h1 : Integrable (fun x => (e x i) ^ 2 - 2 * c * e x i) μ :=
      (hint2 i).sub ((hint i).const_mul (2 * c))
    rw [integral_add h1 (integrable_const _), integral_sub (hint2 i) ((hint i).const_mul (2 * c)),
      integral_const_mul, integral_const, smul_eq_mul, hmean i, hμreal] at hsq_nn
    have halg : 2 * c * (V * E i) - c ^ 2 * ((1 - φ) * V) = V / (1 - φ) * (E i) ^ 2 := by
      dsimp only [c]; field_simp [ne_of_gt h1φ]; ring
    linarith
  have hsum_int : (∫ x, dotProduct (e x) (e x) ∂μ) = ∑ i : Fin 5, ∫ x, (e x i) ^ 2 ∂μ := by
    have heq : (fun x => dotProduct (e x) (e x)) = fun x => ∑ i : Fin 5, (e x i) ^ 2 := by
      ext x; simp only [dotProduct, sq]
    rw [heq, integral_fin5_sum hint2]
  have hsum_le : V / (1 - φ) * dotProduct E E ≤ ∫ x, dotProduct (e x) (e x) ∂μ := by
    rw [hsum_int]
    have hE : dotProduct E E = ∑ i : Fin 5, (E i) ^ 2 := by simp only [dotProduct, sq]
    rw [hE, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hcomp i
  have h2μ₀ : 0 < 2 * μ₀ := by positivity
  calc 2 * μ₀ * V / (1 - φ) * dotProduct E E
      = (2 * μ₀) * (V / (1 - φ) * dotProduct E E) := by ring
    _ ≤ (2 * μ₀) * ∫ x, dotProduct (e x) (e x) ∂μ :=
        mul_le_mul_of_nonneg_left hsum_le (le_of_lt h2μ₀)

/-! ## Part (B): Master Parabola, Superfluidity Floor & Stokes--Carnot Ceiling -/

/-- Theorem 1(B) (Zero-gap rigidity P_ext = Phi_ns): Abstract Hilbert-space zero-gap rigidity: when Phi_ns = Phi_ref and u_act in V_ref, P_ext = Phi_ns identically. -/
theorem thm1B_zero_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V_ns V_ref : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ref.HasOrthogonalProjection]
    (hle : V_ns ≤ V_ref) (u0 u_act : H) (hact : u_act ∈ V_ref)
    (hgap0 : dissipation (passiveRefFlow V_ns u0) = dissipation (passiveRefFlow V_ref u0)) :
    @inner ℝ H _ (passiveRefFlow V_ns u0) (passiveRefFlow V_ns u0 + u_act) =
      dissipation (passiveRefFlow V_ns u0) := by
  have hp := passiveRefFlow_pythagoras hle u0
  have hd0 : ‖passiveRefFlow V_ns u0 - passiveRefFlow V_ref u0‖ ^ 2 = 0 := by
    change dissipation (passiveRefFlow V_ns u0 - passiveRefFlow V_ref u0) = 0; linarith
  have heq : passiveRefFlow V_ns u0 = passiveRefFlow V_ref u0 :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd0))
  rw [inner_add_right, real_inner_self_eq_norm_sq, heq,
    inner_passiveRefFlow_eq_zero V_ref u0 hact, add_zero, ← heq, dissipation]

/-- Theorem 1(B) (Master parabola, superfluidity floors, and Stokes-Carnot ceiling): Abstract Hilbert-space master parabola (Phi_ns > Phi_ref), superfluidity active-dissipation/input floors (Phi_ns > Phi_ref and P_ext <= 0), and sharp Stokes-Carnot efficiency ceiling, unique active optimizer u_act^* = alpha^*(u_ref - u_ns), and attainment (all for Phi_ns > Phi_ref > 0, with P_out > 0 for the efficiency comparison). Derivation of Phi_ref > 0 from Delta Phi > 0, 3D Stokes PDE, and surface-slip quotient derivation are not formalized. -/
theorem thm1B_master_parabola_superfluidity_carnot
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V_ns V_ref : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ref.HasOrthogonalProjection]
    (hle : V_ns ≤ V_ref) (u0 : H)
    (hgap : 0 < dissipation (passiveRefFlow V_ns u0) - dissipation (passiveRefFlow V_ref u0)) :
    let u_ns := passiveRefFlow V_ns u0
    let u_ref := passiveRefFlow V_ref u0
    let Φ_ns := dissipation u_ns
    let Φ_ref := dissipation u_ref
    let ΔΦ := Φ_ns - Φ_ref
    (∀ u_act ∈ V_ref,
      let u := u_ns + u_act
      let P_ext := @inner ℝ H _ u_ns u
      let P_in := dissipation u - P_ext
      let P_out := -P_ext
      |P_ext - Φ_ns| ≤ Real.sqrt (dissipation u_act * ΔΦ) ∧
      Φ_ref + (P_ext - Φ_ref) ^ 2 / ΔΦ ≤ dissipation u ∧
      (P_ext - Φ_ns) * (P_ext - Φ_ref) / ΔΦ ≤ P_in ∧
      (P_ext ≤ 0 →
        superfluidityFloor Φ_ns Φ_ref ≤ dissipation u_act ∧
        superfluidityInputFloor Φ_ns Φ_ref ≤ P_in) ∧
      (0 < P_out → 0 < Φ_ref →
        0 < P_in ∧
        P_out / P_in ≤ stokesCarnotCeiling Φ_ns Φ_ref ∧
        (P_out / P_in = stokesCarnotCeiling Φ_ns Φ_ref ↔
          u_act = optimalAlpha Φ_ns Φ_ref • (u_ref - u_ns)))) ∧
    (0 < Φ_ref →
      let u_act_star := optimalAlpha Φ_ns Φ_ref • (u_ref - u_ns)
      let u_star := u_ns + u_act_star
      let P_out_star := -@inner ℝ H _ u_ns u_star
      let P_in_star := dissipation u_star + P_out_star
      u_act_star ∈ V_ref ∧
      P_out_star = Real.sqrt (Φ_ns * Φ_ref) ∧
      P_out_star / P_in_star = stokesCarnotCeiling Φ_ns Φ_ref) := by
  dsimp only
  set u_ns := passiveRefFlow V_ns u0
  set u_ref := passiveRefFlow V_ref u0
  set Φ_ns := dissipation u_ns
  set Φ_ref := dissipation u_ref
  have hpyth := passiveRefFlow_pythagoras hle u0
  have hd_norm : dissipation (u_ns - u_ref) = Φ_ns - Φ_ref := by linarith
  have hgap' : Φ_ref < Φ_ns := sub_pos.mp hgap
  have hns_pos : 0 < Φ_ns := lt_of_le_of_lt (sq_nonneg _) hgap'
  have hdiff_mem : u_ns - u_ref ∈ V_ref := passiveRefFlow_sub_mem hle u0
  have horth_diff : @inner ℝ H _ u_ref (u_ns - u_ref) = 0 :=
    inner_passiveRefFlow_eq_zero V_ref u0 hdiff_mem
  have hinner_d : ∀ v ∈ V_ref, @inner ℝ H _ (u_ns - u_ref) v = @inner ℝ H _ u_ns v := by
    intro v hv
    rw [inner_sub_left, inner_passiveRefFlow_eq_zero V_ref u0 hv, sub_zero]
  constructor
  · intro u_act hact
    have hPext : @inner ℝ H _ u_ns (u_ns + u_act) = Φ_ns + @inner ℝ H _ u_ns u_act := by
      rw [inner_add_right, real_inner_self_eq_norm_sq]; rfl
    have htot : dissipation (u_ns + u_act) =
        2 * @inner ℝ H _ u_ns (u_ns + u_act) - Φ_ns + dissipation u_act := by
      rw [dissipation, norm_add_sq_real, hPext]
      change ‖u_ns‖ ^ 2 + 2 * @inner ℝ H _ u_ns u_act + ‖u_act‖ ^ 2 =
        2 * (‖u_ns‖ ^ 2 + @inner ℝ H _ u_ns u_act) - ‖u_ns‖ ^ 2 + ‖u_act‖ ^ 2
      ring
    have hquad_id : ∀ lam : ℝ,
        dissipation (u_act - lam • (u_ns - u_ref)) =
        dissipation u_act - 2 * lam * (@inner ℝ H _ u_ns (u_ns + u_act) - Φ_ns) +
        lam ^ 2 * (Φ_ns - Φ_ref) := by
      intro lam
      rw [dissipation, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm (u_ns - u_ref) u_act, hinner_d u_act hact]
      have hd' : ‖u_ns - u_ref‖ ^ 2 = Φ_ns - Φ_ref := hd_norm
      rw [hPext, hd']; change ‖u_act‖ ^ 2 - 2 * (lam * @inner ℝ H _ u_ns u_act) + lam ^ 2 * (Φ_ns - Φ_ref) =
        ‖u_act‖ ^ 2 - 2 * lam * (Φ_ns + @inner ℝ H _ u_ns u_act - Φ_ns) + lam ^ 2 * (Φ_ns - Φ_ref)
      ring
    have hquad : ∀ lam : ℝ,
        0 ≤ dissipation u_act - 2 * lam * (@inner ℝ H _ u_ns (u_ns + u_act) - Φ_ns) +
        lam ^ 2 * (Φ_ns - Φ_ref) := by
      intro lam; rw [← hquad_id lam]; exact sq_nonneg _
    have hsc := scalar_carnot_algebra (show 0 ≤ Φ_ref from sq_nonneg _)
      (show 0 ≤ dissipation u_act from sq_nonneg _) hgap' hquad
    rcases hsc with ⟨h1, h2, h3, h4, h5, _⟩
    refine ⟨h1, by rw [htot]; exact h2, by rw [htot]; exact h3, ?_, ?_⟩
    · intro hle0
      have := h4 hle0
      exact ⟨this.1, by rw [htot]; exact this.2⟩
    · intro hPout hPhi_ref_pos
      rcases h5 hPout hPhi_ref_pos with ⟨hPin_pos, _, hceil, hiff⟩
      refine ⟨by rw [htot]; exact hPin_pos, by rw [htot]; exact hceil, ?_⟩
      rw [htot, hiff]
      have hdev_id : 2 * @inner ℝ H _ u_ns (u_ns + u_act) - Φ_ns + dissipation u_act -
          @inner ℝ H _ u_ns (u_ns + u_act) -
          ((Real.sqrt Φ_ns + Real.sqrt Φ_ref) / (Real.sqrt Φ_ns - Real.sqrt Φ_ref)) *
          (-@inner ℝ H _ u_ns (u_ns + u_act)) =
          dissipation (u_act - optimalAlpha Φ_ns Φ_ref • (u_ref - u_ns)) := by
        have hsub : u_act - optimalAlpha Φ_ns Φ_ref • (u_ref - u_ns) =
            u_act - (-optimalAlpha Φ_ns Φ_ref) • (u_ns - u_ref) := by
          rw [neg_smul, ← smul_neg, neg_sub]
        rw [hsub, hquad_id (-optimalAlpha Φ_ns Φ_ref)]
        have hsr_sub : Real.sqrt Φ_ns - Real.sqrt Φ_ref ≠ 0 :=
          ne_of_gt (sub_pos.mpr (Real.sqrt_lt_sqrt (sq_nonneg _) hgap'))
        have hs_sq : Real.sqrt Φ_ns ^ 2 = Φ_ns := Real.sq_sqrt (le_of_lt hns_pos)
        have hr_sq : Real.sqrt Φ_ref ^ 2 = Φ_ref := Real.sq_sqrt (le_of_lt hPhi_ref_pos)
        simp only [optimalAlpha]
        field_simp [hsr_sub]
        nlinarith [hs_sq, hr_sq]
      rw [hdev_id]
      constructor
      · intro h0
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      · intro heq; simp [heq, dissipation]
  · intro hPhi_ref_pos
    set α := optimalAlpha Φ_ns Φ_ref
    set u_act_star := α • (u_ref - u_ns)
    have hmem_star : u_act_star ∈ V_ref := by
      have : u_ref - u_ns = -(u_ns - u_ref) := by abel
      rw [show u_act_star = α • (u_ref - u_ns) from rfl, this]
      exact V_ref.smul_mem α (V_ref.neg_mem hdiff_mem)
    have hs_pos : 0 < Real.sqrt Φ_ns := Real.sqrt_pos.mpr hns_pos
    have hr_pos : 0 < Real.sqrt Φ_ref := Real.sqrt_pos.mpr hPhi_ref_pos
    have hsr_sub : 0 < Real.sqrt Φ_ns - Real.sqrt Φ_ref :=
      sub_pos.mpr (Real.sqrt_lt_sqrt (sq_nonneg _) hgap')
    have hs_sq : Real.sqrt Φ_ns ^ 2 = Φ_ns := Real.sq_sqrt (le_of_lt hns_pos)
    have hr_sq : Real.sqrt Φ_ref ^ 2 = Φ_ref := Real.sq_sqrt (le_of_lt hPhi_ref_pos)
    have hinner_star : @inner ℝ H _ u_ns u_act_star = -α * (Φ_ns - Φ_ref) := by
      have h1 : @inner ℝ H _ u_ns (u_ref - u_ns) = -dissipation (u_ns - u_ref) := by
        have : u_ref - u_ns = -(u_ns - u_ref) := by abel
        rw [this, inner_neg_right, ← hinner_d (u_ns - u_ref) hdiff_mem,
          real_inner_self_eq_norm_sq, dissipation]
      simp only [u_act_star, inner_smul_right, h1, hd_norm]; ring
    have hPout_star : -@inner ℝ H _ u_ns (u_ns + u_act_star) = Real.sqrt (Φ_ns * Φ_ref) := by
      rw [inner_add_right, real_inner_self_eq_norm_sq, hinner_star]
      change -(Φ_ns + -α * (Φ_ns - Φ_ref)) = Real.sqrt (Φ_ns * Φ_ref)
      rw [Real.sqrt_mul (le_of_lt hns_pos)]
      simp only [α, optimalAlpha]
      field_simp [ne_of_gt hsr_sub]
      nlinarith [hs_sq, hr_sq]
    have hPout_pos : 0 < -@inner ℝ H _ u_ns (u_ns + u_act_star) := by
      rw [hPout_star]; exact Real.sqrt_pos.mpr (mul_pos hns_pos hPhi_ref_pos)
    have hact_eq : dissipation (u_ns + u_act_star) + -@inner ℝ H _ u_ns (u_ns + u_act_star) =
        ((Real.sqrt Φ_ns + Real.sqrt Φ_ref) / (Real.sqrt Φ_ns - Real.sqrt Φ_ref)) *
        Real.sqrt (Φ_ns * Φ_ref) := by
      have htot : dissipation (u_ns + u_act_star) =
          Φ_ns + 2 * @inner ℝ H _ u_ns u_act_star + dissipation u_act_star := by
        rw [dissipation, norm_add_sq_real]; change ‖u_ns‖ ^ 2 + 2 * @inner ℝ H _ u_ns u_act_star + ‖u_act_star‖ ^ 2 =
          ‖u_ns‖ ^ 2 + 2 * @inner ℝ H _ u_ns u_act_star + ‖u_act_star‖ ^ 2; rfl
      have hd_star : dissipation u_act_star = α ^ 2 * (Φ_ns - Φ_ref) := by
        simp only [u_act_star, dissipation, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have : ‖u_ref - u_ns‖ = ‖u_ns - u_ref‖ := norm_sub_rev _ _
        rw [this, show ‖u_ns - u_ref‖ ^ 2 = Φ_ns - Φ_ref from hd_norm]
      rw [hPout_star, htot, hinner_star, hd_star, Real.sqrt_mul (le_of_lt hns_pos)]
      simp only [α, optimalAlpha]
      field_simp [ne_of_gt hsr_sub]
      nlinarith [hs_sq, hr_sq]
    refine ⟨hmem_star, hPout_star, ?_⟩
    rw [hact_eq, hPout_star]
    simp only [stokesCarnotCeiling]
    have hsr_add : Real.sqrt Φ_ns + Real.sqrt Φ_ref ≠ 0 := ne_of_gt (add_pos hs_pos hr_pos)
    have hrt_ne : Real.sqrt (Φ_ns * Φ_ref) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (mul_pos hns_pos hPhi_ref_pos))
    field_simp [ne_of_gt hsr_sub, hsr_add, hrt_ne]

/-- Theorem 1(B) (Periodic 5x5 deviatoric active-stress Moore-Penrose floor): Abstract Hilbert-space 5x5 deviatoric active-stress feasibility Sigma_act in Ran(M_ns - M_ref), Moore-Penrose dissipation floor, and full deviatoric superfluidity floor. Batchelor 3D stress identity is not formalized. -/
theorem thm1B_periodic_deviatoric_moore_penrose
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u0_map : (Fin 5 → ℝ) →ₗ[ℝ] H) (V_ns V_ref : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ref.HasOrthogonalProjection]
    (hle : V_ns ≤ V_ref) {V : ℝ} (hV : 0 < V) (u_act : H) (hact : u_act ∈ V_ref) :
    let M_ns := periodicViscosityMatrix u0_map V_ns V
    let M_ref := periodicViscosityMatrix u0_map V_ref V
    let Sigma_act := activeStressVec u0_map V_ns V u_act
    Sigma_act ∈ LinearMap.range (M_ns - M_ref).mulVecLin ∧
    (V / 2) * quadForm (moorePenroseSymm (M_ns - M_ref)) Sigma_act ≤ dissipation u_act ∧
    (∀ E : Fin 5 → ℝ, Sigma_act = -((2 : ℝ) • M_ns.mulVec E) →
      M_ns.mulVec E ∈ LinearMap.range (M_ns - M_ref).mulVecLin ∧
      2 * V * quadForm (M_ns * moorePenroseSymm (M_ns - M_ref) * M_ns) E ≤
        dissipation u_act) := by
  dsimp only
  set M_ns := periodicViscosityMatrix u0_map V_ns V
  set M_ref := periodicViscosityMatrix u0_map V_ref V
  set Sigma_act := activeStressVec u0_map V_ns V u_act
  have hdiff_psd : (M_ns - M_ref).PosSemidef :=
    (thm1A_periodic_matrix_ordering u0_map V_ns V_ref V_ref hle le_rfl hV).2.2
  have hc_nn : 0 ≤ (2 / V) * dissipation u_act := by
    have : 0 ≤ dissipation u_act := sq_nonneg _; positivity
  have hcs : ∀ E : Fin 5 → ℝ,
      |dotProduct Sigma_act E| ≤
        Real.sqrt (((2 / V) * dissipation u_act) * quadForm (M_ns - M_ref) E) := by
    intro E
    set w_ns := passiveRefFlow V_ns (u0_map E)
    set w_ref := passiveRefFlow V_ref (u0_map E)
    have hdot : dotProduct Sigma_act E = V⁻¹ * @inner ℝ H _ w_ns u_act := by
      simp only [Sigma_act, activeStressVec, dotProduct]
      rw [show w_ns = passiveRefFlow V_ns (u0_map E) from rfl,
        ← passiveRefFlow_linear_sum u0_map V_ns E, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, conj_trivial]; ring
    have hinner : @inner ℝ H _ w_ns u_act = @inner ℝ H _ (w_ns - w_ref) u_act := by
      rw [inner_sub_left, inner_passiveRefFlow_eq_zero V_ref (u0_map E) hact, sub_zero]
    have hnorm_d : dissipation (w_ns - w_ref) = 2 * V * quadForm (M_ns - M_ref) E := by
      have hp := passiveRefFlow_pythagoras hle (u0_map E)
      have hq : quadForm (M_ns - M_ref) E =
          quadForm M_ns E - quadForm M_ref E := by
        simp only [quadForm, Matrix.sub_mulVec, dotProduct_sub]
      rw [hq, quadForm_periodicViscosityMatrix, quadForm_periodicViscosityMatrix]
      have hVne : V ≠ 0 := ne_of_gt hV
      field_simp [hVne]; linarith
    have hcs_H : |@inner ℝ H _ (w_ns - w_ref) u_act| ≤ ‖w_ns - w_ref‖ * ‖u_act‖ :=
      abs_real_inner_le_norm _ _
    rw [hdot, hinner, abs_mul, abs_of_pos (inv_pos.mpr hV)]
    have hmul_le : V⁻¹ * |@inner ℝ H _ (w_ns - w_ref) u_act| ≤ V⁻¹ * (‖w_ns - w_ref‖ * ‖u_act‖) :=
      mul_le_mul_of_nonneg_left hcs_H (le_of_lt (inv_pos.mpr hV))
    have hrhs_eq : V⁻¹ * (‖w_ns - w_ref‖ * ‖u_act‖) =
        Real.sqrt (((2 / V) * dissipation u_act) * quadForm (M_ns - M_ref) E) := by
      have h1 : (V⁻¹ * (‖w_ns - w_ref‖ * ‖u_act‖)) ^ 2 =
          ((2 / V) * dissipation u_act) * quadForm (M_ns - M_ref) E := by
        have hVne : V ≠ 0 := ne_of_gt hV
        have hsq : ‖w_ns - w_ref‖ ^ 2 = 2 * V * quadForm (M_ns - M_ref) E := hnorm_d
        simp only [dissipation]
        calc (V⁻¹ * (‖w_ns - w_ref‖ * ‖u_act‖)) ^ 2
            = V⁻¹ ^ 2 * ‖w_ns - w_ref‖ ^ 2 * ‖u_act‖ ^ 2 := by ring
          _ = V⁻¹ ^ 2 * (2 * V * quadForm (M_ns - M_ref) E) * ‖u_act‖ ^ 2 := by rw [hsq]
          _ = ((2 / V) * ‖u_act‖ ^ 2) * quadForm (M_ns - M_ref) E := by field_simp [hVne]
      rw [← h1, Real.sqrt_sq (by positivity)]
    linarith
  obtain ⟨hmem, hpinv⟩ := posSemidef_range_and_pinv_le_of_cauchy_schwarz hdiff_psd hc_nn hcs
  have hfloor : (V / 2) * quadForm (moorePenroseSymm (M_ns - M_ref)) Sigma_act ≤
      dissipation u_act := by
    have hV2 : 0 < V / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hpinv (le_of_lt hV2)
    have hsimp : (V / 2) * ((2 / V) * dissipation u_act) = dissipation u_act := by
      field_simp [ne_of_gt hV]
    linarith
  refine ⟨hmem, hfloor, ?_⟩
  intro E hSigma_eq
  constructor
  · rw [hSigma_eq] at hmem
    have hneg : (-((2 : ℝ)⁻¹)) • (-((2 : ℝ) • M_ns.mulVec E)) = M_ns.mulVec E := by
      simp [smul_smul]
    rw [← hneg]
    exact (LinearMap.range (M_ns - M_ref).mulVecLin).smul_mem _ hmem
  · have hM_symm : M_nsᵀ = M_ns := by
      have hG := (gramMatrix_posSemidef fun i : Fin 5 => passiveRefFlow V_ns (u0_map (Pi.single i 1))).isHermitian
      have hH : M_ns.IsHermitian := by
        rw [show M_ns = periodicViscosityMatrix u0_map V_ns V from rfl, periodicViscosityMatrix,
          Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hG.eq]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
    have hq_eq : quadForm (moorePenroseSymm (M_ns - M_ref)) Sigma_act =
        4 * quadForm (M_ns * moorePenroseSymm (M_ns - M_ref) * M_ns) E := by
      rw [hSigma_eq]
      simp only [quadForm, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_neg, neg_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have h1 : dotProduct (M_ns.mulVec E)
          ((moorePenroseSymm (M_ns - M_ref)).mulVec (M_ns.mulVec E)) =
          dotProduct E ((M_ns * moorePenroseSymm (M_ns - M_ref) * M_ns).mulVec E) := by
        calc dotProduct (M_ns.mulVec E) ((moorePenroseSymm (M_ns - M_ref)).mulVec (M_ns.mulVec E))
            = dotProduct ((moorePenroseSymm (M_ns - M_ref)).mulVec (M_ns.mulVec E)) (M_ns.mulVec E) :=
              dotProduct_comm _ _
          _ = dotProduct (M_nsᵀ.mulVec ((moorePenroseSymm (M_ns - M_ref)).mulVec (M_ns.mulVec E))) E := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
          _ = dotProduct E ((M_ns * moorePenroseSymm (M_ns - M_ref) * M_ns).mulVec E) := by
              rw [hM_symm, dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1]; ring
    rw [hq_eq] at hfloor
    linarith

/-- Theorem 1(B) (Concentric-shell zero-gap streamfunction witness): Unconditional verification that f(r) = 3r^5 - 7r^3 + 7 - 3r^-2 satisfies f(1) = f'(1) = f''(1) = 0 and f(2) != 0. Neither Delta Phi = 0 nor Phi_ps > 0 is stated in Lean. -/
theorem thm1B_zero_gap_shell_witness :
    zeroGapShellF 1 = 0 ∧
    deriv zeroGapShellF 1 = 0 ∧
    deriv (deriv zeroGapShellF) 1 = 0 ∧
    zeroGapShellF 2 ≠ 0 := by
  let g : ℝ → ℝ := fun r => 15 * r ^ 4 - 21 * r ^ 2 + 6 * r ^ (-3 : ℤ)
  have hderiv1 : ∀ r : ℝ, r ≠ 0 → HasDerivAt zeroGapShellF (g r) r := by
    intro r hr
    have h1 : HasDerivAt (fun x : ℝ => 3 * x ^ 5) (3 * (5 * r ^ 4)) r :=
      (hasDerivAt_pow 5 r).const_mul 3
    have h2 : HasDerivAt (fun x : ℝ => 7 * x ^ 3) (7 * (3 * r ^ 2)) r :=
      (hasDerivAt_pow 3 r).const_mul 7
    have h3 : HasDerivAt (fun _ : ℝ => (7 : ℝ)) 0 r := hasDerivAt_const r 7
    have h4 : HasDerivAt (fun x : ℝ => 3 * x ^ (-2 : ℤ))
        (3 * ((-2 : ℤ) * r ^ ((-2 : ℤ) - 1))) r :=
      (hasDerivAt_zpow (-2 : ℤ) r (Or.inl hr)).const_mul 3
    have hall := ((h1.sub h2).add h3).sub h4
    convert hall using 1
    · ext x; simp [zeroGapShellF]
    · have hexp : (-2 : ℤ) - 1 = (-3 : ℤ) := by norm_num
      rw [hexp]; push_cast; ring
  have hev : deriv zeroGapShellF =ᶠ[𝓝 (1 : ℝ)] g := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with r hr
    exact (hderiv1 r hr).deriv
  have hderiv2 : HasDerivAt g 0 1 := by
    have h1 : HasDerivAt (fun x : ℝ => 15 * x ^ 4) (15 * (4 * (1 : ℝ) ^ 3)) 1 :=
      (hasDerivAt_pow 4 1).const_mul 15
    have h2 : HasDerivAt (fun x : ℝ => 21 * x ^ 2) (21 * (2 * (1 : ℝ) ^ 1)) 1 :=
      (hasDerivAt_pow 2 1).const_mul 21
    have h3 : HasDerivAt (fun x : ℝ => 6 * x ^ (-3 : ℤ))
        (6 * ((-3 : ℤ) * (1 : ℝ) ^ ((-3 : ℤ) - 1))) 1 :=
      (hasDerivAt_zpow (-3 : ℤ) 1 (Or.inl one_ne_zero)).const_mul 6
    have hall := (h1.sub h2).add h3
    convert hall using 1
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [zeroGapShellF]
  · rw [(hderiv1 1 one_ne_zero).deriv]; dsimp only [g]; norm_num
  · rw [hev.deriv_eq, hderiv2.deriv]
  · simp only [zeroGapShellF]; norm_num

/-! ## Part (C): Time-Averaged and Ensemble-Averaged Chaotic Active Turbulence -/

/-- Theorem 1(C)(i) (Probability/finite-window averaged laws and a.e. equality): Probability-measure averaged parabola, superfluidity floors (P_ext_bar <= 0), zero-reference strict ceiling < 1 (for P_out_bar > 0, Phi_ref_bar = 0), and Stokes-Carnot ceiling with a.e. equality iff (requiring positive mean gap, P_out_bar > 0, and Phi_ref_bar > 0) from a.e. orthogonality and integrability. 3D Stokes PDE orthogonality is not formalized. -/
theorem thm1C_probability_average_laws
    {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u_ns u_ref u_act : Ω → H)
    (horth_act : ∀ᵐ t ∂μ, @inner ℝ H _ (u_ref t) (u_act t) = 0)
    (horth_diff : ∀ᵐ t ∂μ, @inner ℝ H _ (u_ref t) (u_ns t - u_ref t) = 0)
    (h_ns : Integrable (fun t => dissipation (u_ns t)) μ)
    (h_ref : Integrable (fun t => dissipation (u_ref t)) μ)
    (h_act : Integrable (fun t => dissipation (u_act t)) μ)
    (h_cross : Integrable (fun t => @inner ℝ H _ (u_ns t) (u_act t)) μ)
    (hgap : ∫ t, dissipation (u_ref t) ∂μ < ∫ t, dissipation (u_ns t) ∂μ) :
    let Phi_ns_bar := ∫ t, dissipation (u_ns t) ∂μ
    let Phi_ref_bar := ∫ t, dissipation (u_ref t) ∂μ
    let Phi_act_bar := ∫ t, dissipation (u_act t) ∂μ
    let Phi_tot_bar := ∫ t, dissipation (u_ns t + u_act t) ∂μ
    let P_ext_bar := ∫ t, @inner ℝ H _ (u_ns t) (u_ns t + u_act t) ∂μ
    let P_in_bar := Phi_tot_bar - P_ext_bar
    let P_out_bar := -P_ext_bar
    let Delta_bar := Phi_ns_bar - Phi_ref_bar
    |P_ext_bar - Phi_ns_bar| ≤ Real.sqrt (Phi_act_bar * Delta_bar) ∧
    Phi_ref_bar + (P_ext_bar - Phi_ref_bar) ^ 2 / Delta_bar ≤ Phi_tot_bar ∧
    (P_ext_bar - Phi_ns_bar) * (P_ext_bar - Phi_ref_bar) / Delta_bar ≤ P_in_bar ∧
    (P_ext_bar ≤ 0 →
      superfluidityFloor Phi_ns_bar Phi_ref_bar ≤ Phi_act_bar ∧
      superfluidityInputFloor Phi_ns_bar Phi_ref_bar ≤ P_in_bar) ∧
    (0 < P_out_bar → 0 < Phi_ref_bar →
      let alpha_bar := optimalAlpha Phi_ns_bar Phi_ref_bar
      0 < P_in_bar ∧
      P_in_bar - ((Real.sqrt Phi_ns_bar + Real.sqrt Phi_ref_bar) /
        (Real.sqrt Phi_ns_bar - Real.sqrt Phi_ref_bar)) * P_out_bar =
        ∫ t, dissipation (u_act t - alpha_bar • (u_ref t - u_ns t)) ∂μ ∧
      P_out_bar / P_in_bar ≤ stokesCarnotCeiling Phi_ns_bar Phi_ref_bar ∧
      (P_out_bar / P_in_bar = stokesCarnotCeiling Phi_ns_bar Phi_ref_bar ↔
        (∀ᵐ t ∂μ, u_act t = alpha_bar • (u_ref t - u_ns t)))) ∧
    (0 < P_out_bar → Phi_ref_bar = 0 → 0 < P_in_bar ∧ P_out_bar / P_in_bar < 1) := by
  dsimp only
  set Phi_ns_bar := ∫ t, dissipation (u_ns t) ∂μ
  set Phi_ref_bar := ∫ t, dissipation (u_ref t) ∂μ
  set Phi_act_bar := ∫ t, dissipation (u_act t) ∂μ
  set P_ext_bar := ∫ t, @inner ℝ H _ (u_ns t) (u_ns t + u_act t) ∂μ
  have hPext_eq : P_ext_bar = Phi_ns_bar + ∫ t, @inner ℝ H _ (u_ns t) (u_act t) ∂μ := by
    have heq : (fun t => @inner ℝ H _ (u_ns t) (u_ns t + u_act t)) =
        fun t => dissipation (u_ns t) + @inner ℝ H _ (u_ns t) (u_act t) := by
      ext t; rw [inner_add_right, real_inner_self_eq_norm_sq, dissipation]
    simp only [P_ext_bar, heq]
    exact integral_add h_ns h_cross
  have hadd_int : ∀ (a b : Ω → ℝ), Integrable a μ → Integrable b μ →
      (∫ t, (a t + b t) ∂μ) = (∫ t, a t ∂μ) + ∫ t, b t ∂μ := fun _ _ ha hb => integral_add ha hb
  have hsub_int : ∀ (a b : Ω → ℝ), Integrable a μ → Integrable b μ →
      (∫ t, (a t - b t) ∂μ) = (∫ t, a t ∂μ) - ∫ t, b t ∂μ := fun _ _ ha hb => integral_sub ha hb
  have htot_eq : (∫ t, dissipation (u_ns t + u_act t) ∂μ) =
      2 * P_ext_bar - Phi_ns_bar + Phi_act_bar := by
    have heq : (fun t => dissipation (u_ns t + u_act t)) =
        fun t => dissipation (u_ns t) + 2 * @inner ℝ H _ (u_ns t) (u_act t) +
          dissipation (u_act t) := by
      ext t; simp only [dissipation, norm_add_sq_real]
    have h12 : Integrable (fun t => dissipation (u_ns t) + 2 * @inner ℝ H _ (u_ns t) (u_act t)) μ :=
      h_ns.add (h_cross.const_mul 2)
    rw [heq, hadd_int _ _ h12 h_act, hadd_int _ _ h_ns (h_cross.const_mul 2), integral_const_mul]
    linarith [hPext_eq]
  have hquad_ae : ∀ lam : ℝ,
      (fun t => dissipation (u_act t - lam • (u_ns t - u_ref t))) =ᵐ[μ]
      fun t => dissipation (u_act t) - 2 * lam * @inner ℝ H _ (u_ns t) (u_act t) +
        lam ^ 2 * (dissipation (u_ns t) - dissipation (u_ref t)) := by
    intro lam
    filter_upwards [horth_act, horth_diff] with t hta htd
    have hp : dissipation (u_ns t - u_ref t) = dissipation (u_ns t) - dissipation (u_ref t) := by
      have hsum : u_ns t = u_ref t + (u_ns t - u_ref t) := by abel
      have := dissipation_add_of_inner_eq_zero htd
      rw [← hsum] at this; linarith
    have hin : @inner ℝ H _ (u_ns t - u_ref t) (u_act t) = @inner ℝ H _ (u_ns t) (u_act t) := by
      rw [inner_sub_left, hta, sub_zero]
    rw [dissipation, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, real_inner_comm (u_ns t - u_ref t) (u_act t), hin]
    have hp' : ‖u_ns t - u_ref t‖ ^ 2 = dissipation (u_ns t) - dissipation (u_ref t) := hp
    rw [hp']
    simp only [dissipation]; ring
  have hquad_int : ∀ lam : ℝ,
      Integrable (fun t => dissipation (u_act t - lam • (u_ns t - u_ref t))) μ ∧
      (∫ t, dissipation (u_act t - lam • (u_ns t - u_ref t)) ∂μ) =
        Phi_act_bar - 2 * lam * (P_ext_bar - Phi_ns_bar) + lam ^ 2 * (Phi_ns_bar - Phi_ref_bar) := by
    intro lam
    have h1 : Integrable (fun t => dissipation (u_act t) - 2 * lam * @inner ℝ H _ (u_ns t) (u_act t)) μ :=
      h_act.sub (h_cross.const_mul (2 * lam))
    have h2 : Integrable (fun t => lam ^ 2 * (dissipation (u_ns t) - dissipation (u_ref t))) μ :=
      (h_ns.sub h_ref).const_mul (lam ^ 2)
    have hint_rhs : Integrable (fun t => dissipation (u_act t) -
        2 * lam * @inner ℝ H _ (u_ns t) (u_act t) +
        lam ^ 2 * (dissipation (u_ns t) - dissipation (u_ref t))) μ := h1.add h2
    refine ⟨hint_rhs.congr (hquad_ae lam).symm, ?_⟩
    rw [integral_congr_ae (hquad_ae lam), hadd_int _ _ h1 h2,
      hsub_int _ _ h_act (h_cross.const_mul (2 * lam)), integral_const_mul, integral_const_mul,
      hsub_int _ _ h_ns h_ref]
    change Phi_act_bar - 2 * lam * (∫ t, @inner ℝ H _ (u_ns t) (u_act t) ∂μ) +
        lam ^ 2 * (Phi_ns_bar - Phi_ref_bar) = _
    rw [hPext_eq]; ring
  have hquad : ∀ lam : ℝ,
      0 ≤ Phi_act_bar - 2 * lam * (P_ext_bar - Phi_ns_bar) +
        lam ^ 2 * (Phi_ns_bar - Phi_ref_bar) := by
    intro lam
    rw [← (hquad_int lam).2]
    exact integral_nonneg fun t => sq_nonneg _
  have href_nn : 0 ≤ Phi_ref_bar := integral_nonneg fun t => sq_nonneg _
  have hact_nn : 0 ≤ Phi_act_bar := integral_nonneg fun t => sq_nonneg _
  have hsc := scalar_carnot_algebra href_nn hact_nn hgap hquad
  rcases hsc with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h1, by rw [htot_eq]; exact h2, by rw [htot_eq]; exact h3, ?_, ?_, ?_⟩
  · intro hle0
    have := h4 hle0
    exact ⟨this.1, by rw [htot_eq]; exact this.2⟩
  · intro hPout hPhi_ref_pos
    rcases h5 hPout hPhi_ref_pos with ⟨hPin_pos, _, hceil, hiff⟩
    set alpha_bar := optimalAlpha Phi_ns_bar Phi_ref_bar
    have hsub_fun : (fun t => dissipation (u_act t - alpha_bar • (u_ref t - u_ns t))) =
        fun t => dissipation (u_act t - (-alpha_bar) • (u_ns t - u_ref t)) := by
      ext t; congr 1; rw [neg_smul, ← smul_neg, neg_sub]
    have hdev_id : (∫ t, dissipation (u_ns t + u_act t) ∂μ) - P_ext_bar -
        ((Real.sqrt Phi_ns_bar + Real.sqrt Phi_ref_bar) /
          (Real.sqrt Phi_ns_bar - Real.sqrt Phi_ref_bar)) * (-P_ext_bar) =
        ∫ t, dissipation (u_act t - alpha_bar • (u_ref t - u_ns t)) ∂μ := by
      rw [htot_eq, hsub_fun, (hquad_int (-alpha_bar)).2]
      have hns_pos : 0 < Phi_ns_bar := lt_of_le_of_lt href_nn hgap
      have hsr_sub : Real.sqrt Phi_ns_bar - Real.sqrt Phi_ref_bar ≠ 0 :=
        ne_of_gt (sub_pos.mpr (Real.sqrt_lt_sqrt href_nn hgap))
      have hs_sq : Real.sqrt Phi_ns_bar ^ 2 = Phi_ns_bar := Real.sq_sqrt (le_of_lt hns_pos)
      have hr_sq : Real.sqrt Phi_ref_bar ^ 2 = Phi_ref_bar := Real.sq_sqrt (le_of_lt hPhi_ref_pos)
      simp only [alpha_bar, optimalAlpha]
      field_simp [hsr_sub]
      nlinarith [hs_sq, hr_sq]
    refine ⟨by rw [htot_eq]; exact hPin_pos, hdev_id, by rw [htot_eq]; exact hceil, ?_⟩
    rw [htot_eq, hiff, ← htot_eq, hdev_id]
    have hint_dev : Integrable (fun t => dissipation (u_act t - alpha_bar • (u_ref t - u_ns t))) μ := by
      rw [hsub_fun]; exact (hquad_int (-alpha_bar)).1
    rw [integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => show 0 ≤ dissipation (u_act t - alpha_bar • (u_ref t - u_ns t)) from sq_nonneg _)
      hint_dev]
    constructor
    · intro hae
      filter_upwards [hae] with t ht
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
    · intro hae
      filter_upwards [hae] with t ht
      simp [ht, dissipation]
  · intro hPout href0
    have := h6 hPout href0
    rw [htot_eq]; exact this

/-- Theorem 1(C) (Probability-averaged 5x5 deviatoric Moore-Penrose floor): Probability-averaged PSD ordering, range feasibility, and Moore-Penrose dissipation floor from V > 0, a.e. nonnegative Phi_act, a.e. instantaneous PSD ordering M_ns - M_ref >= 0, a.e. Cauchy-Schwarz stress bound hinst, and integrability. -/
theorem thm1C_averaged_deviatoric_moore_penrose
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V : ℝ} (hV : 0 < V)
    (Φ_act : Ω → ℝ) (Sigma_act : Ω → Fin 5 → ℝ)
    (M_ns M_ref : Ω → Matrix (Fin 5) (Fin 5) ℝ)
    (hΦ_nn : ∀ᵐ t ∂μ, 0 ≤ Φ_act t)
    (hM_diff : ∀ᵐ t ∂μ, (M_ns t - M_ref t).PosSemidef)
    (hinst : ∀ E : Fin 5 → ℝ, ∀ᵐ t ∂μ,
      |V * dotProduct (Sigma_act t) E| ≤
        Real.sqrt (Φ_act t * (2 * V * quadForm (M_ns t - M_ref t) E)))
    (hΦ_int : Integrable Φ_act μ)
    (hSigma_int : ∀ i : Fin 5, Integrable (fun t => Sigma_act t i) μ)
    (hM_ns_int : ∀ i j : Fin 5, Integrable (fun t => M_ns t i j) μ)
    (hM_ref_int : ∀ i j : Fin 5, Integrable (fun t => M_ref t i j) μ) :
    let Phi_act_bar := ∫ t, Φ_act t ∂μ
    let Sigma_act_bar : Fin 5 → ℝ := fun i => ∫ t, Sigma_act t i ∂μ
    let M_ns_bar : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of (fun i j => ∫ t, M_ns t i j ∂μ)
    let M_ref_bar : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of (fun i j => ∫ t, M_ref t i j ∂μ)
    (M_ns_bar - M_ref_bar).PosSemidef ∧
    Sigma_act_bar ∈ LinearMap.range (M_ns_bar - M_ref_bar).mulVecLin ∧
    (V / 2) * quadForm (moorePenroseSymm (M_ns_bar - M_ref_bar)) Sigma_act_bar ≤ Phi_act_bar := by
  dsimp only
  set Phi_act_bar := ∫ t, Φ_act t ∂μ
  set Sigma_act_bar : Fin 5 → ℝ := fun i => ∫ t, Sigma_act t i ∂μ
  set M_ns_bar : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of (fun i j => ∫ t, M_ns t i j ∂μ)
  set M_ref_bar : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of (fun i j => ∫ t, M_ref t i j ∂μ)
  have hM_diff_int : ∀ i j : Fin 5, Integrable (fun t => M_ns t i j - M_ref t i j) μ :=
    fun i j => (hM_ns_int i j).sub (hM_ref_int i j)
  have hq_int : ∀ E : Fin 5 → ℝ, Integrable (fun t => quadForm (M_ns t - M_ref t) E) μ := by
    intro E
    have heq : (fun t => quadForm (M_ns t - M_ref t) E) =
        fun t => ∑ i : Fin 5, E i * ∑ j : Fin 5, (M_ns t i j - M_ref t i j) * E j := by
      ext t; simp only [quadForm, dotProduct, Matrix.mulVec, Matrix.sub_apply]
    rw [heq]
    exact integrable_fin5_sum fun i =>
      (integrable_fin5_sum fun j => (hM_diff_int i j).mul_const (E j)).const_mul (E i)
  have hq_bar : ∀ E : Fin 5 → ℝ,
      quadForm (M_ns_bar - M_ref_bar) E = ∫ t, quadForm (M_ns t - M_ref t) E ∂μ := by
    intro E
    have heq : (fun t => quadForm (M_ns t - M_ref t) E) =
        fun t => ∑ i : Fin 5, E i * ∑ j : Fin 5, (M_ns t i j - M_ref t i j) * E j := by
      ext t; simp only [quadForm, dotProduct, Matrix.mulVec, Matrix.sub_apply]
    rw [heq, integral_fin5_sum fun i =>
      (integrable_fin5_sum fun j => (hM_diff_int i j).mul_const (E j)).const_mul (E i)]
    simp only [quadForm, dotProduct, Matrix.mulVec, Matrix.sub_apply, M_ns_bar, M_ref_bar,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_fin5_sum fun j =>
      (hM_diff_int i j).mul_const (E j)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_sub (hM_ns_int i j) (hM_ref_int i j)]
  have hM_bar_psd : (M_ns_bar - M_ref_bar).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, M_ns_bar, M_ref_bar,
        Matrix.of_apply, star_trivial]
      rw [← integral_sub (hM_ns_int j i) (hM_ref_int j i),
        ← integral_sub (hM_ns_int i j) (hM_ref_int i j)]
      refine integral_congr_ae ?_
      filter_upwards [hM_diff] with t ht
      have hsym := congr_fun (congr_fun ht.isHermitian.eq i) j
      simpa [Matrix.conjTranspose_apply, Matrix.sub_apply, star_trivial] using hsym
    · intro E
      simp only [star_trivial]
      change 0 ≤ quadForm (M_ns_bar - M_ref_bar) E
      rw [hq_bar E]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hM_diff] with t ht
      simpa [quadForm] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp ht).2 E
  have hPhi_bar_nn : 0 ≤ Phi_act_bar := integral_nonneg_of_ae hΦ_nn
  have hc_nn : 0 ≤ (2 / V) * Phi_act_bar := by positivity
  have hcs : ∀ E : Fin 5 → ℝ,
      |dotProduct Sigma_act_bar E| ≤
        Real.sqrt (((2 / V) * Phi_act_bar) * quadForm (M_ns_bar - M_ref_bar) E) := by
    intro E
    set A := Phi_act_bar
    set B := 2 * V * quadForm (M_ns_bar - M_ref_bar) E
    have hB_nn : 0 ≤ B := by
      have hqnn : 0 ≤ quadForm (M_ns_bar - M_ref_bar) E := by
        simpa [quadForm] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_bar_psd).2 E
      positivity
    have hdot_bar : V * dotProduct Sigma_act_bar E = ∫ t, V * dotProduct (Sigma_act t) E ∂μ := by
      have heq : (fun t => V * dotProduct (Sigma_act t) E) =
          fun t => V * ∑ i : Fin 5, Sigma_act t i * E i := rfl
      rw [heq, integral_const_mul, integral_fin5_sum fun i => (hSigma_int i).mul_const (E i)]
      congr 1
      simp only [dotProduct, Sigma_act_bar]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_mul_const]
    have hSig_int : Integrable (fun t => V * dotProduct (Sigma_act t) E) μ :=
      (integrable_fin5_sum fun i => (hSigma_int i).mul_const (E i)).const_mul V
    have hamgm_all : ∀ s : ℝ, 0 < s →
        |V * dotProduct Sigma_act_bar E| ≤ (s / 2) * A + (2 * s)⁻¹ * B := by
      intro s hs
      have hstep1 : |V * dotProduct Sigma_act_bar E| ≤ ∫ t, |V * dotProduct (Sigma_act t) E| ∂μ := by
        rw [hdot_bar]
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t => V * dotProduct (Sigma_act t) E)
      have hupper_int : Integrable (fun t => (s / 2) * Φ_act t +
          (2 * s)⁻¹ * (2 * V * quadForm (M_ns t - M_ref t) E)) μ :=
        (hΦ_int.const_mul (s / 2)).add (((hq_int E).const_mul (2 * V)).const_mul (2 * s)⁻¹)
      have hstep2 : (∫ t, |V * dotProduct (Sigma_act t) E| ∂μ) ≤
          ∫ t, ((s / 2) * Φ_act t + (2 * s)⁻¹ * (2 * V * quadForm (M_ns t - M_ref t) E)) ∂μ := by
        refine integral_mono_ae hSig_int.abs hupper_int ?_
        filter_upwards [hinst E, hΦ_nn, hM_diff] with t hti hta htm
        have htb : 0 ≤ 2 * V * quadForm (M_ns t - M_ref t) E := by
          have : 0 ≤ quadForm (M_ns t - M_ref t) E := by
            simpa [quadForm] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp htm).2 E
          positivity
        have hamgm : Real.sqrt (Φ_act t * (2 * V * quadForm (M_ns t - M_ref t) E)) ≤
            (s / 2) * Φ_act t + (2 * s)⁻¹ * (2 * V * quadForm (M_ns t - M_ref t) E) := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          have hcancel : (s / 2) * (2 * s)⁻¹ = (1 / 4 : ℝ) := by field_simp [ne_of_gt hs]; ring
          nlinarith [sq_nonneg ((s / 2) * Φ_act t - (2 * s)⁻¹ * (2 * V * quadForm (M_ns t - M_ref t) E)),
            hcancel]
        exact le_trans hti hamgm
      have hstep3 : (∫ t, ((s / 2) * Φ_act t +
            (2 * s)⁻¹ * (2 * V * quadForm (M_ns t - M_ref t) E)) ∂μ) =
          (s / 2) * A + (2 * s)⁻¹ * B := by
        rw [integral_add (hΦ_int.const_mul (s / 2)) (((hq_int E).const_mul (2 * V)).const_mul (2 * s)⁻¹),
          integral_const_mul, integral_const_mul, integral_const_mul, ← hq_bar E]
      linarith
    have hVbound : |V * dotProduct Sigma_act_bar E| ≤ Real.sqrt (A * B) := by
      by_cases hA0 : A = 0
      · have hX0 : |V * dotProduct Sigma_act_bar E| = 0 := by
          by_contra hne
          have hXpos : 0 < |V * dotProduct Sigma_act_bar E| :=
            lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
          set s := B / |V * dotProduct Sigma_act_bar E| + 1
          have hs : 0 < s := by positivity
          have hle := hamgm_all s hs
          rw [hA0, mul_zero, zero_add] at hle
          have hlt : (2 * s)⁻¹ * B < |V * dotProduct Sigma_act_bar E| := by
            rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
            have hmul : B / |V * dotProduct Sigma_act_bar E| * |V * dotProduct Sigma_act_bar E| = B :=
              div_mul_cancel₀ B (ne_of_gt hXpos)
            nlinarith
          linarith
        rw [hX0]; exact Real.sqrt_nonneg _
      · by_cases hB0 : B = 0
        · have hX0 : |V * dotProduct Sigma_act_bar E| = 0 := by
            by_contra hne
            have hXpos : 0 < |V * dotProduct Sigma_act_bar E| :=
              lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
            have hApos : 0 < A := lt_of_le_of_ne hPhi_bar_nn (Ne.symm hA0)
            set s := |V * dotProduct Sigma_act_bar E| / A
            have hs : 0 < s := div_pos hXpos hApos
            have hle := hamgm_all s hs
            rw [hB0, mul_zero, add_zero] at hle
            have hcalc : (s / 2) * A = |V * dotProduct Sigma_act_bar E| / 2 := by
              dsimp only [s]; field_simp [ne_of_gt hApos]
            linarith
          rw [hX0]; exact Real.sqrt_nonneg _
        · have hApos : 0 < A := lt_of_le_of_ne hPhi_bar_nn (Ne.symm hA0)
          have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
          set s := Real.sqrt (B / A)
          have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hBpos hApos)
          have hle := hamgm_all s hs
          have hcalc : (s / 2) * A + (2 * s)⁻¹ * B = Real.sqrt (A * B) := by
            have hs_sq : s ^ 2 = B / A := Real.sq_sqrt (le_of_lt (div_pos hBpos hApos))
            have hrt_sq : Real.sqrt (A * B) ^ 2 = A * B := Real.sq_sqrt (by positivity)
            have heq_sq : ((s / 2) * A + (2 * s)⁻¹ * B) ^ 2 = Real.sqrt (A * B) ^ 2 := by
              rw [hrt_sq]
              have hA_ne : A ≠ 0 := ne_of_gt hApos
              have hs_ne : s ≠ 0 := ne_of_gt hs
              field_simp [hs_ne]
              have h1 : s ^ 2 * A = B := by rw [hs_sq]; field_simp [hA_ne]
              have h2 : s ^ 4 * A ^ 2 = B ^ 2 := by
                calc s ^ 4 * A ^ 2 = (s ^ 2 * A) ^ 2 := by ring
                  _ = B ^ 2 := by rw [h1]
              nlinarith [h1, h2]
            have hnn1 : 0 ≤ (s / 2) * A + (2 * s)⁻¹ * B := by positivity
            have hnn2 : 0 ≤ Real.sqrt (A * B) := Real.sqrt_nonneg _
            nlinarith
          linarith
    rw [abs_mul, abs_of_pos hV] at hVbound
    have hdiv : |dotProduct Sigma_act_bar E| ≤ V⁻¹ * Real.sqrt (A * B) := by
      have := mul_le_mul_of_nonneg_left hVbound (le_of_lt (inv_pos.mpr hV))
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hV), one_mul] at this
      exact this
    have hrhs_eq : V⁻¹ * Real.sqrt (A * B) =
        Real.sqrt (((2 / V) * Phi_act_bar) * quadForm (M_ns_bar - M_ref_bar) E) := by
      rw [show V⁻¹ = Real.sqrt (V⁻¹ ^ 2) from (Real.sqrt_sq (le_of_lt (inv_pos.mpr hV))).symm,
        ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      dsimp only [A, B]
      field_simp [ne_of_gt hV]
    linarith
  obtain ⟨hmem, hpinv⟩ := posSemidef_range_and_pinv_le_of_cauchy_schwarz hM_bar_psd hc_nn hcs
  have hfloor : (V / 2) * quadForm (moorePenroseSymm (M_ns_bar - M_ref_bar)) Sigma_act_bar ≤
      Phi_act_bar := by
    have := mul_le_mul_of_nonneg_left hpinv (le_of_lt (by positivity : (0 : ℝ) < V / 2))
    have hsimp : (V / 2) * ((2 / V) * Phi_act_bar) = Phi_act_bar := by field_simp [ne_of_gt hV]
    linarith
  exact ⟨hM_bar_psd, hmem, hfloor⟩

/-- Theorem 1(C)(ii) (Infinite-time Cesaro averaged laws and mean-square equality): Infinite-time Cesaro averaged parabola, superfluidity floors (P_ext_bar <= 0), and Stokes-Carnot ceiling with Cesaro mean-square equality iff (requiring positive mean gap, P_out_bar > 0, and Phi_ref_bar > 0) from pointwise orthogonality, local interval integrability, and the stated Cesaro limits (no zero-reference strict ceiling). -/
theorem thm1C_cesaro_average_laws
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u_ns u_ref u_act : ℝ → H)
    {Phi_ns_bar Phi_ref_bar Phi_act_bar P_ext_bar : ℝ}
    (horth_act : ∀ t : ℝ, 0 ≤ t → @inner ℝ H _ (u_ref t) (u_act t) = 0)
    (horth_diff : ∀ t : ℝ, 0 ≤ t → @inner ℝ H _ (u_ref t) (u_ns t - u_ref t) = 0)
    (hloc_ns : ∀ T : ℝ, 0 < T → IntervalIntegrable (fun t => dissipation (u_ns t)) volume 0 T)
    (hloc_ref : ∀ T : ℝ, 0 < T → IntervalIntegrable (fun t => dissipation (u_ref t)) volume 0 T)
    (hloc_act : ∀ T : ℝ, 0 < T → IntervalIntegrable (fun t => dissipation (u_act t)) volume 0 T)
    (hloc_cross : ∀ T : ℝ, 0 < T →
      IntervalIntegrable (fun t => @inner ℝ H _ (u_ns t) (u_act t)) volume 0 T)
    (ht_ns : Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T, dissipation (u_ns t)) atTop (𝓝 Phi_ns_bar))
    (ht_ref : Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T, dissipation (u_ref t)) atTop (𝓝 Phi_ref_bar))
    (ht_act : Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T, dissipation (u_act t)) atTop (𝓝 Phi_act_bar))
    (ht_ext : Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T,
      @inner ℝ H _ (u_ns t) (u_ns t + u_act t)) atTop (𝓝 P_ext_bar))
    (hgap : Phi_ref_bar < Phi_ns_bar) :
    let Phi_tot_bar := 2 * P_ext_bar - Phi_ns_bar + Phi_act_bar
    let P_in_bar := Phi_tot_bar - P_ext_bar
    let P_out_bar := -P_ext_bar
    let Delta_bar := Phi_ns_bar - Phi_ref_bar
    0 ≤ Phi_ref_bar ∧ 0 ≤ Phi_act_bar ∧
    |P_ext_bar - Phi_ns_bar| ≤ Real.sqrt (Phi_act_bar * Delta_bar) ∧
    Phi_ref_bar + (P_ext_bar - Phi_ref_bar) ^ 2 / Delta_bar ≤ Phi_tot_bar ∧
    (P_ext_bar - Phi_ns_bar) * (P_ext_bar - Phi_ref_bar) / Delta_bar ≤ P_in_bar ∧
    (P_ext_bar ≤ 0 →
      superfluidityFloor Phi_ns_bar Phi_ref_bar ≤ Phi_act_bar ∧
      superfluidityInputFloor Phi_ns_bar Phi_ref_bar ≤ P_in_bar) ∧
    (0 < P_out_bar → 0 < Phi_ref_bar →
      let alpha_bar := optimalAlpha Phi_ns_bar Phi_ref_bar
      0 < P_in_bar ∧
      P_out_bar / P_in_bar ≤ stokesCarnotCeiling Phi_ns_bar Phi_ref_bar ∧
      (P_out_bar / P_in_bar = stokesCarnotCeiling Phi_ns_bar Phi_ref_bar ↔
        Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T,
          dissipation (u_act t - alpha_bar • (u_ref t - u_ns t))) atTop (𝓝 0))) := by
  dsimp only
  have href_nn : 0 ≤ Phi_ref_bar := by
    refine ge_of_tendsto ht_ref ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hT))
      (intervalIntegral.integral_nonneg (le_of_lt hT) fun t _ => sq_nonneg _)
  have hact_nn : 0 ≤ Phi_act_bar := by
    refine ge_of_tendsto ht_act ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hT))
      (intervalIntegral.integral_nonneg (le_of_lt hT) fun t _ => sq_nonneg _)
  have ht_cross : Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T, @inner ℝ H _ (u_ns t) (u_act t))
      atTop (𝓝 (P_ext_bar - Phi_ns_bar)) := by
    refine (ht_ext.sub ht_ns).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have heq : (fun t => @inner ℝ H _ (u_ns t) (u_ns t + u_act t)) =
        fun t => dissipation (u_ns t) + @inner ℝ H _ (u_ns t) (u_act t) := by
      ext t; rw [inner_add_right, real_inner_self_eq_norm_sq, dissipation]
    rw [heq, intervalIntegral.integral_add (hloc_ns T hT) (hloc_cross T hT)]
    ring
  have ht_quad : ∀ lam : ℝ,
      Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T,
        dissipation (u_act t - lam • (u_ns t - u_ref t)))
      atTop (𝓝 (Phi_act_bar - 2 * lam * (P_ext_bar - Phi_ns_bar) +
        lam ^ 2 * (Phi_ns_bar - Phi_ref_bar))) := by
    intro lam
    have ht_rhs := (ht_act.sub (ht_cross.const_mul (2 * lam))).add
      ((ht_ns.sub ht_ref).const_mul (lam ^ 2))
    refine ht_rhs.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hcongr : (∫ t in (0 : ℝ)..T, dissipation (u_act t - lam • (u_ns t - u_ref t))) =
        ∫ t in (0 : ℝ)..T, (dissipation (u_act t) - 2 * lam * @inner ℝ H _ (u_ns t) (u_act t) +
          lam ^ 2 * (dissipation (u_ns t) - dissipation (u_ref t))) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht0 : 0 ≤ t := by
        rw [Set.uIcc_of_le (le_of_lt hT)] at ht; exact ht.1
      have hta := horth_act t ht0
      have htd := horth_diff t ht0
      have hp : dissipation (u_ns t - u_ref t) = dissipation (u_ns t) - dissipation (u_ref t) := by
        have hsum : u_ns t = u_ref t + (u_ns t - u_ref t) := by abel
        have := dissipation_add_of_inner_eq_zero htd
        rw [← hsum] at this; linarith
      have hin : @inner ℝ H _ (u_ns t - u_ref t) (u_act t) = @inner ℝ H _ (u_ns t) (u_act t) := by
        rw [inner_sub_left, hta, sub_zero]
      rw [dissipation, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm (u_ns t - u_ref t) (u_act t), hin]
      have hp' : ‖u_ns t - u_ref t‖ ^ 2 = dissipation (u_ns t) - dissipation (u_ref t) := hp
      rw [hp']; simp only [dissipation]; ring
    rw [hcongr,
      intervalIntegral.integral_add ((hloc_act T hT).sub ((hloc_cross T hT).const_mul (2 * lam)))
        (((hloc_ns T hT).sub (hloc_ref T hT)).const_mul (lam ^ 2)),
      intervalIntegral.integral_sub (hloc_act T hT) ((hloc_cross T hT).const_mul (2 * lam)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hloc_ns T hT) (hloc_ref T hT)]
    ring
  have hquad : ∀ lam : ℝ,
      0 ≤ Phi_act_bar - 2 * lam * (P_ext_bar - Phi_ns_bar) +
        lam ^ 2 * (Phi_ns_bar - Phi_ref_bar) := by
    intro lam
    refine ge_of_tendsto (ht_quad lam) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hT))
      (intervalIntegral.integral_nonneg (le_of_lt hT) fun t _ => sq_nonneg _)
  have hsc := scalar_carnot_algebra href_nn hact_nn hgap hquad
  rcases hsc with ⟨h1, h2, h3, h4, h5, _⟩
  refine ⟨href_nn, hact_nn, h1, h2, h3, h4, ?_⟩
  intro hPout hPhi_ref_pos
  rcases h5 hPout hPhi_ref_pos with ⟨hPin_pos, _, hceil, hiff⟩
  refine ⟨hPin_pos, hceil, ?_⟩
  rw [hiff]
  set alpha_bar := optimalAlpha Phi_ns_bar Phi_ref_bar
  have hlim_eq : Phi_act_bar - 2 * (-alpha_bar) * (P_ext_bar - Phi_ns_bar) +
      (-alpha_bar) ^ 2 * (Phi_ns_bar - Phi_ref_bar) =
      2 * P_ext_bar - Phi_ns_bar + Phi_act_bar - P_ext_bar -
        ((Real.sqrt Phi_ns_bar + Real.sqrt Phi_ref_bar) /
          (Real.sqrt Phi_ns_bar - Real.sqrt Phi_ref_bar)) * (-P_ext_bar) := by
    have hns_pos : 0 < Phi_ns_bar := lt_of_le_of_lt href_nn hgap
    have hsr_sub : Real.sqrt Phi_ns_bar - Real.sqrt Phi_ref_bar ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.sqrt_lt_sqrt href_nn hgap))
    have hs_sq : Real.sqrt Phi_ns_bar ^ 2 = Phi_ns_bar := Real.sq_sqrt (le_of_lt hns_pos)
    have hr_sq : Real.sqrt Phi_ref_bar ^ 2 = Phi_ref_bar := Real.sq_sqrt (le_of_lt hPhi_ref_pos)
    simp only [alpha_bar, optimalAlpha]
    field_simp [hsr_sub]
    nlinarith [hs_sq, hr_sq]
  have ht_dev : Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T,
      dissipation (u_act t - alpha_bar • (u_ref t - u_ns t)))
      atTop (𝓝 (2 * P_ext_bar - Phi_ns_bar + Phi_act_bar - P_ext_bar -
        ((Real.sqrt Phi_ns_bar + Real.sqrt Phi_ref_bar) /
          (Real.sqrt Phi_ns_bar - Real.sqrt Phi_ref_bar)) * (-P_ext_bar))) := by
    rw [← hlim_eq]
    refine (ht_quad (-alpha_bar)).congr fun T => ?_
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 1
    rw [neg_smul, ← smul_neg, neg_sub]
  constructor
  · intro h0; rw [h0] at ht_dev; exact ht_dev
  · intro ht0; exact tendsto_nhds_unique ht_dev ht0

/-! ## Part (D): Dilute `25/9` Ratio, Interfacial Dissipation, Taylor Droplets & Gears -/

private lemma dilute_carnot_and_superfluidity_asymptotics
    {f g : ℝ → ℝ} {a b : ℝ} (hba : b < a)
    (hf : (fun φ => f φ - (1 + a * φ)) =o[𝓝[>] (0 : ℝ)] id)
    (hg : (fun φ => g φ - (1 + b * φ)) =o[𝓝[>] (0 : ℝ)] id) :
    Tendsto (fun φ => stokesCarnotCeiling (f φ) (g φ) / φ) (𝓝[>] 0) (𝓝 ((a - b) / 4)) ∧
    Tendsto (fun φ => φ * superfluidityFloor (f φ) (g φ)) (𝓝[>] 0) (𝓝 ((a - b)⁻¹)) := by
  have hf_div : Tendsto (fun φ => (f φ - (1 + a * φ)) / φ) (𝓝[>] 0) (𝓝 0) :=
    hf.tendsto_div_nhds_zero
  have hg_div : Tendsto (fun φ => (g φ - (1 + b * φ)) / φ) (𝓝[>] 0) (𝓝 0) :=
    hg.tendsto_div_nhds_zero
  have hφ0 : Tendsto (fun φ : ℝ => φ) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hf1 : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    have ht : Tendsto (fun φ => 1 + a * φ + φ * ((f φ - (1 + a * φ)) / φ))
        (𝓝[>] 0) (𝓝 (1 + a * 0 + 0 * 0)) :=
      (tendsto_const_nhds.add (hφ0.const_mul a)).add (hφ0.mul hf_div)
    simp only [mul_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    field_simp [ne_of_gt hφ]; ring
  have hg1 : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    have ht : Tendsto (fun φ => 1 + b * φ + φ * ((g φ - (1 + b * φ)) / φ))
        (𝓝[>] 0) (𝓝 (1 + b * 0 + 0 * 0)) :=
      (tendsto_const_nhds.add (hφ0.const_mul b)).add (hφ0.mul hg_div)
    simp only [mul_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    field_simp [ne_of_gt hφ]; ring
  have hdiff_div : Tendsto (fun φ => (f φ - g φ) / φ) (𝓝[>] 0) (𝓝 (a - b)) := by
    have ht : Tendsto (fun φ => (a - b) + (f φ - (1 + a * φ)) / φ - (g φ - (1 + b * φ)) / φ)
        (𝓝[>] 0) (𝓝 ((a - b) + 0 - 0)) :=
      (tendsto_const_nhds.add hf_div).sub hg_div
    simp only [add_zero, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    field_simp [ne_of_gt hφ]; ring
  have hf_pos : ∀ᶠ φ in 𝓝[>] (0 : ℝ), 0 < f φ := hf1.eventually (Ioi_mem_nhds zero_lt_one)
  have hg_pos : ∀ᶠ φ in 𝓝[>] (0 : ℝ), 0 < g φ := hg1.eventually (Ioi_mem_nhds zero_lt_one)
  constructor
  · have hden : Tendsto (fun φ => (Real.sqrt (f φ) + Real.sqrt (g φ)) ^ 2) (𝓝[>] 0) (𝓝 4) := by
      have ht := ((Real.continuous_sqrt.tendsto 1 |>.comp hf1).add
        (Real.continuous_sqrt.tendsto 1 |>.comp hg1)).pow 2
      convert ht using 2; simp; norm_num
    have hquot : Tendsto (fun φ => ((f φ - g φ) / φ) / (Real.sqrt (f φ) + Real.sqrt (g φ)) ^ 2)
        (𝓝[>] 0) (𝓝 ((a - b) / 4)) :=
      hdiff_div.div hden (by norm_num)
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hf_pos, hg_pos] with φ (hφ : 0 < φ) hfp hgp
    simp only [stokesCarnotCeiling]
    have hs_pos : 0 < Real.sqrt (f φ) + Real.sqrt (g φ) :=
      add_pos (Real.sqrt_pos.mpr hfp) (Real.sqrt_pos.mpr hgp)
    have hsf : Real.sqrt (f φ) ^ 2 = f φ := Real.sq_sqrt (le_of_lt hfp)
    have hsg : Real.sqrt (g φ) ^ 2 = g φ := Real.sq_sqrt (le_of_lt hgp)
    field_simp [ne_of_gt hφ, ne_of_gt hs_pos]
    nlinarith [hsf, hsg]
  · have hnum : Tendsto (fun φ => (f φ) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa using hf1.pow 2
    have hquot : Tendsto (fun φ => (f φ) ^ 2 / ((f φ - g φ) / φ))
        (𝓝[>] 0) (𝓝 (1 / (a - b))) :=
      hnum.div hdiff_div (ne_of_gt (sub_pos.mpr hba))
    rw [one_div] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    simp only [superfluidityFloor]
    field_simp [ne_of_gt hφ]

/-- Theorem 1(D) (Dilute sphere 25/9 deformation gain asymptotics): Derives exact 3/8, 25/24, 25/9, 2/3, 6/25, and 9/25 dilute limits as phi -> 0+ from first-order expansions mu_ns = 1 + 5/2*phi + o(phi), mu_ps = 1 + phi + o(phi), mu_void = 1 - 5/3*phi + o(phi). -/
theorem thm1D_dilute_25_over_9_asymptotics
    (μ_ns μ_ps μ_void : ℝ → ℝ)
    (h_ns : (fun φ => μ_ns φ - (1 + (5 / 2 : ℝ) * φ)) =o[𝓝[>] (0 : ℝ)] id)
    (h_ps : (fun φ => μ_ps φ - (1 + φ)) =o[𝓝[>] (0 : ℝ)] id)
    (h_void : (fun φ => μ_void φ - (1 - (5 / 3 : ℝ) * φ)) =o[𝓝[>] (0 : ℝ)] id) :
    Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) (μ_ps φ) / φ) (𝓝[>] 0) (𝓝 (3 / 8 : ℝ)) ∧
    Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) (μ_void φ) / φ) (𝓝[>] 0) (𝓝 (25 / 24 : ℝ)) ∧
    Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) (μ_void φ) /
      stokesCarnotCeiling (μ_ns φ) (μ_ps φ)) (𝓝[>] 0) (𝓝 (25 / 9 : ℝ)) ∧
    Tendsto (fun φ => φ * superfluidityFloor (μ_ns φ) (μ_ps φ)) (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)) ∧
    Tendsto (fun φ => φ * superfluidityFloor (μ_ns φ) (μ_void φ)) (𝓝[>] 0) (𝓝 (6 / 25 : ℝ)) ∧
    Tendsto (fun φ => superfluidityFloor (μ_ns φ) (μ_void φ) /
      superfluidityFloor (μ_ns φ) (μ_ps φ)) (𝓝[>] 0) (𝓝 (9 / 25 : ℝ)) := by
  have h_ps' : (fun φ => μ_ps φ - (1 + (1 : ℝ) * φ)) =o[𝓝[>] (0 : ℝ)] id := by
    simpa [one_mul] using h_ps
  have h_void' : (fun φ => μ_void φ - (1 + (-(5 / 3 : ℝ)) * φ)) =o[𝓝[>] (0 : ℝ)] id := by
    have : (fun φ => μ_void φ - (1 + (-(5 / 3 : ℝ)) * φ)) =
        fun φ => μ_void φ - (1 - (5 / 3 : ℝ) * φ) := by ext φ; ring
    rw [this]; exact h_void
  obtain ⟨h1, h4⟩ := dilute_carnot_and_superfluidity_asymptotics (by norm_num : (1 : ℝ) < 5 / 2) h_ns h_ps'
  obtain ⟨h2, h5⟩ := dilute_carnot_and_superfluidity_asymptotics (by norm_num : -(5 / 3 : ℝ) < 5 / 2) h_ns h_void'
  have h1' : Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) (μ_ps φ) / φ) (𝓝[>] 0) (𝓝 (3 / 8 : ℝ)) := by
    convert h1 using 2; norm_num
  have h2' : Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) (μ_void φ) / φ) (𝓝[>] 0) (𝓝 (25 / 24 : ℝ)) := by
    convert h2 using 2; norm_num
  have h4' : Tendsto (fun φ => φ * superfluidityFloor (μ_ns φ) (μ_ps φ)) (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)) := by
    convert h4 using 2; norm_num
  have h5' : Tendsto (fun φ => φ * superfluidityFloor (μ_ns φ) (μ_void φ)) (𝓝[>] 0) (𝓝 (6 / 25 : ℝ)) := by
    convert h5 using 2; norm_num
  have h3 : Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) (μ_void φ) /
      stokesCarnotCeiling (μ_ns φ) (μ_ps φ)) (𝓝[>] 0) (𝓝 (25 / 9 : ℝ)) := by
    have hq := h2'.div h1' (by norm_num)
    have hval : (25 / 24 : ℝ) / (3 / 8) = 25 / 9 := by norm_num
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    exact div_div_div_cancel_right₀ (ne_of_gt hφ) _ _
  have h6 : Tendsto (fun φ => superfluidityFloor (μ_ns φ) (μ_void φ) /
      superfluidityFloor (μ_ns φ) (μ_ps φ)) (𝓝[>] 0) (𝓝 (9 / 25 : ℝ)) := by
    have hq := h5'.div h4' (by norm_num)
    have hval : (6 / 25 : ℝ) / (2 / 3) = 9 / 25 := by norm_num
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    exact mul_div_mul_left _ _ (ne_of_gt hφ)
  exact ⟨h1', h2', h3, h4', h5', h6⟩

/-- Theorem 1(D) (Augmented interfacial-dissipation monotonicity): Abstract Hilbert-space monotonicity Phi_ref <= Phi_aug <= Phi_ns on WithLp 2 (H x K) given V_ns x {0} <= D_aug and first-coordinate projection of D_aug into V_ref, plus Carnot ceiling monotonicity for Phi_ref > 0. 3D Boussinesq-Scriven surface Korn closure is not formalized. -/
theorem thm1D_interfacial_dissipation_monotonicity
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (V_ns V_ref : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ref.HasOrthogonalProjection]
    (hle : V_ns ≤ V_ref)
    (D_aug : Submodule ℝ (WithLp 2 (H × K))) [D_aug.HasOrthogonalProjection]
    (hD_contains_ns : ∀ v ∈ V_ns, WithLp.toLp 2 (v, (0 : K)) ∈ D_aug)
    (hD_proj_ref : ∀ p ∈ D_aug, (WithLp.ofLp p).1 ∈ V_ref)
    (u0 : H) :
    let p0 : WithLp 2 (H × K) := WithLp.toLp 2 (u0, 0)
    let p_aug := passiveRefFlow D_aug p0
    let Φ_ref := dissipation (passiveRefFlow V_ref u0)
    let Φ_aug := dissipation p_aug
    let Φ_ns := dissipation (passiveRefFlow V_ns u0)
    Φ_ref ≤ Φ_aug ∧ Φ_aug ≤ Φ_ns ∧
    (0 < Φ_ref → stokesCarnotCeiling Φ_ns Φ_aug ≤ stokesCarnotCeiling Φ_ns Φ_ref) := by
  dsimp only
  have _ := hle
  set p0 : WithLp 2 (H × K) := WithLp.toLp 2 (u0, 0)
  set p_aug := passiveRefFlow D_aug p0
  set d := (D_aug.starProjection p0 : WithLp 2 (H × K))
  have hnorm_lp : ∀ (x : H) (y : K),
      dissipation (WithLp.toLp 2 (x, y)) = dissipation x + dissipation y := by
    intro x y
    simp only [dissipation, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hlo : dissipation (passiveRefFlow V_ref u0) ≤ dissipation p_aug := by
    have hd1 : (WithLp.ofLp d).1 ∈ V_ref := hD_proj_ref d (Submodule.coe_mem _)
    have hkin := (thm1A_kinematic_floor V_ref u0 (u0 - (WithLp.ofLp d).1)
      (by simpa [sub_sub_cancel_left] using V_ref.neg_mem hd1)).2.1
    have hp_eq : p_aug = WithLp.toLp 2 (u0 - (WithLp.ofLp d).1, -(WithLp.ofLp d).2) := by
      apply (WithLp.equiv 2 (H × K)).injective
      ext <;> simp [p_aug, passiveRefFlow, p0, d]
    rw [hp_eq, hnorm_lp]
    linarith [show 0 ≤ dissipation (-(WithLp.ofLp d).2) from sq_nonneg _]
  have hhi : dissipation p_aug ≤ dissipation (passiveRefFlow V_ns u0) := by
    let p_ns : WithLp 2 (H × K) := WithLp.toLp 2 (passiveRefFlow V_ns u0, 0)
    have hmem : p_ns - p0 ∈ D_aug := by
      have heq : p_ns - p0 = WithLp.toLp 2 (-(V_ns.starProjection u0 : H), 0) := by
        apply (WithLp.equiv 2 (H × K)).injective
        ext <;> simp [p_ns, p0, passiveRefFlow]
      rw [heq]
      exact hD_contains_ns _ (V_ns.neg_mem (Submodule.coe_mem _))
    have hkin := (thm1A_kinematic_floor D_aug p0 p_ns hmem).2.1
    have hns_eq : dissipation p_ns = dissipation (passiveRefFlow V_ns u0) := by
      rw [show p_ns = WithLp.toLp 2 (passiveRefFlow V_ns u0, 0) from rfl, hnorm_lp]
      simp [dissipation]
    linarith
  refine ⟨hlo, hhi, ?_⟩
  intro hPhi_ref_pos
  simp only [stokesCarnotCeiling]
  have hPhi_aug_pos : 0 < dissipation p_aug := lt_of_lt_of_le hPhi_ref_pos hlo
  have hPhi_ns_pos : 0 < dissipation (passiveRefFlow V_ns u0) := lt_of_lt_of_le hPhi_aug_pos hhi
  have hs_ns : 0 < Real.sqrt (dissipation (passiveRefFlow V_ns u0)) := Real.sqrt_pos.mpr hPhi_ns_pos
  have hs_ref : 0 < Real.sqrt (dissipation (passiveRefFlow V_ref u0)) := Real.sqrt_pos.mpr hPhi_ref_pos
  have hs_aug : 0 < Real.sqrt (dissipation p_aug) := Real.sqrt_pos.mpr hPhi_aug_pos
  have hsqrt_le : Real.sqrt (dissipation (passiveRefFlow V_ref u0)) ≤ Real.sqrt (dissipation p_aug) :=
    Real.sqrt_le_sqrt hlo
  rw [div_le_div_iff₀ (add_pos hs_ns hs_aug) (add_pos hs_ns hs_ref)]
  nlinarith

/-- Theorem 1(D) (Taylor viscous-droplet efficiency asymptotics): Given lam >= 0 and dilute first-order expansions for mu_ns and Taylor droplet viscosity mu_drop, derives dilute efficiency asymptotics 3/(8*(lam+1)) and 5/8. -/
theorem thm1D_taylor_viscous_droplet_asymptotics
    {lam : ℝ} (hlam : 0 ≤ lam) (μ_ns μ_drop : ℝ → ℝ)
    (h_ns : (fun φ => μ_ns φ - (1 + (5 / 2 : ℝ) * φ)) =o[𝓝[>] (0 : ℝ)] id)
    (h_drop : (fun φ => μ_drop φ - (1 + (5 * lam + 2) / (2 * (lam + 1)) * φ))
      =o[𝓝[>] (0 : ℝ)] id) :
    Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) (μ_drop φ) / φ)
      (𝓝[>] 0) (𝓝 (3 / (8 * (lam + 1)))) ∧
    Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) 1 / φ)
      (𝓝[>] 0) (𝓝 (5 / 8 : ℝ)) := by
  have hlam1 : 0 < lam + 1 := by linarith
  have hba : (5 * lam + 2) / (2 * (lam + 1)) < 5 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1 := (dilute_carnot_and_superfluidity_asymptotics hba h_ns h_drop).1
  have hval1 : (5 / 2 - (5 * lam + 2) / (2 * (lam + 1))) / 4 = 3 / (8 * (lam + 1)) := by
    field_simp [ne_of_gt hlam1]; ring
  rw [hval1] at h1
  have hconst : (fun φ : ℝ => (1 : ℝ) - (1 + (0 : ℝ) * φ)) =o[𝓝[>] (0 : ℝ)] id := by
    have : (fun φ : ℝ => (1 : ℝ) - (1 + (0 : ℝ) * φ)) = 0 := by ext φ; simp
    rw [this]; exact Asymptotics.isLittleO_zero _ _
  have h2 := (dilute_carnot_and_superfluidity_asymptotics (by norm_num : (0 : ℝ) < 5 / 2) h_ns hconst).1
  have hval2 : ((5 / 2 : ℝ) - 0) / 4 = 5 / 8 := by norm_num
  rw [hval2] at h2
  exact ⟨h1, h2⟩

/-- Theorem 1(D) (Bacterial-gear efficiency ceiling): Abstract Hilbert-space rotor gear efficiency ceiling (tau_load * Omega_g)/P_in <= stokesCarnotCeiling Gamma_ns Gamma_ref given Omega_g != 0, 0 < Gamma_ref < Gamma_ns, matching passive rotational-drag dissipation identities, and tau_load * Omega_g > 0. -/
theorem thm1D_bacterial_gear_ceiling
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V_ns V_ref : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ref.HasOrthogonalProjection]
    (hle : V_ns ≤ V_ref) (u0 u_act : H) (hact : u_act ∈ V_ref)
    {Γ_ns Γ_ref Ω_g τ_load : ℝ}
    (hΩ : Ω_g ≠ 0) (hΓref : 0 < Γ_ref) (hΓgap : Γ_ref < Γ_ns)
    (hns_eq : dissipation (passiveRefFlow V_ns u0) = Γ_ns * Ω_g ^ 2)
    (href_eq : dissipation (passiveRefFlow V_ref u0) = Γ_ref * Ω_g ^ 2)
    (hload : τ_load * Ω_g = -@inner ℝ H _ (passiveRefFlow V_ns u0) (passiveRefFlow V_ns u0 + u_act))
    (hload_pos : 0 < τ_load * Ω_g) :
    let P_in := dissipation (passiveRefFlow V_ns u0 + u_act) + τ_load * Ω_g
    0 < P_in ∧
    (τ_load * Ω_g) / P_in ≤ stokesCarnotCeiling Γ_ns Γ_ref := by
  dsimp only
  have hΩ2 : 0 < Ω_g ^ 2 := sq_pos_of_ne_zero hΩ
  have hgap : 0 < dissipation (passiveRefFlow V_ns u0) - dissipation (passiveRefFlow V_ref u0) := by
    rw [hns_eq, href_eq]; nlinarith
  have h1B := (thm1B_master_parabola_superfluidity_carnot V_ns V_ref hle u0 hgap).1 u_act hact
  have hPout : 0 < -@inner ℝ H _ (passiveRefFlow V_ns u0) (passiveRefFlow V_ns u0 + u_act) := by
    linarith
  have hPhi_ref_pos : 0 < dissipation (passiveRefFlow V_ref u0) := by
    rw [href_eq]; positivity
  obtain ⟨hPin_pos, hceil, _⟩ := h1B.2.2.2.2 hPout hPhi_ref_pos
  have hPin_eq : dissipation (passiveRefFlow V_ns u0 + u_act) + τ_load * Ω_g =
      dissipation (passiveRefFlow V_ns u0 + u_act) -
        @inner ℝ H _ (passiveRefFlow V_ns u0) (passiveRefFlow V_ns u0 + u_act) := by
    linarith
  have hscale : stokesCarnotCeiling (dissipation (passiveRefFlow V_ns u0))
      (dissipation (passiveRefFlow V_ref u0)) = stokesCarnotCeiling Γ_ns Γ_ref := by
    rw [hns_eq, href_eq]
    simp only [stokesCarnotCeiling]
    have hΓns : 0 < Γ_ns := lt_trans hΓref hΓgap
    rw [Real.sqrt_mul (le_of_lt hΓns), Real.sqrt_mul (le_of_lt hΓref), Real.sqrt_sq_eq_abs]
    have habs : |Ω_g| ≠ 0 := abs_ne_zero.mpr hΩ
    have hden : Real.sqrt Γ_ns + Real.sqrt Γ_ref ≠ 0 :=
      ne_of_gt (add_pos (Real.sqrt_pos.mpr hΓns) (Real.sqrt_pos.mpr hΓref))
    field_simp [habs, hden]
  rw [hPin_eq, hload, ← hscale]
  exact ⟨hPin_pos, hceil⟩

end StokesianActiveLaws
