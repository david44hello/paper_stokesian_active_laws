-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import StokesianActiveLaws.Defs
public import StokesianActiveLaws.LinearAlgebraHelpers
public import StokesianActiveLaws.Theorem1
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

namespace StokesianActiveLaws

open scoped RealInnerProductSpace MatrixOrder Topology
open Matrix MeasureTheory Filter Asymptotics

/-!
# Theorem 3: Collective `6N × 6N` Grand-Resistance Floor, Tight-Capillary
Components & Amplification Limit, and Ciliary-Pump Ceiling

Partial formalization of Theorem 3 (Parts A--C) of v1; see `CLAIM_MAP.tsv` and each
theorem's doc comment for exact scope and hypotheses.
-/

/-! ## Part (A): Collective `6N × 6N` Grand-Resistance Law -/

private lemma linearMap_fin_eq_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] H) (X : Fin m → ℝ) :
    L X = ∑ i : Fin m, X i • L (Pi.single i 1) := by
  have hX : X = ∑ i : Fin m, X i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hX]
  simp [map_sum, map_smul]

/-- Theorem 3(A) (Collective 6N x 6N confined grand-resistance dissipation floor): Abstract Hilbert-space 6N x 6N Moore-Penrose dissipation floor V^T D_perp^+ V with symmetry-axis kernel projection P = symmRangeProj R_ps and unique optimizer u_star, given R_ns > 0, hcross, D_perp > 0 on Ran(R_ps), V in Ran(R_ps), and both active-flow orthogonality conditions. 3D Stokes PDE construction of grand resistance matrices is not formalized. -/
theorem thm3A_collective_6N_grand_resistance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (u_ns u_ps : (Fin (6 * N) → ℝ) →ₗ[ℝ] H)
    (hRns_pd : (gramMatrix (fun i : Fin (6 * N) => u_ns (Pi.single i 1))).PosDef)
    (hcross : ∀ W₁ W₂ : Fin (6 * N) → ℝ,
      @inner ℝ H _ (u_ns W₁) (u_ps W₂) = @inner ℝ H _ (u_ps W₁) (u_ps W₂))
    (hDperp_pd :
      let R_ns := gramMatrix (fun i : Fin (6 * N) => u_ns (Pi.single i 1))
      let R_ps := gramMatrix (fun i : Fin (6 * N) => u_ps (Pi.single i 1))
      let P := symmRangeProj R_ps
      let D_perp := P * (moorePenroseSymm R_ps - R_ns⁻¹) * P
      ∀ A ∈ LinearMap.range R_ps.mulVecLin, A ≠ 0 → 0 < quadForm D_perp A)
    (V : Fin (6 * N) → ℝ)
    (hV : V ∈ LinearMap.range (gramMatrix (fun i : Fin (6 * N) => u_ps (Pi.single i 1))).mulVecLin) :
    let R_ns := gramMatrix (fun i : Fin (6 * N) => u_ns (Pi.single i 1))
    let R_ps := gramMatrix (fun i : Fin (6 * N) => u_ps (Pi.single i 1))
    let P := symmRangeProj R_ps
    let D_perp := P * (moorePenroseSymm R_ps - R_ns⁻¹) * P
    let A_star := (moorePenroseSymm D_perp).mulVec V
    let u_star := u_ps ((moorePenroseSymm R_ps).mulVec A_star) - u_ns (R_ns⁻¹.mulVec A_star)
    (∀ u : H,
      (∀ W : Fin (6 * N) → ℝ, @inner ℝ H _ u (u_ns W) = 0) →
      (∀ W : Fin (6 * N) → ℝ, @inner ℝ H _ (u - u_ps V) (u_ps W) = 0) →
      quadForm (moorePenroseSymm D_perp) V ≤ dissipation u ∧
      (dissipation u = quadForm (moorePenroseSymm D_perp) V ↔ u = u_star)) ∧
    (∀ W : Fin (6 * N) → ℝ, @inner ℝ H _ u_star (u_ns W) = 0) ∧
    (∀ W : Fin (6 * N) → ℝ, @inner ℝ H _ (u_star - u_ps V) (u_ps W) = 0) ∧
    dissipation u_star = quadForm (moorePenroseSymm D_perp) V := by
  dsimp only
  set R_ns := gramMatrix (fun i : Fin (6 * N) => u_ns (Pi.single i 1))
  set R_ps := gramMatrix (fun i : Fin (6 * N) => u_ps (Pi.single i 1))
  set P := symmRangeProj R_ps
  set D_perp := P * (moorePenroseSymm R_ps - R_ns⁻¹) * P
  set A_star := (moorePenroseSymm D_perp).mulVec V
  set u_star := u_ps ((moorePenroseSymm R_ps).mulVec A_star) - u_ns (R_ns⁻¹.mulVec A_star)
  have hRps_psd : R_ps.PosSemidef := gramMatrix_posSemidef _
  have hRps_herm : R_ps.IsHermitian := hRps_psd.isHermitian
  have hRns_herm : R_ns.IsHermitian := hRns_pd.isHermitian
  have hP_props := symmRangeProj_props hRps_herm
  have hPt : Pᵀ = P := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP_props.1.eq
  have hRps_t : R_psᵀ = R_ps := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hRps_herm.eq
  have hRns_t : R_nsᵀ = R_ns := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hRns_herm.eq
  have hRnsinv_eq : R_ns⁻¹ = moorePenroseSymm R_ns := (moorePenroseSymm_eq_inv_of_posDef hRns_pd).symm
  have hRnsinv_herm : R_ns⁻¹.IsHermitian := by
    rw [hRnsinv_eq]; exact moorePenroseSymm_isHermitian hRns_herm
  have hRnsinv_t : R_ns⁻¹ᵀ = R_ns⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hRnsinv_herm.eq
  have hRps_pinv_herm : (moorePenroseSymm R_ps).IsHermitian := moorePenroseSymm_isHermitian hRps_herm
  have hRps_pinv_t : (moorePenroseSymm R_ps)ᵀ = moorePenroseSymm R_ps := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hRps_pinv_herm.eq
  have hRns_mul_inv : R_ns * R_ns⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R_ns (isUnit_iff_ne_zero.mpr (ne_of_gt hRns_pd.det_pos))
  have hRns_inv_mul : R_ns⁻¹ * R_ns = 1 :=
    Matrix.nonsing_inv_mul R_ns (isUnit_iff_ne_zero.mpr (ne_of_gt hRns_pd.det_pos))
  have hD_herm : D_perp.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [D_perp, Matrix.transpose_mul, Matrix.transpose_sub, hPt, hRps_pinv_t, hRnsinv_t,
      Matrix.mul_assoc]
  have hPP : P * P = P := hP_props.2.1
  have hDP : D_perp * P = D_perp := by
    simp only [D_perp, Matrix.mul_assoc, hPP]
  have hPD : P * D_perp = D_perp := by
    simp only [D_perp, ← Matrix.mul_assoc, hPP]
  have hP_mem_range : ∀ x : Fin (6 * N) → ℝ, P.mulVec x ∈ LinearMap.range R_ps.mulVecLin := by
    intro x
    refine ⟨(moorePenroseSymm R_ps).mulVec x, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      (mul_moorePenroseSymm_eq_rangeProj hRps_herm).1]
    rfl
  have hqD_P : ∀ x : Fin (6 * N) → ℝ, quadForm D_perp x = quadForm D_perp (P.mulVec x) := by
    intro x
    simp only [quadForm]
    calc x ⬝ᵥ (D_perp.mulVec x)
        = x ⬝ᵥ ((P * D_perp * P).mulVec x) := by rw [hPD, hDP]
      _ = dotProduct (Pᵀ.mulVec x) ((D_perp * P).mulVec x) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = dotProduct (P.mulVec x) (D_perp.mulVec (P.mulVec x)) := by
            rw [hPt, Matrix.mulVec_mulVec]
  have hrange_le : LinearMap.range D_perp.mulVecLin ≤ LinearMap.range R_ps.mulVecLin := by
    rintro y ⟨x, rfl⟩
    simp only [Matrix.mulVecLin_apply]
    rw [← hPD, ← Matrix.mulVec_mulVec]
    exact hP_mem_range (D_perp.mulVec x)
  have hker_le : LinearMap.ker D_perp.mulVecLin ≤ LinearMap.ker R_ps.mulVecLin := by
    intro x hx
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have hq0 : quadForm D_perp (P.mulVec x) = 0 := by
      rw [← hqD_P x, quadForm, hx, dotProduct_zero]
    have hPx0 : P.mulVec x = 0 := by
      by_contra hne
      have hpos := hDperp_pd (P.mulVec x) (hP_mem_range x) hne
      linarith
    have hRP : R_ps * P = R_ps := by
      rw [show P = symmRangeProj R_ps from rfl, ← (mul_moorePenroseSymm_eq_rangeProj hRps_herm).2,
        ← Matrix.mul_assoc, mul_moorePenroseSymm_mul hRps_herm]
    rw [← hRP, ← Matrix.mulVec_mulVec, hPx0, Matrix.mulVec_zero]
  have hrange_eq : LinearMap.range D_perp.mulVecLin = LinearMap.range R_ps.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le hrange_le
    have h1 := LinearMap.finrank_range_add_finrank_ker D_perp.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker R_ps.mulVecLin
    have h3 : Module.finrank ℝ (LinearMap.ker D_perp.mulVecLin) ≤
        Module.finrank ℝ (LinearMap.ker R_ps.mulVecLin) := Submodule.finrank_mono hker_le
    omega
  have hV_D : V ∈ LinearMap.range D_perp.mulVecLin := by rw [hrange_eq]; exact hV
  have hDA_star : D_perp.mulVec A_star = V := by
    dsimp only [A_star]
    rw [Matrix.mulVec_mulVec, (mul_moorePenroseSymm_eq_rangeProj hD_herm).1]
    exact (symmRangeProj_props hD_herm).2.2.1 V hV_D
  have hA_star_range : A_star ∈ LinearMap.range R_ps.mulVecLin := by
    rw [← hrange_eq]
    refine ⟨(moorePenroseSymm D_perp * moorePenroseSymm D_perp).mulVec V, ?_⟩
    have h1 : D_perp * (moorePenroseSymm D_perp * moorePenroseSymm D_perp) = moorePenroseSymm D_perp := by
      calc D_perp * (moorePenroseSymm D_perp * moorePenroseSymm D_perp)
          = (D_perp * moorePenroseSymm D_perp) * moorePenroseSymm D_perp := (Matrix.mul_assoc _ _ _).symm
        _ = (moorePenroseSymm D_perp * D_perp) * moorePenroseSymm D_perp := by
            rw [(mul_moorePenroseSymm_eq_rangeProj hD_herm).1, (mul_moorePenroseSymm_eq_rangeProj hD_herm).2]
        _ = moorePenroseSymm D_perp := moorePenroseSymm_mul_self_mul hD_herm
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [h1]
  have hPA_star : P.mulVec A_star = A_star := hP_props.2.2.1 A_star hA_star_range
  -- Inner product formulas for u_ps and u_ns
  have hinner_ps : ∀ X Y : Fin (6 * N) → ℝ, @inner ℝ H _ (u_ps X) (u_ps Y) = dotProduct X (R_ps.mulVec Y) := by
    intro X Y
    rw [linearMap_fin_eq_sum u_ps X, linearMap_fin_eq_sum u_ps Y, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, conj_trivial, dotProduct, Matrix.mulVec,
      R_ps, gramMatrix, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hinner_ns : ∀ X Y : Fin (6 * N) → ℝ, @inner ℝ H _ (u_ns X) (u_ns Y) = dotProduct X (R_ns.mulVec Y) := by
    intro X Y
    rw [linearMap_fin_eq_sum u_ns X, linearMap_fin_eq_sum u_ns Y, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, conj_trivial, dotProduct, Matrix.mulVec,
      R_ns, gramMatrix, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hinner_cross : ∀ X Y : Fin (6 * N) → ℝ, @inner ℝ H _ (u_ns X) (u_ps Y) = dotProduct X (R_ps.mulVec Y) := by
    intro X Y; rw [hcross X Y, hinner_ps X Y]
  -- Check the 3 properties of u_star
  have hu_star_ns : ∀ W : Fin (6 * N) → ℝ, @inner ℝ H _ u_star (u_ns W) = 0 := by
    intro W
    simp only [u_star, inner_sub_left]
    rw [real_inner_comm (u_ns W) (u_ps _), hinner_cross, hinner_ns]
    have h1 : dotProduct W (R_ps.mulVec ((moorePenroseSymm R_ps).mulVec A_star)) = dotProduct W A_star := by
      rw [Matrix.mulVec_mulVec, (mul_moorePenroseSymm_eq_rangeProj hRps_herm).1, hPA_star]
    have h2 : dotProduct (R_ns⁻¹.mulVec A_star) (R_ns.mulVec W) = dotProduct W A_star := by
      calc dotProduct (R_ns⁻¹.mulVec A_star) (R_ns.mulVec W)
          = dotProduct (R_nsᵀ.mulVec (R_ns⁻¹.mulVec A_star)) W := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = dotProduct A_star W := by
              rw [hRns_t, Matrix.mulVec_mulVec, hRns_mul_inv, Matrix.one_mulVec]
        _ = dotProduct W A_star := dotProduct_comm _ _
    linarith
  have hu_star_ps : ∀ W : Fin (6 * N) → ℝ, @inner ℝ H _ (u_star - u_ps V) (u_ps W) = 0 := by
    intro W
    rw [inner_sub_left, sub_eq_zero]
    simp only [u_star, inner_sub_left]
    rw [hinner_ps, hinner_cross, hinner_ps]
    have hPW : P.mulVec (R_ps.mulVec W) = R_ps.mulVec W :=
      hP_props.2.2.1 (R_ps.mulVec W) ⟨W, rfl⟩
    have h1 : dotProduct ((moorePenroseSymm R_ps).mulVec A_star) (R_ps.mulVec W) -
        dotProduct (R_ns⁻¹.mulVec A_star) (R_ps.mulVec W) =
        dotProduct (D_perp.mulVec A_star) (R_ps.mulVec W) := by
      rw [← sub_dotProduct, ← Matrix.sub_mulVec]
      calc dotProduct ((moorePenroseSymm R_ps - R_ns⁻¹).mulVec A_star) (R_ps.mulVec W)
          = dotProduct ((moorePenroseSymm R_ps - R_ns⁻¹).mulVec (P.mulVec A_star)) (P.mulVec (R_ps.mulVec W)) := by
              rw [hPA_star, hPW]
        _ = dotProduct (Pᵀ.mulVec ((moorePenroseSymm R_ps - R_ns⁻¹).mulVec (P.mulVec A_star))) (R_ps.mulVec W) := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = dotProduct (D_perp.mulVec A_star) (R_ps.mulVec W) := by
              rw [hPt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, hDA_star]
  have hu_star_diss : dissipation u_star = quadForm (moorePenroseSymm D_perp) V := by
    rw [dissipation, ← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; rw [show u_star = u_ps ((moorePenroseSymm R_ps).mulVec A_star) -
        u_ns (R_ns⁻¹.mulVec A_star) from rfl]
    rw [inner_sub_right, hu_star_ns, sub_zero]
    have hps_eq : @inner ℝ H _ u_star (u_ps ((moorePenroseSymm R_ps).mulVec A_star)) =
        @inner ℝ H _ (u_ps V) (u_ps ((moorePenroseSymm R_ps).mulVec A_star)) := by
      have := hu_star_ps ((moorePenroseSymm R_ps).mulVec A_star)
      rw [inner_sub_left, sub_eq_zero] at this
      exact this
    rw [hps_eq, hinner_ps, Matrix.mulVec_mulVec,
      (mul_moorePenroseSymm_eq_rangeProj hRps_herm).1, hPA_star]
    rfl
  refine ⟨?_, hu_star_ns, hu_star_ps, hu_star_diss⟩
  intro u hu_ns hu_ps
  have hinner_u_star : @inner ℝ H _ u u_star = quadForm (moorePenroseSymm D_perp) V := by
    simp only [u_star, inner_sub_right, hu_ns, sub_zero]
    have hps_eq : @inner ℝ H _ u (u_ps ((moorePenroseSymm R_ps).mulVec A_star)) =
        @inner ℝ H _ (u_ps V) (u_ps ((moorePenroseSymm R_ps).mulVec A_star)) := by
      have := hu_ps ((moorePenroseSymm R_ps).mulVec A_star)
      rw [inner_sub_left, sub_eq_zero] at this
      exact this
    rw [hps_eq, hinner_ps, Matrix.mulVec_mulVec,
      (mul_moorePenroseSymm_eq_rangeProj hRps_herm).1, hPA_star]
    rfl
  have hpyth : dissipation (u - u_star) = dissipation u - quadForm (moorePenroseSymm D_perp) V := by
    rw [dissipation, norm_sub_sq_real, hinner_u_star]
    have hd : ‖u_star‖ ^ 2 = quadForm (moorePenroseSymm D_perp) V := hu_star_diss
    rw [hd]; simp only [dissipation]; ring
  have hnn : 0 ≤ dissipation (u - u_star) := sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have h0 : ‖u - u_star‖ ^ 2 = 0 := by
      change dissipation (u - u_star) = 0; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · intro heq; rw [heq]; exact hu_star_diss

/-! ## Part (B): Tight-Capillary Trial Profiles, Neck Integral, Axial Balance & Amplification Limit -/

/-- Theorem 3(B) (Tight-capillary neck trial profiles and bending integrals): Unconditional verification of boundary conditions and exact bending-energy integrals 12 and 3 for capillary trial profiles g_ns, g_ps on [0, 1]. -/
theorem thm3B_capillary_trial_profiles :
    capillaryG_ns 0 = 0 ∧ deriv capillaryG_ns 0 = 0 ∧
    capillaryG_ns 1 = 1 ∧ deriv capillaryG_ns 1 = 0 ∧
    capillaryG_ps 0 = 0 ∧ deriv capillaryG_ps 0 = 0 ∧
    capillaryG_ps 1 = 1 ∧ deriv (deriv capillaryG_ps) 1 = 0 ∧
    (∫ t in (0 : ℝ)..1, (deriv (deriv capillaryG_ns) t) ^ 2) = 12 ∧
    (∫ t in (0 : ℝ)..1, (deriv (deriv capillaryG_ps) t) ^ 2) = 3 := by
  have hns1 : ∀ t : ℝ, HasDerivAt capillaryG_ns (6 * t - 6 * t ^ 2) t := by
    intro t
    have h1 := (hasDerivAt_pow 2 t).const_mul (3 : ℝ)
    have h2 := (hasDerivAt_pow 3 t).const_mul (2 : ℝ)
    convert h1.sub h2 using 1
    · ext x; simp [capillaryG_ns]
    · ring
  have hns_d1 : deriv capillaryG_ns = fun t => 6 * t - 6 * t ^ 2 := by
    ext t; exact (hns1 t).deriv
  have hns2 : ∀ t : ℝ, HasDerivAt (deriv capillaryG_ns) (6 - 12 * t) t := by
    intro t
    rw [hns_d1]
    have h1 := (hasDerivAt_id t).const_mul (6 : ℝ)
    have h2 := (hasDerivAt_pow 2 t).const_mul (6 : ℝ)
    convert h1.sub h2 using 1
    · ext x; simp
    · ring
  have hns_d2 : deriv (deriv capillaryG_ns) = fun t => 6 - 12 * t := by
    ext t; exact (hns2 t).deriv
  have hps1 : ∀ t : ℝ, HasDerivAt capillaryG_ps (3 * t - (3 / 2 : ℝ) * t ^ 2) t := by
    intro t
    have h1 := (hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ)
    have h2 := (hasDerivAt_pow 3 t).const_mul (1 / 2 : ℝ)
    convert h1.sub h2 using 1
    · ext x; simp [capillaryG_ps]
    · ring
  have hps_d1 : deriv capillaryG_ps = fun t => 3 * t - (3 / 2 : ℝ) * t ^ 2 := by
    ext t; exact (hps1 t).deriv
  have hps2 : ∀ t : ℝ, HasDerivAt (deriv capillaryG_ps) (3 - 3 * t) t := by
    intro t
    rw [hps_d1]
    have h1 := (hasDerivAt_id t).const_mul (3 : ℝ)
    have h2 := (hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ)
    convert h1.sub h2 using 1
    · ext x; simp
    · ring
  have hps_d2 : deriv (deriv capillaryG_ps) = fun t => 3 - 3 * t := by
    ext t; exact (hps2 t).deriv
  refine ⟨by simp [capillaryG_ns], by rw [hns_d1]; norm_num,
    by simp [capillaryG_ns]; norm_num, by rw [hns_d1]; norm_num,
    by simp [capillaryG_ps], by rw [hps_d1]; norm_num,
    by simp [capillaryG_ps]; norm_num, by rw [hps_d2]; norm_num, ?_, ?_⟩
  · rw [hns_d2]
    let F : ℝ → ℝ := fun t => 36 * t - 72 * t ^ 2 + 48 * t ^ 3
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((6 - 12 * t) ^ 2) t := by
      intro t _
      have h1 := (hasDerivAt_id t).const_mul (36 : ℝ)
      have h2 := (hasDerivAt_pow 2 t).const_mul (72 : ℝ)
      have h3 := (hasDerivAt_pow 3 t).const_mul (48 : ℝ)
      convert (h1.sub h2).add h3 using 1
      · ext x; simp [F]
      · ring
    have hint : IntervalIntegrable (fun t : ℝ => (6 - 12 * t) ^ 2) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F]; norm_num
  · rw [hps_d2]
    let F : ℝ → ℝ := fun t => 9 * t - 9 * t ^ 2 + 3 * t ^ 3
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((3 - 3 * t) ^ 2) t := by
      intro t _
      have h1 := (hasDerivAt_id t).const_mul (9 : ℝ)
      have h2 := (hasDerivAt_pow 2 t).const_mul (9 : ℝ)
      have h3 := (hasDerivAt_pow 3 t).const_mul (3 : ℝ)
      convert (h1.sub h2).add h3 using 1
      · ext x; simp [F]
      · ring
    have hint : IntervalIntegrable (fun t : ℝ => (3 - 3 * t) ^ 2) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F]; norm_num

/-- Theorem 3(B) (Exact tight-capillary neck improper integral): Unconditional evaluation of exact improper integral int_R (eps + z^2/2)^(-3) dz = 3*sqrt(2)*pi/(8*eps^(5/2)) for eps > 0. -/
theorem thm3B_capillary_neck_integral {ε : ℝ} (hε : 0 < ε) :
    (∫ z : ℝ, (ε + z ^ 2 / 2) ^ (-3 : ℤ)) =
      3 * Real.sqrt 2 * Real.pi / (8 * ε ^ ((5 : ℝ) / 2)) := by
  set a : ℝ := Real.sqrt (2 * ε)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * ε := Real.sq_sqrt (by positivity)
  set C : ℝ := Real.sqrt 2 / (8 * ε ^ ((5 : ℝ) / 2))
  have hC_pos : 0 < C := by positivity
  have hCa : C / a = (8 * ε ^ 3)⁻¹ := by
    have hε52 : ε ^ ((5 : ℝ) / 2) = ε ^ 2 * Real.sqrt ε := by
      rw [Real.sqrt_eq_rpow, show (5 : ℝ) / 2 = (2 : ℕ) + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add hε, Real.rpow_natCast]
    have ha_eq : a = Real.sqrt 2 * Real.sqrt ε := by
      simp only [a, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [C, hε52, ha_eq]
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsqe : Real.sqrt ε ≠ 0 := by positivity
    have hsqe2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε)
    field_simp [hsq2, hsqe, ne_of_gt hε]
    nlinarith [hsqe2]
  -- Antiderivative of (ε + z^2 / 2)^(-3)
  let G : ℝ → ℝ := fun u => 3 * Real.arctan u + 3 * u / (1 + u ^ 2) + 2 * u / (1 + u ^ 2) ^ 2
  let F : ℝ → ℝ := fun z => C * G (z / a)
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (8 / (1 + u ^ 2) ^ 3) u := by
    intro u
    have h1u : 0 < 1 + u ^ 2 := by positivity
    have h1u_ne : 1 + u ^ 2 ≠ 0 := ne_of_gt h1u
    have hd1 : HasDerivAt (fun x => 3 * Real.arctan x) (3 * (1 / (1 + u ^ 2))) u :=
      (Real.hasDerivAt_arctan u).const_mul 3
    have hden1 : HasDerivAt (fun x => 1 + x ^ 2) (2 * u) u := by
      convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u) using 1; ring
    have hd2 : HasDerivAt (fun x => 3 * x / (1 + x ^ 2))
        ((3 * (1 + u ^ 2) - 3 * u * (2 * u)) / (1 + u ^ 2) ^ 2) u := by
      have hnum : HasDerivAt (fun x => 3 * x) 3 u := by simpa using (hasDerivAt_id u).const_mul 3
      exact hnum.div hden1 h1u_ne
    have hden2 : HasDerivAt (fun x => (1 + x ^ 2) ^ 2) (2 * (1 + u ^ 2) * (2 * u)) u := by
      convert (hasDerivAt_pow 2 (1 + u ^ 2)).comp u hden1 using 1
      · ext x; simp [Function.comp]
      · ring
    have hd3 : HasDerivAt (fun x => 2 * x / (1 + x ^ 2) ^ 2)
        ((2 * (1 + u ^ 2) ^ 2 - 2 * u * (2 * (1 + u ^ 2) * (2 * u))) / ((1 + u ^ 2) ^ 2) ^ 2) u := by
      have hnum : HasDerivAt (fun x => 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      exact hnum.div hden2 (pow_ne_zero 2 h1u_ne)
    convert (hd1.add hd2).add hd3 using 1
    field_simp [h1u_ne]; ring
  have hF_deriv : ∀ z : ℝ, HasDerivAt F ((ε + z ^ 2 / 2) ^ (-3 : ℤ)) z := by
    intro z
    have hlin : HasDerivAt (fun x => x / a) a⁻¹ z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const a⁻¹
    have hcomp := ((hG_deriv (z / a)).comp z hlin).const_mul C
    convert hcomp using 1
    · ext x; simp [F, Function.comp]
    · have hpos : 0 < ε + z ^ 2 / 2 := by positivity
      have h1u : 1 + (z / a) ^ 2 = (ε + z ^ 2 / 2) / ε := by
        rw [div_pow, ha_sq]; field_simp [ne_of_gt hε]
      rw [h1u, _root_.zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
      have hmul : C * (8 / ((ε + z ^ 2 / 2) / ε) ^ 3 * a⁻¹) = (C / a) * (8 * ε ^ 3 / (ε + z ^ 2 / 2) ^ 3) := by
        field_simp [ne_of_gt ha_pos, ne_of_gt hε, ne_of_gt hpos]
      rw [hmul, hCa]
      field_simp [ne_of_gt hε, ne_of_gt hpos]
  have hG_top : Tendsto G atTop (𝓝 (3 * (Real.pi / 2))) := by
    have h1 : Tendsto (fun u : ℝ => 3 * Real.arctan u) atTop (𝓝 (3 * (Real.pi / 2))) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 3
    have h2 : Tendsto (fun u : ℝ => 3 * u / (1 + u ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun u => 3 / u) ?_
        (by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (3 : ℝ))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hu]
      nlinarith
    have h3 : Tendsto (fun u : ℝ => 2 * u / (1 + u ^ 2) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun u => 2 / u) ?_
        (by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 : ℝ))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hu]
      have : 1 + u ^ 2 ≤ (1 + u ^ 2) ^ 2 := le_self_pow₀ (by nlinarith) two_ne_zero
      nlinarith
    have hall := (h1.add h2).add h3
    simpa [G] using hall
  have hF_top : Tendsto F atTop (𝓝 (C * (3 * (Real.pi / 2)))) := by
    have hlin : Tendsto (fun z : ℝ => z / a) atTop atTop := by
      simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr ha_pos)
    exact (hG_top.comp hlin).const_mul C
  have hnonneg : ∀ z : ℝ, 0 ≤ (ε + z ^ 2 / 2) ^ (-3 : ℤ) := fun z => by
    have : 0 < ε + z ^ 2 / 2 := by positivity
    positivity
  have hIoi : (∫ z in Set.Ioi (0 : ℝ), (ε + z ^ 2 / 2) ^ (-3 : ℤ)) =
      C * (3 * (Real.pi / 2)) - F 0 :=
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun z _ => hF_deriv z) (fun z _ => hnonneg z) hF_top
  have hInt_Ioi : IntegrableOn (fun z : ℝ => (ε + z ^ 2 / 2) ^ (-3 : ℤ)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun z _ => hF_deriv z) (fun z _ => hnonneg z) hF_top
  have hF_odd : ∀ z : ℝ, F (-z) = -F z := by
    intro z
    simp only [F, G, neg_div, Real.arctan_neg, neg_sq]
    ring
  have hF_bot : Tendsto F atBot (𝓝 (-(C * (3 * (Real.pi / 2))))) := by
    have h1 := (hF_top.comp tendsto_neg_atBot_atTop).neg
    refine h1.congr fun z => ?_
    simp only [Function.comp, hF_odd, neg_neg]
  have hInt_Iio : IntegrableOn (fun z : ℝ => (ε + z ^ 2 / 2) ^ (-3 : ℤ)) (Set.Iio (0 : ℝ)) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
    have hcomp : IntegrableOn (fun z : ℝ => (ε + (-z) ^ 2 / 2) ^ (-3 : ℤ)) ((fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ)) :=
      hInt_Ioi.comp_neg
    rw [hpre] at hcomp
    simpa [neg_sq] using hcomp
  have hInt_Iic : IntegrableOn (fun z : ℝ => (ε + z ^ 2 / 2) ^ (-3 : ℤ)) (Set.Iic (0 : ℝ)) := by
    have hIic_eq : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by ext x; simp [le_iff_lt_or_eq]
    rw [hIic_eq]
    exact hInt_Iio.union (integrableOn_singleton (hx := by simp))
  have hInt_all : Integrable (fun z : ℝ => (ε + z ^ 2 / 2) ^ (-3 : ℤ)) volume := by
    rw [← integrableOn_univ, (Set.Iic_union_Ioi (a := (0 : ℝ))).symm]
    exact hInt_Iic.union hInt_Ioi
  rw [integral_of_hasDerivAt_of_tendsto hF_deriv hInt_all hF_bot hF_top]
  simp only [C]; ring

/-- Theorem 3(B) (Axial Castigliano force-balance ODE and zero-stress radius): Unconditional verification of axial force balance -p0' + r^-1 d/dr(r * tau_rz) = 0 (for r != 0) and tau_rz(r_s) = 0 (for r_s != 0). The radial balance with s_rr is not in Lean. -/
theorem thm3B_castigliano_stress_equilibrium (p₀' r_s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    let τ_rz : ℝ → ℝ := fun ρ => p₀' * (ρ ^ 2 - r_s ^ 2) / (2 * ρ);
    -p₀' + r⁻¹ * deriv (fun ρ => ρ * τ_rz ρ) r = 0 ∧
    (r_s ≠ 0 → τ_rz r_s = 0) := by
  dsimp only
  constructor
  · have hev : (fun ρ => ρ * (p₀' * (ρ ^ 2 - r_s ^ 2) / (2 * ρ))) =ᶠ[𝓝 r]
        (fun ρ => p₀' * (ρ ^ 2 - r_s ^ 2) / 2) := by
      filter_upwards [isOpen_ne.mem_nhds hr] with ρ hρ
      field_simp [hρ]
    have hd : HasDerivAt (fun ρ => p₀' * (ρ ^ 2 - r_s ^ 2) / 2) (p₀' * r) r := by
      have h1 := ((hasDerivAt_pow 2 r).sub (hasDerivAt_const r (r_s ^ 2))).const_mul p₀' |>.div_const 2
      convert h1 using 1; ring
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    field_simp [hr]; ring
  · intro _
    simp

/-- Theorem 3(B) (Sixfold tight-capillary amplification limit D_ns/D_ps -> 4, eta_L^max -> 3): Given mu_0 > 0, R > 0, and assumed eps^(-5/2) drag asymptotics with leading coefficients (9*pi^2*sqrt(2)/4)*mu_0*R and (9*pi^2*sqrt(2)/16)*mu_0*R (ratio 4; hypotheses hns, hps), derives D_ns/D_ps -> 4 and D_ns/D_ps - 1 -> 3 as eps -> 0+. This paper's own Section 4 curved-sphere Castigliano/variational upper and lower tight-capillary PDE derivations of D_ns(eps) and D_ps(eps) are NOT formalized. -/
theorem thm3B_sixfold_capillary_amplification
    {μ₀ R : ℝ} (hμ₀ : 0 < μ₀) (hR : 0 < R)
    (D_ns D_ps : ℝ → ℝ)
    (hns : Tendsto (fun ε => D_ns ε / ((9 * Real.pi ^ 2 * Real.sqrt 2 / 4) * μ₀ * R *
      ε ^ (-(5 : ℝ) / 2))) (𝓝[>] 0) (𝓝 1))
    (hps : Tendsto (fun ε => D_ps ε / ((9 * Real.pi ^ 2 * Real.sqrt 2 / 16) * μ₀ * R *
      ε ^ (-(5 : ℝ) / 2))) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun ε => D_ns ε / D_ps ε) (𝓝[>] 0) (𝓝 4) ∧
    Tendsto (fun ε => D_ns ε / D_ps ε - 1) (𝓝[>] 0) (𝓝 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4 : Tendsto (fun ε => D_ns ε / D_ps ε) (𝓝[>] 0) (𝓝 4) := by
    have hq := (hns.div hps one_ne_zero).const_mul (4 : ℝ)
    rw [div_one, mul_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpow : ε ^ (-(5 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hε _)
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    simp only [Pi.div_apply]
    field_simp [ne_of_gt hpi, ne_of_gt hμ₀, ne_of_gt hR, hpow, hsq2]
    ring
  refine ⟨h4, ?_⟩
  have h3 := h4.sub (tendsto_const_nhds (x := (1 : ℝ)))
  convert h3 using 2; norm_num

/-! ## Part (C): Active Ciliary-Pump Efficiency Ceiling -/

/-- Theorem 3(C) (Active ciliary-pump efficiency ceiling and attainment): Abstract Hilbert-space ciliary-pump efficiency ceiling, exact attainment for R_slip > 0, and approach to 1 for R_slip = 0 (uniqueness of the optimizer is not stated), assuming our port-work identity Q*Delta P = -<u_ns, u> and both passive dissipation identities. 3D conduit Stokes PDE port formulation is not formalized. -/
theorem thm3C_ciliary_pump_ceiling
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V_ns V_slip : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_slip.HasOrthogonalProjection]
    (hle : V_ns ≤ V_slip) (u0 : H)
    {Q R_ns R_slip : ℝ} (hQ : 0 < Q) (hRslip_nn : 0 ≤ R_slip) (hRgap : R_slip < R_ns)
    (hns_eq : dissipation (passiveRefFlow V_ns u0) = R_ns * Q ^ 2)
    (hslip_eq : dissipation (passiveRefFlow V_slip u0) = R_slip * Q ^ 2) :
    let u_ns := passiveRefFlow V_ns u0
    let u_slip := passiveRefFlow V_slip u0
    (∀ u_act ∈ V_slip, ∀ ΔP : ℝ, 0 < ΔP →
      Q * ΔP = -@inner ℝ H _ u_ns (u_ns + u_act) →
      let P_act := dissipation (u_ns + u_act) + Q * ΔP
      0 < P_act ∧
      Q * ΔP / P_act ≤ pumpEfficiencyCeiling R_ns R_slip ∧
      (R_slip = 0 →
        Q * ΔP / P_act ≤ (1 + ΔP / (Q * R_ns))⁻¹ ∧
        Q * ΔP / P_act < 1)) ∧
    (0 < R_slip →
      let α_star := optimalAlpha (R_ns * Q ^ 2) (R_slip * Q ^ 2)
      let u_act_star := α_star • (u_slip - u_ns)
      let ΔP_star := Q * Real.sqrt (R_ns * R_slip)
      let P_act_star := dissipation (u_ns + u_act_star) + Q * ΔP_star
      u_act_star ∈ V_slip ∧
      Q * ΔP_star = -@inner ℝ H _ u_ns (u_ns + u_act_star) ∧
      Q * ΔP_star / P_act_star = pumpEfficiencyCeiling R_ns R_slip) ∧
    (R_slip = 0 →
      (∀ ΔP : ℝ, 0 < ΔP →
        let α := 1 + ΔP / (Q * R_ns)
        let u_act := α • (u_slip - u_ns)
        let P_act := dissipation (u_ns + u_act) + Q * ΔP
        u_act ∈ V_slip ∧
        Q * ΔP = -@inner ℝ H _ u_ns (u_ns + u_act) ∧
        Q * ΔP / P_act = (1 + ΔP / (Q * R_ns))⁻¹) ∧
      Tendsto (fun x : ℝ => (1 + x)⁻¹) (𝓝[>] 0) (𝓝 1)) := by
  dsimp only
  set u_ns := passiveRefFlow V_ns u0
  set u_slip := passiveRefFlow V_slip u0
  have hRns_pos : 0 < R_ns := lt_of_le_of_lt hRslip_nn hRgap
  have hQ2 : 0 < Q ^ 2 := sq_pos_of_pos hQ
  have hgap : 0 < dissipation u_ns - dissipation u_slip := by
    rw [hns_eq, hslip_eq]; nlinarith
  have h1B := thm1B_master_parabola_superfluidity_carnot V_ns V_slip hle u0 hgap
  have hscale : stokesCarnotCeiling (dissipation u_ns) (dissipation u_slip) =
      pumpEfficiencyCeiling R_ns R_slip := by
    rw [hns_eq, hslip_eq]
    simp only [stokesCarnotCeiling, pumpEfficiencyCeiling]
    rw [Real.sqrt_mul (le_of_lt hRns_pos), Real.sqrt_mul hRslip_nn, Real.sqrt_sq (le_of_lt hQ)]
    have hden : Real.sqrt R_ns + Real.sqrt R_slip ≠ 0 := by positivity
    field_simp [ne_of_gt hQ, hden]
  refine ⟨?_, ?_, ?_⟩
  · intro u_act hact ΔP hΔP hload
    have hPout_pos : 0 < -@inner ℝ H _ u_ns (u_ns + u_act) := by rw [← hload]; positivity
    have hPact_eq : dissipation (u_ns + u_act) + Q * ΔP =
        dissipation (u_ns + u_act) - @inner ℝ H _ u_ns (u_ns + u_act) := by linarith
    rcases eq_or_lt_of_le hRslip_nn with hR0 | hRpos
    · have hRslip0 : R_slip = 0 := hR0.symm
      have hpin_lb := (h1B.1 u_act hact).2.2.1
      rw [hns_eq, hslip_eq, hRslip0, zero_mul, sub_zero, sub_zero] at hpin_lb
      have hPext : @inner ℝ H _ u_ns (u_ns + u_act) = -(Q * ΔP) := by linarith
      rw [hPext, sub_neg_eq_add] at hpin_lb
      change (-(Q * ΔP) - R_ns * Q ^ 2) * -(Q * ΔP) / (R_ns * Q ^ 2) ≤
        dissipation (u_ns + u_act) + Q * ΔP at hpin_lb
      have hlb_eq : (-(Q * ΔP) - R_ns * Q ^ 2) * -(Q * ΔP) / (R_ns * Q ^ 2) =
          Q * ΔP * (1 + ΔP / (Q * R_ns)) := by
        field_simp [ne_of_gt hQ, ne_of_gt hRns_pos]; ring
      rw [hlb_eq] at hpin_lb
      have hfac_gt1 : 1 < 1 + ΔP / (Q * R_ns) := by
        have : 0 < ΔP / (Q * R_ns) := by positivity
        linarith
      have hPact_pos : 0 < dissipation (u_ns + u_act) + Q * ΔP := by
        have : 0 < Q * ΔP * (1 + ΔP / (Q * R_ns)) := by positivity
        linarith
      have hdiv_le : Q * ΔP / (dissipation (u_ns + u_act) + Q * ΔP) ≤
          (1 + ΔP / (Q * R_ns))⁻¹ := by
        rw [div_le_iff₀ hPact_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      have hlt1 : Q * ΔP / (dissipation (u_ns + u_act) + Q * ΔP) < 1 := by
        have h1 : (1 + ΔP / (Q * R_ns))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hfac_gt1
        linarith
      have hceil1 : pumpEfficiencyCeiling R_ns R_slip = 1 := by
        rw [hRslip0, pumpEfficiencyCeiling, Real.sqrt_zero, sub_zero, add_zero,
          div_self (ne_of_gt (Real.sqrt_pos.mpr hRns_pos))]
      refine ⟨hPact_pos, by rw [hceil1]; exact le_of_lt hlt1, fun _ => ⟨hdiv_le, hlt1⟩⟩
    · have hPhi_pos : 0 < dissipation u_slip := by rw [hslip_eq]; positivity
      obtain ⟨hPin_pos, hceil, _⟩ := (h1B.1 u_act hact).2.2.2.2 hPout_pos hPhi_pos
      rw [← hPact_eq] at hPin_pos hceil
      rw [← hload, hscale] at hceil
      refine ⟨hPin_pos, hceil, fun h0 => absurd h0 (ne_of_gt hRpos)⟩
  · intro hRpos
    have hPhi_pos : 0 < dissipation u_slip := by rw [hslip_eq]; positivity
    obtain ⟨hmem, hPout, hceil⟩ := h1B.2 hPhi_pos
    have hPout' : Q * (Q * Real.sqrt (R_ns * R_slip)) =
        -@inner ℝ H _ u_ns (u_ns + optimalAlpha (R_ns * Q ^ 2) (R_slip * Q ^ 2) • (u_slip - u_ns)) := by
      rw [← hns_eq, ← hslip_eq, hPout, hns_eq, hslip_eq]
      have h1 : R_ns * Q ^ 2 * (R_slip * Q ^ 2) = (R_ns * R_slip) * (Q ^ 2) ^ 2 := by ring
      rw [h1, Real.sqrt_mul (mul_nonneg (le_of_lt hRns_pos) (le_of_lt hRpos)),
        Real.sqrt_sq (le_of_lt hQ2)]
      ring
    have hmem' : optimalAlpha (R_ns * Q ^ 2) (R_slip * Q ^ 2) • (u_slip - u_ns) ∈ V_slip := by
      rw [← hns_eq, ← hslip_eq]; exact hmem
    refine ⟨hmem', hPout', ?_⟩
    rw [hPout', ← hns_eq, ← hslip_eq, ← hscale]
    exact hceil
  · intro hR0
    have hu_slip0 : u_slip = 0 := by
      have h0 : ‖u_slip‖ ^ 2 = 0 := by change dissipation u_slip = 0; rw [hslip_eq, hR0, zero_mul]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hu_ns_mem : u_ns ∈ V_slip := by
      have hsub : u_ns - u_slip ∈ V_slip := by
        have heq : u_ns - u_slip = (V_slip.starProjection u0 : H) - (V_ns.starProjection u0 : H) := by
          simp only [u_ns, u_slip, passiveRefFlow]; abel
        rw [heq]; exact V_slip.sub_mem (Submodule.coe_mem _) (hle (Submodule.coe_mem _))
      simpa [hu_slip0] using hsub
    constructor
    · intro ΔP hΔP
      set α := 1 + ΔP / (Q * R_ns)
      have hmem : α • (u_slip - u_ns) ∈ V_slip := by
        rw [hu_slip0, zero_sub, smul_neg]
        exact V_slip.neg_mem (V_slip.smul_mem α hu_ns_mem)
      have hsum : u_ns + α • (u_slip - u_ns) = (-(ΔP / (Q * R_ns))) • u_ns := by
        rw [hu_slip0, zero_sub, smul_neg, ← neg_smul]
        conv_lhs => arg 1; rw [← one_smul ℝ u_ns]
        rw [← add_smul]
        congr 1; simp only [α]; ring
      have hload : Q * ΔP = -@inner ℝ H _ u_ns (u_ns + α • (u_slip - u_ns)) := by
        rw [hsum, inner_smul_right, real_inner_self_eq_norm_sq]
        change Q * ΔP = -(-(ΔP / (Q * R_ns)) * dissipation u_ns)
        rw [hns_eq]
        field_simp [ne_of_gt hQ, ne_of_gt hRns_pos]
      have hdiss : dissipation (u_ns + α • (u_slip - u_ns)) = ΔP ^ 2 / R_ns := by
        rw [hsum, dissipation, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        change (-(ΔP / (Q * R_ns))) ^ 2 * dissipation u_ns = ΔP ^ 2 / R_ns
        rw [hns_eq]
        field_simp [ne_of_gt hQ, ne_of_gt hRns_pos]
      refine ⟨hmem, hload, ?_⟩
      rw [hdiss]
      have h1 : 1 + ΔP / (Q * R_ns) ≠ 0 := by positivity
      simp only [α]
      field_simp [ne_of_gt hQ, ne_of_gt hRns_pos, h1]
      ring
    · have hc : ContinuousAt (fun x : ℝ => (1 + x)⁻¹) 0 :=
        (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Theorem 3(C) (One-wall ciliated 2D channel Poiseuille resistances and pumpEfficiencyCeiling = 1/3): Unconditional Poiseuille integration proving R_ns = 12*mu0*L/H^3, R_slip = 3*mu0*L/H^3, and pumpEfficiencyCeiling R_ns R_slip = 1/3 for all dp, mu0, L, H > 0. -/
theorem thm3C_one_wall_ciliated_channel
    {dp μ₀ L H : ℝ} (hdp : 0 < dp) (hμ₀ : 0 < μ₀) (hL : 0 < L) (hH : 0 < H) :
    let Q_ns := ∫ y in (0 : ℝ)..H, poiseuilleNS dp μ₀ L H y
    let Q_slip := ∫ y in (0 : ℝ)..H, poiseuilleSlip dp μ₀ L H y
    let R_ns := dp / Q_ns
    let R_slip := dp / Q_slip
    R_ns = 12 * μ₀ * L / H ^ 3 ∧
    R_slip = 3 * μ₀ * L / H ^ 3 ∧
    pumpEfficiencyCeiling R_ns R_slip = 1 / 3 := by
  dsimp only
  have hQns : (∫ y in (0 : ℝ)..H, poiseuilleNS dp μ₀ L H y) = dp * H ^ 3 / (12 * μ₀ * L) := by
    let F : ℝ → ℝ := fun y => dp / (2 * μ₀ * L) * (H * y ^ 2 / 2 - y ^ 3 / 3)
    have hF : ∀ y ∈ Set.uIcc (0 : ℝ) H, HasDerivAt F (poiseuilleNS dp μ₀ L H y) y := by
      intro y _
      have h1 := ((hasDerivAt_pow 2 y).const_mul H).div_const 2
      have h2 := (hasDerivAt_pow 3 y).div_const 3
      convert (h1.sub h2).const_mul (dp / (2 * μ₀ * L)) using 1
      simp only [poiseuilleNS]; ring
    have hint : IntervalIntegrable (poiseuilleNS dp μ₀ L H) volume 0 H :=
      (Continuous.intervalIntegrable (by unfold poiseuilleNS; fun_prop) 0 H)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F]
    field_simp [ne_of_gt hμ₀, ne_of_gt hL]
    ring
  have hQslip : (∫ y in (0 : ℝ)..H, poiseuilleSlip dp μ₀ L H y) = dp * H ^ 3 / (3 * μ₀ * L) := by
    let F : ℝ → ℝ := fun y => dp / (2 * μ₀ * L) * (H ^ 2 * y - y ^ 3 / 3)
    have hF : ∀ y ∈ Set.uIcc (0 : ℝ) H, HasDerivAt F (poiseuilleSlip dp μ₀ L H y) y := by
      intro y _
      have h1 := (hasDerivAt_id y).const_mul (H ^ 2)
      have h2 := (hasDerivAt_pow 3 y).div_const 3
      convert (h1.sub h2).const_mul (dp / (2 * μ₀ * L)) using 1
      · ext x; simp [F]
      · simp only [poiseuilleSlip]; ring
    have hint : IntervalIntegrable (poiseuilleSlip dp μ₀ L H) volume 0 H :=
      (Continuous.intervalIntegrable (by unfold poiseuilleSlip; fun_prop) 0 H)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F]
    field_simp [ne_of_gt hμ₀, ne_of_gt hL]
    ring
  have hRns : dp / (∫ y in (0 : ℝ)..H, poiseuilleNS dp μ₀ L H y) = 12 * μ₀ * L / H ^ 3 := by
    rw [hQns]; field_simp [ne_of_gt hdp, ne_of_gt hμ₀, ne_of_gt hL, ne_of_gt hH]
  have hRslip : dp / (∫ y in (0 : ℝ)..H, poiseuilleSlip dp μ₀ L H y) = 3 * μ₀ * L / H ^ 3 := by
    rw [hQslip]; field_simp [ne_of_gt hdp, ne_of_gt hμ₀, ne_of_gt hL, ne_of_gt hH]
  refine ⟨hRns, hRslip, ?_⟩
  rw [hRns, hRslip]
  simp only [pumpEfficiencyCeiling]
  have h4 : 12 * μ₀ * L / H ^ 3 = 4 * (3 * μ₀ * L / H ^ 3) := by ring
  rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsq : Real.sqrt (3 * μ₀ * L / H ^ 3) ≠ 0 := by positivity
  field_simp [hsq]; ring

/-- Theorem 3(C) (Long cylindrical pipe active-wall fraction pumpEfficiencyCeiling + O(R/L)): Unconditionally verifies pipe stress-equilibrium ODEs and Hagen-Poiseuille integral 8/(pi*R^4), and proves pumpEfficiencyCeiling = (1 - sqrt(1-f))/(1 + sqrt(1-f)) + O(R/L) from assumed R_slip/R_ns = (1-f) + O(R/L). This paper's own finite-pipe O(R/L) resistance-ratio PDE derivation is not formalized. -/
theorem thm3C_long_pipe_active_fraction
    {f R : ℝ} (hf0 : 0 < f) (hf1 : f < 1) (hR : 0 < R) :
    (∀ p₀' p₀'' r : ℝ, r ≠ 0 →
      -p₀' + r⁻¹ * deriv (fun ρ => ρ * (p₀' * ρ / 2)) r = 0 ∧
      r⁻¹ * deriv (fun ρ => ρ * (-p₀'' * ρ ^ 2 / 6)) r + p₀'' * r / 2 = 0) ∧
    ((2 : ℝ) / (∫ r in (0 : ℝ)..R, 2 * (r / 2) ^ 2 * (2 * Real.pi * r)) =
      8 / (Real.pi * R ^ 4)) ∧
    (∀ R_ns R_slip : ℝ → ℝ,
      (∀ᶠ L : ℝ in atTop, 0 < R_ns L ∧ 0 < R_slip L) →
      (fun L => R_slip L / R_ns L - (1 - f)) =O[atTop] (fun L => R / L) →
      (fun L => pumpEfficiencyCeiling (R_ns L) (R_slip L) -
        (1 - Real.sqrt (1 - f)) / (1 + Real.sqrt (1 - f))) =O[atTop] (fun L => R / L)) := by
  have _ := hf0
  refine ⟨?_, ?_, ?_⟩
  · intro p₀' p₀'' r hr
    constructor
    · have hd : HasDerivAt (fun ρ => ρ * (p₀' * ρ / 2)) (p₀' * r) r := by
        have h1 := ((hasDerivAt_pow 2 r).const_mul p₀').div_const 2
        convert h1 using 1
        · ext x; ring
        · ring
      rw [hd.deriv]; field_simp [hr]; ring
    · have hd : HasDerivAt (fun ρ => ρ * (-p₀'' * ρ ^ 2 / 6)) (-p₀'' * r ^ 2 / 2) r := by
        have h1 := ((hasDerivAt_pow 3 r).const_mul (-p₀'')).div_const 6
        convert h1 using 1
        · ext x; ring
        · ring
      rw [hd.deriv]; field_simp [hr]; ring
  · have hint_val : (∫ r in (0 : ℝ)..R, 2 * (r / 2) ^ 2 * (2 * Real.pi * r)) =
        Real.pi * R ^ 4 / 4 := by
      let F : ℝ → ℝ := fun r => Real.pi * r ^ 4 / 4
      have hF : ∀ r ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt F (2 * (r / 2) ^ 2 * (2 * Real.pi * r)) r := by
        intro r _
        have h1 := ((hasDerivAt_pow 4 r).const_mul Real.pi).div_const 4
        convert h1 using 1; ring
      have hint : IntervalIntegrable (fun r : ℝ => 2 * (r / 2) ^ 2 * (2 * Real.pi * r)) volume 0 R :=
        Continuous.intervalIntegrable (by fun_prop) 0 R
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
      simp [F]
    rw [hint_val]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi, ne_of_gt hR]; ring
  · intro R_ns R_slip hpos hbigO
    have h1f : 0 < 1 - f := sub_pos.mpr hf1
    have hs1f : 0 < Real.sqrt (1 - f) := Real.sqrt_pos.mpr h1f
    let C : ℝ := 2 / ((1 + Real.sqrt (1 - f)) * Real.sqrt (1 - f))
    have hC_pos : 0 < C := by positivity
    have hlip : (fun L => pumpEfficiencyCeiling (R_ns L) (R_slip L) -
        (1 - Real.sqrt (1 - f)) / (1 + Real.sqrt (1 - f))) =O[atTop]
        (fun L => R_slip L / R_ns L - (1 - f)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨C, ?_⟩
      filter_upwards [hpos] with L ⟨hns, hslip⟩
      set x := R_slip L / R_ns L
      have hx_pos : 0 < x := div_pos hslip hns
      have hceil_eq : pumpEfficiencyCeiling (R_ns L) (R_slip L) =
          (1 - Real.sqrt x) / (1 + Real.sqrt x) := by
        simp only [pumpEfficiencyCeiling, x]
        rw [Real.sqrt_div (le_of_lt hslip)]
        have hsq_ns : Real.sqrt (R_ns L) ≠ 0 := by positivity
        have hden : Real.sqrt (R_ns L) + Real.sqrt (R_slip L) ≠ 0 := by positivity
        have hden2 : 1 + Real.sqrt (R_slip L) / Real.sqrt (R_ns L) ≠ 0 := by positivity
        field_simp [hsq_ns, hden, hden2]
      rw [hceil_eq]
      have hdiff : (1 - Real.sqrt x) / (1 + Real.sqrt x) -
          (1 - Real.sqrt (1 - f)) / (1 + Real.sqrt (1 - f)) =
          -(2 * (x - (1 - f))) /
            ((1 + Real.sqrt x) * (1 + Real.sqrt (1 - f)) * (Real.sqrt x + Real.sqrt (1 - f))) := by
        have hd1 : 1 + Real.sqrt x ≠ 0 := by positivity
        have hd2 : 1 + Real.sqrt (1 - f) ≠ 0 := by positivity
        have hd3 : Real.sqrt x + Real.sqrt (1 - f) ≠ 0 := by positivity
        have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx_pos)
        have hsqy : Real.sqrt (1 - f) ^ 2 = 1 - f := Real.sq_sqrt (le_of_lt h1f)
        field_simp [hd1, hd2, hd3]
        nlinarith [hsqx, hsqy]
      rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
        show |(2 : ℝ)| = 2 by norm_num,
        abs_of_pos (by positivity : 0 < (1 + Real.sqrt x) * (1 + Real.sqrt (1 - f)) * (Real.sqrt x + Real.sqrt (1 - f)))]
      have hden_ge : (1 + Real.sqrt (1 - f)) * Real.sqrt (1 - f) ≤
          (1 + Real.sqrt x) * (1 + Real.sqrt (1 - f)) * (Real.sqrt x + Real.sqrt (1 - f)) := by
        have h1 : 1 ≤ 1 + Real.sqrt x := by linarith [Real.sqrt_nonneg x]
        have h2 : Real.sqrt (1 - f) ≤ Real.sqrt x + Real.sqrt (1 - f) := by linarith [Real.sqrt_nonneg x]
        have h3 : 1 * (1 + Real.sqrt (1 - f)) * Real.sqrt (1 - f) ≤
            (1 + Real.sqrt x) * (1 + Real.sqrt (1 - f)) * (Real.sqrt x + Real.sqrt (1 - f)) := by
          gcongr
        linarith
      calc 2 * |x - (1 - f)| /
            ((1 + Real.sqrt x) * (1 + Real.sqrt (1 - f)) * (Real.sqrt x + Real.sqrt (1 - f)))
          ≤ 2 * |x - (1 - f)| / ((1 + Real.sqrt (1 - f)) * Real.sqrt (1 - f)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = C * |x - (1 - f)| := by simp only [C]; ring
    exact hlip.trans hbigO

end StokesianActiveLaws
