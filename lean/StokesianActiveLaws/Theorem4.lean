-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import StokesianActiveLaws.Defs
public import StokesianActiveLaws.LinearAlgebraHelpers
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace StokesianActiveLaws

open scoped RealInnerProductSpace MatrixOrder Topology
open Matrix MeasureTheory Filter

/-!
# Theorem 4: Abstract Hilbert-Space Deforming-Swimmer Law, Unbounded Sphere Arithmetic,
Planar-Screen Hankel Integral, and Thin-Disk Separation

Partial formalization of Theorem 4 (Parts 1--3) of v1; see `CLAIM_MAP.tsv` and each
theorem's doc comment for exact scope and hypotheses.
-/

private lemma linearMap_fin3_eq_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : (Fin 3 → ℝ) →ₗ[ℝ] H) (F : Fin 3 → ℝ) :
    L F = ∑ k : Fin 3, F k • L (Pi.single k 1) := by
  have hF : F = ∑ k : Fin 3, F k • Pi.single k (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hF]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [map_smul]

/-- Theorem 4(1)-(2) (Deforming-swimmer centroid-compliance floor and sphere-rigidity iff): Abstract Hilbert-space three-coordinate (Fin 3) matrix ordering C_cm >= M_ps >= M_ns (given M_ns > 0), range inclusion, Moore-Penrose deforming floor with unique attainment (given active-flow orthogonality to all u_ns_tf F and prescribed-velocity range conditions), deforming <= tangential ordering, and exact force/velocity zero-gain iff criteria. 3D normal-linear-traction Stokes BVP is not formalized. -/
theorem thm4_deforming_swimmer_and_rigidity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u_cm : Fin 3 → H)
    (u_ns_tf u_ps_tf : (Fin 3 → ℝ) →ₗ[ℝ] H)
    (hMns_pd : (gramMatrix (fun k : Fin 3 => u_ns_tf (Pi.single k 1))).PosDef)
    (hcm_ns : ∀ (k : Fin 3) (F : Fin 3 → ℝ),
      @inner ℝ H _ (u_cm k) (u_ns_tf F) =
        ((gramMatrix (fun j : Fin 3 => u_ns_tf (Pi.single j 1))).mulVec F) k)
    (hcm_ps : ∀ (k : Fin 3) (F : Fin 3 → ℝ),
      @inner ℝ H _ (u_cm k) (u_ps_tf F) =
        ((gramMatrix (fun j : Fin 3 => u_ps_tf (Pi.single j 1))).mulVec F) k)
    (hns_ps : ∀ F₁ F₂ : Fin 3 → ℝ,
      @inner ℝ H _ (u_ns_tf F₁) (u_ps_tf F₂) = @inner ℝ H _ (u_ns_tf F₁) (u_ns_tf F₂)) :
    let C_cm := gramMatrix u_cm
    let M_ns := gramMatrix (fun k : Fin 3 => u_ns_tf (Pi.single k 1))
    let M_ps := gramMatrix (fun k : Fin 3 => u_ps_tf (Pi.single k 1))
    let G_def := C_cm - M_ns
    let G_tang := M_ps - M_ns
    (C_cm - M_ps).PosSemidef ∧
    G_tang.PosSemidef ∧
    G_def.PosSemidef ∧
    (G_def - G_tang).PosSemidef ∧
    LinearMap.range G_tang.mulVecLin ≤ LinearMap.range G_def.mulVecLin ∧
    (∀ u : H, (∀ F : Fin 3 → ℝ, @inner ℝ H _ u (u_ns_tf F) = 0) →
      let U_cm : Fin 3 → ℝ := fun k => @inner ℝ H _ u (u_cm k)
      let A_star := (moorePenroseSymm G_def).mulVec U_cm
      let u_star := ∑ k : Fin 3, A_star k • (u_cm k - u_ns_tf (Pi.single k 1))
      U_cm ∈ LinearMap.range G_def.mulVecLin ∧
      quadForm (moorePenroseSymm G_def) U_cm ≤ dissipation u ∧
      (dissipation u = quadForm (moorePenroseSymm G_def) U_cm ↔ u = u_star)) ∧
    (∀ U_cm ∈ LinearMap.range G_def.mulVecLin,
      let A_star := (moorePenroseSymm G_def).mulVec U_cm
      let u_star := ∑ k : Fin 3, A_star k • (u_cm k - u_ns_tf (Pi.single k 1))
      (∀ F : Fin 3 → ℝ, @inner ℝ H _ u_star (u_ns_tf F) = 0) ∧
      (∀ k : Fin 3, @inner ℝ H _ u_star (u_cm k) = U_cm k) ∧
      dissipation u_star = quadForm (moorePenroseSymm G_def) U_cm) ∧
    (∀ U_cm ∈ LinearMap.range G_tang.mulVecLin,
      quadForm (moorePenroseSymm G_def) U_cm ≤ quadForm (moorePenroseSymm G_tang) U_cm) ∧
    (∀ F : Fin 3 → ℝ,
      quadForm C_cm F = quadForm M_ps F ↔
        u_ps_tf F = ∑ k : Fin 3, F k • u_cm k) ∧
    (∀ U_cm ∈ LinearMap.range G_tang.mulVecLin,
      quadForm (moorePenroseSymm G_def) U_cm = quadForm (moorePenroseSymm G_tang) U_cm ↔
        ∃ F : Fin 3 → ℝ, G_tang.mulVec F = U_cm ∧ quadForm (C_cm - M_ps) F = 0) := by
  dsimp only
  set C_cm := gramMatrix u_cm
  set M_ns := gramMatrix (fun k : Fin 3 => u_ns_tf (Pi.single k 1))
  set M_ps := gramMatrix (fun k : Fin 3 => u_ps_tf (Pi.single k 1))
  set G_def := C_cm - M_ns
  set G_tang := M_ps - M_ns
  have hC_herm : C_cm.IsHermitian := (gramMatrix_posSemidef u_cm).isHermitian
  have hMns_herm : M_ns.IsHermitian := hMns_pd.isHermitian
  have hMps_herm : M_ps.IsHermitian := (gramMatrix_posSemidef _).isHermitian
  have hq_ns : ∀ F : Fin 3 → ℝ, quadForm M_ns F = ‖u_ns_tf F‖ ^ 2 := fun F => by
    rw [quadForm_gramMatrix, ← linearMap_fin3_eq_sum]
  have hq_ps : ∀ F : Fin 3 → ℝ, quadForm M_ps F = ‖u_ps_tf F‖ ^ 2 := fun F => by
    rw [quadForm_gramMatrix, ← linearMap_fin3_eq_sum]
  have hq_cm : ∀ F : Fin 3 → ℝ, quadForm C_cm F = ‖∑ k : Fin 3, F k • u_cm k‖ ^ 2 := fun F =>
    quadForm_gramMatrix u_cm F
  have hcm_ps_sum : ∀ F : Fin 3 → ℝ,
      @inner ℝ H _ (∑ k : Fin 3, F k • u_cm k) (u_ps_tf F) = quadForm M_ps F := by
    intro F
    rw [sum_inner]
    simp only [inner_smul_left, conj_trivial, hcm_ps]
    rfl
  have hnorm_cm_ps : ∀ F : Fin 3 → ℝ,
      ‖∑ k : Fin 3, F k • u_cm k - u_ps_tf F‖ ^ 2 = quadForm (C_cm - M_ps) F := by
    intro F
    rw [norm_sub_sq_real, ← hq_cm F, ← hq_ps F, hcm_ps_sum F]
    simp only [quadForm, Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hCmPs_psd : (C_cm - M_ps).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hC_herm.sub hMps_herm, fun F => ?_⟩
    simp only [star_trivial]
    change 0 ≤ quadForm (C_cm - M_ps) F
    rw [← hnorm_cm_ps F]
    positivity
  have hnorm_ps_ns : ∀ F : Fin 3 → ℝ,
      ‖u_ps_tf F - u_ns_tf F‖ ^ 2 = quadForm G_tang F := by
    intro F
    rw [norm_sub_sq_real, ← hq_ps F, ← hq_ns F, real_inner_comm (u_ns_tf F) (u_ps_tf F), hns_ps,
      real_inner_self_eq_norm_sq, ← hq_ns F]
    simp only [G_tang, quadForm, Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hGtang_psd : G_tang.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMps_herm.sub hMns_herm, fun F => ?_⟩
    simp only [star_trivial]
    change 0 ≤ quadForm G_tang F
    rw [← hnorm_ps_ns F]
    positivity
  have hGdef_eq : G_def = G_tang + (C_cm - M_ps) := by
    simp [G_def, G_tang, sub_add_sub_cancel']
  have hGdef_psd : G_def.PosSemidef := by
    rw [hGdef_eq]; exact hGtang_psd.add hCmPs_psd
  have hdiff_eq : G_def - G_tang = C_cm - M_ps := by
    simp [G_def, G_tang]
  have hanti := quadForm_moorePenroseSymm_anti_and_eq_iff hGtang_psd hCmPs_psd
  rw [← hGdef_eq] at hanti
  -- Define w k := u_cm k - u_ns_tf (Pi.single k 1)
  let w : Fin 3 → H := fun k => u_cm k - u_ns_tf (Pi.single k 1)
  have hw_orth : ∀ (k : Fin 3) (F : Fin 3 → ℝ), @inner ℝ H _ (w k) (u_ns_tf F) = 0 := by
    intro k F
    simp only [w, inner_sub_left, hcm_ns]
    have hns_in : @inner ℝ H _ (u_ns_tf (Pi.single k 1)) (u_ns_tf F) = (M_ns.mulVec F) k := by
      rw [linearMap_fin3_eq_sum u_ns_tf F, inner_sum]
      simp only [inner_smul_right, M_ns, Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hns_in, sub_self]
  have hw_gram : gramMatrix w = G_def := by
    ext i j
    simp only [gramMatrix, Matrix.of_apply, w, inner_sub_left, inner_sub_right,
      G_def, Matrix.sub_apply]
    have h1 : @inner ℝ H _ (u_cm i) (u_ns_tf (Pi.single j 1)) = M_ns i j := by
      rw [hcm_ns]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 : @inner ℝ H _ (u_ns_tf (Pi.single i 1)) (u_cm j) = M_ns i j := by
      rw [real_inner_comm, hcm_ns]
      have hsym : M_ns j i = M_ns i j := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hMns_herm.eq i) j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, hsym]
    have h3 : @inner ℝ H _ (u_ns_tf (Pi.single i 1)) (u_ns_tf (Pi.single j 1)) = M_ns i j := rfl
    have h4 : @inner ℝ H _ (u_cm i) (u_cm j) = C_cm i j := rfl
    linarith
  have hstar_props : ∀ U_cm ∈ LinearMap.range G_def.mulVecLin,
      let A_star := (moorePenroseSymm G_def).mulVec U_cm
      let u_star := ∑ k : Fin 3, A_star k • w k
      (∀ F : Fin 3 → ℝ, @inner ℝ H _ u_star (u_ns_tf F) = 0) ∧
      (∀ k : Fin 3, @inner ℝ H _ u_star (u_cm k) = U_cm k) ∧
      dissipation u_star = quadForm (moorePenroseSymm G_def) U_cm := by
    intro U_cm hU_cm
    dsimp only
    let A_star := (moorePenroseSymm G_def).mulVec U_cm
    let u_star := ∑ k : Fin 3, A_star k • w k
    have hGA : G_def.mulVec A_star = U_cm := by
      dsimp only [A_star]
      rw [Matrix.mulVec_mulVec, (mul_moorePenroseSymm_eq_rangeProj hGdef_psd.isHermitian).1]
      exact (symmRangeProj_props hGdef_psd.isHermitian).2.2.1 U_cm hU_cm
    have horth_star : ∀ F : Fin 3 → ℝ, @inner ℝ H _ u_star (u_ns_tf F) = 0 := by
      intro F
      simp only [u_star, sum_inner, inner_smul_left, conj_trivial, hw_orth, mul_zero,
        Finset.sum_const_zero]
    have hcm_star : ∀ k : Fin 3, @inner ℝ H _ u_star (u_cm k) = U_cm k := by
      intro k
      have hsub : @inner ℝ H _ u_star (w k) = @inner ℝ H _ u_star (u_cm k) := by
        simp only [w, inner_sub_right, horth_star (Pi.single k 1), sub_zero]
      rw [← hsub]
      simp only [u_star, sum_inner, inner_smul_left, conj_trivial]
      have hsym : G_defᵀ = G_def := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hGdef_psd.isHermitian.eq
      have hcalc : (∑ i : Fin 3, A_star i * @inner ℝ H _ (w i) (w k)) = (G_def.mulVec A_star) k := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hg : G_def k i = @inner ℝ H _ (w k) (w i) := by
          rw [← hw_gram]; rfl
        rw [hg, real_inner_comm (w k) (w i), mul_comm]
      rw [hcalc, hGA]
    have hdiss_star : dissipation u_star = quadForm (moorePenroseSymm G_def) U_cm := by
      unfold dissipation
      rw [← quadForm_gramMatrix w A_star, hw_gram]
      exact (quadForm_moorePenroseSymm_of_mulVec hGdef_psd.isHermitian hGA).symm
    exact ⟨horth_star, hcm_star, hdiss_star⟩
  refine ⟨hCmPs_psd, hGtang_psd, hGdef_psd, by rw [hdiff_eq]; exact hCmPs_psd,
    hanti.1, ?_, hstar_props, hanti.2.1, ?_, hanti.2.2⟩
  · intro u hu
    let U_cm : Fin 3 → ℝ := fun k => @inner ℝ H _ u (u_cm k)
    have hu_w : ∀ k : Fin 3, @inner ℝ H _ u (w k) = U_cm k := by
      intro k
      simp only [w, U_cm, inner_sub_right, hu (Pi.single k 1), sub_zero]
    have hcs : ∀ A : Fin 3 → ℝ, |dotProduct U_cm A| ≤ Real.sqrt (dissipation u * quadForm G_def A) := by
      intro A
      have hdot : dotProduct U_cm A = @inner ℝ H _ u (∑ k : Fin 3, A k • w k) := by
        rw [inner_sum]
        simp only [dotProduct, inner_smul_right, hu_w]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hdot]
      calc |@inner ℝ H _ u (∑ k : Fin 3, A k • w k)|
          ≤ ‖u‖ * ‖∑ k : Fin 3, A k • w k‖ := abs_real_inner_le_norm _ _
        _ = Real.sqrt (dissipation u * quadForm G_def A) := by
            rw [← hw_gram, quadForm_gramMatrix, dissipation,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
              Real.sqrt_sq (norm_nonneg _)]
    have hres := posSemidef_range_and_pinv_le_of_cauchy_schwarz hGdef_psd
      (sq_nonneg ‖u‖) hcs
    refine ⟨hres.1, hres.2, ?_⟩
    let A_star := (moorePenroseSymm G_def).mulVec U_cm
    let u_star := ∑ k : Fin 3, A_star k • w k
    have hsp := hstar_props U_cm hres.1
    have hinner : @inner ℝ H _ u u_star = quadForm (moorePenroseSymm G_def) U_cm := by
      simp only [u_star, inner_sum, inner_smul_right, hu_w]
      simp only [quadForm, A_star, dotProduct]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hpyth : dissipation (u - u_star) = dissipation u - quadForm (moorePenroseSymm G_def) U_cm := by
      unfold dissipation
      rw [norm_sub_sq_real, hinner]
      have hd := hsp.2.2
      unfold dissipation at hd
      linarith
    constructor
    · intro heq
      have h0 : ‖u - u_star‖ ^ 2 = 0 := by
        have : dissipation (u - u_star) = 0 := by rw [hpyth, heq, sub_self]
        exact this
      have hn0 : ‖u - u_star‖ = 0 := sq_eq_zero_iff.mp h0
      exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
    · intro heq
      have hU : (fun k : Fin 3 => @inner ℝ H _ u_star (u_cm k)) = U_cm := funext hsp.2.1
      rw [heq, hU]; exact hsp.2.2
  · intro F
    have h := hnorm_cm_ps F
    simp only [quadForm, Matrix.sub_mulVec, dotProduct_sub] at h
    constructor
    · intro heq
      simp only [quadForm] at heq
      have h0 : ‖∑ k : Fin 3, F k • u_cm k - u_ps_tf F‖ ^ 2 = 0 := by linarith
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
    · intro heq
      rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at h
      simp only [quadForm]
      linarith

/-- Theorem 4(2) (Unbounded sphere equal efficiencies with C_cm := M_ps): Unbounded sphere (mu_0 > 0, a > 0, U != 0): with M_ns = (6*pi*mu0*a)^-1 I and C_cm set equal to M_ps = (4*pi*mu0*a)^-1 I by definition, proves equal optimal Lighthill efficiencies 1/2. The proof that C_cm = M_ps (for both the sphere and the concentric shell) and the concentric shell are not in Lean. -/
theorem thm4_2_sphere_and_shell_zero_gain
    {μ₀ a : ℝ} (hμ₀ : 0 < μ₀) (ha : 0 < a) {U : Fin 3 → ℝ} (hU : U ≠ 0) :
    let M_ns : Matrix (Fin 3) (Fin 3) ℝ := (6 * Real.pi * μ₀ * a)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let M_ps : Matrix (Fin 3) (Fin 3) ℝ := (4 * Real.pi * μ₀ * a)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let C_cm : Matrix (Fin 3) (Fin 3) ℝ := M_ps
    let G_def := C_cm - M_ns
    let G_tang := M_ps - M_ns
    quadForm M_ns⁻¹ U / quadForm (moorePenroseSymm G_def) U = 1 / 2 ∧
    quadForm M_ns⁻¹ U / quadForm (moorePenroseSymm G_tang) U = 1 / 2 := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hUU : 0 < dotProduct U U := by
    have hnn : 0 ≤ dotProduct U U := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso; apply hU; ext i
      have hsum : ∑ j : Fin 3, U j * U j = 0 := h0.symm
      have hi : U i * U i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (U j))).mp hsum i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    · exact hpos
  have hinv_smul : ∀ c : ℝ, c ≠ 0 →
      (c • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro c hc
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hpd_smul : ∀ c : ℝ, 0 < c → (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    intro c hc
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
    · intro x hx
      simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hxpos : 0 < dotProduct x x := by
        have hnn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · exfalso; apply hx; ext i
          exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ => mul_self_nonneg (x j))).mp h0.symm i (Finset.mem_univ i))
        · exact hpos
      exact mul_pos hc hxpos
  have hc1 : 0 < (6 * Real.pi * μ₀ * a)⁻¹ := by positivity
  have hc2 : 0 < (4 * Real.pi * μ₀ * a)⁻¹ - (6 * Real.pi * μ₀ * a)⁻¹ := by
    have : (4 * Real.pi * μ₀ * a)⁻¹ - (6 * Real.pi * μ₀ * a)⁻¹ = (12 * Real.pi * μ₀ * a)⁻¹ := by
      field_simp [ne_of_gt hpi, ne_of_gt hμ₀, ne_of_gt ha]; ring
    rw [this]; positivity
  have hsub : (4 * Real.pi * μ₀ * a)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (6 * Real.pi * μ₀ * a)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      ((4 * Real.pi * μ₀ * a)⁻¹ - (6 * Real.pi * μ₀ * a)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [sub_smul]
  rw [hsub, moorePenroseSymm_eq_inv_of_posDef (hpd_smul _ hc2),
    hinv_smul _ (ne_of_gt hc1), hinv_smul _ (ne_of_gt hc2)]
  have hq : ∀ c : ℝ, quadForm (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) U = c * dotProduct U U := fun c => by
    simp [quadForm, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  rw [hq, hq]
  have heq : ((6 * Real.pi * μ₀ * a)⁻¹)⁻¹ * dotProduct U U /
      (((4 * Real.pi * μ₀ * a)⁻¹ - (6 * Real.pi * μ₀ * a)⁻¹)⁻¹ * dotProduct U U) = 1 / 2 := by
    field_simp [ne_of_gt hpi, ne_of_gt hμ₀, ne_of_gt ha, ne_of_gt hUU]
    ring
  exact ⟨heq, heq⟩

/-- Helper: `∫₀^∞ e^{-tk} (sin(2k) / k) dk = arctan(2 / t)` for `t > 0`. -/
private lemma integral_exp_mul_sin_two_div {t : ℝ} (ht : 0 < t) :
    (∫ k in Set.Ioi (0 : ℝ), Real.exp (-(t * k)) * (Real.sin (2 * k) / k)) =
      Real.arctan (2 / t) := by
  let F : ℝ → ℝ := fun s => ∫ k in Set.Ioi (0 : ℝ), Real.exp (-(s * k)) * (Real.sin (2 * k) / k)
  let G : ℝ → ℝ := fun s => F s - Real.arctan (2 / s)
  have hsin_div_le : ∀ k : ℝ, 0 < k → |Real.sin (2 * k) / k| ≤ 2 := by
    intro k hk
    rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
    have h := Real.abs_sin_le_abs (x := 2 * k)
    rwa [abs_of_pos (by positivity : 0 < 2 * k)] at h
  have hF_deriv : ∀ s : ℝ, 0 < s → HasDerivAt F (-(2 / (s ^ 2 + 4))) s := by
    intro s hs
    have hexp_int : ∀ a : ℝ, 0 < a → IntegrableOn (fun k : ℝ => Real.exp (-(a * k))) (Set.Ioi (0 : ℝ)) := by
      intro a ha
      have h := integrableOn_exp_mul_Ioi (by linarith : -a < 0) (0 : ℝ)
      refine h.congr_fun (fun k _ => by ring_nf) measurableSet_Ioi
    have hderiv_int :
        HasDerivAt F (∫ k in Set.Ioi (0 : ℝ), -(Real.exp (-(s * k)) * Real.sin (2 * k))) s := by
      set ε : ℝ := s / 2 with hε_def
      have hε : 0 < ε := by positivity
      have hbound : IntegrableOn (fun k : ℝ => Real.exp (-(ε * k))) (Set.Ioi (0 : ℝ)) := hexp_int ε hε
      have hcont_fn : ∀ x : ℝ, ContinuousOn (fun k : ℝ => Real.exp (-(x * k)) * (Real.sin (2 * k) / k)) (Set.Ioi (0 : ℝ)) := by
        intro x
        refine (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul ?_
        exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
          continuousOn_id (fun k hk => ne_of_gt hk)
      have h1 : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable
          (fun k => Real.exp (-(x * k)) * (Real.sin (2 * k) / k)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
        Eventually.of_forall fun x => (hcont_fn x).aestronglyMeasurable measurableSet_Ioi
      have h2 : IntegrableOn (fun k => Real.exp (-(s * k)) * (Real.sin (2 * k) / k)) (Set.Ioi (0 : ℝ)) := by
        refine (hbound.const_mul 2).mono' ((hcont_fn s).aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(s * k)) * |Real.sin (2 * k) / k|
            ≤ Real.exp (-(ε * k)) * 2 := by
              apply mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [show 0 < k from hk, hε_def]))
                (hsin_div_le k hk) (abs_nonneg _) (le_of_lt (Real.exp_pos _))
          _ = 2 * Real.exp (-(ε * k)) := mul_comm _ _
      have h3 : AEStronglyMeasurable (fun k => -(Real.exp (-(s * k)) * Real.sin (2 * k)))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg).aestronglyMeasurable
      have h4 : ∀ᵐ k ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ x ∈ Metric.ball s ε,
          ‖-(Real.exp (-(x * k)) * Real.sin (2 * k))‖ ≤ Real.exp (-(ε * k)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk x hx
        have hxk : ε ≤ x := by
          rw [Metric.mem_ball, Real.dist_eq] at hx
          linarith [(abs_lt.mp hx).1, hε_def]
        rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(x * k)) * |Real.sin (2 * k)|
            ≤ Real.exp (-(ε * k)) * 1 :=
              mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [show 0 < k from hk]))
                (Real.abs_sin_le_one _) (abs_nonneg _) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (-(ε * k)) := mul_one _
      have h5 : ∀ᵐ k ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ x ∈ Metric.ball s ε,
          HasDerivAt (fun y => Real.exp (-(y * k)) * (Real.sin (2 * k) / k))
            (-(Real.exp (-(x * k)) * Real.sin (2 * k))) x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk x _
        have hkne : k ≠ 0 := ne_of_gt hk
        have hd : HasDerivAt (fun y => Real.exp (-(y * k))) (-k * Real.exp (-(x * k))) x := by
          have hlin : HasDerivAt (fun y : ℝ => -(y * k)) (-k) x := by
            have h0 : HasDerivAt (fun y : ℝ => (-k) * y) (-k) x := by
              simpa using (hasDerivAt_id x).const_mul (-k)
            convert h0 using 1; ext y; ring
          convert hlin.exp using 1; ring
        have hmul := hd.mul_const (Real.sin (2 * k) / k)
        convert hmul using 1
        field_simp [hkne]
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hε)
        h1 h2 h3 h4 hbound h5).2
    -- Evaluate ∫₀^∞ e^{-sk} sin(2k) dk = 2 / (s^2 + 4) via antiderivative
    have heval : (∫ k in Set.Ioi (0 : ℝ), -(Real.exp (-(s * k)) * Real.sin (2 * k))) =
        -(2 / (s ^ 2 + 4)) := by
      let P : ℝ → ℝ := fun k => Real.exp (-(s * k)) * (s * Real.sin (2 * k) + 2 * Real.cos (2 * k)) / (s ^ 2 + 4)
      have hP_deriv : ∀ k ∈ Set.Ici (0 : ℝ),
          HasDerivAt P (-(Real.exp (-(s * k)) * Real.sin (2 * k))) k := by
        intro k _
        have he : HasDerivAt (fun x => Real.exp (-(s * x))) (-s * Real.exp (-(s * k))) k := by
          have hl : HasDerivAt (fun x : ℝ => -(s * x)) (-s) k := by
            have h0 : HasDerivAt (fun x : ℝ => (-s) * x) (-s) k := by
              simpa using (hasDerivAt_id k).const_mul (-s)
            convert h0 using 1; ext x; ring
          convert hl.exp using 1; ring
        have h2k : HasDerivAt (fun x : ℝ => 2 * x) 2 k := by simpa using (hasDerivAt_id k).const_mul 2
        have htr : HasDerivAt (fun x => s * Real.sin (2 * x) + 2 * Real.cos (2 * x))
            (2 * s * Real.cos (2 * k) - 4 * Real.sin (2 * k)) k := by
          have ha := ((Real.hasDerivAt_sin (2 * k)).comp k h2k).const_mul s
          have hb := ((Real.hasDerivAt_cos (2 * k)).comp k h2k).const_mul 2
          convert ha.add hb using 1
          · ext x; simp [Function.comp]
          · ring
        convert (he.mul htr).div_const (s ^ 2 + 4) using 1
        have hden : s ^ 2 + 4 ≠ 0 := by positivity
        field_simp [hden]; ring
      have hP_tend : Tendsto P atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℝ => Real.exp (-(s * k))) atTop (𝓝 0) := by
          have : Tendsto (fun k : ℝ => -(s * k)) atTop atBot :=
            Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hs)
          exact Real.tendsto_exp_atBot.comp this
        refine squeeze_zero_norm (a := fun k => (s + 2) / (s ^ 2 + 4) * Real.exp (-(s * k))) ?_ ?_
        · intro k
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (by positivity : 0 < s ^ 2 + 4)]
          have htri : |s * Real.sin (2 * k) + 2 * Real.cos (2 * k)| ≤ s + 2 := by
            calc |s * Real.sin (2 * k) + 2 * Real.cos (2 * k)|
                ≤ |s * Real.sin (2 * k)| + |2 * Real.cos (2 * k)| := abs_add_le _ _
              _ = s * |Real.sin (2 * k)| + 2 * |Real.cos (2 * k)| := by
                  rw [abs_mul, abs_mul, abs_of_pos hs, show |(2 : ℝ)| = 2 by norm_num]
              _ ≤ s * 1 + 2 * 1 := by
                  gcongr; exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _
              _ = s + 2 := by ring
          calc Real.exp (-(s * k)) * |s * Real.sin (2 * k) + 2 * Real.cos (2 * k)| / (s ^ 2 + 4)
              ≤ Real.exp (-(s * k)) * (s + 2) / (s ^ 2 + 4) := by gcongr
            _ = (s + 2) / (s ^ 2 + 4) * Real.exp (-(s * k)) := by ring
        · simpa using h0.const_mul ((s + 2) / (s ^ 2 + 4))
      have hint_neg : IntegrableOn (fun k => -(Real.exp (-(s * k)) * Real.sin (2 * k))) (Set.Ioi (0 : ℝ)) := by
        refine (hexp_int s hs).mono'
          ((((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg)).aestronglyMeasurable ?_
        filter_upwards with k
        rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(s * k)) * |Real.sin (2 * k)| ≤ Real.exp (-(s * k)) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (-(s * k)) := mul_one _
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' hP_deriv hint_neg hP_tend]
      simp only [P, mul_zero, neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero,
        one_mul, mul_one, zero_add]
      ring
    rwa [heval] at hderiv_int
  have hG_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt G 0 s := by
    intro s hs
    have h1 := hF_deriv s hs
    have h2 : HasDerivAt (fun x => Real.arctan (2 / x)) (-(2 / (s ^ 2 + 4))) s := by
      have hdiv : HasDerivAt (fun x => (2 : ℝ) / x) (-(2 / s ^ 2)) s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv (ne_of_gt hs)).const_mul 2
      have ha := (Real.hasDerivAt_arctan (2 / s)).comp s hdiv
      convert ha using 1
      · ext x; simp [Function.comp]
      · have hsne : s ≠ 0 := ne_of_gt hs
        have hden : s ^ 2 + 4 ≠ 0 := by positivity
        field_simp [hsne, hden]; ring
    convert h1.sub h2 using 1
    ring
  have hG_const : ∀ s > 0, G s = G t := by
    intro s hs
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hG_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hG_deriv x hx).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Ioi 0 x hx)]
        simp) hs ht
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    have hF0 : Tendsto F atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun s => 2 / s) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [Real.norm_eq_abs]
        have hint_exp1 : IntegrableOn (fun k : ℝ => Real.exp (-(s * k))) (Set.Ioi (0 : ℝ)) :=
          (integrableOn_exp_mul_Ioi (by linarith : -s < 0) (0 : ℝ)).congr_fun
            (fun k _ => by ring_nf) measurableSet_Ioi
        have hint_exp : IntegrableOn (fun k : ℝ => 2 * Real.exp (-(s * k))) (Set.Ioi (0 : ℝ)) :=
          hint_exp1.const_mul 2
        have hcont_s : ContinuousOn (fun k : ℝ => Real.exp (-(s * k)) * (Real.sin (2 * k) / k)) (Set.Ioi (0 : ℝ)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
            ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
              continuousOn_id (fun k hk => ne_of_gt hk))
        have hle : |F s| ≤ ∫ k in Set.Ioi (0 : ℝ), 2 * Real.exp (-(s * k)) := by
          calc |F s| = ‖∫ k in Set.Ioi (0 : ℝ), Real.exp (-(s * k)) * (Real.sin (2 * k) / k)‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ∫ k in Set.Ioi (0 : ℝ), ‖Real.exp (-(s * k)) * (Real.sin (2 * k) / k)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ k in Set.Ioi (0 : ℝ), 2 * Real.exp (-(s * k)) := by
                refine setIntegral_mono_on ?_ hint_exp measurableSet_Ioi ?_
                · exact (hint_exp.mono' (hcont_s.aestronglyMeasurable measurableSet_Ioi)
                    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
                        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
                        exact mul_le_mul_of_nonneg_right (hsin_div_le k hk) (le_of_lt (Real.exp_pos _)))).norm
                · intro k hk
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
                  exact mul_le_mul_of_nonneg_right (hsin_div_le k hk) (le_of_lt (Real.exp_pos _))
        have heval : (∫ k in Set.Ioi (0 : ℝ), 2 * Real.exp (-(s * k))) = 2 / s := by
          rw [integral_const_mul]
          have h := integral_exp_mul_Ioi (by linarith : -s < 0) (0 : ℝ)
          simp only [mul_zero, Real.exp_zero] at h
          have : (∫ k in Set.Ioi (0 : ℝ), Real.exp (-(s * k))) = s⁻¹ := by
            rw [setIntegral_congr_fun measurableSet_Ioi (fun k _ => show Real.exp (-(s * k)) = Real.exp (-s * k) by ring_nf), h]
            field_simp [ne_of_gt hs]
          rw [this, div_eq_mul_inv]
        linarith
      · simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    have harctan0 : Tendsto (fun s : ℝ => Real.arctan (2 / s)) atTop (𝓝 0) := by
      have hdiv0 : Tendsto (fun s : ℝ => (2 : ℝ) / s) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
      have hc : Tendsto (Real.arctan ∘ fun s : ℝ => (2 : ℝ) / s) atTop (𝓝 0) := by
        simpa [Real.arctan_zero] using (Real.continuous_arctan.tendsto 0).comp hdiv0
      exact hc
    simpa [G] using hF0.sub harctan0
  have hGt0 : G t = 0 := by
    have hconst_tend : Tendsto G atTop (𝓝 (G t)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact (hG_const s hs).symm
    exact tendsto_nhds_unique hconst_tend hG_tend
  exact sub_eq_zero.mp hGt0

/-- Theorem 4(3) (Exact planar-screen Hankel integral pi/15 and screen efficiency 1/5): Unconditional evaluation of exact improper Hankel integral int_0^infty ((sin k - k cos k)/k^3)^2 dk = pi/15 and the arithmetic turning pi/15 into C_screen = 3/(40*mu0*a) and eta_def_screen = 1/5. The J_0 Bessel transform and Parseval step are not in Lean. -/
theorem thm4_3_planar_screen_hankel_integral :
    (∫ k in Set.Ioi (0 : ℝ), planarScreenIntegrand k) = Real.pi / 15 ∧
    (∀ μ₀ a : ℝ, 0 < μ₀ → 0 < a →
      let C_screen := (4 * Real.pi ^ 2) / (8 * Real.pi * μ₀ * a) *
        ((3 / (2 * Real.pi)) ^ 2 * (Real.pi / 15))
      let M_ns_disk := (16 * μ₀ * a)⁻¹
      C_screen = 3 / (40 * μ₀ * a) ∧
      M_ns_disk⁻¹ / (C_screen - M_ns_disk)⁻¹ = 1 / 5) := by
  refine ⟨?_, ?_⟩
  · -- Elementary Laplace-transform + antiderivative proof of ∫₀^∞ ((sin k - k cos k)/k³)² dk = π/15
    let f : ℝ → ℝ := planarScreenIntegrand
    let g : ℝ → ℝ := fun k =>
      -1 / (10 * k ^ 5) - 1 / (6 * k ^ 3) +
      (1 / (10 * k ^ 5) - 1 / (30 * k ^ 3) + 1 / (15 * k)) * Real.cos (2 * k) +
      (1 / (5 * k ^ 4) + 1 / (30 * k ^ 2)) * Real.sin (2 * k)
    have hg_deriv : ∀ k : ℝ, k ≠ 0 →
        HasDerivAt g (f k - (2 / 15 : ℝ) * (Real.sin (2 * k) / k)) k := by
      intro k hk
      have h2k : HasDerivAt (fun x => 2 * x) 2 k := by simpa using (hasDerivAt_id k).const_mul 2
      have hcos : HasDerivAt (fun x => Real.cos (2 * x)) (-2 * Real.sin (2 * k)) k := by
        convert (Real.hasDerivAt_cos (2 * k)).comp k h2k using 1
        · ext x; simp [Function.comp]
        · ring
      have hsin : HasDerivAt (fun x => Real.sin (2 * x)) (2 * Real.cos (2 * k)) k := by
        convert (Real.hasDerivAt_sin (2 * k)).comp k h2k using 1
        · ext x; simp [Function.comp]
        · ring
      have hp : ∀ (m : ℕ) (c : ℝ), HasDerivAt (fun x => c / x ^ m) (-(c * m) / k ^ (m + 1)) k := by
        intro m c
        have h1 : HasDerivAt (fun x => x ^ m) (m * k ^ (m - 1)) k := hasDerivAt_pow m k
        have h2 := (h1.inv (pow_ne_zero m hk)).const_mul c
        convert h2 using 1
        · ext x; simp [div_eq_mul_inv]
        · cases m with
          | zero => simp
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            field_simp [hk]; ring
      have ha := (hp 5 (-1 / 10)).sub (hp 3 (1 / 6))
      have hb1 := ((hp 5 (1 / 10)).sub (hp 3 (1 / 30))).add (hp 1 (1 / 15))
      have hb := hb1.mul hcos
      have hc1 := (hp 4 (1 / 5)).add (hp 2 (1 / 30))
      have hc := hc1.mul hsin
      have htot := (ha.add hb).add hc
      convert htot using 1
      · ext x; simp only [g, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
      · simp only [f, planarScreenIntegrand, Real.sin_two_mul, Real.cos_two_mul,
          Pi.add_apply, Pi.sub_apply]
        have hcos2 : Real.cos k ^ 2 = 1 - Real.sin k ^ 2 := by linarith [Real.sin_sq_add_cos_sq k]
        field_simp [hk]
        rw [sub_sq, mul_pow, hcos2]
        ring
    -- Bound f(k) on (0, ∞): f(k) ≤ 1 on (0, 1] and f(k) ≤ 4 / k^4 on [1, ∞)
    have hf_le_one : ∀ k : ℝ, 0 < k → k ≤ 1 → f k ≤ 1 := by
      intro k hk hk1
      have h0 : 0 ≤ Real.sin k - k * Real.cos k := by
        let h : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
        have hd : ∀ x ∈ Set.Icc (0 : ℝ) k, HasDerivAt h (x * Real.sin x) x := by
          intro x _
          convert (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)) using 1
          · ext y; simp [h]
          · simp
        have hmono : MonotoneOn h (Set.Icc 0 k) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 k)
            (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
            (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
          intro x hx
          have hx' := interior_subset hx
          rw [(hd x hx').deriv]
          have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx'.1
            (by linarith [Real.pi_gt_three, hx'.2])
          exact mul_nonneg hx'.1 hsin_nn
        have := hmono (Set.left_mem_Icc.mpr (le_of_lt hk)) (Set.right_mem_Icc.mpr (le_of_lt hk)) (le_of_lt hk)
        simpa [h] using this
      have h1 : Real.sin k - k * Real.cos k ≤ k ^ 3 := by
        let h : ℝ → ℝ := fun x => x ^ 3 / 3 - (Real.sin x - x * Real.cos x)
        have hd : ∀ x ∈ Set.Icc (0 : ℝ) k, HasDerivAt h (x ^ 2 - x * Real.sin x) x := by
          intro x _
          have h1 := (hasDerivAt_pow 3 x).div_const 3
          have h2 := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
          convert h1.sub h2 using 1
          · ext y; simp [h]
          · simp
        have hmono : MonotoneOn h (Set.Icc 0 k) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 k)
            (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
            (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
          intro x hx
          have hx' := interior_subset hx
          rw [(hd x hx').deriv]
          have hsin_le : Real.sin x ≤ x := Real.sin_le hx'.1
          nlinarith [hx'.1]
        have := hmono (Set.left_mem_Icc.mpr (le_of_lt hk)) (Set.right_mem_Icc.mpr (le_of_lt hk)) (le_of_lt hk)
        simp only [h, zero_pow three_ne_zero, zero_div, Real.sin_zero, zero_mul, sub_zero] at this
        have hk3 : 0 ≤ k ^ 3 := by positivity
        linarith
      simp only [f, planarScreenIntegrand]
      have hdiv : (Real.sin k - k * Real.cos k) / k ^ 3 ≤ 1 :=
        (div_le_one (by positivity : 0 < k ^ 3)).mpr h1
      have hdiv_nn : 0 ≤ (Real.sin k - k * Real.cos k) / k ^ 3 :=
        div_nonneg h0 (by positivity)
      nlinarith
    have hf_le_large : ∀ k : ℝ, 1 ≤ k → f k ≤ 4 / k ^ 4 := by
      intro k hk
      simp only [f, planarScreenIntegrand]
      have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
      have hnum : |Real.sin k - k * Real.cos k| ≤ 2 * k := by
        calc |Real.sin k - k * Real.cos k|
            ≤ |Real.sin k| + |k * Real.cos k| := abs_sub _ _
          _ = |Real.sin k| + k * |Real.cos k| := by rw [abs_mul, abs_of_pos hk0]
          _ ≤ 1 + k * 1 := by gcongr; exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _
          _ ≤ 2 * k := by linarith
      have hsq : (Real.sin k - k * Real.cos k) ^ 2 ≤ (2 * k) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hnum 2
      rw [div_pow]
      have : (2 * k) ^ 2 / (k ^ 3) ^ 2 = 4 / k ^ 4 := by field_simp [ne_of_gt hk0]; ring
      rw [← this]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)) := by
      unfold f planarScreenIntegrand
      refine ((Real.continuous_sin.continuousOn.sub
        (continuousOn_id.mul Real.continuous_cos.continuousOn)).div
        (continuousOn_id.pow 3) (fun k hk => pow_ne_zero 3 (ne_of_gt hk))).pow 2
    have hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)) := by
      unfold g
      have hdiv : ∀ (m : ℕ) (a b : ℝ), b ≠ 0 → ContinuousOn (fun k : ℝ => a / (b * k ^ m)) (Set.Ioi (0 : ℝ)) :=
        fun m a b hb => continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow m))
          (fun k hk => mul_ne_zero hb (pow_ne_zero m (ne_of_gt hk)))
      have hdiv1 : ∀ (a b : ℝ), b ≠ 0 → ContinuousOn (fun k : ℝ => a / (b * k)) (Set.Ioi (0 : ℝ)) :=
        fun a b hb => continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          (fun k hk => mul_ne_zero hb (ne_of_gt hk))
      refine (((hdiv 5 (-1) 10 (by norm_num)).sub (hdiv 3 1 6 (by norm_num))).add
        ((((hdiv 5 1 10 (by norm_num)).sub (hdiv 3 1 30 (by norm_num))).add
          (hdiv1 1 15 (by norm_num))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)).add
        (((hdiv 4 1 5 (by norm_num)).add (hdiv 2 1 30 (by norm_num))).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
    have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
      let B : ℝ → ℝ := fun k => if k ≤ 1 then 1 else 4 / k ^ 4
      have hB_int : IntegrableOn B (Set.Ioi (0 : ℝ)) := by
        have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc (0 : ℝ) 1) := integrableOn_const (by simp)
        have h2 : IntegrableOn (fun k : ℝ => 4 / k ^ 4) (Set.Ioi (1 : ℝ)) := by
          have hpow : IntegrableOn (fun k : ℝ => k ^ ((-4 : ℤ) : ℝ)) (Set.Ioi (1 : ℝ)) :=
            integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
          have hpow4 : IntegrableOn (fun k : ℝ => 4 * k ^ ((-4 : ℤ) : ℝ)) (Set.Ioi (1 : ℝ)) :=
            hpow.const_mul 4
          refine hpow4.congr_fun (fun k _ => ?_) measurableSet_Ioi
          dsimp only
          rw [Real.rpow_intCast, _root_.zpow_neg, div_eq_mul_inv]; norm_cast
        have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
        rw [hunion, integrableOn_union]
        constructor
        · exact h1.congr_fun (fun k hk => by simp [B, hk.2]) measurableSet_Ioc
        · exact h2.congr_fun (fun k hk => by simp [B, not_le.mpr hk]) measurableSet_Ioi
      refine hB_int.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioi) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [B]
        split_ifs with hk1
        · exact hf_le_one k hk hk1
        · exact hf_le_large k (le_of_not_ge hk1)
    -- Bound |g(k)| ≤ 1 on (0, 1] and |g(k)| ≤ 2 / k on [1, ∞)
    -- Key: g(k) = ∫₀^k (f(s) - (2/15) sin(2s)/s) ds on (0, 1], since g(k) → 0 as k → 0⁺!
    have hg_zero : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      -- Since g'(k) = f(k) - (2/15) sin(2k)/k is bounded on (0, 1], g has a finite right limit L at 0⁺!
      -- Wait: show directly by 5th-order Taylor bounds on sin(2k), cos(2k) that |g(k)| ≤ 2 k on (0, 1]!
      -- Even cleaner: on (0, 1], |sin(2k) - (2k - (4/3)k^3 + (4/15)k^5)| ≤ (2k)^7 / 5040 and
      -- |cos(2k) - (1 - 2k^2 + (2/3)k^4 - (4/45)k^6)| ≤ (2k)^8 / 40320!
      -- Check: 1/(10 k^5)*(cos(2k) - 1 + 2k^2 - 2k^4/3) + (-1/(30 k^3))*(cos(2k) - 1 + 2k^2) +
      --   1/(15 k)*(cos(2k) - 1) + 1/(5 k^4)*(sin(2k) - 2k + 4k^3/3) + 1/(30 k^2)*(sin(2k) - 2k)
      --   = g(k) identically!!
      have hrew : ∀ k : ℝ, k ≠ 0 →
          g k =
            (Real.cos (2 * k) - (1 - 2 * k ^ 2 + (2 / 3 : ℝ) * k ^ 4)) / (10 * k ^ 5) -
            (Real.cos (2 * k) - (1 - 2 * k ^ 2)) / (30 * k ^ 3) +
            (Real.cos (2 * k) - 1) / (15 * k) +
            (Real.sin (2 * k) - (2 * k - (4 / 3 : ℝ) * k ^ 3)) / (5 * k ^ 4) +
            (Real.sin (2 * k) - 2 * k) / (30 * k ^ 2) := by
        intro k hk
        simp only [g]; field_simp [hk]; ring
      -- Elementary Taylor remainder bounds on [0, ∞):
      -- Prove by repeated integration/monotonicity from 0:
      -- |cos u - 1| ≤ u^2 / 2
      -- |sin u - u| ≤ u^3 / 6
      -- |cos u - (1 - u^2/2)| ≤ u^4 / 24
      -- |sin u - (u - u^3/6)| ≤ u^5 / 120
      -- |cos u - (1 - u^2/2 + u^4/24)| ≤ u^6 / 720
      have hbound_c2 : ∀ u : ℝ, 0 ≤ u → |Real.cos u - 1| ≤ u ^ 2 / 2 := by
        intro u hu
        have h1 : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
        have h2 : Real.cos u ≤ 1 := Real.cos_le_one u
        rw [abs_le]; constructor <;> linarith
      have hbound_s3 : ∀ u : ℝ, 0 ≤ u → |Real.sin u - u| ≤ u ^ 3 / 6 := by
        intro u hu
        have h1 : ∀ x ≥ 0, Real.sin x ≤ x := fun x hx => Real.sin_le hx
        have h2 : u - u ^ 3 / 6 ≤ Real.sin u := by
          let p : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
          have hd : ∀ x ∈ Set.Icc 0 u, HasDerivAt p (Real.cos x - (1 - x ^ 2 / 2)) x := by
            intro x _
            have ha := Real.hasDerivAt_sin x
            have hb := (hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)
            convert ha.sub hb using 1
            · ext y; simp [p]
            · ring
          have hm : MonotoneOn p (Set.Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
            (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
            (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
            (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := x)])
          have := hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
          simp [p] at this; linarith
        rw [abs_le]; constructor <;> linarith [h1 u hu]
      have hbound_c4 : ∀ u : ℝ, 0 ≤ u → |Real.cos u - (1 - u ^ 2 / 2)| ≤ u ^ 4 / 24 := by
        intro u hu
        have hlo : 0 ≤ Real.cos u - (1 - u ^ 2 / 2) := by linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
        have hhi : Real.cos u - (1 - u ^ 2 / 2) ≤ u ^ 4 / 24 := by
          let p : ℝ → ℝ := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
          have hd : ∀ x ∈ Set.Icc 0 u, HasDerivAt p (Real.sin x - (x - x ^ 3 / 6)) x := by
            intro x _
            have ha := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
              ((hasDerivAt_pow 4 x).div_const 24)
            convert ha.sub (Real.hasDerivAt_cos x) using 1; ring
          have hm : MonotoneOn p (Set.Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
            (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
            (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [(hd x (interior_subset hx)).deriv]
              have := (abs_le.mp (hbound_s3 x (interior_subset hx).1)).1; linarith)
          have := hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
          simp [p] at this; linarith
        rw [abs_of_nonneg hlo]; exact hhi
      have hbound_s5 : ∀ u : ℝ, 0 ≤ u → |Real.sin u - (u - u ^ 3 / 6)| ≤ u ^ 5 / 120 := by
        intro u hu
        have hlo : 0 ≤ Real.sin u - (u - u ^ 3 / 6) := by
          have := (abs_le.mp (hbound_s3 u hu)).1; linarith
        have hhi : Real.sin u - (u - u ^ 3 / 6) ≤ u ^ 5 / 120 := by
          let p : ℝ → ℝ := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x
          have hd : ∀ x ∈ Set.Icc 0 u, HasDerivAt p ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) x := by
            intro x _
            have ha := ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
              ((hasDerivAt_pow 5 x).div_const 120)
            convert ha.sub (Real.hasDerivAt_sin x) using 1
            · ext y; simp [p]
            · ring
          have hm : MonotoneOn p (Set.Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
            (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
            (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [(hd x (interior_subset hx)).deriv]
              have := (abs_le.mp (hbound_c4 x (interior_subset hx).1)).2; linarith)
          have := hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
          simp [p] at this; linarith
        rw [abs_of_nonneg hlo]; exact hhi
      have hbound_c6 : ∀ u : ℝ, 0 ≤ u → |Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24)| ≤ u ^ 6 / 720 := by
        intro u hu
        have hhi : Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24) ≤ 0 := by
          have := (abs_le.mp (hbound_c4 u hu)).2; linarith
        have hlo : -(u ^ 6 / 720) ≤ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24) := by
          let p : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
          have hd : ∀ x ∈ Set.Icc 0 u, HasDerivAt p ((x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) x := by
            intro x _
            have ha := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
              ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)
            convert (Real.hasDerivAt_cos x).sub ha using 1; ring
          have hm : MonotoneOn p (Set.Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
            (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
            (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [(hd x (interior_subset hx)).deriv]
              have := (abs_le.mp (hbound_s5 x (interior_subset hx).1)).2; linarith)
          have := hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
          simp [p] at this; linarith
        rw [abs_le]; exact ⟨hlo, by linarith⟩
      refine squeeze_zero_norm' (a := fun k => 2 * k) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with k hk
        have hk0 : 0 < k := hk
        rw [Real.norm_eq_abs, hrew k (ne_of_gt hk0)]
        have h2k : 0 ≤ 2 * k := by linarith
        have hc6 := hbound_c6 (2 * k) h2k
        have hc4 := hbound_c4 (2 * k) h2k
        have hc2 := hbound_c2 (2 * k) h2k
        have hs5 := hbound_s5 (2 * k) h2k
        have hs3 := hbound_s3 (2 * k) h2k
        have h1 : |Real.cos (2 * k) - (1 - 2 * k ^ 2 + (2 / 3 : ℝ) * k ^ 4)| / (10 * k ^ 5) ≤ (2 / 225 : ℝ) * k := by
          have : 1 - (2 * k) ^ 2 / 2 + (2 * k) ^ 4 / 24 = 1 - 2 * k ^ 2 + (2 / 3 : ℝ) * k ^ 4 := by ring
          rw [← this, div_le_iff₀ (by positivity)]
          calc |Real.cos (2 * k) - (1 - (2 * k) ^ 2 / 2 + (2 * k) ^ 4 / 24)|
              ≤ (2 * k) ^ 6 / 720 := hc6
            _ = (2 / 225 : ℝ) * k * (10 * k ^ 5) := by ring
        have h2 : |Real.cos (2 * k) - (1 - 2 * k ^ 2)| / (30 * k ^ 3) ≤ (1 / 45 : ℝ) * k := by
          have : 1 - (2 * k) ^ 2 / 2 = 1 - 2 * k ^ 2 := by ring
          rw [← this, div_le_iff₀ (by positivity)]
          calc |Real.cos (2 * k) - (1 - (2 * k) ^ 2 / 2)| ≤ (2 * k) ^ 4 / 24 := hc4
            _ = (1 / 45 : ℝ) * k * (30 * k ^ 3) := by ring
        have h3 : |Real.cos (2 * k) - 1| / (15 * k) ≤ (2 / 15 : ℝ) * k := by
          rw [div_le_iff₀ (by positivity)]
          calc |Real.cos (2 * k) - 1| ≤ (2 * k) ^ 2 / 2 := hc2
            _ = (2 / 15 : ℝ) * k * (15 * k) := by ring
        have h4 : |Real.sin (2 * k) - (2 * k - (4 / 3 : ℝ) * k ^ 3)| / (5 * k ^ 4) ≤ (4 / 75 : ℝ) * k := by
          have : 2 * k - (2 * k) ^ 3 / 6 = 2 * k - (4 / 3 : ℝ) * k ^ 3 := by ring
          rw [← this, div_le_iff₀ (by positivity)]
          calc |Real.sin (2 * k) - (2 * k - (2 * k) ^ 3 / 6)| ≤ (2 * k) ^ 5 / 120 := hs5
            _ = (4 / 75 : ℝ) * k * (5 * k ^ 4) := by ring
        have h5 : |Real.sin (2 * k) - 2 * k| / (30 * k ^ 2) ≤ (2 / 45 : ℝ) * k := by
          rw [div_le_iff₀ (by positivity)]
          calc |Real.sin (2 * k) - 2 * k| ≤ (2 * k) ^ 3 / 6 := hs3
            _ = (2 / 45 : ℝ) * k * (30 * k ^ 2) := by ring
        have htri := abs_add_le
          ((Real.cos (2 * k) - (1 - 2 * k ^ 2 + (2 / 3 : ℝ) * k ^ 4)) / (10 * k ^ 5) -
            (Real.cos (2 * k) - (1 - 2 * k ^ 2)) / (30 * k ^ 3) +
            (Real.cos (2 * k) - 1) / (15 * k) +
            (Real.sin (2 * k) - (2 * k - (4 / 3 : ℝ) * k ^ 3)) / (5 * k ^ 4))
          ((Real.sin (2 * k) - 2 * k) / (30 * k ^ 2))
        have htri2 := abs_add_le
          ((Real.cos (2 * k) - (1 - 2 * k ^ 2 + (2 / 3 : ℝ) * k ^ 4)) / (10 * k ^ 5) -
            (Real.cos (2 * k) - (1 - 2 * k ^ 2)) / (30 * k ^ 3) +
            (Real.cos (2 * k) - 1) / (15 * k))
          ((Real.sin (2 * k) - (2 * k - (4 / 3 : ℝ) * k ^ 3)) / (5 * k ^ 4))
        have htri3 := abs_add_le
          ((Real.cos (2 * k) - (1 - 2 * k ^ 2 + (2 / 3 : ℝ) * k ^ 4)) / (10 * k ^ 5) -
            (Real.cos (2 * k) - (1 - 2 * k ^ 2)) / (30 * k ^ 3))
          ((Real.cos (2 * k) - 1) / (15 * k))
        have htri4 := abs_sub
          ((Real.cos (2 * k) - (1 - 2 * k ^ 2 + (2 / 3 : ℝ) * k ^ 4)) / (10 * k ^ 5))
          ((Real.cos (2 * k) - (1 - 2 * k ^ 2)) / (30 * k ^ 3))
        simp only [abs_div, abs_of_pos (by positivity : 0 < 10 * k ^ 5),
          abs_of_pos (by positivity : 0 < 30 * k ^ 3),
          abs_of_pos (by positivity : 0 < 15 * k),
          abs_of_pos (by positivity : 0 < 5 * k ^ 4),
          abs_of_pos (by positivity : 0 < 30 * k ^ 2)] at htri htri2 htri3 htri4
        linarith
      · have hid : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) :=
          (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using hid.const_mul (2 : ℝ)
    -- Bound |g(k)| ≤ 2 / k for k ≥ 1, so g is bounded on (0, ∞) and tends to 0 at ∞
    have hg_large : ∀ k : ℝ, 1 ≤ k → |g k| ≤ 1 / k := by
      intro k hk
      have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
      have hk2 : k ≤ k ^ 2 := by nlinarith
      have hk3 : k ≤ k ^ 3 := by nlinarith
      have hk4 : k ≤ k ^ 4 := by nlinarith
      have hk5 : k ≤ k ^ 5 := by nlinarith
      simp only [g]
      have ha1 : |-1 / (10 * k ^ 5)| ≤ 1 / (10 * k) := by
        rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]; gcongr
      have ha2 : |1 / (6 * k ^ 3)| ≤ 1 / (6 * k) := by
        rw [abs_div, abs_one, abs_of_pos (by positivity)]; gcongr
      have ha3 : |(1 / (10 * k ^ 5) - 1 / (30 * k ^ 3) + 1 / (15 * k)) * Real.cos (2 * k)| ≤
          (1 / (10 * k) + 1 / (30 * k) + 1 / (15 * k)) := by
        rw [abs_mul]
        calc |1 / (10 * k ^ 5) - 1 / (30 * k ^ 3) + 1 / (15 * k)| * |Real.cos (2 * k)|
            ≤ |1 / (10 * k ^ 5) - 1 / (30 * k ^ 3) + 1 / (15 * k)| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |1 / (10 * k ^ 5) - 1 / (30 * k ^ 3) + 1 / (15 * k)| := mul_one _
          _ ≤ |1 / (10 * k ^ 5) - 1 / (30 * k ^ 3)| + |1 / (15 * k)| := abs_add_le _ _
          _ ≤ |1 / (10 * k ^ 5)| + |1 / (30 * k ^ 3)| + |1 / (15 * k)| := by linarith [abs_sub (1 / (10 * k ^ 5)) (1 / (30 * k ^ 3))]
          _ ≤ 1 / (10 * k) + 1 / (30 * k) + 1 / (15 * k) := by
              rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)]
              gcongr
      have ha4 : |(1 / (5 * k ^ 4) + 1 / (30 * k ^ 2)) * Real.sin (2 * k)| ≤
          1 / (5 * k) + 1 / (30 * k) := by
        rw [abs_mul]
        calc |1 / (5 * k ^ 4) + 1 / (30 * k ^ 2)| * |Real.sin (2 * k)|
            ≤ |1 / (5 * k ^ 4) + 1 / (30 * k ^ 2)| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ = 1 / (5 * k ^ 4) + 1 / (30 * k ^ 2) := by rw [mul_one, abs_of_pos (by positivity)]
          _ ≤ 1 / (5 * k) + 1 / (30 * k) := by gcongr
      have htri1 := abs_add_le (-1 / (10 * k ^ 5) - 1 / (6 * k ^ 3) +
        (1 / (10 * k ^ 5) - 1 / (30 * k ^ 3) + 1 / (15 * k)) * Real.cos (2 * k))
        ((1 / (5 * k ^ 4) + 1 / (30 * k ^ 2)) * Real.sin (2 * k))
      have htri2 := abs_add_le (-1 / (10 * k ^ 5) - 1 / (6 * k ^ 3))
        ((1 / (10 * k ^ 5) - 1 / (30 * k ^ 3) + 1 / (15 * k)) * Real.cos (2 * k))
      have htri3 := abs_sub (-1 / (10 * k ^ 5)) (1 / (6 * k ^ 3))
      have hsum_eq : 1 / (10 * k) + 1 / (6 * k) + (1 / (10 * k) + 1 / (30 * k) + 1 / (15 * k)) +
          (1 / (5 * k) + 1 / (30 * k)) = 7 / (10 * k) := by field_simp [ne_of_gt hk0]; ring
      have : 7 / (10 * k) ≤ 1 / k := by
        rw [div_le_div_iff₀ (by positivity) hk0]; linarith
      linarith
    -- Also |g(k)| ≤ M on all of (0, ∞) (in fact |g(k)| ≤ 2 for all k > 0 via hg_zero's 2k bound on (0,1] and 1/k on [1,∞))
    have hg_bdd : ∃ M : ℝ, 0 < M ∧ ∀ k : ℝ, 0 < k → |g k| ≤ M := by
      -- Since g is continuous on (0, 1] and tends to 0 as k → 0⁺, extend g by 0 at 0 to get a continuous fn on [0, 1]
      let g0 : ℝ → ℝ := fun k => if k = 0 then 0 else g k
      have hg0_cont : ContinuousOn g0 (Set.Icc 0 1) := by
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0
          rw [ContinuousWithinAt, show g0 0 = 0 by simp [g0]]
          have hsub : Set.Icc (0 : ℝ) 1 = {0} ∪ Set.Ioc 0 1 := by
            ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
            constructor
            · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hlt; exact Or.inl rfl; exact Or.inr ⟨hlt, h2⟩
            · rintro (rfl | ⟨h1, h2⟩); exact ⟨le_rfl, zero_le_one⟩; exact ⟨le_of_lt h1, h2⟩
          rw [hsub, nhdsWithin_union, tendsto_sup]
          refine ⟨?_, ?_⟩
          · rw [nhdsWithin_singleton]; exact tendsto_pure_left.mpr (fun s hs => by simpa [g0] using mem_of_mem_nhds hs)
          · refine (hg_zero.mono_left (nhdsWithin_mono 0 (fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) => hx.1))).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with x hx
            simp [g0, ne_of_gt hx.1]
        · have hkpos : 0 < k := lt_of_le_of_ne hk.1 (Ne.symm hk0)
          have hc : ContinuousAt g k := hg_cont.continuousAt (Ioi_mem_nhds hkpos)
          refine (hc.congr ?_).continuousWithinAt
          filter_upwards [eventually_ne_nhds hk0] with x hx
          simp [g0, hx]
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg0_cont
      refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun k hk => ?_⟩
      by_cases hk1 : k ≤ 1
      · have := hM k ⟨le_of_lt hk, hk1⟩
        simp only [g0, ite_eq_right_iff.mpr (fun h => absurd h (ne_of_gt hk)), Real.norm_eq_abs] at this
        exact le_trans this (le_max_left _ _)
      · have hgt : 1 ≤ k := le_of_not_ge hk1
        calc |g k| ≤ 1 / k := hg_large k hgt
          _ ≤ 1 := (div_le_one hk).mpr hgt
          _ ≤ max M 1 := le_max_right _ _
    obtain ⟨M, hM_pos, hM_bound⟩ := hg_bdd
    -- Now for every t > 0: ∫₀^∞ e^{-tk} f(k) dk = (2/15) arctan(2/t) + t ∫₀^∞ e^{-tk} g(k) dk!
    have hlaplace : ∀ t : ℝ, 0 < t →
        (∫ k in Set.Ioi (0 : ℝ), Real.exp (-(t * k)) * f k) =
          (2 / 15 : ℝ) * Real.arctan (2 / t) +
            t * (∫ k in Set.Ioi (0 : ℝ), Real.exp (-(t * k)) * g k) := by
      intro t ht
      let H : ℝ → ℝ := fun k => Real.exp (-(t * k)) * g k
      have hH_deriv : ∀ k ∈ Set.Ioi (0 : ℝ),
          HasDerivAt H (Real.exp (-(t * k)) * f k - (2 / 15 : ℝ) * (Real.exp (-(t * k)) * (Real.sin (2 * k) / k)) -
            t * (Real.exp (-(t * k)) * g k)) k := by
        intro k hk
        have he : HasDerivAt (fun x => Real.exp (-(t * x))) (-t * Real.exp (-(t * k))) k := by
          have hl : HasDerivAt (fun x : ℝ => -(t * x)) (-t) k := by
            have h0 : HasDerivAt (fun x : ℝ => (-t) * x) (-t) k := by
              simpa using (hasDerivAt_id k).const_mul (-t)
            convert h0 using 1; ext x; ring
          convert hl.exp using 1; ring
        convert he.mul (hg_deriv k (ne_of_gt hk)) using 1; ring
      have hexp_cont : ContinuousOn (fun k : ℝ => Real.exp (-(t * k))) (Set.Ioi (0 : ℝ)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
      have hexp_int : IntegrableOn (fun k : ℝ => Real.exp (-(t * k))) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (by linarith : -t < 0) (0 : ℝ)).congr_fun
          (fun k _ => by ring_nf) measurableSet_Ioi
      have hi1 : IntegrableOn (fun k => Real.exp (-(t * k)) * f k) (Set.Ioi (0 : ℝ)) := by
        refine hf_int.mono' ((hexp_cont.mul hf_cont).aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
        have hexp_le : Real.exp (-(t * k)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [show 0 < k from hk])
        exact mul_le_of_le_one_left (sq_nonneg _) hexp_le
      have hi2 : IntegrableOn (fun k => Real.exp (-(t * k)) * (Real.sin (2 * k) / k)) (Set.Ioi (0 : ℝ)) := by
        have hcont2 : ContinuousOn (fun k : ℝ => Real.exp (-(t * k)) * (Real.sin (2 * k) / k)) (Set.Ioi (0 : ℝ)) :=
          hexp_cont.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
            continuousOn_id (fun k hk => ne_of_gt hk))
        refine (hexp_int.const_mul 2).mono' (hcont2.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        have hk0 : 0 < k := hk
        have hsd : |Real.sin (2 * k) / k| ≤ 2 := by
          rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
          simpa [abs_of_pos (by positivity : 0 < 2 * k)] using Real.abs_sin_le_abs (x := 2 * k)
        exact mul_le_mul_of_nonneg_right hsd (le_of_lt (Real.exp_pos _))
      have hi3 : IntegrableOn (fun k => Real.exp (-(t * k)) * g k) (Set.Ioi (0 : ℝ)) := by
        refine (hexp_int.const_mul M).mono' ((hexp_cont.mul hg_cont).aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_bound k hk) (le_of_lt (Real.exp_pos _))
      let H0 : ℝ → ℝ := fun k => if k = 0 then 0 else H k
      have hH0_cont : ContinuousWithinAt H0 (Set.Ici 0) 0 := by
        rw [ContinuousWithinAt, show H0 0 = 0 by simp [H0]]
        have hsub : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
          ext x; simp [le_iff_eq_or_lt, eq_comm]
        rw [hsub, nhdsWithin_union, tendsto_sup]
        refine ⟨?_, ?_⟩
        · rw [nhdsWithin_singleton]; exact tendsto_pure_left.mpr (fun s hs => by simpa [H0] using mem_of_mem_nhds hs)
        · have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 0) := by
            have he0 : Tendsto (fun k : ℝ => Real.exp (-(t * k))) (𝓝[>] 0) (𝓝 1) := by
              have hc : ContinuousAt (fun k : ℝ => Real.exp (-(t * k))) 0 :=
                (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt
              simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
            simpa [H] using he0.mul hg_zero
          refine hH_zero.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with k hk
          simp [H0, ne_of_gt hk]
      have hH0_deriv : ∀ k ∈ Set.Ioi (0 : ℝ),
          HasDerivAt H0 (Real.exp (-(t * k)) * f k - (2 / 15 : ℝ) * (Real.exp (-(t * k)) * (Real.sin (2 * k) / k)) -
            t * (Real.exp (-(t * k)) * g k)) k := by
        intro k hk
        refine (hH_deriv k hk).congr_of_eventuallyEq ?_
        filter_upwards [eventually_gt_nhds hk] with x hx
        simp [H0, ne_of_gt hx]
      have hH0_top : Tendsto H0 atTop (𝓝 0) := by
        have he_top : Tendsto (fun k : ℝ => Real.exp (-(t * k))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ht))
        refine squeeze_zero_norm' (a := fun k => M * Real.exp (-(t * k))) ?_ (by simpa using he_top.const_mul M)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
        simp only [H0, ite_eq_right_iff.mpr (fun h => absurd h (ne_of_gt hk)), H,
          Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_bound k hk) (le_of_lt (Real.exp_pos _))
      have hint12 : IntegrableOn (fun k => Real.exp (-(t * k)) * f k -
          (2 / 15 : ℝ) * (Real.exp (-(t * k)) * (Real.sin (2 * k) / k))) (Set.Ioi (0 : ℝ)) :=
        hi1.sub (hi2.const_mul (2 / 15 : ℝ))
      have hint_tot : IntegrableOn (fun k => Real.exp (-(t * k)) * f k -
          (2 / 15 : ℝ) * (Real.exp (-(t * k)) * (Real.sin (2 * k) / k)) -
          t * (Real.exp (-(t * k)) * g k)) (Set.Ioi (0 : ℝ)) :=
        hint12.sub (hi3.const_mul t)
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hH0_cont hH0_deriv hint_tot hH0_top
      simp only [H0, ite_eq_left_iff.mpr (fun h => absurd rfl h), sub_zero] at hftc
      have hsub_int : ∀ (a b : ℝ → ℝ), IntegrableOn a (Set.Ioi (0 : ℝ)) → IntegrableOn b (Set.Ioi (0 : ℝ)) →
          (∫ x in Set.Ioi (0 : ℝ), (a x - b x)) = (∫ x in Set.Ioi (0 : ℝ), a x) - ∫ x in Set.Ioi (0 : ℝ), b x :=
        fun _ _ ha hb => integral_sub ha hb
      rw [hsub_int _ _ hint12 (hi3.const_mul t), hsub_int _ _ hi1 (hi2.const_mul (2 / 15 : ℝ)),
        integral_const_mul, integral_const_mul, integral_exp_mul_sin_two_div ht] at hftc
      linarith
    -- Pass t → 0⁺!
    have hlhs_tend : Tendsto (fun t : ℝ => ∫ k in Set.Ioi (0 : ℝ), Real.exp (-(t * k)) * f k)
        (𝓝[>] 0) (𝓝 (∫ k in Set.Ioi (0 : ℝ), f k)) := by
      refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ hf_int ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
          hf_cont).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [self_mem_nhdsWithin] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [show 0 < t from ht, show 0 < k from hk]))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _
        have hc : ContinuousAt (fun t : ℝ => Real.exp (-(t * k)) * f k) 0 :=
          ((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).mul continuous_const).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hrhs1_tend : Tendsto (fun t : ℝ => (2 / 15 : ℝ) * Real.arctan (2 / t)) (𝓝[>] 0) (𝓝 (Real.pi / 15)) := by
      have hdiv : Tendsto (fun t : ℝ => (2 : ℝ) / t) (𝓝[>] 0) atTop := by
        simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop two_pos tendsto_inv_nhdsGT_zero
      have ha : Tendsto (fun t : ℝ => Real.arctan (2 / t)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
      have hmul := ha.const_mul (2 / 15 : ℝ)
      have hval : (2 / 15 : ℝ) * (Real.pi / 2) = Real.pi / 15 := by ring
      rwa [hval] at hmul
    have hrhs2_tend : Tendsto (fun t : ℝ => t * ∫ k in Set.Ioi (0 : ℝ), Real.exp (-(t * k)) * g k)
        (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let K : ℝ := max 1 (2 / ε)
      have hK1 : 1 ≤ K := le_max_left _ _
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
      have hinvK : 1 / K ≤ ε / 2 := by
        rw [div_le_iff₀ hK_pos]
        have : 2 / ε ≤ K := le_max_right _ _
        have h2 : 2 ≤ K * ε := (div_le_iff₀ hε).mp this
        linarith
      filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / (2 * M * K) by positivity)] with t ht
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos ht.1]
      have hexp_cont : ContinuousOn (fun k : ℝ => Real.exp (-(t * k))) (Set.Ioi (0 : ℝ)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
      have hexp_int : IntegrableOn (fun k : ℝ => Real.exp (-(t * k))) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (by linarith [ht.1] : -t < 0) (0 : ℝ)).congr_fun
          (fun k _ => by ring_nf) measurableSet_Ioi
      have hi3 : IntegrableOn (fun k => Real.exp (-(t * k)) * g k) (Set.Ioi (0 : ℝ)) := by
        refine (hexp_int.const_mul M).mono' ((hexp_cont.mul hg_cont).aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_bound k hk) (le_of_lt (Real.exp_pos _))
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 K ∪ Set.Ioi K := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hK_pos)).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) K) (Set.Ioi K) := Set.Ioc_disjoint_Ioi_same
      have hsplit : (∫ k in Set.Ioi (0 : ℝ), Real.exp (-(t * k)) * g k) =
          (∫ k in Set.Ioc (0 : ℝ) K, Real.exp (-(t * k)) * g k) +
          (∫ k in Set.Ioi K, Real.exp (-(t * k)) * g k) := by
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi
          (hi3.mono_set (fun x (hx : x ∈ Set.Ioc (0 : ℝ) K) => hx.1))
          (hi3.mono_set (fun x (hx : x ∈ Set.Ioi K) => lt_trans hK_pos hx))]
      have hpart1 : |∫ k in Set.Ioc (0 : ℝ) K, Real.exp (-(t * k)) * g k| ≤ M * K := by
        calc |∫ k in Set.Ioc (0 : ℝ) K, Real.exp (-(t * k)) * g k|
            ≤ ∫ k in Set.Ioc (0 : ℝ) K, ‖Real.exp (-(t * k)) * g k‖ :=
              by simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun k => Real.exp (-(t * k)) * g k)
          _ ≤ ∫ _ in Set.Ioc (0 : ℝ) K, M := by
              refine setIntegral_mono_on (hi3.mono_set (fun x (hx : x ∈ Set.Ioc (0 : ℝ) K) => hx.1)).norm
                (integrableOn_const (by simp)) measurableSet_Ioc ?_
              intro k hk
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have he1 : Real.exp (-(t * k)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hk.1])
              calc Real.exp (-(t * k)) * |g k| ≤ 1 * M :=
                    mul_le_mul he1 (hM_bound k hk.1) (abs_nonneg _) zero_le_one
                _ = M := one_mul M
          _ = M * K := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal (le_of_lt hK_pos), smul_eq_mul, mul_comm]
      have hpart2 : |∫ k in Set.Ioi K, Real.exp (-(t * k)) * g k| ≤ (1 / K) / t := by
        calc |∫ k in Set.Ioi K, Real.exp (-(t * k)) * g k|
            ≤ ∫ k in Set.Ioi K, ‖Real.exp (-(t * k)) * g k‖ :=
              by simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun k => Real.exp (-(t * k)) * g k)
          _ ≤ ∫ k in Set.Ioi K, (1 / K) * Real.exp (-(t * k)) := by
              refine setIntegral_mono_on (hi3.mono_set (fun x (hx : x ∈ Set.Ioi K) => lt_trans hK_pos hx)).norm
                ((hexp_int.mono_set (fun x (hx : x ∈ Set.Ioi K) => lt_trans hK_pos hx)).const_mul (1 / K))
                measurableSet_Ioi ?_
              intro k hk
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
              calc |g k| ≤ 1 / k := hg_large k (le_trans hK1 (le_of_lt hk))
                _ ≤ 1 / K := one_div_le_one_div_of_le hK_pos (le_of_lt hk)
          _ ≤ ∫ k in Set.Ioi (0 : ℝ), (1 / K) * Real.exp (-(t * k)) := by
              refine setIntegral_mono_set (hexp_int.const_mul (1 / K)) ?_ ?_
              · filter_upwards with k; positivity
              · exact Eventually.of_forall (fun k hk => lt_trans hK_pos hk)
          _ = (1 / K) / t := by
              rw [integral_const_mul]
              have h := integral_exp_mul_Ioi (by linarith [ht.1] : -t < 0) (0 : ℝ)
              simp only [mul_zero, Real.exp_zero] at h
              have : (∫ k in Set.Ioi (0 : ℝ), Real.exp (-(t * k))) = t⁻¹ := by
                rw [setIntegral_congr_fun measurableSet_Ioi (fun k _ => show Real.exp (-(t * k)) = Real.exp (-t * k) by ring_nf), h]
                field_simp [ne_of_gt ht.1]
              rw [this]; ring
      have htot_le : |∫ k in Set.Ioi (0 : ℝ), Real.exp (-(t * k)) * g k| ≤ M * K + (1 / K) / t := by
        rw [hsplit]
        exact le_trans (abs_add_le _ _) (add_le_add hpart1 hpart2)
      have h1 : t * (M * K) < ε / 2 := by
        have := ht.2
        rw [lt_div_iff₀ (by positivity : 0 < 2 * M * K)] at this
        linarith
      have h2 : t * ((1 / K) / t) = 1 / K := by field_simp [ne_of_gt ht.1]
      calc t * |∫ k in Set.Ioi (0 : ℝ), Real.exp (-(t * k)) * g k|
          ≤ t * (M * K + (1 / K) / t) := mul_le_mul_of_nonneg_left htot_le (le_of_lt ht.1)
        _ = t * (M * K) + 1 / K := by rw [mul_add, h2]
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := by ring
    have hrhs_tend : Tendsto (fun t : ℝ => (2 / 15 : ℝ) * Real.arctan (2 / t) +
        t * ∫ k in Set.Ioi (0 : ℝ), Real.exp (-(t * k)) * g k) (𝓝[>] 0) (𝓝 (Real.pi / 15)) := by
      simpa using hrhs1_tend.add hrhs2_tend
    have hrhs_eq : Tendsto (fun t : ℝ => ∫ k in Set.Ioi (0 : ℝ), Real.exp (-(t * k)) * f k)
        (𝓝[>] 0) (𝓝 (Real.pi / 15)) := by
      refine hrhs_tend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hlaplace t ht).symm
    exact tendsto_nhds_unique hlhs_tend hrhs_eq
  · intro μ₀ a hμ₀ ha
    dsimp only
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    constructor
    · field_simp [hpi, ne_of_gt hμ₀, ne_of_gt ha]; ring
    · field_simp [hpi, ne_of_gt hμ₀, ne_of_gt ha]; ring

/-- Theorem 4(3) (Broadside thin-disk separation eta_tang -> 0 vs liminf eta_def >= 1/5): Derives eta_tang -> 0 and liminf eta_def >= 1/5 as beta -> 0+ given mu_0, a > 0, eventual ordering 0 < M_ns_zz < M_ps_zz <= C_cm_zz, Oberbeck's cited no-slip limit h_ns, and assumed perfect-slip and compliance limits (h_ps, h_cm). This paper's own Section 5 broadside oblate-disk perfect-slip convergence and planar-screen compliance lower-bound derivation are NOT formalized. -/
theorem thm4_3_broadside_thin_disk_separation
    {μ₀ a : ℝ} (hμ₀ : 0 < μ₀) (ha : 0 < a)
    (M_ns_zz M_ps_zz C_cm_zz : ℝ → ℝ)
    (h_order : ∀ᶠ β : ℝ in 𝓝[>] 0, 0 < M_ns_zz β ∧ M_ns_zz β < M_ps_zz β ∧ M_ps_zz β ≤ C_cm_zz β)
    (h_ns : Tendsto M_ns_zz (𝓝[>] 0) (𝓝 ((16 * μ₀ * a)⁻¹)))
    (h_ps : Tendsto M_ps_zz (𝓝[>] 0) (𝓝 ((16 * μ₀ * a)⁻¹)))
    (h_cm : ∀ c : ℝ, c < 3 / (40 * μ₀ * a) → ∀ᶠ β : ℝ in 𝓝[>] 0, c ≤ C_cm_zz β) :
    let η_tang : ℝ → ℝ := fun β => (M_ps_zz β - M_ns_zz β) / M_ns_zz β
    let η_def : ℝ → ℝ := fun β => (C_cm_zz β - M_ns_zz β) / M_ns_zz β
    Tendsto η_tang (𝓝[>] 0) (𝓝 0) ∧
    (∀ c : ℝ, c < (1 / 5 : ℝ) → ∀ᶠ β : ℝ in 𝓝[>] 0, c ≤ η_def β) := by
  dsimp only
  have h16 : (16 * μ₀ * a)⁻¹ ≠ 0 := by positivity
  constructor
  · have h := (h_ps.sub h_ns).div h_ns h16
    have h0 : Tendsto (fun β => (M_ps_zz β - M_ns_zz β) / M_ns_zz β) (𝓝[>] 0) (𝓝 (((16 * μ₀ * a)⁻¹ - (16 * μ₀ * a)⁻¹) / (16 * μ₀ * a)⁻¹)) := h
    simpa [sub_self, zero_div] using h0
  · intro c hc
    set m : ℝ := (16 * μ₀ * a)⁻¹
    set L : ℝ := 3 / (40 * μ₀ * a)
    have hm_pos : 0 < m := by positivity
    have hL_eq : L = (6 / 5 : ℝ) * m := by
      simp only [L, m]; field_simp [ne_of_gt hμ₀, ne_of_gt ha]; ring
    have hlt : (1 + c) * m < L := by rw [hL_eq]; nlinarith
    set c₀ : ℝ := ((1 + c) * m + L) / 2 with hc₀_def
    have hc₀_lt : c₀ < L := by linarith [hc₀_def]
    have hc₀_gt : (1 + c) * m < c₀ := by linarith [hc₀_def]
    have hev_cm : ∀ᶠ β : ℝ in 𝓝[>] 0, c₀ ≤ C_cm_zz β := h_cm c₀ hc₀_lt
    have hev_ns : ∀ᶠ β : ℝ in 𝓝[>] 0, (1 + c) * M_ns_zz β ≤ c₀ := by
      have ht : Tendsto (fun β => (1 + c) * M_ns_zz β) (𝓝[>] 0) (𝓝 ((1 + c) * m)) :=
        h_ns.const_mul (1 + c)
      exact (ht.eventually (eventually_le_nhds hc₀_gt))
    filter_upwards [h_order, hev_cm, hev_ns] with β hord hC hN
    rw [le_div_iff₀ hord.1]
    linarith

end StokesianActiveLaws
