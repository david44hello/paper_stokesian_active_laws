-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import StokesianActiveLaws.Defs
public import StokesianActiveLaws.LinearAlgebraHelpers
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

namespace StokesianActiveLaws

open scoped RealInnerProductSpace MatrixOrder Topology
open Matrix MeasureTheory Filter

/-!
# Theorem 5 (Parts A--C & Chemical Dirichlet Ratio):
Abstract Hilbert-Sphere Speed Ceilings, Multipole Envelopes & Chemical Dirichlet Ratio

Partial formalization of Theorem 5 (Parts A, B, C, and the first half of Part D) of v1;
see `CLAIM_MAP.tsv` and each theorem's doc comment for exact scope and hypotheses.
-/

/-! ## Part (A): Advection-Annihilation Hilbert-Sphere Identity -/

/-- Theorem 5(A) (Steady advection-annihilation Hilbert-sphere equivalence): Unconditional inner-product equivalence ||g||^2 = <g, g0> iff ||g - (1/2)g0|| = (1/2)||g0|| in any real inner product space. 3D advection-diffusion PDE derivation of ||nabla c||^2 = <nabla c, nabla c_diff> is not formalized. -/
theorem thm5A_hilbert_sphere_steady {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g g₀ : E) :
    ‖g‖ ^ 2 = @inner ℝ E _ g g₀ ↔ ‖g - (1 / 2 : ℝ) • g₀‖ = (1 / 2 : ℝ) * ‖g₀‖ := by
  have hexp : ‖g - (1 / 2 : ℝ) • g₀‖ ^ 2 = ‖g‖ ^ 2 - @inner ℝ E _ g g₀ + ((1 / 2 : ℝ) * ‖g₀‖) ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  constructor
  · intro h
    have hsq : ‖g - (1 / 2 : ℝ) • g₀‖ ^ 2 = ((1 / 2 : ℝ) * ‖g₀‖) ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · intro h
    have hsq : ‖g - (1 / 2 : ℝ) • g₀‖ ^ 2 = ((1 / 2 : ℝ) * ‖g₀‖) ^ 2 := by rw [h]
    linarith

/-- Theorem 5(A) (Time-averaged Cesaro Hilbert-sphere identity): Given D > 0, M >= 0, bounded nonnegative variance V with pointwise HasDerivAt derivative D(<g, g0> - ||g||^2) at every t >= 0, continuity, and local interval integrability, proves the Cesaro Hilbert-sphere identity. 3D Reynolds transport is not formalized. -/
theorem thm5A_hilbert_sphere_time_averaged
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D M : ℝ} (hD : 0 < D) (hM : 0 ≤ M)
    (V : ℝ → ℝ) (g g₀ : ℝ → E)
    (hV_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ V t)
    (hV_ub : ∀ t : ℝ, 0 ≤ t → V t ≤ M)
    (hV_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt V (D * (@inner ℝ E _ (g t) (g₀ t) - ‖g t‖ ^ 2)) t)
    (hcont_bal : ContinuousOn (fun t => @inner ℝ E _ (g t) (g₀ t) - ‖g t‖ ^ 2) (Set.Ici 0))
    (hint_g0 : ∀ T : ℝ, 0 < T → IntervalIntegrable (fun t => ‖g₀ t‖ ^ 2) volume 0 T)
    (hint_dev : ∀ T : ℝ, 0 < T →
      IntervalIntegrable (fun t => ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) volume 0 T) :
    Tendsto
      (fun T => T⁻¹ * (∫ t in (0 : ℝ)..T, ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) -
        (1 / 4 : ℝ) * (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖g₀ t‖ ^ 2))
      atTop (𝓝 0) := by
  have _ := hM
  refine squeeze_zero_norm' (a := fun T => M / (D * T)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hbal_int : IntervalIntegrable (fun t => D * (@inner ℝ E _ (g t) (g₀ t) - ‖g t‖ ^ 2)) volume 0 T :=
      ((hcont_bal.mono (fun x hx => by
        rw [Set.uIcc_of_le (le_of_lt hT)] at hx; exact hx.1)).const_mul D).intervalIntegrable
    have hftc : (∫ t in (0 : ℝ)..T, D * (@inner ℝ E _ (g t) (g₀ t) - ‖g t‖ ^ 2)) = V T - V 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hV_deriv t (by rw [Set.uIcc_of_le (le_of_lt hT)] at ht; exact ht.1)) hbal_int
    have hpt : ∀ t : ℝ, ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2 - (1 / 4 : ℝ) * ‖g₀ t‖ ^ 2 =
        -(@inner ℝ E _ (g t) (g₀ t) - ‖g t‖ ^ 2) := by
      intro t
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    have hdiff : (∫ t in (0 : ℝ)..T, ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) -
        (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..T, ‖g₀ t‖ ^ 2) = -(V T - V 0) / D := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hint_dev T hT) ((hint_g0 T hT).const_mul (1 / 4 : ℝ))]
      simp_rw [hpt]
      rw [intervalIntegral.integral_neg]
      have hD_pull : D * (∫ t in (0 : ℝ)..T, (@inner ℝ E _ (g t) (g₀ t) - ‖g t‖ ^ 2)) = V T - V 0 := by
        rw [← intervalIntegral.integral_const_mul]; exact hftc
      field_simp [ne_of_gt hD]
      linarith
    have hrew : T⁻¹ * (∫ t in (0 : ℝ)..T, ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) -
        (1 / 4 : ℝ) * (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖g₀ t‖ ^ 2) = -(V T - V 0) / (D * T) := by
      have : T⁻¹ * ((∫ t in (0 : ℝ)..T, ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) -
          (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..T, ‖g₀ t‖ ^ 2)) = T⁻¹ * (-(V T - V 0) / D) := by
        rw [hdiff]
      calc T⁻¹ * (∫ t in (0 : ℝ)..T, ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) -
            (1 / 4 : ℝ) * (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖g₀ t‖ ^ 2)
          = T⁻¹ * ((∫ t in (0 : ℝ)..T, ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) -
              (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..T, ‖g₀ t‖ ^ 2)) := by ring
        _ = T⁻¹ * (-(V T - V 0) / D) := this
        _ = -(V T - V 0) / (D * T) := by field_simp [ne_of_gt hD, ne_of_gt hT]
    rw [hrew, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (mul_pos hD hT)]
    have habs : |V T - V 0| ≤ M := by
      rw [abs_le]; constructor <;> linarith [hV_nn T (le_of_lt hT), hV_ub T (le_of_lt hT),
        hV_nn 0 le_rfl, hV_ub 0 le_rfl]
    exact div_le_div_of_nonneg_right habs (le_of_lt (mul_pos hD hT))
  · have h : Tendsto (fun T : ℝ => (M / D) * T⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (M / D)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp [ne_of_gt hD, ne_of_gt hT]

/-! ## Part (B): All-Pe Speed Ceiling (Steady & Unsteady Matrix Form) -/

/-- Theorem 5(B) (All-Peclet steady directional speed ceiling): Abstract Hilbert-space speed ceiling |e . R_ns (U - (1/2)U0)| <= (1/2)*||g0||*||psi_e|| from Hilbert-sphere balance and reciprocity identities. -/
theorem thm5B_steady_speed_ceiling
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g g₀ ψ_e : E) (R_ns : Matrix (Fin 3) (Fin 3) ℝ) (e U U₀ : Fin 3 → ℝ)
    (hbal : ‖g‖ ^ 2 = @inner ℝ E _ g g₀)
    (hU : dotProduct e (R_ns.mulVec U) = -@inner ℝ E _ g ψ_e)
    (hU₀ : dotProduct e (R_ns.mulVec U₀) = -@inner ℝ E _ g₀ ψ_e) :
    |dotProduct e (R_ns.mulVec (U - (1 / 2 : ℝ) • U₀))| ≤
      (1 / 2 : ℝ) * ‖g₀‖ * ‖ψ_e‖ := by
  have hlin : dotProduct e (R_ns.mulVec (U - (1 / 2 : ℝ) • U₀)) =
      -@inner ℝ E _ (g - (1 / 2 : ℝ) • g₀) ψ_e := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hU, hU₀, inner_sub_left, inner_smul_left, conj_trivial]
    ring
  rw [hlin, abs_neg]
  calc |@inner ℝ E _ (g - (1 / 2 : ℝ) • g₀) ψ_e|
      ≤ ‖g - (1 / 2 : ℝ) • g₀‖ * ‖ψ_e‖ := abs_real_inner_le_norm _ _
    _ = (1 / 2 : ℝ) * ‖g₀‖ * ‖ψ_e‖ := by rw [(thm5A_hilbert_sphere_steady g g₀).mp hbal]

/-- Theorem 5(B) (Unsteady matrix RMS all-Peclet speed ceiling): Abstract Hilbert-space pointwise speed bound from PosDef R_ns(t), reciprocity, and symmMaxEig <= Lambda, and Cesaro RMS bound Ubar <= (1/4)*Lambda*g0bar from local integrability, speed-average limit Ubar, and assuming our Part (A) limit (1/4)*g0bar again with g0bar a free scalar (no limsup version). -/
theorem thm5B_unsteady_matrix_rms_ceiling
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g g₀ : ℝ → E) (ψ : ℝ → Fin 3 → E)
    (R_ns : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (U U₀ : ℝ → Fin 3 → ℝ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hR_pd : ∀ t : ℝ, 0 ≤ t → (R_ns t).PosDef)
    (hrec : ∀ t : ℝ, 0 ≤ t → ∀ j : Fin 3,
      ((R_ns t).mulVec (U t - (1 / 2 : ℝ) • U₀ t)) j =
        -@inner ℝ E _ (g t - (1 / 2 : ℝ) • g₀ t) (ψ t j))
    (hspec : ∀ t : ℝ, 0 ≤ t →
      symmMaxEig ((R_ns t)⁻¹ * gramMatrix (ψ t) * (R_ns t)⁻¹) ≤ Λ) :
    (∀ t : ℝ, 0 ≤ t →
      dotProduct (U t - (1 / 2 : ℝ) • U₀ t) (U t - (1 / 2 : ℝ) • U₀ t) ≤
        Λ * ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) ∧
    (∀ {Ubar g0bar : ℝ},
      (∀ T : ℝ, 0 < T →
        IntervalIntegrable (fun t => dotProduct (U t - (1 / 2 : ℝ) • U₀ t)
          (U t - (1 / 2 : ℝ) • U₀ t)) volume 0 T) →
      (∀ T : ℝ, 0 < T →
        IntervalIntegrable (fun t => ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) volume 0 T) →
      Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T,
        dotProduct (U t - (1 / 2 : ℝ) • U₀ t) (U t - (1 / 2 : ℝ) • U₀ t)) atTop (𝓝 Ubar) →
      Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T,
        ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) atTop (𝓝 ((1 / 4 : ℝ) * g0bar)) →
      Ubar ≤ (1 / 4 : ℝ) * Λ * g0bar) := by
  have hpt : ∀ t : ℝ, 0 ≤ t →
      dotProduct (U t - (1 / 2 : ℝ) • U₀ t) (U t - (1 / 2 : ℝ) • U₀ t) ≤
        Λ * ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2 := by
    intro t ht
    set v := U t - (1 / 2 : ℝ) • U₀ t
    set w := g t - (1 / 2 : ℝ) • g₀ t
    set R := R_ns t
    set G := gramMatrix (ψ t)
    have hR := hR_pd t ht
    have hRinv_eq : R⁻¹ = moorePenroseSymm R := (moorePenroseSymm_eq_inv_of_posDef hR).symm
    have hRinv_herm : R⁻¹.IsHermitian := by
      rw [hRinv_eq]; exact moorePenroseSymm_isHermitian hR.isHermitian
    have hRinv_t : R⁻¹ᵀ = R⁻¹ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hRinv_herm.eq
    have hS := symmInvSqrt_mul_posDef hR
    have hRinv_mul : R⁻¹ * R = 1 :=
      Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr (ne_of_gt hR.det_pos))
    have hG_psd : G.PosSemidef := gramMatrix_posSemidef (ψ t)
    have hGt : Gᵀ = G := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG_psd.isHermitian.eq
    have hRGR_herm : (R⁻¹ * G * R⁻¹).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [Matrix.transpose_mul, hRinv_t, hGt, Matrix.mul_assoc]
    let y : Fin 3 → ℝ := R⁻¹.mulVec v
    have hvv_eq : dotProduct v v = -@inner ℝ E _ w (∑ j : Fin 3, y j • ψ t j) := by
      have h1 : dotProduct v v = dotProduct y (R.mulVec v) := by
        calc dotProduct v v = dotProduct ((R⁻¹ * R).mulVec v) v := by rw [hRinv_mul, Matrix.one_mulVec]
          _ = dotProduct (R⁻¹.mulVec (R.mulVec v)) v := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct (R.mulVec v) (R⁻¹ᵀ.mulVec v) := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
          _ = dotProduct y (R.mulVec v) := by rw [hRinv_t, dotProduct_comm]
      rw [h1, inner_sum]
      simp only [dotProduct, inner_smul_right, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hrec t ht j]; ring
    have hqG_eq : quadForm G y = quadForm (R⁻¹ * G * R⁻¹) v := by
      dsimp only [quadForm, y]
      calc (R⁻¹.mulVec v) ⬝ᵥ (G.mulVec (R⁻¹.mulVec v))
          = dotProduct (R⁻¹ᵀ.mulVec (G.mulVec (R⁻¹.mulVec v))) v := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
        _ = dotProduct v ((R⁻¹ * G * R⁻¹).mulVec v) := by
              rw [dotProduct_comm, hRinv_t, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hvv_nn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
    have hcs : dotProduct v v ≤ ‖w‖ * Real.sqrt (quadForm (R⁻¹ * G * R⁻¹) v) := by
      rw [← hqG_eq, quadForm_gramMatrix, Real.sqrt_sq (norm_nonneg _)]
      calc dotProduct v v ≤ |dotProduct v v| := le_abs_self _
        _ = |@inner ℝ E _ w (∑ j : Fin 3, y j • ψ t j)| := by rw [hvv_eq, abs_neg]
        _ ≤ ‖w‖ * ‖∑ j : Fin 3, y j • ψ t j‖ := abs_real_inner_le_norm _ _
    have hlam : quadForm (R⁻¹ * G * R⁻¹) v ≤ Λ * dotProduct v v :=
      le_trans (quadForm_le_symmMaxEig hRGR_herm v)
        (mul_le_mul_of_nonneg_right (hspec t ht) hvv_nn)
    have hsq : (dotProduct v v) ^ 2 ≤ ‖w‖ ^ 2 * (Λ * dotProduct v v) := by
      calc (dotProduct v v) ^ 2
          ≤ (‖w‖ * Real.sqrt (quadForm (R⁻¹ * G * R⁻¹) v)) ^ 2 :=
            pow_le_pow_left₀ hvv_nn hcs 2
        _ = ‖w‖ ^ 2 * (Real.sqrt (quadForm (R⁻¹ * G * R⁻¹) v)) ^ 2 := mul_pow _ _ _
        _ = ‖w‖ ^ 2 * quadForm (R⁻¹ * G * R⁻¹) v := by
            rw [Real.sq_sqrt (by rw [← hqG_eq, quadForm_gramMatrix]; positivity)]
        _ ≤ ‖w‖ ^ 2 * (Λ * dotProduct v v) := mul_le_mul_of_nonneg_left hlam (sq_nonneg _)
    rcases eq_or_lt_of_le hvv_nn with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith
  refine ⟨hpt, ?_⟩
  intro Ubar g0bar hIu hIg htu htg
  have hle_T : ∀ T : ℝ, 0 < T →
      T⁻¹ * (∫ t in (0 : ℝ)..T, dotProduct (U t - (1 / 2 : ℝ) • U₀ t) (U t - (1 / 2 : ℝ) • U₀ t)) ≤
        Λ * (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) := by
    intro T hT
    rw [← mul_assoc, mul_comm Λ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hT))
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (le_of_lt hT) (hIu T hT) ((hIg T hT).const_mul Λ)
      (fun t ht => hpt t ht.1)
  have hrhs : Tendsto (fun T => Λ * (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2))
      atTop (𝓝 ((1 / 4 : ℝ) * Λ * g0bar)) := by
    have h1 := htg.const_mul Λ
    rwa [show Λ * ((1 / 4 : ℝ) * g0bar) = (1 / 4 : ℝ) * Λ * g0bar by ring] at h1
  exact le_of_tendsto_of_tendsto htu hrhs (eventually_gt_atTop (0 : ℝ) |>.mono hle_T)

/-! ## Part (C): Isotropic, Dipolar Janus & Axisymmetric Multipole Corollaries -/

/-- Theorem 5(C)(i) (Isotropic autophoretic sphere ceiling and distant-wall chaotic RMS limit): Proves steady ceiling |U| <= |M*A0|/(sqrt(6)*D) assuming our explicit sphere diffusion-energy and Gram formulas (alongside Hilbert-sphere, orthogonality, and reciprocity hypotheses), and distant-wall limsup bound from assumed triangle-inequality, RMS, Lambda within (1+C1*sqrt(delta))^2, g0-energy, and U0 = O(sqrt(delta)) estimates. This paper's own Section 6 domain-comparison, Cattabriga regularity, and trace distant-wall PDE estimates are NOT formalized. -/
theorem thm5C_isotropic_steady_and_distant_wall_rms
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ₀ a M A₀ D : ℝ} (hμ₀ : 0 < μ₀) (ha : 0 < a) (hD : 0 < D) :
    -- (i) Steady isotropic sphere ceiling from stated energy and Gram hypotheses
    (∀ (g g₀ : E) (ψ : Fin 3 → E) (U : Fin 3 → ℝ),
      ‖g‖ ^ 2 = @inner ℝ E _ g g₀ →
      ‖g₀‖ ^ 2 = 4 * Real.pi * a ^ 3 * A₀ ^ 2 / D ^ 2 →
      (∀ j : Fin 3, @inner ℝ E _ g₀ (ψ j) = 0) →
      (∀ i j : Fin 3, @inner ℝ E _ (ψ i) (ψ j) =
        if i = j then 6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a else 0) →
      (∀ j : Fin 3, (6 * Real.pi * μ₀ * a) * U j = -@inner ℝ E _ g (ψ j)) →
      Real.sqrt (dotProduct U U) ≤ |M * A₀| / (Real.sqrt 6 * D)) ∧
    -- (ii) Distant-wall limsup bound from stated triangle-inequality, RMS, Lambda, g0-energy, and U0 estimates
    (∀ (Urms Udev_rms U0_sup Λ_sup g0_bar : ℝ → ℝ) (C₁ C₂ : ℝ),
      0 ≤ C₁ → 0 ≤ C₂ →
      (∀ᶠ δ : ℝ in 𝓝[>] 0,
        0 ≤ Urms δ ∧ 0 ≤ Udev_rms δ ∧ 0 ≤ U0_sup δ ∧ 0 ≤ g0_bar δ ∧
        Urms δ ≤ Udev_rms δ + (1 / 2 : ℝ) * U0_sup δ ∧
        (Udev_rms δ) ^ 2 ≤ (1 / 4 : ℝ) * Λ_sup δ * g0_bar δ ∧
        Λ_sup δ ≤ (6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a) / (6 * Real.pi * μ₀ * a) ^ 2 *
          (1 + C₁ * Real.sqrt δ) ^ 2 ∧
        g0_bar δ ≤ 4 * Real.pi * a ^ 3 * A₀ ^ 2 / D ^ 2 ∧
        U0_sup δ ≤ C₂ * Real.sqrt δ * |M * A₀| / D) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ δ : ℝ in 𝓝[>] 0,
        Urms δ ≤ |M * A₀| / (Real.sqrt 6 * D) + ε) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro g g₀ ψ U hbal hg0 hψ0 hψ_gram hrec
    let c : ℝ := 6 * Real.pi * μ₀ * a
    have hc : 0 < c := by positivity
    let w : E := g - (1 / 2 : ℝ) • g₀
    have hw : ‖w‖ = (1 / 2 : ℝ) * ‖g₀‖ := (thm5A_hilbert_sphere_steady g g₀).mp hbal
    have hrec_w : ∀ j : Fin 3, c * U j = -@inner ℝ E _ w (ψ j) := by
      intro j
      simp only [w, inner_sub_left, inner_smul_left, conj_trivial, hψ0 j, mul_zero, sub_zero]
      exact hrec j
    have hUU_nn : 0 ≤ dotProduct U U := Finset.sum_nonneg fun j _ => mul_self_nonneg (U j)
    have hnorm_sum : ‖∑ j : Fin 3, U j • ψ j‖ ^ 2 = (6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a) * dotProduct U U := by
      rw [← quadForm_gramMatrix]
      simp only [quadForm, dotProduct, Matrix.mulVec, gramMatrix, Matrix.of_apply, hψ_gram,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hdot_eq : c * dotProduct U U = -@inner ℝ E _ w (∑ j : Fin 3, U j • ψ j) := by
      rw [inner_sum]
      simp only [dotProduct, inner_smul_right, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hrec_w j
      calc c * (U j * U j) = U j * (c * U j) := by ring
        _ = U j * (-@inner ℝ E _ w (ψ j)) := by rw [hj]
        _ = -(U j * @inner ℝ E _ w (ψ j)) := by ring
    have hcs : c * dotProduct U U ≤ ‖w‖ * ‖∑ j : Fin 3, U j • ψ j‖ := by
      calc c * dotProduct U U ≤ |c * dotProduct U U| := le_abs_self _
        _ = |@inner ℝ E _ w (∑ j : Fin 3, U j • ψ j)| := by rw [hdot_eq, abs_neg]
        _ ≤ ‖w‖ * ‖∑ j : Fin 3, U j • ψ j‖ := abs_real_inner_le_norm _ _
    have hsq : (c * dotProduct U U) ^ 2 ≤ (‖w‖ ^ 2 * (6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a)) * dotProduct U U := by
      calc (c * dotProduct U U) ^ 2
          ≤ (‖w‖ * ‖∑ j : Fin 3, U j • ψ j‖) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (le_of_lt hc) hUU_nn) hcs 2
        _ = ‖w‖ ^ 2 * ‖∑ j : Fin 3, U j • ψ j‖ ^ 2 := mul_pow _ _ _
        _ = (‖w‖ ^ 2 * (6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a)) * dotProduct U U := by rw [hnorm_sum]; ring
    have hbound_sq : dotProduct U U ≤ (|M * A₀| / (Real.sqrt 6 * D)) ^ 2 := by
      have hrhs_eq : ‖w‖ ^ 2 * (6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a) / c ^ 2 =
          (|M * A₀| / (Real.sqrt 6 * D)) ^ 2 := by
        rw [hw, mul_pow, hg0]
        simp only [div_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
        simp only [c]
        field_simp [ne_of_gt hpi, ne_of_gt hμ₀, ne_of_gt ha, ne_of_gt hD]
        ring
      rw [← hrhs_eq, le_div_iff₀ (sq_pos_of_pos hc)]
      rcases eq_or_lt_of_le hUU_nn with h0 | hpos
      · rw [← h0, zero_mul]; positivity
      · nlinarith
    rw [Real.sqrt_le_left (by positivity)]
    exact hbound_sq
  · intro Urms Udev_rms U0_sup Λ_sup g0_bar C₁ C₂ hC₁ hC₂ hev ε hε
    have hstep : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        Urms δ ≤ |M * A₀| / (Real.sqrt 6 * D) +
          ((C₁ / Real.sqrt 6 + C₂ / 2) * (|M * A₀| / D)) * Real.sqrt δ := by
      filter_upwards [self_mem_nhdsWithin, hev] with δ hδ ⟨_, hUdev, _, hg0_nn, htri, hdev_sq, hΛ, hg0, hU0⟩
      have hprod_eq : (1 / 4 : ℝ) * ((6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a) / (6 * Real.pi * μ₀ * a) ^ 2 *
          (1 + C₁ * Real.sqrt δ) ^ 2) * (4 * Real.pi * a ^ 3 * A₀ ^ 2 / D ^ 2) =
          ((|M * A₀| / (Real.sqrt 6 * D)) * (1 + C₁ * Real.sqrt δ)) ^ 2 := by
        simp only [mul_pow, div_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
        field_simp [ne_of_gt hpi, ne_of_gt hμ₀, ne_of_gt ha, ne_of_gt hD]
      have hdev_ub : Udev_rms δ ≤ (|M * A₀| / (Real.sqrt 6 * D)) * (1 + C₁ * Real.sqrt δ) := by
        have hsq_le : (Udev_rms δ) ^ 2 ≤ ((|M * A₀| / (Real.sqrt 6 * D)) * (1 + C₁ * Real.sqrt δ)) ^ 2 := by
          rw [← hprod_eq]
          have h1 : (1 / 4 : ℝ) * Λ_sup δ * g0_bar δ ≤
              (1 / 4 : ℝ) * ((6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a) / (6 * Real.pi * μ₀ * a) ^ 2 *
                (1 + C₁ * Real.sqrt δ) ^ 2) * (4 * Real.pi * a ^ 3 * A₀ ^ 2 / D ^ 2) := by
            have hΛ_nn : 0 ≤ (6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a) / (6 * Real.pi * μ₀ * a) ^ 2 *
                (1 + C₁ * Real.sqrt δ) ^ 2 := by positivity
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ (by norm_num : (0 : ℝ) ≤ 1 / 4)) hg0_nn
            exact le_trans h2 (mul_le_mul_of_nonneg_left hg0 (by positivity))
          exact le_trans hdev_sq h1
        have hnonneg : 0 ≤ (|M * A₀| / (Real.sqrt 6 * D)) * (1 + C₁ * Real.sqrt δ) := by positivity
        nlinarith [sq_nonneg (Udev_rms δ - (|M * A₀| / (Real.sqrt 6 * D)) * (1 + C₁ * Real.sqrt δ))]
      have hcalc : (|M * A₀| / (Real.sqrt 6 * D)) * (1 + C₁ * Real.sqrt δ) +
          (1 / 2 : ℝ) * (C₂ * Real.sqrt δ * |M * A₀| / D) =
          |M * A₀| / (Real.sqrt 6 * D) + ((C₁ / Real.sqrt 6 + C₂ / 2) * (|M * A₀| / D)) * Real.sqrt δ := by
        field_simp [ne_of_gt hD, show Real.sqrt 6 ≠ 0 by positivity]; ring
      linarith
    have hcoeff_nn : 0 ≤ (C₁ / Real.sqrt 6 + C₂ / 2) * (|M * A₀| / D) := by positivity
    have htend : Tendsto (fun δ : ℝ => ((C₁ / Real.sqrt 6 + C₂ / 2) * (|M * A₀| / D)) * Real.sqrt δ)
        (𝓝[>] 0) (𝓝 0) := by
      have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using hs.const_mul ((C₁ / Real.sqrt 6 + C₂ / 2) * (|M * A₀| / D))
    have hev_eps : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ((C₁ / Real.sqrt 6 + C₂ / 2) * (|M * A₀| / D)) * Real.sqrt δ ≤ ε :=
      htend.eventually (eventually_le_nhds hε)
    filter_upwards [hstep, hev_eps] with δ h1 h2
    linarith

/-- Theorem 5(C)(ii) (Steady purely dipolar Janus two-sided law [0, 1]): Abstract Hilbert-space two-sided bound 0 <= <g, psi>/<g0, psi> <= 1 (attained at g = g0), assuming our dipole collinearity g0 = alpha*psi with alpha != 0, psi != 0, and ||g||^2 = <g, g0>. -/
theorem thm5C_dipolar_janus_two_sided
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g g₀ ψ : E) {α : ℝ} (hα : α ≠ 0) (hψ : ψ ≠ 0)
    (hg₀ : g₀ = α • ψ) (hbal : ‖g‖ ^ 2 = @inner ℝ E _ g g₀) :
    0 ≤ @inner ℝ E _ g ψ / @inner ℝ E _ g₀ ψ ∧
    @inner ℝ E _ g ψ / @inner ℝ E _ g₀ ψ ≤ 1 ∧
    @inner ℝ E _ g₀ ψ / @inner ℝ E _ g₀ ψ = 1 := by
  have hψ_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  have hg₀_ψ : @inner ℝ E _ g₀ ψ = α * ‖ψ‖ ^ 2 := by
    rw [hg₀, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  have hg₀_ψ_ne : @inner ℝ E _ g₀ ψ ≠ 0 := by
    rw [hg₀_ψ]; exact mul_ne_zero hα (ne_of_gt hψ_pos)
  have hg₀_norm : ‖g₀‖ ^ 2 = α ^ 2 * ‖ψ‖ ^ 2 := by
    rw [hg₀, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hratio : @inner ℝ E _ g ψ / @inner ℝ E _ g₀ ψ = ‖g‖ ^ 2 / ‖g₀‖ ^ 2 := by
    have h1 : @inner ℝ E _ g g₀ = α * @inner ℝ E _ g ψ := by rw [hg₀, inner_smul_right]
    rw [hbal, h1, hg₀_ψ, hg₀_norm]
    field_simp [hα, ne_of_gt hψ_pos]
  have hle : ‖g‖ ≤ ‖g₀‖ := by
    have hcs : ‖g‖ ^ 2 ≤ ‖g‖ * ‖g₀‖ := by
      calc ‖g‖ ^ 2 = @inner ℝ E _ g g₀ := hbal
        _ ≤ |@inner ℝ E _ g g₀| := le_abs_self _
        _ ≤ ‖g‖ * ‖g₀‖ := abs_real_inner_le_norm g g₀
    rcases eq_or_lt_of_le (norm_nonneg g) with h0 | hpos
    · rw [← h0]; exact norm_nonneg g₀
    · nlinarith
  refine ⟨?_, ?_, div_self hg₀_ψ_ne⟩
  · rw [hratio]; positivity
  · rw [hratio, div_le_one (by rw [hg₀_norm]; positivity)]
    exact pow_le_pow_left₀ (norm_nonneg g) hle 2

private lemma central_binom_wallis_bound (m : ℕ) (hm : 12 ≤ m) :
    ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 ≤ 1 / ((31 / 10 : ℝ) * ((m : ℝ) + 1 / 3)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num [Nat.choose]
  | succ k hk ih =>
    have hrec : ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1)) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) := by
      have hnat : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k := by
        have h1 : Nat.choose (2 * (k + 1)) (k + 1) =
            Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
          simpa [show 2 * (k + 1) = (2 * k + 1) + 1 by omega] using Nat.choose_succ_succ (2 * k + 1) k
        have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
          have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
          simpa [show 2 * k + 1 - k = k + 1 by omega] using this.symm
        have h2 : Nat.choose (2 * k + 1) (k + 1) =
            Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1) :=
          Nat.choose_succ_succ (2 * k) k
        have h3 : Nat.choose (2 * k) (k + 1) * (k + 1) = Nat.choose (2 * k) k * k := by
          simpa [show 2 * k - k = k by omega] using Nat.choose_succ_right_eq (2 * k) k
        have h4 : Nat.choose (2 * (k + 1)) (k + 1) = 2 * (Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1)) := by
          omega
        rw [h4]
        linarith
      have hreal : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
          (4 * (k : ℝ) + 2) * (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast hnat
      have hpow : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ]; ring
      rw [hpow]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2k2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
      have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hk1, h2k2, h4k]
      nlinarith [hreal]
    rw [hrec, mul_pow]
    have hstep_le : ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * (1 / ((31 / 10 : ℝ) * ((k : ℝ) + 1 / 3))) ≤
        1 / ((31 / 10 : ℝ) * (((k + 1 : ℕ) : ℝ) + 1 / 3)) := by
      push_cast
      rw [div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) hstep_le

private lemma halfCoated_odd_term_le (m : ℕ) (hm : 12 ≤ m) :
    (halfCoatedCoeff (2 * m + 1)) ^ 2 / ((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * (((2 * m + 1 : ℕ) : ℝ) + 1)) ≤
      (1 / 48 : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 1)) - 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
  have hm12 : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hcoeff : halfCoatedCoeff (2 * m + 1) =
      ((-1 : ℝ) ^ m) * ((4 * (m : ℝ) + 3) / 2) *
        ((Nat.choose (2 * m) m : ℝ) / ((2 : ℝ) ^ (2 * m + 1) * ((m : ℝ) + 1))) := by
    have h2m : 2 * m + 1 = (2 * m - 1) + 2 := by omega
    rw [h2m, halfCoatedCoeff]
    have hmod : (2 * m - 1) % 2 = 1 := by omega
    have hdiv : (2 * m - 1 + 1) / 2 = m := by omega
    simp [hmod, hdiv, ← h2m]
  rw [hcoeff]
  have h2pow : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have hlhs : (((-1 : ℝ) ^ m) * ((4 * (m : ℝ) + 3) / 2) *
      ((Nat.choose (2 * m) m : ℝ) / ((2 : ℝ) ^ (2 * m + 1) * ((m : ℝ) + 1)))) ^ 2 /
      ((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * (((2 * m + 1 : ℕ) : ℝ) + 1)) =
      ((4 * (m : ℝ) + 3) / (32 * ((m : ℝ) + 1) ^ 3)) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by
    push_cast
    rw [h2pow, mul_pow, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]
    have h4m3 : 4 * (m : ℝ) + 3 ≠ 0 := by positivity
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h4m3, hm1, h4m]
    ring
  rw [hlhs]
  have hwallis := central_binom_wallis_bound m hm
  have h1 : ((4 * (m : ℝ) + 3) / (32 * ((m : ℝ) + 1) ^ 3)) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 ≤
      ((4 * (m : ℝ) + 3) / (32 * ((m : ℝ) + 1) ^ 3)) * (1 / ((31 / 10 : ℝ) * ((m : ℝ) + 1 / 3))) :=
    mul_le_mul_of_nonneg_left hwallis (by positivity)
  have h2 : ((4 * (m : ℝ) + 3) / (32 * ((m : ℝ) + 1) ^ 3)) * (1 / ((31 / 10 : ℝ) * ((m : ℝ) + 1 / 3))) ≤
      (1 / 48 : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 1)) - 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
    have htel : (1 / 48 : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 1)) - 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) =
        1 / (24 * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      field_simp [ne_of_gt hm_pos, show (m : ℝ) + 1 ≠ 0 by positivity, show (m : ℝ) + 2 ≠ 0 by positivity]
      ring
    rw [htel, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    set d : ℝ := (m : ℝ) - 12
    have hd : 0 ≤ d := by linarith
    have hm_eq : (m : ℝ) = d + 12 := by ring
    rw [hm_eq]
    nlinarith [sq_nonneg d, mul_nonneg hd (sq_nonneg d), mul_nonneg (sq_nonneg d) (sq_nonneg d)]
  exact le_trans h1 h2

private lemma halfCoated_even_eq_zero (m : ℕ) (hm : 1 ≤ m) : halfCoatedCoeff (2 * m) = 0 := by
  have h2m : 2 * m = (2 * m - 2) + 2 := by omega
  rw [h2m, halfCoatedCoeff]
  have hmod : (2 * m - 2) % 2 = 0 := by omega
  simp [hmod]

/-- Theorem 5(C)(iii) (Axisymmetric Janus multipole envelope and certified numerical brackets): Proves general multipole envelope assuming our explicit diffusion-energy and projected inner-product formulas (with 0 < S1 <= S_dir, c != 0, ||psi|| != 0, and ||g||^2 = <g, g0>), and unconditionally proves summability and certified numerical brackets (-0.4718, 1.4718) (half-coated) and (-0.0270, 1.0270) (antisymmetric). 3D H^(-1/2) regularization convergence is not formalized. -/
theorem thm5C_axisymmetric_janus_and_certified_envelopes :
    -- General multipole envelope under stated Hilbert-sphere and inner-product hypotheses
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (g g₀ ψ : E) (S_dir S₁ : ℝ) (c : ℝ),
      0 < S₁ → S₁ ≤ S_dir → c ≠ 0 → ‖ψ‖ ≠ 0 →
      ‖g‖ ^ 2 = @inner ℝ E _ g g₀ →
      ‖g₀‖ ^ 2 = c ^ 2 * S_dir →
      |@inner ℝ E _ g₀ ψ| = |c| * Real.sqrt S₁ * ‖ψ‖ →
      (1 - Real.sqrt (S_dir / S₁)) / 2 ≤ @inner ℝ E _ g ψ / @inner ℝ E _ g₀ ψ ∧
      @inner ℝ E _ g ψ / @inner ℝ E _ g₀ ψ ≤ (1 + Real.sqrt (S_dir / S₁)) / 2) ∧
    -- Certified half-coated sphere: S₁ = 3/32, envelope strictly inside (-0.4718, 1.4718)
    (Summable (fun l : ℕ => (halfCoatedCoeff l) ^ 2 / ((2 * (l : ℝ) + 1) * ((l : ℝ) + 1))) ∧
     -(0.4718 : ℝ) < (1 - Real.sqrt (janusSdir halfCoatedCoeff / (3 / 32 : ℝ))) / 2 ∧
     (1 + Real.sqrt (janusSdir halfCoatedCoeff / (3 / 32 : ℝ))) / 2 < (1.4718 : ℝ)) ∧
    -- Certified antisymmetric sphere: S₁ = 3/8, envelope strictly inside (-0.0270, 1.0270)
    (Summable (fun l : ℕ => (antisymCoeff l) ^ 2 / ((2 * (l : ℝ) + 1) * ((l : ℝ) + 1))) ∧
     -(0.0270 : ℝ) < (1 - Real.sqrt (janusSdir antisymCoeff / (3 / 8 : ℝ))) / 2 ∧
     (1 + Real.sqrt (janusSdir antisymCoeff / (3 / 8 : ℝ))) / 2 < (1.0270 : ℝ)) := by
  let f : ℕ → ℝ := fun l => (halfCoatedCoeff l) ^ 2 / ((2 * (l : ℝ) + 1) * ((l : ℝ) + 1))
  let g : ℕ → ℝ := fun l => (antisymCoeff l) ^ 2 / ((2 * (l : ℝ) + 1) * ((l : ℝ) + 1))
  have hf_nn : ∀ l : ℕ, 0 ≤ f l := fun l => by unfold f; positivity
  have hf_even : ∀ m : ℕ, 1 ≤ m → f (2 * m) = 0 := fun m hm => by
    simp only [f, halfCoated_even_eq_zero m hm]; simp
  have hf_range_ub : ∀ K : ℕ,
      (∑ l ∈ Finset.range K, f l) ≤ (∑ l ∈ Finset.range 25, f l) + 1 / (48 * (12 : ℝ) * 13) := by
    intro K
    by_cases hK : K ≤ 25
    · have hmono : ∑ l ∈ Finset.range K, f l ≤ ∑ l ∈ Finset.range 25, f l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) (fun _ _ _ => hf_nn _)
      linarith [show (0 : ℝ) ≤ 1 / (48 * (12 : ℝ) * 13) by norm_num]
    · push Not at hK
      have hle_even : ∑ l ∈ Finset.range K, f l ≤ ∑ l ∈ Finset.range (2 * (K + 12) + 1), f l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => hf_nn _)
      suffices hstep : ∀ N : ℕ,
          (∑ l ∈ Finset.range (2 * (12 + N) + 1), f l) ≤
            (∑ l ∈ Finset.range 25, f l) +
              (1 / 48 : ℝ) * (1 / ((12 : ℝ) * 13) - 1 / (((12 + N : ℕ) : ℝ) * (((12 + N : ℕ) : ℝ) + 1))) by
        have hN := hstep K
        have hpos_sub : 0 ≤ (1 : ℝ) / (((12 + K : ℕ) : ℝ) * (((12 + K : ℕ) : ℝ) + 1)) := by positivity
        have h2eq : 2 * (12 + K) + 1 = 2 * (K + 12) + 1 := by omega
        rw [h2eq] at hN
        linarith
      intro N
      induction N with
      | zero => norm_num
      | succ n ih =>
        have h2s : 2 * (12 + (n + 1)) + 1 = (2 * (12 + n) + 1) + 1 + 1 := by omega
        rw [h2s, Finset.sum_range_succ, Finset.sum_range_succ]
        have hev0 : f (2 * (12 + n) + 1 + 1) = 0 := by
          have : 2 * (12 + n) + 1 + 1 = 2 * (12 + n + 1) := by omega
          rw [this]; exact hf_even (12 + n + 1) (by omega)
        have hodd : f (2 * (12 + n) + 1) ≤
            (1 / 48 : ℝ) * (1 / (((12 + n : ℕ) : ℝ) * (((12 + n : ℕ) : ℝ) + 1)) -
              1 / ((((12 + n : ℕ) : ℝ) + 1) * (((12 + n : ℕ) : ℝ) + 2))) := by
          simpa [f] using halfCoated_odd_term_le (12 + n) (by omega)
        rw [hev0, add_zero]
        have htel_eq : (1 / 48 : ℝ) * (1 / ((12 : ℝ) * 13) -
            1 / (((12 + n : ℕ) : ℝ) * (((12 + n : ℕ) : ℝ) + 1))) +
            (1 / 48 : ℝ) * (1 / (((12 + n : ℕ) : ℝ) * (((12 + n : ℕ) : ℝ) + 1)) -
            1 / ((((12 + n : ℕ) : ℝ) + 1) * (((12 + n : ℕ) : ℝ) + 2))) =
            (1 / 48 : ℝ) * (1 / ((12 : ℝ) * 13) -
            1 / (((12 + (n + 1) : ℕ) : ℝ) * (((12 + (n + 1) : ℕ) : ℝ) + 1))) := by
          push_cast; ring
        linarith
  have hf_summable : Summable f := summable_of_sum_range_le hf_nn hf_range_ub
  have hf_tsum_le : janusSdir halfCoatedCoeff ≤
      (∑ l ∈ Finset.range 25, f l) + 1 / (48 * (12 : ℝ) * 13) :=
    hf_summable.tsum_le_of_sum_range_le hf_range_ub
  have hpart_val : (∑ l ∈ Finset.range 25, f l) + 1 / (48 * (12 : ℝ) * 13) < (0.354148 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      f, halfCoatedCoeff]
    norm_num [Nat.choose]
  have hf_ub : janusSdir halfCoatedCoeff < (0.354148 : ℝ) := lt_of_le_of_lt hf_tsum_le hpart_val
  have hf_sqrt : Real.sqrt (janusSdir halfCoatedCoeff / (3 / 32 : ℝ)) < (1.9436 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hg_rel : ∀ l : ℕ, g (l + 1) = 4 * f (l + 1) := by
    intro l
    simp only [g, f, antisymCoeff]
    ring
  have hg_summable : Summable g := by
    rw [← summable_nat_add_iff 1]
    have hf1 : Summable (fun l : ℕ => f (l + 1)) := (summable_nat_add_iff 1).mpr hf_summable
    exact (hf1.mul_left 4).congr (fun l => (hg_rel l).symm)
  have hg_tsum : janusSdir antisymCoeff = 4 * (janusSdir halfCoatedCoeff - 1 / 4) := by
    have hg0 : g 0 = 0 := by simp [g, antisymCoeff]
    have hf0 : f 0 = 1 / 4 := by simp [f, halfCoatedCoeff]; norm_num
    have h1 : janusSdir antisymCoeff = ∑' l : ℕ, g (l + 1) := by
      unfold janusSdir
      rw [hg_summable.tsum_eq_zero_add, hg0, zero_add]
    have h2 : janusSdir halfCoatedCoeff = 1 / 4 + ∑' l : ℕ, f (l + 1) := by
      unfold janusSdir
      rw [hf_summable.tsum_eq_zero_add, hf0]
    rw [h1, h2]
    have h3 : (∑' l : ℕ, g (l + 1)) = ∑' l : ℕ, (4 : ℝ) * f (l + 1) := by
      congr 1; ext l; exact hg_rel l
    rw [h3, tsum_mul_left]
    ring
  have hg_sqrt : Real.sqrt (janusSdir antisymCoeff / (3 / 8 : ℝ)) < (1.0540 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num), hg_tsum]
    linarith
  refine ⟨?_, ⟨hf_summable, by linarith, by linarith⟩, ⟨hg_summable, by linarith, by linarith⟩⟩
  intro E _ _ g g₀ ψ S_dir S₁ c hS₁ hSdir hc hψ hbal hg₀ hinner
  have hg₀_norm : ‖g₀‖ = |c| * Real.sqrt S_dir := by
    have hsq : ‖g₀‖ ^ 2 = (|c| * Real.sqrt S_dir) ^ 2 := by
      rw [hg₀, mul_pow, sq_abs, Real.sq_sqrt (le_trans (le_of_lt hS₁) hSdir)]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hden_pos : 0 < |@inner ℝ E _ g₀ ψ| := by
    rw [hinner]
    have hcpos : 0 < |c| := abs_pos.mpr hc
    have hψpos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm hψ)
    positivity
  have hden_ne : @inner ℝ E _ g₀ ψ ≠ 0 := abs_pos.mp hden_pos
  have hdev : |@inner ℝ E _ g ψ - (1 / 2 : ℝ) * @inner ℝ E _ g₀ ψ| ≤
      (1 / 2 : ℝ) * |c| * Real.sqrt S_dir * ‖ψ‖ := by
    have heq : @inner ℝ E _ g ψ - (1 / 2 : ℝ) * @inner ℝ E _ g₀ ψ =
        @inner ℝ E _ (g - (1 / 2 : ℝ) • g₀) ψ := by
      rw [inner_sub_left, inner_smul_left, conj_trivial]
    rw [heq]
    calc |@inner ℝ E _ (g - (1 / 2 : ℝ) • g₀) ψ|
        ≤ ‖g - (1 / 2 : ℝ) • g₀‖ * ‖ψ‖ := abs_real_inner_le_norm _ _
      _ = (1 / 2 : ℝ) * ‖g₀‖ * ‖ψ‖ := by rw [(thm5A_hilbert_sphere_steady g g₀).mp hbal]
      _ = (1 / 2 : ℝ) * |c| * Real.sqrt S_dir * ‖ψ‖ := by rw [hg₀_norm]; ring
  have hquot : |@inner ℝ E _ g ψ / @inner ℝ E _ g₀ ψ - 1 / 2| ≤ Real.sqrt (S_dir / S₁) / 2 := by
    have heq : @inner ℝ E _ g ψ / @inner ℝ E _ g₀ ψ - 1 / 2 =
        (@inner ℝ E _ g ψ - (1 / 2 : ℝ) * @inner ℝ E _ g₀ ψ) / @inner ℝ E _ g₀ ψ := by
      field_simp [hden_ne]
    rw [heq, abs_div, div_le_iff₀ hden_pos, hinner, Real.sqrt_div (le_trans (le_of_lt hS₁) hSdir)]
    calc |@inner ℝ E _ g ψ - (1 / 2 : ℝ) * @inner ℝ E _ g₀ ψ|
        ≤ (1 / 2 : ℝ) * |c| * Real.sqrt S_dir * ‖ψ‖ := hdev
      _ = Real.sqrt S_dir / Real.sqrt S₁ / 2 * (|c| * Real.sqrt S₁ * ‖ψ‖) := by
          have hsq1 : Real.sqrt S₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS₁)
          field_simp [hsq1]
  have habs := abs_le.mp hquot
  constructor <;> linarith

/-- Theorem 5(D) (Chemical Dirichlet-energy ratio and uniform-mobility sphere bound): Given reciprocity, D > 0, g != 0, positive-definite R_ns, proves Phi_ns/Phi_sol <= D^-1 * symmMaxEig(R^-1/2 G_psi R^-1/2) and, for the sphere, mu0*M^2/(D*a^2) assuming the stated resistance and our explicit sphere Gram formula. -/
theorem thm5D_chemical_dirichlet_ratio
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : ℝ} (hD : 0 < D) (g : E) (hg : g ≠ 0) (ψ : Fin 3 → E)
    (R_ns : Matrix (Fin 3) (Fin 3) ℝ) (hR : R_ns.PosDef) (U : Fin 3 → ℝ)
    (hrec : ∀ j : Fin 3, (R_ns.mulVec U) j = -@inner ℝ E _ g (ψ j)) :
    let Φ_ns := quadForm R_ns U
    let Φ_sol := D * ‖g‖ ^ 2
    let G_psi := gramMatrix ψ
    let R_inv_sqrt := symmInvSqrt R_ns
    Φ_ns / Φ_sol ≤ D⁻¹ * symmMaxEig (R_inv_sqrt * G_psi * R_inv_sqrt) ∧
    (∀ μ₀ a M : ℝ, 0 < μ₀ → 0 < a →
      R_ns = (6 * Real.pi * μ₀ * a) • (1 : Matrix (Fin 3) (Fin 3) ℝ) →
      G_psi = (6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a) • (1 : Matrix (Fin 3) (Fin 3) ℝ) →
      Φ_ns / Φ_sol ≤ μ₀ * M ^ 2 / (D * a ^ 2)) := by
  dsimp only
  set S := symmInvSqrt R_ns
  set G := gramMatrix ψ
  have hS := symmInvSqrt_mul_posDef hR
  have hSt : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.1.eq
  have hRt : R_nsᵀ = R_ns := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have hG_psd : G.PosSemidef := gramMatrix_posSemidef ψ
  have hGt : Gᵀ = G := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG_psd.isHermitian.eq
  have hSGS_herm : (S * G * S).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul, hSt, hGt, Matrix.mul_assoc]
  let y : Fin 3 → ℝ := (R_ns * S).mulVec U
  have hU_eq : U = S.mulVec y := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hS.2.1, Matrix.one_mulVec]
  have hΦ_eq : quadForm R_ns U = dotProduct y y := by
    rw [hU_eq]
    simp only [quadForm]
    calc (S.mulVec y) ⬝ᵥ (R_ns.mulVec (S.mulVec y))
        = dotProduct (Sᵀ.mulVec (R_ns.mulVec (S.mulVec y))) y := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
      _ = dotProduct y ((S * R_ns * S).mulVec y) := by
            rw [dotProduct_comm, hSt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct y y := by rw [hS.2.1, Matrix.one_mulVec]
  have hqG_eq : quadForm G U = quadForm (S * G * S) y := by
    rw [hU_eq]
    simp only [quadForm]
    calc (S.mulVec y) ⬝ᵥ (G.mulVec (S.mulVec y))
        = dotProduct (Sᵀ.mulVec (G.mulVec (S.mulVec y))) y := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
      _ = dotProduct y ((S * G * S).mulVec y) := by
            rw [dotProduct_comm, hSt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hdot_rec : quadForm R_ns U = -@inner ℝ E _ g (∑ j : Fin 3, U j • ψ j) := by
    rw [inner_sum]
    simp only [quadForm, dotProduct, inner_smul_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hrec j]; ring
  have hyy_nn : 0 ≤ dotProduct y y := Finset.sum_nonneg fun j _ => mul_self_nonneg (y j)
  have hcs : dotProduct y y ≤ ‖g‖ * Real.sqrt (quadForm (S * G * S) y) := by
    rw [← hΦ_eq, ← hqG_eq, quadForm_gramMatrix, Real.sqrt_sq (norm_nonneg _)]
    calc quadForm R_ns U ≤ |quadForm R_ns U| := le_abs_self _
      _ = |@inner ℝ E _ g (∑ j : Fin 3, U j • ψ j)| := by rw [hdot_rec, abs_neg]
      _ ≤ ‖g‖ * ‖∑ j : Fin 3, U j • ψ j‖ := abs_real_inner_le_norm _ _
  have hlam_bound : quadForm (S * G * S) y ≤ symmMaxEig (S * G * S) * dotProduct y y :=
    quadForm_le_symmMaxEig hSGS_herm y
  have hlam_nn : 0 ≤ symmMaxEig (S * G * S) := by
    let e0 : Fin 3 → ℝ := Pi.single 0 1
    have h0 : 0 ≤ quadForm (S * G * S) e0 := by
      have hq : quadForm (S * G * S) e0 = quadForm G (S.mulVec e0) := by
        simp only [quadForm]
        calc e0 ⬝ᵥ ((S * G * S).mulVec e0)
            = dotProduct (Sᵀ.mulVec e0) (G.mulVec (S.mulVec e0)) := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                  Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
          _ = (S.mulVec e0) ⬝ᵥ (G.mulVec (S.mulVec e0)) := by rw [hSt]
      rw [hq, quadForm_gramMatrix]; positivity
    have h1 := quadForm_le_symmMaxEig hSGS_herm e0
    have he0 : dotProduct e0 e0 = 1 := by simp [e0]
    rw [he0, mul_one] at h1
    linarith
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hmain : quadForm R_ns U / (D * ‖g‖ ^ 2) ≤ D⁻¹ * symmMaxEig (S * G * S) := by
    rw [hΦ_eq]
    have hnum_le : dotProduct y y ≤ ‖g‖ ^ 2 * symmMaxEig (S * G * S) := by
      have hsq : (dotProduct y y) ^ 2 ≤ ‖g‖ ^ 2 * (symmMaxEig (S * G * S) * dotProduct y y) := by
        calc (dotProduct y y) ^ 2
            ≤ (‖g‖ * Real.sqrt (quadForm (S * G * S) y)) ^ 2 := pow_le_pow_left₀ hyy_nn hcs 2
          _ = ‖g‖ ^ 2 * (Real.sqrt (quadForm (S * G * S) y)) ^ 2 := mul_pow _ _ _
          _ = ‖g‖ ^ 2 * quadForm (S * G * S) y := by
              rw [Real.sq_sqrt (by rw [← hqG_eq, quadForm_gramMatrix]; positivity)]
          _ ≤ ‖g‖ ^ 2 * (symmMaxEig (S * G * S) * dotProduct y y) :=
              mul_le_mul_of_nonneg_left hlam_bound (sq_nonneg _)
      rcases eq_or_lt_of_le hyy_nn with h0 | hpos
      · rw [← h0]; positivity
      · nlinarith
    rw [div_le_iff₀ (mul_pos hD hg_pos)]
    calc dotProduct y y ≤ ‖g‖ ^ 2 * symmMaxEig (S * G * S) := hnum_le
      _ = D⁻¹ * symmMaxEig (S * G * S) * (D * ‖g‖ ^ 2) := by field_simp [ne_of_gt hD]
  refine ⟨hmain, ?_⟩
  intro μ₀ a M hμ₀ ha hR_eq hG_eq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc1 : 0 < 6 * Real.pi * μ₀ * a := by positivity
  -- Compute S * G * S = (μ₀ * M^2 / a^2) • 1 directly from S * S = R_ns⁻¹!
  have hSGS_eq : S * G * S = (μ₀ * M ^ 2 / a ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have hRinv : R_ns⁻¹ = (6 * Real.pi * μ₀ * a)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [hR_eq]
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ (ne_of_gt hc1), one_smul]
    rw [hG_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS.2.2, hRinv, smul_smul]
    congr 1
    field_simp [ne_of_gt hpi, ne_of_gt hμ₀, ne_of_gt ha]
  -- All eigenvalues of k • 1 equal k, so symmMaxEig (k • 1) = k
  have hmax_eq : symmMaxEig (S * G * S) = μ₀ * M ^ 2 / a ^ 2 := by
    rw [hSGS_eq]
    set k := μ₀ * M ^ 2 / a ^ 2
    have hk_herm : (k • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
    simp only [symmMaxEig, hk_herm, ↓reduceDIte]
    have heig : ∀ i : Fin 3, hk_herm.eigenvalues i = k := by
      intro i
      have h1 := hk_herm.eigenvalues_eq i
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        RCLike.re_to_real] at h1
      have hnorm : dotProduct (star ⇑(hk_herm.eigenvectorBasis i)) ⇑(hk_herm.eigenvectorBasis i) = 1 := by
        have horth := hk_herm.eigenvectorBasis.orthonormal.1 i
        have hinner : @inner ℝ (EuclideanSpace ℝ (Fin 3)) _
            (hk_herm.eigenvectorBasis i) (hk_herm.eigenvectorBasis i) = 1 := by
          rw [real_inner_self_eq_norm_sq, horth, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
        simpa [dotProduct_comm] using hinner
      rw [hnorm, mul_one] at h1
      exact h1
    simp_rw [heig]
    exact Finset.sup'_const Finset.univ_nonempty k
  calc quadForm R_ns U / (D * ‖g‖ ^ 2)
      ≤ D⁻¹ * symmMaxEig (S * G * S) := hmain
    _ = D⁻¹ * (μ₀ * M ^ 2 / a ^ 2) := by rw [hmax_eq]
    _ = μ₀ * M ^ 2 / (D * a ^ 2) := by field_simp [ne_of_gt hD, ne_of_gt ha]

end StokesianActiveLaws
