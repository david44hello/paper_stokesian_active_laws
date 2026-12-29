-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import StokesianActiveLaws.Defs
public import StokesianActiveLaws.LinearAlgebraHelpers
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace StokesianActiveLaws

open scoped RealInnerProductSpace Topology
open MeasureTheory Filter

/-!
# Theorem 5 (Part D, Global Nonlinear Stability Components):
Unbounded Radial Riesz ODEs, Strict Monotonicity in `ℓ ≥ 2`,
Scalar Energy Decay, and Bounded-Shell `ℓ = 1` Asymptotic & Exponential Bound

Partial formalization of Theorem 5(D) of v1; see `CLAIM_MAP.tsv` and each
theorem's doc comment for exact scope and hypotheses.
-/

private lemma integral_Ioi_one_zpow_neg {m : ℕ} (hm : 2 ≤ m) :
    (∫ ρ in Set.Ioi (1 : ℝ), ρ ^ (-(m : ℤ))) = 1 / ((m : ℝ) - 1) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm_sub : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hm1)
  have h1m_ne : (1 : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_lt hm1)
  let F : ℝ → ℝ := fun ρ => ρ ^ (1 - (m : ℤ)) / (1 - (m : ℝ))
  have hderiv : ∀ ρ ∈ Set.Ici (1 : ℝ), HasDerivAt F (ρ ^ (-(m : ℤ))) ρ := by
    intro ρ hρ
    have hρ_pos : (0 : ℝ) < ρ := lt_of_lt_of_le zero_lt_one hρ
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
    have hzp := (hasDerivAt_zpow (1 - (m : ℤ)) ρ (Or.inl hρ_ne)).div_const (1 - (m : ℝ))
    convert hzp using 1
    have hcast : ((1 - (m : ℤ) : ℤ) : ℝ) = 1 - (m : ℝ) := by push_cast; ring
    have hexp : (1 - (m : ℤ)) - 1 = -(m : ℤ) := by omega
    rw [hcast, hexp]
    field_simp [h1m_ne]
  have hnonneg : ∀ ρ ∈ Set.Ioi (1 : ℝ), 0 ≤ ρ ^ (-(m : ℤ)) := fun ρ hρ => by
    have : 0 < ρ := lt_trans zero_lt_one hρ
    positivity
  have htend : Tendsto F atTop (𝓝 0) := by
    have hexp : (1 : ℤ) - (m : ℤ) = -((m - 1 : ℕ) : ℤ) := by omega
    have hm1_pos : 0 < m - 1 := by omega
    have hpow : Tendsto (fun ρ : ℝ => ρ ^ (m - 1)) atTop atTop :=
      tendsto_pow_atTop (Nat.ne_of_gt hm1_pos)
    have hinv : Tendsto (fun ρ : ℝ => (ρ ^ (m - 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow
    have hdiv : Tendsto (fun ρ : ℝ => (ρ ^ (m - 1))⁻¹ / (1 - (m : ℝ))) atTop (𝓝 0) := by
      simpa using hinv.div_const (1 - (m : ℝ))
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ _
    simp only [F, hexp, zpow_neg, zpow_natCast]
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [hint]
  simp only [F, one_zpow]
  field_simp [hm_sub, h1m_ne]
  ring

private lemma integrableOn_Ioi_one_zpow_neg {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (fun ρ : ℝ => ρ ^ (-(m : ℤ))) (Set.Ioi (1 : ℝ)) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have h1m_ne : (1 : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_lt hm1)
  let F : ℝ → ℝ := fun ρ => ρ ^ (1 - (m : ℤ)) / (1 - (m : ℝ))
  have hderiv : ∀ ρ ∈ Set.Ici (1 : ℝ), HasDerivAt F (ρ ^ (-(m : ℤ))) ρ := by
    intro ρ hρ
    have hρ_ne : ρ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hρ)
    have hzp := (hasDerivAt_zpow (1 - (m : ℤ)) ρ (Or.inl hρ_ne)).div_const (1 - (m : ℝ))
    convert hzp using 1
    have hcast : ((1 - (m : ℤ) : ℤ) : ℝ) = 1 - (m : ℝ) := by push_cast; ring
    have hexp : (1 - (m : ℤ)) - 1 = -(m : ℤ) := by omega
    rw [hcast, hexp]
    field_simp [h1m_ne]
  have hnonneg : ∀ ρ ∈ Set.Ioi (1 : ℝ), 0 ≤ ρ ^ (-(m : ℤ)) := fun ρ hρ => by
    have : 0 < ρ := lt_trans zero_lt_one hρ
    positivity
  have htend : Tendsto F atTop (𝓝 0) := by
    have hexp : (1 : ℤ) - (m : ℤ) = -((m - 1 : ℕ) : ℤ) := by omega
    have hpow : Tendsto (fun ρ : ℝ => ρ ^ (m - 1)) atTop atTop :=
      tendsto_pow_atTop (by omega)
    have hdiv : Tendsto (fun ρ : ℝ => (ρ ^ (m - 1))⁻¹ / (1 - (m : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hpow).div_const (1 - (m : ℝ))
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ _
    simp only [F, hexp, zpow_neg, zpow_natCast]
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend

/-- Theorem 5(D) (Unbounded radial Riesz Sturm-Liouville ODEs and improper integrals for l >= 2): Unconditional verification for all integers l >= 2 of radial Riesz ODEs, boundary values at rho = 1, exact improper integral int_1^infty phi_f * f, and closed-form peGlobInf l. -/
theorem thm5D_unbounded_radial_riesz_ode_and_integrals (l : ℕ) (hl : 2 ≤ l) :
    let φ₀ := rieszPhi0Inf l
    let φf := rieszPhifInf l
    let f := stokesRadialKernel l
    (∀ ρ : ℝ, 1 < ρ →
      -deriv (fun r => r ^ 2 * deriv φ₀ r) ρ + (l : ℝ) * ((l : ℝ) + 1) * φ₀ ρ = 0 ∧
      -deriv (fun r => r ^ 2 * deriv φf r) ρ + (l : ℝ) * ((l : ℝ) + 1) * φf ρ = f ρ) ∧
    (-deriv φ₀ 1 = 1) ∧
    (deriv φf 1 = 0) ∧
    (φ₀ 1 = 1 / ((l : ℝ) + 1)) ∧
    (φf 1 = 1 / (4 * ((l : ℝ) + 1))) ∧
    ((1 / ((l : ℝ) + 1)) * (∫ ρ in Set.Ioi (1 : ℝ), φf ρ * f ρ) =
      stabilityX (l : ℝ) / (16 * ((l : ℝ) + 1) ^ 2)) ∧
    (2 / (φf 1 + Real.sqrt (φ₀ 1 * ∫ ρ in Set.Ioi (1 : ℝ), φf ρ * f ρ)) =
      peGlobInf (l : ℝ)) := by
  dsimp only
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by linarith
  have hl1_ne : (l : ℝ) + 1 ≠ 0 := ne_of_gt hl1_pos
  have h2lm1 : (0 : ℝ) < 2 * (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  have h2lp1 : (0 : ℝ) < 2 * (l : ℝ) + 1 := by linarith
  have h2lp3 : (0 : ℝ) < 2 * (l : ℝ) + 3 := by linarith
  -- Derivatives of φ₀ and φf on (0, ∞)
  have hφ₀_deriv : ∀ r : ℝ, 0 < r → HasDerivAt (rieszPhi0Inf l) (-r ^ (-(l : ℤ) - 2)) r := by
    intro r hr
    have hrne : r ≠ 0 := ne_of_gt hr
    have hd := (hasDerivAt_zpow (-(l : ℤ) - 1) r (Or.inl hrne)).div_const ((l : ℝ) + 1)
    unfold rieszPhi0Inf
    convert hd using 1
    have hcast : ((-(l : ℤ) - 1 : ℤ) : ℝ) = -((l : ℝ) + 1) := by push_cast; ring
    have hexp : (-(l : ℤ) - 1) - 1 = -(l : ℤ) - 2 := by omega
    rw [hcast, hexp]
    field_simp [hl1_ne]
  have hφf_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt (rieszPhifInf l)
        (-((l : ℝ) * ((l : ℝ) + 1) / 4) * r ^ (-(l : ℤ) - 1)
          + ((l : ℝ) * (2 * (l : ℝ) + 3) / 4) * r ^ (-(l : ℤ) - 2)
          - ((l : ℝ) * ((l : ℝ) + 2) / 4) * r ^ (-(l : ℤ) - 3)) r := by
    intro r hr
    have hrne : r ≠ 0 := ne_of_gt hr
    have hd1 := (hasDerivAt_zpow (-(l : ℤ)) r (Or.inl hrne)).const_mul (((l : ℝ) + 1) / 4)
    have hd2 := (hasDerivAt_zpow (-(l : ℤ) - 1) r (Or.inl hrne)).const_mul
      ((l : ℝ) * (2 * (l : ℝ) + 3) / (4 * ((l : ℝ) + 1)))
    have hd3 := (hasDerivAt_zpow (-(l : ℤ) - 2) r (Or.inl hrne)).const_mul ((l : ℝ) / 4)
    have hcomb := (hd1.sub hd2).add hd3
    unfold rieszPhifInf
    convert hcomb using 1
    have hc1 : ((-(l : ℤ) : ℤ) : ℝ) = -(l : ℝ) := by push_cast; ring
    have hc2 : ((-(l : ℤ) - 1 : ℤ) : ℝ) = -((l : ℝ) + 1) := by push_cast; ring
    have hc3 : ((-(l : ℤ) - 2 : ℤ) : ℝ) = -((l : ℝ) + 2) := by push_cast; ring
    have he2 : (-(l : ℤ) - 1) - 1 = -(l : ℤ) - 2 := by omega
    have he3 : (-(l : ℤ) - 2) - 1 = -(l : ℤ) - 3 := by omega
    rw [hc1, hc2, hc3, he2, he3]
    field_simp [hl1_ne]
    ring
  have hφ₀_val1 : rieszPhi0Inf l 1 = 1 / ((l : ℝ) + 1) := by
    simp [rieszPhi0Inf]
  have hφf_val1 : rieszPhifInf l 1 = 1 / (4 * ((l : ℝ) + 1)) := by
    simp only [rieszPhifInf, one_zpow, mul_one]
    field_simp [hl1_ne]
    ring
  have hint_eq : (1 / ((l : ℝ) + 1)) * (∫ ρ in Set.Ioi (1 : ℝ), rieszPhifInf l ρ * stokesRadialKernel l ρ) =
      stabilityX (l : ℝ) / (16 * ((l : ℝ) + 1) ^ 2) := by
    let c0 : ℝ := ((l : ℝ) + 1) / 4 * ((l : ℝ) * ((l : ℝ) + 1) / 2)
    let c1 : ℝ := -((l : ℝ) * (2 * (l : ℝ) + 3) / (4 * ((l : ℝ) + 1))) * ((l : ℝ) * ((l : ℝ) + 1) / 2)
    let c2 : ℝ := ((l : ℝ) / 4 - ((l : ℝ) + 1) / 4) * ((l : ℝ) * ((l : ℝ) + 1) / 2)
    let c3 : ℝ := ((l : ℝ) * (2 * (l : ℝ) + 3) / (4 * ((l : ℝ) + 1))) * ((l : ℝ) * ((l : ℝ) + 1) / 2)
    let c4 : ℝ := -((l : ℝ) / 4) * ((l : ℝ) * ((l : ℝ) + 1) / 2)
    have hfun_eq : Set.EqOn (fun ρ : ℝ => rieszPhifInf l ρ * stokesRadialKernel l ρ)
        (fun ρ : ℝ =>
          c0 * ρ ^ (-((2 * l : ℕ) : ℤ)) +
          c1 * ρ ^ (-((2 * l + 1 : ℕ) : ℤ)) +
          c2 * ρ ^ (-((2 * l + 2 : ℕ) : ℤ)) +
          c3 * ρ ^ (-((2 * l + 3 : ℕ) : ℤ)) +
          c4 * ρ ^ (-((2 * l + 4 : ℕ) : ℤ))) (Set.Ioi (1 : ℝ)) := by
      intro ρ hρ
      have hρne : ρ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hρ)
      simp only [rieszPhifInf, stokesRadialKernel, c0, c1, c2, c3, c4]
      have hz0 : ρ ^ (-(l : ℤ)) * ρ ^ (-(l : ℤ)) = ρ ^ (-((2 * l : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hρne]; congr 1; omega
      have hz1 : ρ ^ (-(l : ℤ) - 1) * ρ ^ (-(l : ℤ)) = ρ ^ (-((2 * l + 1 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hρne]; congr 1; omega
      have hz2a : ρ ^ (-(l : ℤ) - 2) * ρ ^ (-(l : ℤ)) = ρ ^ (-((2 * l + 2 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hρne]; congr 1; omega
      have hz2b : ρ ^ (-(l : ℤ)) * ρ ^ (-(l : ℤ) - 2) = ρ ^ (-((2 * l + 2 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hρne]; congr 1; omega
      have hz3 : ρ ^ (-(l : ℤ) - 1) * ρ ^ (-(l : ℤ) - 2) = ρ ^ (-((2 * l + 3 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hρne]; congr 1; omega
      have hz4 : ρ ^ (-(l : ℤ) - 2) * ρ ^ (-(l : ℤ) - 2) = ρ ^ (-((2 * l + 4 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hρne]; congr 1; omega
      linear_combination
        ((l : ℝ) + 1) / 4 * ((l : ℝ) * ((l : ℝ) + 1) / 2) * hz0
        - ((l : ℝ) * (2 * (l : ℝ) + 3) / (4 * ((l : ℝ) + 1))) * ((l : ℝ) * ((l : ℝ) + 1) / 2) * hz1
        + ((l : ℝ) / 4) * ((l : ℝ) * ((l : ℝ) + 1) / 2) * hz2a
        - ((l : ℝ) + 1) / 4 * ((l : ℝ) * ((l : ℝ) + 1) / 2) * hz2b
        + ((l : ℝ) * (2 * (l : ℝ) + 3) / (4 * ((l : ℝ) + 1))) * ((l : ℝ) * ((l : ℝ) + 1) / 2) * hz3
        - ((l : ℝ) / 4) * ((l : ℝ) * ((l : ℝ) + 1) / 2) * hz4
    have hi0 := (integrableOn_Ioi_one_zpow_neg (m := 2 * l) (by omega)).const_mul c0
    have hi1 := (integrableOn_Ioi_one_zpow_neg (m := 2 * l + 1) (by omega)).const_mul c1
    have hi2 := (integrableOn_Ioi_one_zpow_neg (m := 2 * l + 2) (by omega)).const_mul c2
    have hi3 := (integrableOn_Ioi_one_zpow_neg (m := 2 * l + 3) (by omega)).const_mul c3
    have hi4 := (integrableOn_Ioi_one_zpow_neg (m := 2 * l + 4) (by omega)).const_mul c4
    rw [setIntegral_congr_fun measurableSet_Ioi hfun_eq]
    have hadd : ∀ (f g : ℝ → ℝ), IntegrableOn f (Set.Ioi (1 : ℝ)) → IntegrableOn g (Set.Ioi (1 : ℝ)) →
        (∫ x in Set.Ioi (1 : ℝ), (f x + g x)) = (∫ x in Set.Ioi (1 : ℝ), f x) + ∫ x in Set.Ioi (1 : ℝ), g x :=
      fun _ _ hf hg => integral_add hf hg
    have hi01 : IntegrableOn (fun x : ℝ => c0 * x ^ (-((2 * l : ℕ) : ℤ)) + c1 * x ^ (-((2 * l + 1 : ℕ) : ℤ))) (Set.Ioi (1 : ℝ)) := hi0.add hi1
    have hi012 : IntegrableOn (fun x : ℝ => c0 * x ^ (-((2 * l : ℕ) : ℤ)) + c1 * x ^ (-((2 * l + 1 : ℕ) : ℤ)) + c2 * x ^ (-((2 * l + 2 : ℕ) : ℤ))) (Set.Ioi (1 : ℝ)) := hi01.add hi2
    have hi0123 : IntegrableOn (fun x : ℝ => c0 * x ^ (-((2 * l : ℕ) : ℤ)) + c1 * x ^ (-((2 * l + 1 : ℕ) : ℤ)) + c2 * x ^ (-((2 * l + 2 : ℕ) : ℤ)) + c3 * x ^ (-((2 * l + 3 : ℕ) : ℤ))) (Set.Ioi (1 : ℝ)) := hi012.add hi3
    rw [hadd _ _ hi0123 hi4, hadd _ _ hi012 hi3, hadd _ _ hi01 hi2, hadd _ _ hi0 hi1]
    simp only [integral_const_mul]
    rw [integral_Ioi_one_zpow_neg (by omega),
        integral_Ioi_one_zpow_neg (by omega),
        integral_Ioi_one_zpow_neg (by omega),
        integral_Ioi_one_zpow_neg (by omega),
        integral_Ioi_one_zpow_neg (by omega)]
    push_cast
    simp only [c0, c1, c2, c3, c4, stabilityX,
      show (2 * (l : ℝ) + 1) - 1 = 2 * (l : ℝ) by ring,
      show (2 * (l : ℝ) + 2) - 1 = 2 * (l : ℝ) + 1 by ring,
      show (2 * (l : ℝ) + 3) - 1 = 2 * (l : ℝ) + 2 by ring,
      show (2 * (l : ℝ) + 4) - 1 = 2 * (l : ℝ) + 3 by ring]
    have halg : ∀ x : ℝ, x ≠ 0 → x + 1 ≠ 0 → 2 * x - 1 ≠ 0 → 2 * x + 1 ≠ 0 →
        2 * x + 2 ≠ 0 → 2 * x + 3 ≠ 0 →
        1 / (x + 1) *
          ((x + 1) / 4 * (x * (x + 1) / 2) * (1 / (2 * x - 1)) +
           -(x * (2 * x + 3) / (4 * (x + 1))) * (x * (x + 1) / 2) * (1 / (2 * x)) +
           (x / 4 - (x + 1) / 4) * (x * (x + 1) / 2) * (1 / (2 * x + 1)) +
           x * (2 * x + 3) / (4 * (x + 1)) * (x * (x + 1) / 2) * (1 / (2 * x + 2)) +
           -(x / 4) * (x * (x + 1) / 2) * (1 / (2 * x + 3))) =
        x * (28 * x ^ 2 + 52 * x + 21) / ((2 * x - 1) * (2 * x + 1) * (2 * x + 3)) /
          (16 * (x + 1) ^ 2) := by
      intro x hx0 hx1 hx2 hx3 hx4 hx5
      set d0 := 2 * x - 1
      set d1 := 2 * x
      set d2 := 2 * x + 1
      set d3 := 2 * x + 2
      set d4 := 2 * x + 3
      set d5 := x + 1
      have hd0 : d0 ≠ 0 := hx2
      have hd1 : d1 ≠ 0 := mul_ne_zero two_ne_zero hx0
      have hd2 : d2 ≠ 0 := hx3
      have hd3 : d3 ≠ 0 := hx4
      have hd4 : d4 ≠ 0 := hx5
      have hd5 : d5 ≠ 0 := hx1
      have hden : 16 * d5 ^ 2 * d0 * d1 * d2 * d3 * d4 ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd5)) hd0) hd1) hd2) hd3) hd4
      apply mul_right_cancel₀ hden
      have hL : (1 / d5 *
          (d5 / 4 * (x * d5 / 2) * (1 / d0) +
           -(x * d4 / (4 * d5)) * (x * d5 / 2) * (1 / d1) +
           (x / 4 - d5 / 4) * (x * d5 / 2) * (1 / d2) +
           x * d4 / (4 * d5) * (x * d5 / 2) * (1 / d3) +
           -(x / 4) * (x * d5 / 2) * (1 / d4))) * (16 * d5 ^ 2 * d0 * d1 * d2 * d3 * d4) =
          2 * x * d5 ^ 3 * d1 * d2 * d3 * d4 -
          2 * x ^ 2 * d4 * d5 * d0 * d2 * d3 * d4 +
          2 * x * (x - d5) * d5 ^ 2 * d0 * d1 * d3 * d4 +
          2 * x ^ 2 * d4 * d5 * d0 * d1 * d2 * d4 -
          2 * x ^ 2 * d5 ^ 2 * d0 * d1 * d2 * d3 := by
        field_simp [hd0, hd1, hd2, hd3, hd4, hd5]; ring
      have hR : (x * (28 * x ^ 2 + 52 * x + 21) / (d0 * d2 * d4) / (16 * d5 ^ 2)) *
          (16 * d5 ^ 2 * d0 * d1 * d2 * d3 * d4) =
          x * (28 * x ^ 2 + 52 * x + 21) * d1 * d3 := by
        field_simp [hd0, hd2, hd4, hd5]
      rw [hL, hR]
      dsimp only [d0, d1, d2, d3, d4, d5]
      ring
    exact halg (l : ℝ) (ne_of_gt hl_pos) hl1_ne (ne_of_gt h2lm1) (ne_of_gt h2lp1)
      (by positivity) (ne_of_gt h2lp3)
  refine ⟨?_, ?_, ?_, hφ₀_val1, hφf_val1, hint_eq, ?_⟩
  · intro ρ hρ
    have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ
    have hρne : ρ ≠ 0 := ne_of_gt hρ_pos
    constructor
    · have hev : (fun r => r ^ 2 * deriv (rieszPhi0Inf l) r) =ᶠ[𝓝 ρ]
          (fun r => -r ^ (-(l : ℤ))) := by
        filter_upwards [eventually_gt_nhds hρ_pos] with r hr
        have hrne : r ≠ 0 := ne_of_gt hr
        rw [(hφ₀_deriv r hr).deriv]
        have : r ^ 2 * r ^ (-(l : ℤ) - 2) = r ^ (-(l : ℤ)) := by
          rw [← zpow_natCast r 2, ← zpow_add₀ hrne]; congr 1; omega
        linear_combination -this
      have hd : HasDerivAt (fun r => -r ^ (-(l : ℤ))) ((l : ℝ) * ρ ^ (-(l : ℤ) - 1)) ρ := by
        have h1 := (hasDerivAt_zpow (-(l : ℤ)) ρ (Or.inl hρne)).neg
        convert h1 using 1
        push_cast; ring
      rw [(hd.congr_of_eventuallyEq hev).deriv]
      simp only [rieszPhi0Inf]
      field_simp [hl1_ne]
      ring
    · have hev : (fun r => r ^ 2 * deriv (rieszPhifInf l) r) =ᶠ[𝓝 ρ]
          (fun r =>
            -((l : ℝ) * ((l : ℝ) + 1) / 4) * r ^ (-(l : ℤ) + 1)
            + ((l : ℝ) * (2 * (l : ℝ) + 3) / 4) * r ^ (-(l : ℤ))
            - ((l : ℝ) * ((l : ℝ) + 2) / 4) * r ^ (-(l : ℤ) - 1)) := by
        filter_upwards [eventually_gt_nhds hρ_pos] with r hr
        have hrne : r ≠ 0 := ne_of_gt hr
        rw [(hφf_deriv r hr).deriv]
        have ha : r ^ 2 * r ^ (-(l : ℤ) - 1) = r ^ (-(l : ℤ) + 1) := by
          rw [← zpow_natCast r 2, ← zpow_add₀ hrne]; congr 1; omega
        have hb : r ^ 2 * r ^ (-(l : ℤ) - 2) = r ^ (-(l : ℤ)) := by
          rw [← zpow_natCast r 2, ← zpow_add₀ hrne]; congr 1; omega
        have hc : r ^ 2 * r ^ (-(l : ℤ) - 3) = r ^ (-(l : ℤ) - 1) := by
          rw [← zpow_natCast r 2, ← zpow_add₀ hrne]; congr 1; omega
        linear_combination
          -((l : ℝ) * ((l : ℝ) + 1) / 4) * ha
          + ((l : ℝ) * (2 * (l : ℝ) + 3) / 4) * hb
          - ((l : ℝ) * ((l : ℝ) + 2) / 4) * hc
      have hd1 := (hasDerivAt_zpow (-(l : ℤ) + 1) ρ (Or.inl hρne)).const_mul
        (-((l : ℝ) * ((l : ℝ) + 1) / 4))
      have hd2 := (hasDerivAt_zpow (-(l : ℤ)) ρ (Or.inl hρne)).const_mul
        ((l : ℝ) * (2 * (l : ℝ) + 3) / 4)
      have hd3 := (hasDerivAt_zpow (-(l : ℤ) - 1) ρ (Or.inl hρne)).const_mul
        ((l : ℝ) * ((l : ℝ) + 2) / 4)
      have hd := (hd1.add hd2).sub hd3
      rw [(hd.congr_of_eventuallyEq hev).deriv]
      have he1 : (-(l : ℤ) + 1) - 1 = -(l : ℤ) := by omega
      have he3 : (-(l : ℤ) - 1) - 1 = -(l : ℤ) - 2 := by omega
      have hc1 : ((-(l : ℤ) + 1 : ℤ) : ℝ) = -(l : ℝ) + 1 := by push_cast; ring
      have hc2 : ((-(l : ℤ) : ℤ) : ℝ) = -(l : ℝ) := by push_cast; ring
      have hc3 : ((-(l : ℤ) - 1 : ℤ) : ℝ) = -(l : ℝ) - 1 := by push_cast; ring
      rw [he1, he3, hc1, hc2, hc3]
      simp only [rieszPhifInf, stokesRadialKernel]
      field_simp [hl1_ne]
      ring
  · rw [(hφ₀_deriv 1 zero_lt_one).deriv]; simp
  · rw [(hφf_deriv 1 zero_lt_one).deriv]; simp; ring
  · rw [hφf_val1, hφ₀_val1, hint_eq]
    have hX_nn : 0 ≤ stabilityX (l : ℝ) := by
      unfold stabilityX; positivity
    have hsq : Real.sqrt (stabilityX (l : ℝ) / (16 * ((l : ℝ) + 1) ^ 2)) =
        Real.sqrt (stabilityX (l : ℝ)) / (4 * ((l : ℝ) + 1)) := by
      rw [Real.sqrt_div hX_nn]
      have h16 : (16 : ℝ) * ((l : ℝ) + 1) ^ 2 = (4 * ((l : ℝ) + 1)) ^ 2 := by ring
      rw [h16, Real.sqrt_sq (by positivity)]
    rw [hsq]
    unfold peGlobInf
    have hden_ne : 1 + Real.sqrt (stabilityX (l : ℝ)) ≠ 0 := by positivity
    field_simp [hl1_ne, hden_ne]
    ring

/-- Theorem 5(D) (Strict monotonicity of unbounded stability thresholds and exact l=2 minima): Unconditional proof of stabilityX > 1, deriv stabilityX < 0 on [2, infty), strict monotonicity of peGlobInf and |peGlobNegInf|, exact l=2 signed closed forms peGlobInf 2 = (8*sqrt(5530) - 280)/41 and peGlobNegInf 2 = -(8*sqrt(5530) + 280)/41 (magnitudes (8*sqrt(5530) +- 280)/41), and numerical brackets (7.68077, 7.68078) and (-21.34, -21.339). -/
theorem thm5D_pe_glob_strict_mono_and_l2_minima :
    (∀ l : ℝ, 2 ≤ l → 1 < stabilityX l ∧ deriv stabilityX l < 0) ∧
    StrictMonoOn peGlobInf (Set.Ici (2 : ℝ)) ∧
    StrictMonoOn (fun l => |peGlobNegInf l|) (Set.Ici (2 : ℝ)) ∧
    peGlobInf 2 = (8 * Real.sqrt 5530 - 280) / 41 ∧
    peGlobNegInf 2 = -((8 * Real.sqrt 5530 + 280) / 41) ∧
    (7.68077 : ℝ) < peGlobInf 2 ∧ peGlobInf 2 < (7.68078 : ℝ) ∧
    (-(21.34 : ℝ) < peGlobNegInf 2 ∧ peGlobNegInf 2 < -(21.339 : ℝ)) := by
  have hX_prop : ∀ l : ℝ, 2 ≤ l → 1 < stabilityX l ∧ deriv stabilityX l < 0 := by
    intro l hl
    have hd1 : 0 < 2 * l - 1 := by linarith
    have hd2 : 0 < 2 * l + 1 := by linarith
    have hd3 : 0 < 2 * l + 3 := by linarith
    have hden : 0 < (2 * l - 1) * (2 * l + 1) * (2 * l + 3) := by positivity
    constructor
    · unfold stabilityX
      rw [one_lt_div hden]
      nlinarith
    · have hnum : HasDerivAt (fun x : ℝ => x * (28 * x ^ 2 + 52 * x + 21))
          (84 * l ^ 2 + 104 * l + 21) l := by
        have h1 : HasDerivAt (fun x : ℝ => 28 * x ^ 2 + 52 * x + 21) (56 * l + 52) l := by
          have ha : HasDerivAt (fun x : ℝ => 28 * x ^ 2) (28 * (2 * l ^ 1)) l :=
            (hasDerivAt_pow 2 l).const_mul (28 : ℝ)
          have hb : HasDerivAt (fun x : ℝ => 52 * x) (52 * 1) l :=
            (hasDerivAt_id l).const_mul (52 : ℝ)
          have hc : HasDerivAt (fun _ : ℝ => (21 : ℝ)) 0 l := hasDerivAt_const l (21 : ℝ)
          convert (ha.add hb).add hc using 1; ring
        have hprod := (hasDerivAt_id l).mul h1
        have heq : (84 * l ^ 2 + 104 * l + 21) = 1 * (28 * l ^ 2 + 52 * l + 21) + l * (56 * l + 52) := by ring
        rw [heq]; exact hprod
      have hden_d : HasDerivAt (fun x : ℝ => (2 * x - 1) * (2 * x + 1) * (2 * x + 3))
          (24 * l ^ 2 + 24 * l - 2) l := by
        have h1 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 l := by
          simpa using ((hasDerivAt_id l).const_mul 2).sub_const 1
        have h2 : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 l := by
          simpa using ((hasDerivAt_id l).const_mul 2).add_const 1
        have h3 : HasDerivAt (fun x : ℝ => 2 * x + 3) 2 l := by
          simpa using ((hasDerivAt_id l).const_mul 2).add_const 3
        have hprod := (h1.mul h2).mul h3
        have heq : (24 * l ^ 2 + 24 * l - 2) =
            (2 * (2 * l + 1) + (2 * l - 1) * 2) * (2 * l + 3) + (2 * l - 1) * (2 * l + 1) * 2 := by ring
        rw [heq]; exact hprod
      have hdiv : HasDerivAt stabilityX
          (((84 * l ^ 2 + 104 * l + 21) * ((2 * l - 1) * (2 * l + 1) * (2 * l + 3)) -
            l * (28 * l ^ 2 + 52 * l + 21) * (24 * l ^ 2 + 24 * l - 2)) /
            ((2 * l - 1) * (2 * l + 1) * (2 * l + 3)) ^ 2) l := hnum.div hden_d (ne_of_gt hden)
      have hderiv_eq : deriv stabilityX l =
          -(80 * l ^ 4 + 448 * l ^ 3 + 608 * l ^ 2 + 312 * l + 63) /
            ((2 * l - 1) * (2 * l + 1) * (2 * l + 3)) ^ 2 := by
        rw [hdiv.deriv]
        field_simp [ne_of_gt hden]
        ring
      rw [hderiv_eq]
      exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hden)
  have hX_anti : StrictAntiOn stabilityX (Set.Ici (2 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 2) ?_ ?_
    · intro l hl
      have hl2 : 2 ≤ l := hl
      have hd1 : 0 < 2 * l - 1 := by linarith
      have hd2 : 0 < 2 * l + 1 := by linarith
      have hd3 : 0 < 2 * l + 3 := by linarith
      have hden : (2 * l - 1) * (2 * l + 1) * (2 * l + 3) ≠ 0 := by positivity
      exact (ContinuousAt.continuousWithinAt (by
        unfold stabilityX
        fun_prop (disch := assumption)))
    · intro l hl
      exact (hX_prop l (le_of_lt (by simpa [interior_Ici] using hl))).2
  have hpe_mono : StrictMonoOn peGlobInf (Set.Ici (2 : ℝ)) := by
    intro a ha b hb hab
    have hXa : 1 < stabilityX a := (hX_prop a ha).1
    have hXb : 1 < stabilityX b := (hX_prop b hb).1
    have hXlt : stabilityX b < stabilityX a := hX_anti ha hb hab
    have hsqrt_lt : Real.sqrt (stabilityX b) < Real.sqrt (stabilityX a) :=
      Real.sqrt_lt_sqrt (by linarith) hXlt
    unfold peGlobInf
    have hda : 0 < 1 + Real.sqrt (stabilityX a) := by positivity
    have hdb : 0 < 1 + Real.sqrt (stabilityX b) := by positivity
    rw [div_lt_div_iff₀ hda hdb]
    have ha1 : 0 < a + 1 := by linarith [Set.mem_Ici.mp ha]
    nlinarith
  have hpeneg_mono : StrictMonoOn (fun l => |peGlobNegInf l|) (Set.Ici (2 : ℝ)) := by
    intro a ha b hb hab
    have hXa : 1 < stabilityX a := (hX_prop a ha).1
    have hXb : 1 < stabilityX b := (hX_prop b hb).1
    have hXlt : stabilityX b < stabilityX a := hX_anti ha hb hab
    have hsq_a : 1 < Real.sqrt (stabilityX a) := by
      simpa using Real.sqrt_lt_sqrt zero_le_one hXa
    have hsq_b : 1 < Real.sqrt (stabilityX b) := by
      simpa using Real.sqrt_lt_sqrt zero_le_one hXb
    have hsq_lt : Real.sqrt (stabilityX b) < Real.sqrt (stabilityX a) :=
      Real.sqrt_lt_sqrt (by linarith) hXlt
    have hda : 0 < Real.sqrt (stabilityX a) - 1 := sub_pos.mpr hsq_a
    have hdb : 0 < Real.sqrt (stabilityX b) - 1 := sub_pos.mpr hsq_b
    have ha1 : 0 < a + 1 := by linarith [Set.mem_Ici.mp ha]
    have hb1 : 0 < b + 1 := by linarith [Set.mem_Ici.mp hb]
    have ha_pos : 0 < 8 * (a + 1) / (Real.sqrt (stabilityX a) - 1) := div_pos (by linarith) hda
    have hb_pos : 0 < 8 * (b + 1) / (Real.sqrt (stabilityX b) - 1) := div_pos (by linarith) hdb
    simp only [peGlobNegInf, abs_neg, abs_of_pos ha_pos, abs_of_pos hb_pos]
    rw [div_lt_div_iff₀ hda hdb]
    nlinarith
  have hX2 : stabilityX 2 = 158 / 35 := by unfold stabilityX; norm_num
  have hsq5530 : Real.sqrt (158 / 35 : ℝ) = Real.sqrt 5530 / 35 := by
    have h1 : (158 / 35 : ℝ) = 5530 / 35 ^ 2 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hpe2 : peGlobInf 2 = (8 * Real.sqrt 5530 - 280) / 41 := by
    unfold peGlobInf
    rw [hX2, hsq5530]
    have hden : 1 + Real.sqrt 5530 / 35 ≠ 0 := by positivity
    have hsq : (Real.sqrt 5530) ^ 2 = 5530 := Real.sq_sqrt (by norm_num)
    field_simp [hden]
    nlinarith [hsq]
  have hpeneg2 : peGlobNegInf 2 = -((8 * Real.sqrt 5530 + 280) / 41) := by
    unfold peGlobNegInf
    rw [hX2, hsq5530]
    have hsq_gt : 35 < Real.sqrt 5530 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hden : Real.sqrt 5530 / 35 - 1 ≠ 0 := by linarith
    have hsq : (Real.sqrt 5530) ^ 2 = 5530 := Real.sq_sqrt (by norm_num)
    field_simp [hden]
    nlinarith [hsq]
  have h5530_lo : (74.36396 : ℝ) < Real.sqrt 5530 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5530_hi : Real.sqrt 5530 < (74.36398 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨hX_prop, hpe_mono, hpeneg_mono, hpe2, hpeneg2, ?_, ?_, ?_, ?_⟩ <;>
    linarith [hpe2, hpeneg2, h5530_lo, h5530_hi]

/-- Theorem 5(D) (Unbounded L^2-energy decay and exclusion of non-translating shakers): Given D > 0, peGlobNegInf 2 < Pe < peGlobInf 2, E >= 0, continuous G > 0, our perturbation energy balance as pointwise HasDerivAt at every t >= 0, and modal bounds, proves strict decay of scalar energy E, finite-window estimate int_0^T G <= E(0)/(2*D*alpha), and strict nonreturn E(T) != E(0) for every T > 0. This paper's own Section 6 3D spherical-harmonic decomposition, even-parity invariance, and modal radial Riesz bounds are NOT formalized. -/
theorem thm5D_unbounded_l2_decay_and_no_shakers
    {D Pe : ℝ} (hD : 0 < D)
    (hPe_lo : peGlobNegInf 2 < Pe) (hPe_hi : Pe < peGlobInf 2)
    (E G P : ℝ → ℝ)
    (hE_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ E t)
    (hG_pos : ∀ t : ℝ, 0 ≤ t → 0 < G t)
    (hG_cont : ContinuousOn G (Set.Ici 0))
    (hbal : ∀ t : ℝ, 0 ≤ t → HasDerivAt E (-2 * D * (G t - Pe * P t)) t)
    (hmodal : ∀ t : ℝ, 0 ≤ t →
      (peGlobNegInf 2)⁻¹ * G t ≤ P t ∧ P t ≤ (peGlobInf 2)⁻¹ * G t) :
    let α := 1 - max (Pe / peGlobInf 2) (Pe / peGlobNegInf 2)
    0 < α ∧
    (∀ t : ℝ, 0 ≤ t → deriv E t ≤ -2 * D * α * G t ∧ deriv E t < 0) ∧
    StrictAntiOn E (Set.Ici 0) ∧
    (∀ T : ℝ, 0 < T → ∫ t in (0 : ℝ)..T, G t ≤ E 0 / (2 * D * α)) ∧
    (∀ T : ℝ, 0 < T → E T ≠ E 0) := by
  dsimp only
  have hpe2_pos : 0 < peGlobInf 2 := by
    have := thm5D_pe_glob_strict_mono_and_l2_minima.2.2.2.2.2.1; linarith
  have hpeneg2_neg : peGlobNegInf 2 < 0 := by
    have := thm5D_pe_glob_strict_mono_and_l2_minima.2.2.2.2.2.2.2.2; linarith
  have h1 : Pe / peGlobInf 2 < 1 := (div_lt_one hpe2_pos).mpr hPe_hi
  have h2 : Pe / peGlobNegInf 2 < 1 := (div_lt_one_of_neg hpeneg2_neg).mpr hPe_lo
  set α := 1 - max (Pe / peGlobInf 2) (Pe / peGlobNegInf 2) with hα_def
  have hα_pos : 0 < α := by
    rw [hα_def, sub_pos, max_lt_iff]
    exact ⟨h1, h2⟩
  have hderiv_bound : ∀ t : ℝ, 0 ≤ t → deriv E t ≤ -2 * D * α * G t ∧ deriv E t < 0 := by
    intro t ht
    rw [(hbal t ht).deriv]
    have hGt := hG_pos t ht
    have hPeP : Pe * P t ≤ (1 - α) * G t := by
      have hmax1 : Pe / peGlobInf 2 ≤ 1 - α := by
        rw [hα_def, sub_sub_cancel]; exact le_max_left _ _
      have hmax2 : Pe / peGlobNegInf 2 ≤ 1 - α := by
        rw [hα_def, sub_sub_cancel]; exact le_max_right _ _
      by_cases hPe0 : 0 ≤ Pe
      · calc Pe * P t ≤ Pe * ((peGlobInf 2)⁻¹ * G t) :=
            mul_le_mul_of_nonneg_left (hmodal t ht).2 hPe0
          _ = (Pe / peGlobInf 2) * G t := by ring
          _ ≤ (1 - α) * G t := mul_le_mul_of_nonneg_right hmax1 (le_of_lt hGt)
      · push Not at hPe0
        calc Pe * P t ≤ Pe * ((peGlobNegInf 2)⁻¹ * G t) :=
            mul_le_mul_of_nonpos_left (hmodal t ht).1 (le_of_lt hPe0)
          _ = (Pe / peGlobNegInf 2) * G t := by ring
          _ ≤ (1 - α) * G t := mul_le_mul_of_nonneg_right hmax2 (le_of_lt hGt)
    have hle : -2 * D * (G t - Pe * P t) ≤ -2 * D * α * G t := by nlinarith
    have hneg : -2 * D * α * G t < 0 := by
      have : 0 < 2 * D * α * G t := by positivity
      linarith
    exact ⟨hle, lt_of_le_of_lt hle hneg⟩
  have hE_cont : ContinuousOn E (Set.Ici 0) := fun t ht =>
    (hbal t ht).continuousAt.continuousWithinAt
  have hE_anti : StrictAntiOn E (Set.Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hE_cont (fun t ht =>
      (hderiv_bound t (le_of_lt (by simpa [interior_Ici] using ht))).2)
  refine ⟨hα_pos, hderiv_bound, hE_anti, ?_, ?_⟩
  · intro T hT
    let H : ℝ → ℝ := fun t => E t + 2 * D * α * ∫ s in (0 : ℝ)..t, G s
    have hG_int_T : ∀ t ∈ Set.Icc (0 : ℝ) T, IntervalIntegrable G volume 0 t := fun t ht =>
      (hG_cont.mono (fun x hx => by
        rw [Set.uIcc_of_le ht.1] at hx
        exact hx.1)).intervalIntegrable
    have hI_cont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, G s) (Set.Icc (0 : ℝ) T) := by
      have hGi : IntegrableOn G (Set.uIcc (0 : ℝ) T) volume :=
        (hG_cont.mono (fun x hx => by
          rw [Set.uIcc_of_le (le_of_lt hT)] at hx; exact hx.1)).integrableOn_compact isCompact_uIcc
      have hloc := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (f := G)
        (μ := volume) hGi
      rwa [Set.uIcc_of_le (le_of_lt hT)] at hloc
    have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) T) :=
      (hE_cont.mono (fun x (hx : x ∈ Set.Icc (0 : ℝ) T) => hx.1)).add (hI_cont.const_mul (2 * D * α))
    have hH_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
        HasDerivAt H (deriv E t + 2 * D * α * G t) t := by
      intro t ht
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have hE_d : HasDerivAt E (deriv E t) t := by
        rw [(hbal t ht0).deriv]; exact hbal t ht0
      have hG_at : ContinuousAt G t :=
        hG_cont.continuousAt (Ici_mem_nhds ht.1)
      have hG_sm : StronglyMeasurableAtFilter G (𝓝 t) volume :=
        (hG_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht.1
      have hI_d : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, G s) (G t) t :=
        intervalIntegral.integral_hasDerivAt_right (hG_int_T t ⟨ht0, le_of_lt ht.2⟩)
          hG_sm hG_at
      exact hE_d.add (hI_d.const_mul (2 * D * α))
    have hH_anti : AntitoneOn H (Set.Icc (0 : ℝ) T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hH_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hH_deriv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hH_deriv t ht).deriv]
        linarith [(hderiv_bound t (le_of_lt ht.1)).1]
    have hle : H T ≤ H 0 :=
      hH_anti (Set.left_mem_Icc.mpr (le_of_lt hT)) (Set.right_mem_Icc.mpr (le_of_lt hT)) (le_of_lt hT)
    simp only [H, intervalIntegral.integral_same, mul_zero, add_zero] at hle
    have hET : 0 ≤ E T := hE_nn T (le_of_lt hT)
    rw [le_div_iff₀ (by positivity)]
    linarith
  · intro T hT
    exact ne_of_lt (hE_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hT)) hT)

/-- Theorem 5(D) (Bounded-shell l=1 asymptotic, crossing bracket, and global exponential L^2 decay): Unconditionally proves peGlobL1Shell(rho_R)*sqrt(rho_R) -> 6*sqrt(2), crossing bracket peGlobL1Shell 3 < peGlobInf 2 < peGlobL1Shell (29/10), and unbounded threshold comparison peGlobInf 2 <= peGlobInf l for l >= 2 (no finite-shell domain monotonicity); proves scalar exponential bound for 0 <= Pe < Pe_all given free Pe_all > 0, positive D, lam_1, nonnegative energy, pointwise energy balance, Poincare and modal bounds. The l=1 shell BVP behind peGlobL1Shell and this paper's own Section 6 3D finite-shell domain monotonicity and modal PDE bounds are NOT formalized. -/
theorem thm5D_bounded_shell_l1_and_exponential_decay :
    -- (1) Exact l=1 shell asymptotic peGlobL1Shell(rho_R)*sqrt(rho_R) -> 6*sqrt(2) and crossing bracket
    (Tendsto (fun ρR => peGlobL1Shell ρR * Real.sqrt ρR) atTop (𝓝 (6 * Real.sqrt 2)) ∧
     peGlobL1Shell 3 < peGlobInf 2 ∧ peGlobInf 2 < peGlobL1Shell (29 / 10 : ℝ)) ∧
    -- (2) Unbounded threshold comparison peGlobInf 2 <= peGlobInf l for l >= 2 (no finite-shell domain monotonicity)
    (∀ (l : ℕ), 2 ≤ l → peGlobInf 2 ≤ peGlobInf (l : ℝ)) ∧
    -- (3) Scalar exponential energy bound for 0 <= Pe < Pe_all under the stated hypotheses
    (∀ {D lam₁ Pe_all Pe : ℝ}, 0 < D → 0 < lam₁ → 0 < Pe_all →
      0 ≤ Pe → Pe < Pe_all →
      ∀ (E G P : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → 0 ≤ E t) →
      (∀ t : ℝ, 0 ≤ t → lam₁ * E t ≤ G t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt E (-2 * D * (G t - Pe * P t)) t) →
      (∀ t : ℝ, 0 ≤ t → P t ≤ Pe_all⁻¹ * G t) →
      ∀ t : ℝ, 0 ≤ t →
        E t ≤ E 0 * Real.exp (-2 * D * (1 - Pe / Pe_all) * lam₁ * t)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- Asymptotic peGlobL1Shell ρR * √ρR → 6 * √2
    have hinv0 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto l1ShellInner atTop (𝓝 (1 / 4 : ℝ)) := by
      have h : Tendsto (fun x : ℝ => (1 - x⁻¹) ^ 3 * (1 + x⁻¹) / (2 * (2 + (x⁻¹) ^ 3)))
          atTop (𝓝 ((1 - 0) ^ 3 * (1 + 0) / (2 * (2 + 0 ^ 3)))) := by
        refine ((((tendsto_const_nhds.sub hinv0).pow 3).mul
          (tendsto_const_nhds.add hinv0)).div
          ((tendsto_const_nhds.add (hinv0.pow 3)).const_mul 2) (by norm_num))
      rw [show ((1 - (0 : ℝ)) ^ 3 * (1 + 0) / (2 * (2 + 0 ^ 3))) = 1 / 4 by norm_num] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      unfold l1ShellInner
      field_simp [ne_of_gt hx]
    have h1_div : Tendsto (fun x : ℝ => l1ShellInner x / Real.sqrt x) atTop (𝓝 0) := by
      have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr (fun b => ⟨max b 0 ^ 2, fun x hx =>
          le_trans (le_max_left b 0) (by
            have := Real.sqrt_le_sqrt hx
            rwa [Real.sqrt_sq (le_max_right b 0)] at this)⟩)
      simpa using h1.div_atTop hsqrt_top
    have h2 : Tendsto l1ShellPhi0NormSq atTop (𝓝 (1 / 2 : ℝ)) := by
      have h : Tendsto (fun x : ℝ => (1 - (x⁻¹) ^ 3) / (2 + (x⁻¹) ^ 3))
          atTop (𝓝 ((1 - 0 ^ 3) / (2 + 0 ^ 3))) :=
        (tendsto_const_nhds.sub (hinv0.pow 3)).div (tendsto_const_nhds.add (hinv0.pow 3)) (by norm_num)
      rw [show (1 - (0 : ℝ) ^ 3) / (2 + 0 ^ 3) = 1 / 2 by norm_num] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      unfold l1ShellPhi0NormSq
      field_simp [ne_of_gt hx]
    have h3 : Tendsto (fun x : ℝ => l1ShellPhifNormSq x / x) atTop (𝓝 (1 / 9 : ℝ)) := by
      have h : Tendsto (fun x : ℝ =>
          (1 - x⁻¹) ^ 5 * (40 + 47 * x⁻¹ + 15 * (x⁻¹) ^ 2 + 5 * (x⁻¹) ^ 3 + (x⁻¹) ^ 4) /
            (180 * (2 + (x⁻¹) ^ 3)))
          atTop (𝓝 ((1 - 0) ^ 5 * (40 + 47 * 0 + 15 * 0 ^ 2 + 5 * 0 ^ 3 + 0 ^ 4) /
            (180 * (2 + 0 ^ 3)))) := by
        refine (((tendsto_const_nhds.sub hinv0).pow 5).mul
          ((((tendsto_const_nhds.add (hinv0.const_mul 47)).add
            ((hinv0.pow 2).const_mul 15)).add
            ((hinv0.pow 3).const_mul 5)).add (hinv0.pow 4))).div
          ((tendsto_const_nhds.add (hinv0.pow 3)).const_mul 180) (by norm_num)
      rw [show (1 - (0 : ℝ)) ^ 5 * (40 + 47 * 0 + 15 * 0 ^ 2 + 5 * 0 ^ 3 + 0 ^ 4) /
          (180 * (2 + 0 ^ 3)) = 1 / 9 by norm_num] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      unfold l1ShellPhifNormSq
      field_simp [ne_of_gt hx]
    have hprod_mul : Tendsto (fun x : ℝ => l1ShellPhi0NormSq x * (l1ShellPhifNormSq x / x))
        atTop (𝓝 (1 / 18 : ℝ)) := by
      convert h2.mul h3 using 2; norm_num
    have hprod := (Real.continuous_sqrt.tendsto (1 / 18 : ℝ)).comp hprod_mul
    have hden := h1_div.add hprod
    have hden_val : 0 + Real.sqrt (1 / 18 : ℝ) = 1 / (3 * Real.sqrt 2) := by
      rw [zero_add, Real.sqrt_div zero_le_one, Real.sqrt_one]
      have h18 : (18 : ℝ) = 3 ^ 2 * 2 := by norm_num
      rw [h18, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hden_val] at hden
    have hquot : Tendsto (fun x : ℝ => 2 / (l1ShellInner x / Real.sqrt x +
        Real.sqrt (l1ShellPhi0NormSq x * (l1ShellPhifNormSq x / x))))
        atTop (𝓝 (2 / (1 / (3 * Real.sqrt 2)))) :=
      tendsto_const_nhds.div hden (by positivity)
    rw [show 2 / (1 / (3 * Real.sqrt 2)) = 6 * Real.sqrt 2 by field_simp; ring] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hphi0_nn : 0 ≤ l1ShellPhi0NormSq x := by
      unfold l1ShellPhi0NormSq
      have h1 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ (le_of_lt hx)
      have : 0 ≤ x ^ 3 - 1 := by linarith
      positivity
    have hphif_nn : 0 ≤ l1ShellPhifNormSq x := by
      unfold l1ShellPhifNormSq
      have : 0 ≤ x - 1 := by linarith
      positivity
    unfold peGlobL1Shell
    have hsqrt_div : Real.sqrt (l1ShellPhi0NormSq x * (l1ShellPhifNormSq x / x)) =
        Real.sqrt (l1ShellPhi0NormSq x * l1ShellPhifNormSq x) / Real.sqrt x := by
      rw [← mul_div_assoc, Real.sqrt_div (mul_nonneg hphi0_nn hphif_nn)]
    rw [hsqrt_div, ← add_div, div_div_eq_mul_div]; ring
  · -- peGlobL1Shell 3 < peGlobInf 2
    have hgt : (7.68077 : ℝ) < peGlobInf 2 :=
      thm5D_pe_glob_strict_mono_and_l2_minima.2.2.2.2.2.1
    suffices peGlobL1Shell 3 < (7.68077 : ℝ) by linarith
    unfold peGlobL1Shell l1ShellInner l1ShellPhi0NormSq l1ShellPhifNormSq
    norm_num
    rw [div_lt_iff₀ (by positivity)]
    have hsq : (0.171 : ℝ) < Real.sqrt 193856 / Real.sqrt 6615675 := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : (0.171 : ℝ) ^ 2 * 6615675 < 193856 := by norm_num
      have h2 : ((0.171 : ℝ) * Real.sqrt 6615675) ^ 2 < (Real.sqrt 193856) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; exact h1
      nlinarith [Real.sqrt_nonneg 193856, Real.sqrt_nonneg 6615675]
    linarith
  · -- peGlobInf 2 < peGlobL1Shell (29 / 10)
    have hlt : peGlobInf 2 < (7.68078 : ℝ) :=
      thm5D_pe_glob_strict_mono_and_l2_minima.2.2.2.2.2.2.1
    suffices (7.68078 : ℝ) < peGlobL1Shell (29 / 10 : ℝ) by linarith
    unfold peGlobL1Shell l1ShellInner l1ShellPhi0NormSq l1ShellPhifNormSq
    norm_num
    rw [lt_div_iff₀ (by positivity)]
    have hsq : Real.sqrt 238433096215119127 / Real.sqrt 9148236455460116880 < (0.162 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (238433096215119127 : ℝ) < (0.162 : ℝ) ^ 2 * 9148236455460116880 := by norm_num
      have h2 : (Real.sqrt 238433096215119127) ^ 2 < ((0.162 : ℝ) * Real.sqrt 9148236455460116880) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; exact h1
      nlinarith [Real.sqrt_nonneg 238433096215119127, Real.sqrt_nonneg 9148236455460116880]
    linarith
  · intro l hl
    have hmono := thm5D_pe_glob_strict_mono_and_l2_minima.2.1
    rcases eq_or_lt_of_le (show (2 : ℝ) ≤ (l : ℝ) by exact_mod_cast hl) with heq | hlt
    · rw [← heq]
    · exact le_of_lt (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hlt)) hlt)
  · intro D lam₁ Pe_all Pe hD hlam₁ hPe_all hPe0 hPe E G P hE_nn hpoinc hbal hmod t ht
    let γ : ℝ := 2 * D * (1 - Pe / Pe_all) * lam₁
    let Φ : ℝ → ℝ := fun s => E s * Real.exp (γ * s)
    have hΦ_deriv : ∀ s : ℝ, 0 ≤ s →
        HasDerivAt Φ ((-2 * D * (G s - Pe * P s) + γ * E s) * Real.exp (γ * s)) s := by
      intro s hs
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (γ * x)) (γ * Real.exp (γ * s)) s := by
        have h1 : HasDerivAt (fun x : ℝ => γ * x) γ s := by
          simpa using (hasDerivAt_id s).const_mul γ
        convert h1.exp using 1; ring
      convert (hbal s hs).mul hexp using 1; ring
    have hΦ_anti : AntitoneOn Φ (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · exact fun s hs => (hΦ_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hΦ_deriv s (le_of_lt (by simpa [interior_Ici] using hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        rw [(hΦ_deriv s hs0).deriv]
        have h1 : 0 < 1 - Pe / Pe_all := by
          rw [sub_pos, div_lt_one hPe_all]; exact hPe
        have h2 : Pe * P s ≤ (Pe / Pe_all) * G s := by
          calc Pe * P s ≤ Pe * (Pe_all⁻¹ * G s) := mul_le_mul_of_nonneg_left (hmod s hs0) hPe0
            _ = (Pe / Pe_all) * G s := by ring
        have h3 : (1 - Pe / Pe_all) * G s ≤ G s - Pe * P s := by linarith
        have h4 : -2 * D * (G s - Pe * P s) + γ * E s ≤ 0 := by
          have hpo := hpoinc s hs0
          have h5 : (1 - Pe / Pe_all) * (lam₁ * E s) ≤ (1 - Pe / Pe_all) * G s :=
            mul_le_mul_of_nonneg_left hpo (le_of_lt h1)
          have h6 : γ * E s = 2 * D * ((1 - Pe / Pe_all) * (lam₁ * E s)) := by simp [γ]; ring
          nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg h4 (le_of_lt (Real.exp_pos _))
    have hle : Φ t ≤ Φ 0 := hΦ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [Φ, mul_zero, Real.exp_zero, mul_one] at hle
    calc E t = E t * Real.exp (γ * t) * Real.exp (-γ * t) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ E 0 * Real.exp (-γ * t) := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
      _ = E 0 * Real.exp (-2 * D * (1 - Pe / Pe_all) * lam₁ * t) := by simp [γ]

end StokesianActiveLaws
