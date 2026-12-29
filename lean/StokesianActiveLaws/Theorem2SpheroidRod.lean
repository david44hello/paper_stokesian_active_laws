-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import StokesianActiveLaws.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace StokesianActiveLaws

open scoped Topology
open Filter Asymptotics

/-!
# Theorem 2 (Part C): Spheroid `m = 1` Rotational Matching, Punctured `r → 1` Limits,
Eshelby/Potential-Flow Bounds & Slender-Rod Asymptotics

Partial formalization of Theorem 2(C) of v1; see `CLAIM_MAP.tsv` and each
theorem's doc comment for exact scope and hypotheses.
-/

/-! ## Private Calculus & Rational-Envelope Helpers -/

/-- If `f` has strictly negative derivative on `(a, ∞)` and tends to `0` at `+∞`,
then `0 < f x` for all `x > a`. -/
private lemma pos_of_strictAnti_of_tendsto_zero {f : ℝ → ℝ} {a : ℝ}
    (hanti : StrictAntiOn f (Set.Ioi a)) (htend : Tendsto f atTop (𝓝 0))
    {x : ℝ} (hx : a < x) : 0 < f x := by
  have hge : 0 ≤ f x := by
    by_contra hlt
    push Not at hlt
    have h1 : f (x + 1) < f x := hanti hx (show a < x + 1 by linarith) (by linarith)
    have hle : ∀ᶠ y in atTop, f y ≤ f (x + 1) := by
      filter_upwards [eventually_ge_atTop (x + 1)] with y hy
      rcases eq_or_lt_of_le hy with rfl | hgt
      · exact le_rfl
      · exact le_of_lt (hanti (show a < x + 1 by linarith) (Set.mem_Ioi.mpr (by linarith)) hgt)
    have h0le : 0 ≤ f (x + 1) := le_of_tendsto htend hle
    linarith
  have h1 : f (x + 1) < f x := hanti hx (show a < x + 1 by linarith) (by linarith)
  have hle : ∀ᶠ y in atTop, f y ≤ f (x + 1) := by
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    rcases eq_or_lt_of_le hy with rfl | hgt
    · exact le_rfl
    · exact le_of_lt (hanti (show a < x + 1 by linarith) (Set.mem_Ioi.mpr (by linarith)) hgt)
  have h0le : 0 ≤ f (x + 1) := le_of_tendsto htend hle
  linarith

private lemma hasDerivAt_prolateL {ξ₀ : ℝ} (hξ : 1 < ξ₀) :
    HasDerivAt prolateL (-2 / (ξ₀ ^ 2 - 1)) ξ₀ := by
  have hm1 : ξ₀ - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hξ)
  have hp1 : ξ₀ + 1 ≠ 0 := by linarith
  have hquot : HasDerivAt (fun x : ℝ => (x + 1) / (x - 1))
      ((1 * (ξ₀ - 1) - (ξ₀ + 1) * 1) / (ξ₀ - 1) ^ 2) ξ₀ :=
    ((hasDerivAt_id ξ₀).add_const 1).div ((hasDerivAt_id ξ₀).sub_const 1) hm1
  have hne : (ξ₀ + 1) / (ξ₀ - 1) ≠ 0 := div_ne_zero hp1 hm1
  have hlog := hquot.log hne
  unfold prolateL
  convert hlog using 1
  have hsq : ξ₀ ^ 2 - 1 = (ξ₀ - 1) * (ξ₀ + 1) := by ring
  rw [hsq]; field_simp [hm1, hp1]; ring

private lemma tendsto_prolateL_atTop : Tendsto prolateL atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 + x⁻¹) / (1 - x⁻¹)) atTop (𝓝 ((1 + 0) / (1 - 0))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero) (by norm_num)
  rw [add_zero, sub_zero, div_one] at h1
  have h2 : Tendsto (fun x : ℝ => (x + 1) / (x - 1)) atTop (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hm1 : x - 1 ≠ 0 := by linarith
    field_simp [hx0, hm1]
  have hlog : Tendsto (fun x : ℝ => Real.log ((x + 1) / (x - 1))) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp h2
  rw [Real.log_one] at hlog
  exact hlog

private lemma prolateL_pos {ξ₀ : ℝ} (hξ : 1 < ξ₀) : 0 < prolateL ξ₀ := by
  unfold prolateL
  apply Real.log_pos
  rw [one_lt_div (sub_pos.mpr hξ)]
  linarith

private lemma log_le_four_rpow_quarter {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * y ^ ((1 : ℝ) / 4) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy ((1 : ℝ) / 4))
  rw [Real.log_rpow hy] at h1
  linarith

private lemma tendsto_sub_one_mul_prolateL_sq :
    Tendsto (fun ξ₀ : ℝ => (ξ₀ - 1) * (prolateL ξ₀) ^ 2) (𝓝[>] 1) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun ξ₀ => 16 * Real.sqrt (ξ₀ + 1) * Real.sqrt (ξ₀ - 1)) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with ξ₀ hξ
    have hm1 : 0 < ξ₀ - 1 := sub_pos.mpr hξ.1
    have hp1 : 0 < ξ₀ + 1 := by linarith [hξ.1]
    have hLpos : 0 < prolateL ξ₀ := prolateL_pos hξ.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hlog := log_le_four_rpow_quarter (div_pos hp1 hm1)
    have hsq : (prolateL ξ₀) ^ 2 ≤ 16 * ((ξ₀ + 1) / (ξ₀ - 1)) ^ ((1 : ℝ) / 2) := by
      have h1 := pow_le_pow_left₀ (le_of_lt hLpos) hlog 2
      have h2 : (4 * ((ξ₀ + 1) / (ξ₀ - 1)) ^ ((1 : ℝ) / 4)) ^ 2 =
          16 * ((ξ₀ + 1) / (ξ₀ - 1)) ^ ((1 : ℝ) / 2) := by
        rw [mul_pow, ← Real.rpow_natCast (((ξ₀ + 1) / (ξ₀ - 1)) ^ ((1 : ℝ) / 4)) 2,
          ← Real.rpow_mul (le_of_lt (div_pos hp1 hm1))]
        norm_num
      linarith
    have hrpow : ((ξ₀ + 1) / (ξ₀ - 1)) ^ ((1 : ℝ) / 2) =
        Real.sqrt (ξ₀ + 1) / Real.sqrt (ξ₀ - 1) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (le_of_lt hp1)]
    rw [hrpow] at hsq
    calc (ξ₀ - 1) * (prolateL ξ₀) ^ 2
        ≤ (ξ₀ - 1) * (16 * (Real.sqrt (ξ₀ + 1) / Real.sqrt (ξ₀ - 1))) :=
          mul_le_mul_of_nonneg_left hsq (le_of_lt hm1)
      _ = 16 * Real.sqrt (ξ₀ + 1) * Real.sqrt (ξ₀ - 1) := by
          have hs : Real.sqrt (ξ₀ - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm1)
          have hsq' : Real.sqrt (ξ₀ - 1) ^ 2 = ξ₀ - 1 := Real.sq_sqrt (le_of_lt hm1)
          field_simp [hs]; nlinarith [hsq']
  · have hc : ContinuousAt (fun ξ₀ : ℝ => 16 * Real.sqrt (ξ₀ + 1) * Real.sqrt (ξ₀ - 1)) 1 := by
      fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_sub_one_mul_prolateL :
    Tendsto (fun ξ₀ : ℝ => (ξ₀ - 1) * prolateL ξ₀) (𝓝[>] 1) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun ξ₀ => 4 * ((ξ₀ + 1) ^ ((1 : ℝ) / 4)) * (ξ₀ - 1) ^ ((3 : ℝ) / 4)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ξ₀ (hξ : 1 < ξ₀)
    have hm1 : 0 < ξ₀ - 1 := sub_pos.mpr hξ
    have hp1 : 0 < ξ₀ + 1 := by linarith
    have hLpos : 0 < prolateL ξ₀ := prolateL_pos hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hlog := log_le_four_rpow_quarter (div_pos hp1 hm1)
    calc (ξ₀ - 1) * prolateL ξ₀
        ≤ (ξ₀ - 1) * (4 * ((ξ₀ + 1) / (ξ₀ - 1)) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hlog (le_of_lt hm1)
      _ = 4 * (ξ₀ + 1) ^ ((1 : ℝ) / 4) * (ξ₀ - 1) ^ ((3 : ℝ) / 4) := by
          rw [Real.div_rpow (le_of_lt hp1) (le_of_lt hm1)]
          have hsplit : (ξ₀ - 1) = (ξ₀ - 1) ^ ((3 : ℝ) / 4) * (ξ₀ - 1) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_add hm1]; norm_num
          have hne : (ξ₀ - 1) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hm1 _)
          conv_lhs => arg 1; rw [hsplit]
          field_simp [hne]
  · have hc : ContinuousAt (fun ξ₀ : ℝ => 4 * (ξ₀ + 1) ^ ((1 : ℝ) / 4) * (ξ₀ - 1) ^ ((3 : ℝ) / 4)) 1 := by
      refine (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).rpow_const (Or.inr (by norm_num)))).mul
        ((continuousAt_id.sub continuousAt_const).rpow_const (Or.inr (by norm_num)))
    simpa [Real.zero_rpow (by norm_num : (3 : ℝ) / 4 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma prolateL_lt_prolateRhi {ξ₀ : ℝ} (hξ : 1 < ξ₀) : prolateL ξ₀ < prolateRhi ξ₀ := by
  let g : ℝ → ℝ := fun x => prolateRhi x - prolateL x
  have hderiv : ∀ x ∈ Set.Ioi (1 : ℝ),
      HasDerivAt g (-4 / (5 * x ^ 4 * (x ^ 2 - 1) ^ 2)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith [Set.mem_Ioi.mp hx]
    have h1 : HasDerivAt (fun t : ℝ => 2 / t) (-(2 / x ^ 2)) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hx0).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ => 2 / (3 * t ^ 3)) (-(2 / x ^ 4)) x := by
      have hd := ((hasDerivAt_pow 3 x).const_mul 3).inv (mul_ne_zero three_ne_zero (pow_ne_zero 3 hx0)) |>.const_mul 2
      convert hd using 1
      · ext t; simp [div_eq_mul_inv]
      · field_simp [hx0]; ring
    have h3 : HasDerivAt (fun t : ℝ => 2 / (5 * t ^ 3 * (t ^ 2 - 1)))
        (-2 * (5 * x ^ 4 - 3 * x ^ 2) / (5 * x ^ 6 * (x ^ 2 - 1) ^ 2)) x := by
      have hden_d : HasDerivAt (fun t : ℝ => 5 * t ^ 3 * (t ^ 2 - 1))
          (5 * (5 * x ^ 4 - 3 * x ^ 2)) x := by
        have ha := (hasDerivAt_pow 3 x).const_mul (5 : ℝ)
        have hb := (hasDerivAt_pow 2 x).sub_const 1
        convert ha.mul hb using 1; ring
      have hden_ne : 5 * x ^ 3 * (x ^ 2 - 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx0)) hx2
      have hd := (hden_d.inv hden_ne).const_mul 2
      convert hd using 1
      · ext t; simp [div_eq_mul_inv]
      · field_simp [hx0, hx2]
    have hR := (h1.add h2).add h3
    convert hR.sub (hasDerivAt_prolateL hx) using 1
    · ext t; simp [g, prolateRhi]
    · field_simp [hx0, hx2]; ring
  have hanti : StrictAntiOn g (Set.Ioi (1 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 1)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ioi] at hx
    rw [(hderiv x hx).deriv]
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hx2 : 0 < x ^ 2 - 1 := by nlinarith [Set.mem_Ioi.mp hx]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have htend : Tendsto g atTop (𝓝 0) := by
    have hR : Tendsto prolateRhi atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (2 : ℝ) / x) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
      have h2 : Tendsto (fun x : ℝ => (2 : ℝ) / (3 * x ^ 3)) atTop (𝓝 0) := by
        have : Tendsto (fun x : ℝ => (2 / 3 : ℝ) * (x⁻¹) ^ 3) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.pow 3).const_mul (2 / 3 : ℝ)
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [ne_of_gt hx]
      have h3 : Tendsto (fun x : ℝ => (2 : ℝ) / (5 * x ^ 3 * (x ^ 2 - 1))) atTop (𝓝 0) := by
        have ht : Tendsto (fun x : ℝ => 5 * x ^ 3 * (x ^ 2 - 1)) atTop atTop := by
          have ha : Tendsto (fun x : ℝ => 5 * x ^ 3) atTop atTop :=
            (tendsto_pow_atTop three_ne_zero).const_mul_atTop (by norm_num)
          have hb : Tendsto (fun x : ℝ => x ^ 2 - 1) atTop atTop :=
            (tendsto_pow_atTop two_ne_zero).atTop_add tendsto_const_nhds
          exact ha.atTop_mul_atTop₀ hb
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).const_mul (2 : ℝ)
      unfold prolateRhi
      have hsum := (h1.add h2).add h3
      simpa using hsum
    simpa [g] using hR.sub tendsto_prolateL_atTop
  have hpos := pos_of_strictAnti_of_tendsto_zero hanti htend hξ
  dsimp only [g] at hpos; linarith

private lemma prolateL_gt_R1 {ξ₀ : ℝ} (hξ : 1 < ξ₀) :
    2 * ξ₀ * (15 * ξ₀ ^ 2 - 7) / (15 * ξ₀ ^ 4 - 12 * ξ₀ ^ 2 + 1) < prolateL ξ₀ := by
  let R1 : ℝ → ℝ := fun x => 2 * x * (15 * x ^ 2 - 7) / (15 * x ^ 4 - 12 * x ^ 2 + 1)
  let g : ℝ → ℝ := fun x => prolateL x - R1 x
  have hD_pos : ∀ x : ℝ, 1 < x → 0 < 15 * x ^ 4 - 12 * x ^ 2 + 1 := fun x hx => by
    have : 0 < x ^ 2 - 1 := by nlinarith
    nlinarith [sq_nonneg (x ^ 2 - 1)]
  have hderiv : ∀ x ∈ Set.Ioi (1 : ℝ),
      HasDerivAt g (-16 * (x ^ 2 + 1) / ((x ^ 2 - 1) * (15 * x ^ 4 - 12 * x ^ 2 + 1) ^ 2)) x := by
    intro x hx
    have hDne : 15 * x ^ 4 - 12 * x ^ 2 + 1 ≠ 0 := ne_of_gt (hD_pos x hx)
    have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith [Set.mem_Ioi.mp hx]
    have hnum : HasDerivAt (fun t : ℝ => 2 * t * (15 * t ^ 2 - 7)) (90 * x ^ 2 - 14) x := by
      have ha : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      have hb : HasDerivAt (fun t : ℝ => 15 * t ^ 2 - 7) (30 * x) x := by
        convert ((hasDerivAt_pow 2 x).const_mul (15 : ℝ)).sub_const 7 using 1; ring
      convert ha.mul hb using 1; ring
    have hden : HasDerivAt (fun t : ℝ => 15 * t ^ 4 - 12 * t ^ 2 + 1) (60 * x ^ 3 - 24 * x) x := by
      have ha := (hasDerivAt_pow 4 x).const_mul (15 : ℝ)
      have hb := (hasDerivAt_pow 2 x).const_mul (12 : ℝ)
      convert (ha.sub hb).add (hasDerivAt_const x (1 : ℝ)) using 1; ring
    have hR1 : HasDerivAt R1
        (((90 * x ^ 2 - 14) * (15 * x ^ 4 - 12 * x ^ 2 + 1) -
          2 * x * (15 * x ^ 2 - 7) * (60 * x ^ 3 - 24 * x)) / (15 * x ^ 4 - 12 * x ^ 2 + 1) ^ 2) x :=
      hnum.div hden hDne
    convert (hasDerivAt_prolateL hx).sub hR1 using 1
    set D := 15 * x ^ 4 - 12 * x ^ 2 + 1
    set E := x ^ 2 - 1
    have hD2 : D ≠ 0 := hDne
    have hE2 : E ≠ 0 := hx2
    field_simp [hE2, hD2]
    dsimp only [D, E]; ring
  have hanti : StrictAntiOn g (Set.Ioi (1 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 1)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ioi] at hx
    rw [(hderiv x hx).deriv]
    have hx2 : 0 < x ^ 2 - 1 := by nlinarith [Set.mem_Ioi.mp hx]
    have hD : 0 < 15 * x ^ 4 - 12 * x ^ 2 + 1 := hD_pos x hx
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have htend : Tendsto g atTop (𝓝 0) := by
    have hR1 : Tendsto R1 atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => 2 * x⁻¹ * (15 - 7 * (x⁻¹) ^ 2) /
          (15 - 12 * (x⁻¹) ^ 2 + (x⁻¹) ^ 4)) atTop
          (𝓝 (2 * 0 * (15 - 7 * 0 ^ 2) / (15 - 12 * 0 ^ 2 + 0 ^ 4))) := by
        refine ((tendsto_inv_atTop_zero.const_mul 2).mul
          (tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.pow 2).const_mul 7))).div
          ((tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.pow 2).const_mul 12)).add
            (tendsto_inv_atTop_zero.pow 4)) (by norm_num)
      rw [show 2 * (0 : ℝ) * (15 - 7 * 0 ^ 2) / (15 - 12 * 0 ^ 2 + 0 ^ 4) = 0 by norm_num] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : x ≠ 0 := by linarith
      have hDne : 15 * x ^ 4 - 12 * x ^ 2 + 1 ≠ 0 := ne_of_gt (hD_pos x hx)
      simp only [R1]; field_simp [hx0, hDne]
    simpa [g] using tendsto_prolateL_atTop.sub hR1
  have hpos := pos_of_strictAnti_of_tendsto_zero hanti htend hξ
  dsimp only [g, R1] at hpos; linarith

private lemma prolateL_gt_poly5 {ξ₀ : ℝ} (hξ : 1 < ξ₀) :
    2 / ξ₀ + 2 / (3 * ξ₀ ^ 3) + 2 / (5 * ξ₀ ^ 5) < prolateL ξ₀ := by
  let g : ℝ → ℝ := fun x => prolateL x - (2 / x + 2 / (3 * x ^ 3) + 2 / (5 * x ^ 5))
  have hderiv : ∀ x ∈ Set.Ioi (1 : ℝ),
      HasDerivAt g (-2 / (x ^ 6 * (x ^ 2 - 1))) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith [Set.mem_Ioi.mp hx]
    have h1 : HasDerivAt (fun t : ℝ => 2 / t) (-(2 / x ^ 2)) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hx0).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ => 2 / (3 * t ^ 3)) (-(2 / x ^ 4)) x := by
      have hd := ((hasDerivAt_pow 3 x).const_mul 3).inv (mul_ne_zero three_ne_zero (pow_ne_zero 3 hx0)) |>.const_mul 2
      convert hd using 1
      · ext t; simp [div_eq_mul_inv]
      · field_simp [hx0]; ring
    have h3 : HasDerivAt (fun t : ℝ => 2 / (5 * t ^ 5)) (-(2 / x ^ 6)) x := by
      have hd := ((hasDerivAt_pow 5 x).const_mul 5).inv (mul_ne_zero (by norm_num) (pow_ne_zero 5 hx0)) |>.const_mul 2
      convert hd using 1
      · ext t; simp [div_eq_mul_inv]
      · field_simp [hx0]; ring
    convert (hasDerivAt_prolateL hx).sub ((h1.add h2).add h3) using 1
    set E := x ^ 2 - 1
    have hE : E ≠ 0 := hx2
    field_simp [hx0, hE]; dsimp only [E]; ring
  have hanti : StrictAntiOn g (Set.Ioi (1 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 1)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ioi] at hx
    rw [(hderiv x hx).deriv]
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hx2 : 0 < x ^ 2 - 1 := by nlinarith [Set.mem_Ioi.mp hx]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (2 : ℝ) / x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    have h2 : Tendsto (fun x : ℝ => (2 : ℝ) / (3 * x ^ 3)) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ => (2 / 3 : ℝ) * (x⁻¹) ^ 3) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.pow 3).const_mul (2 / 3 : ℝ)
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [ne_of_gt hx]
    have h3 : Tendsto (fun x : ℝ => (2 : ℝ) / (5 * x ^ 5)) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ => (2 / 5 : ℝ) * (x⁻¹) ^ 5) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.pow 5).const_mul (2 / 5 : ℝ)
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [ne_of_gt hx]
    simpa [g] using tendsto_prolateL_atTop.sub ((h1.add h2).add h3)
  have hpos := pos_of_strictAnti_of_tendsto_zero hanti htend hξ
  dsimp only [g] at hpos; linarith

private lemma tendsto_prolateL_rem5 :
    Tendsto (fun x : ℝ => x ^ 5 * (prolateL x - (2 / x + 2 / (3 * x ^ 3)))) atTop (𝓝 (2 / 5 : ℝ)) := by
  have hhi : Tendsto (fun x : ℝ => (2 / 5 : ℝ) / (1 - (x⁻¹) ^ 2)) atTop (𝓝 (2 / 5 : ℝ)) := by
    have h : Tendsto (fun x : ℝ => (2 / 5 : ℝ) / (1 - (x⁻¹) ^ 2)) atTop (𝓝 ((2 / 5 : ℝ) / (1 - 0 ^ 2))) :=
      (tendsto_const_nhds (x := (2 / 5 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.pow 2)) (by norm_num)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlo := prolateL_gt_poly5 hx
    have hmul : x ^ 5 * (2 / (5 * x ^ 5)) = 2 / 5 := by field_simp [ne_of_gt hx0]
    nlinarith [pow_pos hx0 5]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hx2 : 0 < x ^ 2 - 1 := by nlinarith
    have hup := prolateL_lt_prolateRhi hx
    simp only [prolateRhi] at hup
    have hmul : x ^ 5 * (2 / (5 * x ^ 3 * (x ^ 2 - 1))) = (2 / 5 : ℝ) / (1 - (x⁻¹) ^ 2) := by
      field_simp [ne_of_gt hx0, ne_of_gt hx2]
    nlinarith [pow_pos hx0 5]

/-! ## Theorem 2(C) Statements & Proofs -/

/-- Theorem 2(C) (Spheroid m=1 cavity rotational boundary matching): Unconditional algebraic verification for a != 0, b != 0, a^2 != b^2 that rigid spin Omega_star cancels normal velocity of longitudinal m=1 cavity flow on the spheroid boundary. 3D Stokes PDE exterior solution is not formalized. -/
theorem thm2C_m1_cavity_rotational_matching
    {a b K Ω_in x y z : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2) :
    let Ω_star := Ω_in + K * (a ^ 2 + b ^ 2) / (a ^ 2 - b ^ 2)
    let ux := K * z + Ω_in * z - Ω_star * z
    let uz := K * x - Ω_in * x + Ω_star * x
    ux * (x / b ^ 2) + 0 * (y / b ^ 2) + uz * (z / a ^ 2) = 0 := by
  dsimp only
  have hsub : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hab
  field_simp [ha, hb, hsub]
  ring

/-- Theorem 2(C) (Punctured r -> 1 limits -5/3 and -1/15 from assumed mode limits): Defining mu_1 := -(1 - S_1)^-1 and mu_iso := (mu_0 + 2*mu_1 + 2*mu_2)/5, proves punctured limits mu_1 -> -5/3 and mu_iso -> -1/15 as r -> 1 given assumed limits S_1 -> 2/5, mu_0 -> 1, mu_2 -> 1. Identification of mu_1 with physical perfect-slip viscosity, value +1 at r = 1, and 3D Piola-pullback continuity are not formalized. -/
theorem thm2C_discontinuous_jump_at_sphere
    (S₁ μ₀ μ₂ : ℝ → ℝ)
    (hS₁ : Tendsto S₁ (𝓝[≠] (1 : ℝ)) (𝓝 (2 / 5 : ℝ)))
    (hμ₀ : Tendsto μ₀ (𝓝[≠] (1 : ℝ)) (𝓝 (1 : ℝ)))
    (hμ₂ : Tendsto μ₂ (𝓝[≠] (1 : ℝ)) (𝓝 (1 : ℝ))) :
    let μ₁ : ℝ → ℝ := fun r => -((1 - S₁ r)⁻¹)
    let μ_iso : ℝ → ℝ := fun r => (μ₀ r + 2 * μ₁ r + 2 * μ₂ r) / 5
    Tendsto μ₁ (𝓝[≠] (1 : ℝ)) (𝓝 (-(5 / 3 : ℝ))) ∧
    Tendsto μ_iso (𝓝[≠] (1 : ℝ)) (𝓝 (-(1 / 15 : ℝ))) := by
  dsimp only
  have hμ₁ : Tendsto (fun r => -((1 - S₁ r)⁻¹)) (𝓝[≠] (1 : ℝ)) (𝓝 (-(5 / 3 : ℝ))) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hS₁).inv₀ (by norm_num)).neg
    convert h using 2; norm_num
  refine ⟨hμ₁, ?_⟩
  have h := ((hμ₀.add (hμ₁.const_mul 2)).add (hμ₂.const_mul 2)).div_const 5
  convert h using 2; norm_num

/-- Theorem 2(C) (Exact prolate and oblate Eshelby eigenvalue bounds): Unconditional proof for the closed forms of prolate trace sum = 2 and strict bounds S0 in (0, 2/5), S1, S2 in (0, 1/2) for xi0 > 1, and oblate S1 in (2/5, 1) for zeta > 0 (oblate S0, S2 and oblate trace are not stated). -/
theorem thm2C_eshelby_eigenvalue_bounds :
    (∀ ξ₀ : ℝ, 1 < ξ₀ →
      eshelbyS0Prolate ξ₀ + 2 * eshelbyS1Prolate ξ₀ + 2 * eshelbyS2Prolate ξ₀ = 2 ∧
      0 < eshelbyS0Prolate ξ₀ ∧ eshelbyS0Prolate ξ₀ < 2 / 5 ∧
      0 < eshelbyS1Prolate ξ₀ ∧ eshelbyS1Prolate ξ₀ < 1 / 2 ∧
      0 < eshelbyS2Prolate ξ₀ ∧ eshelbyS2Prolate ξ₀ < 1 / 2) ∧
    (∀ ζ : ℝ, 0 < ζ →
      2 / 5 < eshelbyS1Oblate ζ ∧ eshelbyS1Oblate ζ < 1) := by
  -- Part 1: Prolate bounds
  have hS0_mono : StrictMonoOn eshelbyS0Prolate (Set.Ioi (1 : ℝ)) := by
    have hS0_deriv : ∀ x ∈ Set.Ioi (1 : ℝ),
        HasDerivAt eshelbyS0Prolate
          ((3 / 4 : ℝ) * (15 * x ^ 4 - 12 * x ^ 2 + 1) *
            (prolateL x - 2 * x * (15 * x ^ 2 - 7) / (15 * x ^ 4 - 12 * x ^ 2 + 1))) x := by
      intro x hx
      have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith [Set.mem_Ioi.mp hx]
      have hD : 15 * x ^ 4 - 12 * x ^ 2 + 1 ≠ 0 := by
        have : 0 < x ^ 2 - 1 := by nlinarith [Set.mem_Ioi.mp hx]
        nlinarith [sq_nonneg (x ^ 2 - 1)]
      have hev : eshelbyS0Prolate =ᶠ[𝓝 x]
          fun t => (3 / 4 : ℝ) * (3 * t ^ 5 - 4 * t ^ 3 + t) * prolateL t -
            (9 / 2 : ℝ) * t ^ 4 + (9 / 2 : ℝ) * t ^ 2 := by
        filter_upwards [eventually_gt_nhds hx] with t ht
        have ht2 : t ^ 2 - 1 ≠ 0 := by nlinarith
        simp only [eshelbyS0Prolate, prolateI12, prolateN1]
        field_simp [ht2]; ring
      have hp1 : HasDerivAt (fun t : ℝ => (3 / 4 : ℝ) * (3 * t ^ 5 - 4 * t ^ 3 + t))
          ((3 / 4 : ℝ) * (15 * x ^ 4 - 12 * x ^ 2 + 1)) x := by
        have ha := (hasDerivAt_pow 5 x).const_mul (3 : ℝ)
        have hb := (hasDerivAt_pow 3 x).const_mul (4 : ℝ)
        convert ((ha.sub hb).add (hasDerivAt_id x)).const_mul (3 / 4 : ℝ) using 1
        · ext t; simp
        · ring
      have hp2 : HasDerivAt (fun t : ℝ => -(9 / 2 : ℝ) * t ^ 4 + (9 / 2 : ℝ) * t ^ 2)
          (-18 * x ^ 3 + 9 * x) x := by
        have ha := (hasDerivAt_pow 4 x).const_mul (-(9 / 2 : ℝ))
        have hb := (hasDerivAt_pow 2 x).const_mul (9 / 2 : ℝ)
        convert ha.add hb using 1; ring
      have hprod := (hp1.mul (hasDerivAt_prolateL hx)).add hp2
      have hd : HasDerivAt (fun t => (3 / 4 : ℝ) * (3 * t ^ 5 - 4 * t ^ 3 + t) * prolateL t -
          (9 / 2 : ℝ) * t ^ 4 + (9 / 2 : ℝ) * t ^ 2)
          ((3 / 4 : ℝ) * (15 * x ^ 4 - 12 * x ^ 2 + 1) *
            (prolateL x - 2 * x * (15 * x ^ 2 - 7) / (15 * x ^ 4 - 12 * x ^ 2 + 1))) x := by
        convert hprod using 1
        · ext t; simp only [Pi.add_apply, Pi.mul_apply]; ring
        · set D := 15 * x ^ 4 - 12 * x ^ 2 + 1
          set E := x ^ 2 - 1
          have hD' : D ≠ 0 := hD
          have hE' : E ≠ 0 := hx2
          field_simp [hE', hD']
          dsimp only [D, E]; ring
      exact hd.congr_of_eventuallyEq hev
    refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
      (fun x hx => (hS0_deriv x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ioi] at hx
    rw [(hS0_deriv x hx).deriv]
    have hD : 0 < 15 * x ^ 4 - 12 * x ^ 2 + 1 := by
      have : 0 < x ^ 2 - 1 := by nlinarith [Set.mem_Ioi.mp hx]
      nlinarith [sq_nonneg (x ^ 2 - 1)]
    have hL := sub_pos.mpr (prolateL_gt_R1 hx)
    positivity
  have hS0_one : Tendsto eshelbyS0Prolate (𝓝[>] 1) (𝓝 0) := by
    have hN1 : Tendsto prolateN1 (𝓝[>] 1) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (x + 1) * (x / 2) * ((x - 1) * prolateL x) - (x ^ 2 - 1))
          (𝓝[>] 1) (𝓝 ((1 + 1) * (1 / 2) * 0 - (1 ^ 2 - 1))) :=
        (((continuousAt_id.add continuousAt_const).mul
          (continuousAt_id.div_const 2)).tendsto.mono_left nhdsWithin_le_nhds |>.mul
          tendsto_sub_one_mul_prolateL).sub
          (((continuousAt_id.pow 2).sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)
      simp only [mul_zero, one_pow, sub_self] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp only [prolateN1]; ring
    have ht : Tendsto (fun x : ℝ => 1 - (3 * x ^ 2 - 1) * ((1 - 3 * prolateN1 x) / 2))
        (𝓝[>] 1) (𝓝 (1 - (3 * 1 ^ 2 - 1) * ((1 - 3 * 0) / 2))) :=
      tendsto_const_nhds.sub
        ((((continuousAt_const.mul (continuousAt_id.pow 2)).sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).mul
          ((tendsto_const_nhds.sub (hN1.const_mul 3)).div_const 2))
    rw [show 1 - (3 * (1 : ℝ) ^ 2 - 1) * ((1 - 3 * 0) / 2) = 0 by norm_num] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
    simp only [eshelbyS0Prolate, prolateI12]; field_simp [hx2]
  have hS0_top : Tendsto eshelbyS0Prolate atTop (𝓝 (2 / 5 : ℝ)) := by
    have hI12_top : Tendsto prolateI12 atTop (𝓝 (1 / 5 : ℝ)) := by
      have ht : Tendsto (fun x : ℝ =>
          (1 / 2 : ℝ) * (1 - (x⁻¹) ^ 2) * (1 - (3 / 2 : ℝ) * (1 - (x⁻¹) ^ 2) *
            (x ^ 5 * (prolateL x - (2 / x + 2 / (3 * x ^ 3))))))
          atTop (𝓝 ((1 / 2 : ℝ) * (1 - 0 ^ 2) * (1 - (3 / 2 : ℝ) * (1 - 0 ^ 2) * (2 / 5)))) :=
        ((tendsto_const_nhds.sub (tendsto_inv_atTop_zero.pow 2)).const_mul (1 / 2 : ℝ)).mul
          (tendsto_const_nhds.sub
            (((tendsto_const_nhds.sub (tendsto_inv_atTop_zero.pow 2)).const_mul (3 / 2 : ℝ)).mul
              tendsto_prolateL_rem5))
      rw [show (1 / 2 : ℝ) * (1 - (0 : ℝ) ^ 2) * (1 - (3 / 2 : ℝ) * (1 - 0 ^ 2) * (2 / 5)) = 1 / 5 by norm_num] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : x ≠ 0 := by linarith
      simp only [prolateI12, prolateN1]; field_simp [hx0]; ring
    have hfac : Tendsto (fun x : ℝ => (3 - (x⁻¹) ^ 2) / (1 - (x⁻¹) ^ 2)) atTop (𝓝 3) := by
      have h : Tendsto (fun x : ℝ => (3 - (x⁻¹) ^ 2) / (1 - (x⁻¹) ^ 2)) atTop (𝓝 ((3 - 0 ^ 2) / (1 - 0 ^ 2))) :=
        ((tendsto_const_nhds (x := (3 : ℝ))).sub (tendsto_inv_atTop_zero.pow 2)).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.pow 2)) (by norm_num)
      simpa using h
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (hfac.mul hI12_top)
    rw [show (1 : ℝ) - 3 * (1 / 5 : ℝ) = 2 / 5 by norm_num] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
    simp only [eshelbyS0Prolate]; field_simp [hx0, hx2]
  constructor
  · intro ξ₀ hξ
    have hx0 : 0 < ξ₀ := by linarith
    have hx2 : 0 < ξ₀ ^ 2 - 1 := by nlinarith
    have htr : eshelbyS0Prolate ξ₀ + 2 * eshelbyS1Prolate ξ₀ + 2 * eshelbyS2Prolate ξ₀ = 2 := by
      simp only [eshelbyS0Prolate, eshelbyS1Prolate, eshelbyS2Prolate]
      field_simp [ne_of_gt hx2]; ring
    have hI12_pos : 0 < prolateI12 ξ₀ := by
      have hL := prolateL_lt_prolateRhi hξ
      simp only [prolateRhi] at hL
      have hN1_lt : prolateN1 ξ₀ < (5 * ξ₀ ^ 2 - 2) / (15 * ξ₀ ^ 2) := by
        simp only [prolateN1]
        have h1 : ξ₀ * prolateL ξ₀ / 2 - 1 < (5 * ξ₀ ^ 2 - 2) / (15 * ξ₀ ^ 2 * (ξ₀ ^ 2 - 1)) := by
          have hrhs : ξ₀ * (2 / ξ₀ + 2 / (3 * ξ₀ ^ 3) + 2 / (5 * ξ₀ ^ 3 * (ξ₀ ^ 2 - 1))) / 2 - 1 =
              (5 * ξ₀ ^ 2 - 2) / (15 * ξ₀ ^ 2 * (ξ₀ ^ 2 - 1)) := by
            field_simp [ne_of_gt hx0, ne_of_gt hx2]; ring
          nlinarith
        have h2 := mul_lt_mul_of_pos_left h1 hx2
        have h3 : (ξ₀ ^ 2 - 1) * ((5 * ξ₀ ^ 2 - 2) / (15 * ξ₀ ^ 2 * (ξ₀ ^ 2 - 1))) =
            (5 * ξ₀ ^ 2 - 2) / (15 * ξ₀ ^ 2) := by field_simp [ne_of_gt hx0, ne_of_gt hx2]
        linarith
      have h3N1 : 3 * prolateN1 ξ₀ < 1 := by
        have : 3 * ((5 * ξ₀ ^ 2 - 2) / (15 * ξ₀ ^ 2)) < 1 := by
          rw [mul_div_assoc', div_lt_one (by positivity)]; linarith
        linarith
      simp only [prolateI12]; nlinarith
    have hS0_pos : 0 < eshelbyS0Prolate ξ₀ := by
      set mid := (1 + ξ₀) / 2 with hmid_def
      have hmid1 : 1 < mid := by linarith [hmid_def]
      have hmid2 : mid < ξ₀ := by linarith [hmid_def]
      have hlt := hS0_mono hmid1 hξ hmid2
      have hge : 0 ≤ eshelbyS0Prolate mid := by
        refine le_of_tendsto hS0_one ?_
        filter_upwards [Ioo_mem_nhdsGT hmid1] with t ht
        exact le_of_lt (hS0_mono ht.1 hmid1 ht.2)
      linarith
    have hS0_lt : eshelbyS0Prolate ξ₀ < 2 / 5 := by
      have hlt := hS0_mono hξ (show 1 < ξ₀ + 1 by linarith) (by linarith)
      have hle : eshelbyS0Prolate (ξ₀ + 1) ≤ 2 / 5 := by
        refine ge_of_tendsto hS0_top ?_
        filter_upwards [eventually_gt_atTop (ξ₀ + 1)] with t ht
        exact le_of_lt (hS0_mono (show 1 < ξ₀ + 1 by linarith) (Set.mem_Ioi.mpr (by linarith)) ht)
      linarith
    have hS1_pos : 0 < eshelbyS1Prolate ξ₀ := by
      simp only [eshelbyS1Prolate]
      have : 0 < 2 * ξ₀ ^ 2 - 1 := by nlinarith
      positivity
    have hS1_lt : eshelbyS1Prolate ξ₀ < 1 / 2 := by
      have hLR1 := prolateL_gt_R1 hξ
      have hD : 0 < 15 * ξ₀ ^ 4 - 12 * ξ₀ ^ 2 + 1 := by nlinarith [sq_nonneg (ξ₀ ^ 2 - 1)]
      have h2x2 : 0 < 2 * ξ₀ ^ 2 - 1 := by nlinarith
      have hR1_gt : 2 * (6 * ξ₀ ^ 2 - 1) / (3 * ξ₀ * (2 * ξ₀ ^ 2 - 1)) <
          2 * ξ₀ * (15 * ξ₀ ^ 2 - 7) / (15 * ξ₀ ^ 4 - 12 * ξ₀ ^ 2 + 1) := by
        rw [div_lt_div_iff₀ (by positivity) hD]
        nlinarith
      have hL_gt : 2 * (6 * ξ₀ ^ 2 - 1) / (3 * ξ₀ * (2 * ξ₀ ^ 2 - 1)) < prolateL ξ₀ :=
        lt_trans hR1_gt hLR1
      have h1 : 2 / (3 * (2 * ξ₀ ^ 2 - 1)) < ξ₀ * prolateL ξ₀ / 2 - 1 := by
        have hmul := mul_lt_mul_of_pos_left hL_gt hx0
        have hsimp : ξ₀ * (2 * (6 * ξ₀ ^ 2 - 1) / (3 * ξ₀ * (2 * ξ₀ ^ 2 - 1))) / 2 - 1 =
            2 / (3 * (2 * ξ₀ ^ 2 - 1)) := by
          set E := 2 * ξ₀ ^ 2 - 1
          have hE : E ≠ 0 := ne_of_gt h2x2
          field_simp [ne_of_gt hx0, hE]; dsimp only [E]; ring
        linarith
      have hN1_gt : 2 * (ξ₀ ^ 2 - 1) / (3 * (2 * ξ₀ ^ 2 - 1)) < prolateN1 ξ₀ := by
        simp only [prolateN1]
        have := mul_lt_mul_of_pos_left h1 hx2
        have hsimp : (ξ₀ ^ 2 - 1) * (2 / (3 * (2 * ξ₀ ^ 2 - 1))) =
            2 * (ξ₀ ^ 2 - 1) / (3 * (2 * ξ₀ ^ 2 - 1)) := by ring
        linarith
      have hprod : (2 * ξ₀ ^ 2 - 1) * (1 - 3 * prolateN1 ξ₀) < 1 := by
        have h3 : 2 * (ξ₀ ^ 2 - 1) / (2 * ξ₀ ^ 2 - 1) < 3 * prolateN1 ξ₀ := by
          have : 3 * (2 * (ξ₀ ^ 2 - 1) / (3 * (2 * ξ₀ ^ 2 - 1))) = 2 * (ξ₀ ^ 2 - 1) / (2 * ξ₀ ^ 2 - 1) := by
            field_simp [ne_of_gt h2x2]
          linarith
        have h4 : 1 - 3 * prolateN1 ξ₀ < 1 / (2 * ξ₀ ^ 2 - 1) := by
          have : 1 - 2 * (ξ₀ ^ 2 - 1) / (2 * ξ₀ ^ 2 - 1) = 1 / (2 * ξ₀ ^ 2 - 1) := by
            field_simp [ne_of_gt h2x2]; ring
          linarith
        have h5 := mul_lt_mul_of_pos_left h4 h2x2
        rwa [mul_one_div_cancel (ne_of_gt h2x2)] at h5
      have hS1_eq : eshelbyS1Prolate ξ₀ = (2 * ξ₀ ^ 2 - 1) * (1 - 3 * prolateN1 ξ₀) / 2 := by
        simp only [eshelbyS1Prolate, prolateI12]; field_simp [ne_of_gt hx2]
      rw [hS1_eq]; linarith
    have hS2_lt : eshelbyS2Prolate ξ₀ < 1 / 2 := by
      simp only [eshelbyS2Prolate]; linarith
    have hS2_pos : 0 < eshelbyS2Prolate ξ₀ := by
      have hI12_lt : prolateI12 ξ₀ < 1 := by
        have h1 : (2 * ξ₀ ^ 2 - 1) / (ξ₀ ^ 2 - 1) * prolateI12 ξ₀ < 1 / 2 := hS1_lt
        have h2 : 1 < (2 * ξ₀ ^ 2 - 1) / (ξ₀ ^ 2 - 1) := by
          rw [one_lt_div hx2]; nlinarith
        nlinarith
      simp only [eshelbyS2Prolate]; linarith
    exact ⟨htr, hS0_pos, hS0_lt, hS1_pos, hS1_lt, hS2_pos, hS2_lt⟩
  -- Part 2: Oblate bounds
  · have hA_deriv : ∀ ζ : ℝ, 0 < ζ → HasDerivAt (fun t : ℝ => Real.arctan (1 / t)) (-1 / (ζ ^ 2 + 1)) ζ := by
      intro ζ hζ
      have hinv : HasDerivAt (fun t : ℝ => (1 : ℝ) / t) (-(1 / ζ ^ 2)) ζ := by
        simpa [one_div] using hasDerivAt_inv (ne_of_gt hζ)
      have hc := (Real.hasDerivAt_arctan (1 / ζ)).comp ζ hinv
      convert hc using 1
      · ext t; simp [Function.comp]
      · field_simp [ne_of_gt hζ, show ζ ^ 2 + 1 ≠ 0 by positivity]
    have hA_top : Tendsto (fun t : ℝ => Real.arctan (1 / t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (1 : ℝ) / t) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero
      have h2 : Tendsto (fun t : ℝ => Real.arctan (1 / t)) atTop (𝓝 (Real.arctan 0)) :=
        (Real.continuous_arctan.tendsto 0).comp h1
      simpa [Real.arctan_zero] using h2
    have hA_gt_Rob : ∀ ζ : ℝ, 0 < ζ →
        ζ * (30 * ζ ^ 2 + 17) / (3 * (10 * ζ ^ 4 + 9 * ζ ^ 2 + 1)) < Real.arctan (1 / ζ) := by
      let Rob : ℝ → ℝ := fun t => t * (30 * t ^ 2 + 17) / (3 * (10 * t ^ 4 + 9 * t ^ 2 + 1))
      let g : ℝ → ℝ := fun t => Real.arctan (1 / t) - Rob t
      have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
          HasDerivAt g (-4 * (2 * t ^ 2 + 5) / (3 * (t ^ 2 + 1) * (10 * t ^ 4 + 9 * t ^ 2 + 1) ^ 2)) t := by
        intro t ht
        have hD : 10 * t ^ 4 + 9 * t ^ 2 + 1 ≠ 0 := by positivity
        have ht2 : t ^ 2 + 1 ≠ 0 := by positivity
        have hnum : HasDerivAt (fun x : ℝ => x * (30 * x ^ 2 + 17)) (90 * t ^ 2 + 17) t := by
          have hb : HasDerivAt (fun x : ℝ => 30 * x ^ 2 + 17) (60 * t) t := by
            convert ((hasDerivAt_pow 2 t).const_mul (30 : ℝ)).add_const 17 using 1; ring
          convert (hasDerivAt_id t).mul hb using 1
          · ext x; simp
          · simp; ring
        have hden : HasDerivAt (fun x : ℝ => 3 * (10 * x ^ 4 + 9 * x ^ 2 + 1))
            (3 * (40 * t ^ 3 + 18 * t)) t := by
          have ha := (hasDerivAt_pow 4 t).const_mul (10 : ℝ)
          have hb := (hasDerivAt_pow 2 t).const_mul (9 : ℝ)
          convert ((ha.add hb).add (hasDerivAt_const t (1 : ℝ))).const_mul 3 using 1; ring
        have hRob := hnum.div hden (mul_ne_zero three_ne_zero hD)
        convert (hA_deriv t ht).sub hRob using 1
        field_simp [ht2, hD]; ring
      have hanti : StrictAntiOn g (Set.Ioi (0 : ℝ)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
          (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt) ?_
        intro t ht
        rw [interior_Ioi] at ht
        rw [(hg_deriv t ht).deriv]
        exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      have htend : Tendsto g atTop (𝓝 0) := by
        have hRob0 : Tendsto Rob atTop (𝓝 0) := by
          have h0 : Tendsto (fun t : ℝ => t⁻¹ * (30 + 17 * (t⁻¹) ^ 2) /
              (3 * (10 + 9 * (t⁻¹) ^ 2 + (t⁻¹) ^ 4))) atTop
              (𝓝 (0 * (30 + 17 * 0 ^ 2) / (3 * (10 + 9 * 0 ^ 2 + 0 ^ 4)))) := by
            refine (tendsto_inv_atTop_zero.mul
              (tendsto_const_nhds.add ((tendsto_inv_atTop_zero.pow 2).const_mul 17))).div
              (((tendsto_const_nhds.add ((tendsto_inv_atTop_zero.pow 2).const_mul 9)).add
                (tendsto_inv_atTop_zero.pow 4)).const_mul 3) (by norm_num)
          rw [show (0 : ℝ) * (30 + 17 * 0 ^ 2) / (3 * (10 + 9 * 0 ^ 2 + 0 ^ 4)) = 0 by norm_num] at h0
          refine h0.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hD : 10 * t ^ 4 + 9 * t ^ 2 + 1 ≠ 0 := by positivity
          simp only [Rob]; field_simp [ne_of_gt ht, hD]
        simpa [g] using hA_top.sub hRob0
      intro ζ hζ
      have hpos := pos_of_strictAnti_of_tendsto_zero hanti htend hζ
      dsimp only [g, Rob] at hpos; linarith
    have hOb_anti : StrictAntiOn eshelbyS1Oblate (Set.Ioi (0 : ℝ)) := by
      have hOb_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
          HasDerivAt eshelbyS1Oblate
            (-(3 / 2 : ℝ) * (10 * t ^ 4 + 9 * t ^ 2 + 1) *
              (Real.arctan (1 / t) - t * (30 * t ^ 2 + 17) / (3 * (10 * t ^ 4 + 9 * t ^ 2 + 1)))) t := by
        intro t ht
        have hD : 10 * t ^ 4 + 9 * t ^ 2 + 1 ≠ 0 := by positivity
        have ht2 : t ^ 2 + 1 ≠ 0 := by positivity
        have hp1 : HasDerivAt (fun x : ℝ => -(3 / 2 : ℝ) * (2 * x ^ 5 + 3 * x ^ 3 + x))
            (-(3 / 2 : ℝ) * (10 * t ^ 4 + 9 * t ^ 2 + 1)) t := by
          have ha := (hasDerivAt_pow 5 t).const_mul (2 : ℝ)
          have hb := (hasDerivAt_pow 3 t).const_mul (3 : ℝ)
          convert ((ha.add hb).add (hasDerivAt_id t)).const_mul (-(3 / 2 : ℝ)) using 1
          · ext x; simp
          · ring
        have hp2 : HasDerivAt (fun x : ℝ => 3 * x ^ 4 + (7 / 2 : ℝ) * x ^ 2 + 1)
            (12 * t ^ 3 + 7 * t) t := by
          have ha := (hasDerivAt_pow 4 t).const_mul (3 : ℝ)
          have hb := (hasDerivAt_pow 2 t).const_mul (7 / 2 : ℝ)
          convert (ha.add hb).add (hasDerivAt_const t (1 : ℝ)) using 1; ring
        have hcomb := (hp1.mul (hA_deriv t ht)).add hp2
        convert hcomb using 1
        · ext x; simp only [eshelbyS1Oblate, Pi.add_apply, Pi.mul_apply]; ring
        · field_simp [ht2, hD]; ring
      refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
        (fun t ht => (hOb_deriv t ht).continuousAt.continuousWithinAt) ?_
      intro t ht
      rw [interior_Ioi] at ht
      rw [(hOb_deriv t ht).deriv]
      have hpos1 : 0 < 10 * t ^ 4 + 9 * t ^ 2 + 1 := by positivity
      have hpos2 : 0 < Real.arctan (1 / t) - t * (30 * t ^ 2 + 17) / (3 * (10 * t ^ 4 + 9 * t ^ 2 + 1)) :=
        sub_pos.mpr (hA_gt_Rob t ht)
      nlinarith
    have hOb_zero : Tendsto eshelbyS1Oblate (𝓝[>] 0) (𝓝 1) := by
      have hzA : Tendsto (fun t : ℝ => t * Real.arctan (1 / t)) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun t => (Real.pi / 2) * t) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
          have h1 : |Real.arctan (1 / t)| ≤ Real.pi / 2 :=
            abs_le.mpr ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan _), le_of_lt (Real.arctan_lt_pi_div_two _)⟩
          nlinarith
        · have hc : ContinuousAt (fun t : ℝ => (Real.pi / 2) * t) 0 := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hpoly1 : Tendsto (fun t : ℝ => 2 * t ^ 2 + 1) (𝓝[>] 0) (𝓝 1) := by
        have hc : ContinuousAt (fun t : ℝ => 2 * t ^ 2 + 1) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hpoly2 : Tendsto (fun t : ℝ => 1 + t ^ 2) (𝓝[>] 0) (𝓝 1) := by
        have hc : ContinuousAt (fun t : ℝ => 1 + t ^ 2) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have ht := (hpoly1.mul (((hpoly2.const_mul (3 : ℝ)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hzA)).sub (tendsto_const_nhds (x := (1 : ℝ))))).div_const 2
      rw [show (1 : ℝ) * (3 * 1 * (1 - 0) - 1) / 2 = 1 by norm_num] at ht
      exact ht
    have hOb_top : Tendsto eshelbyS1Oblate atTop (𝓝 (2 / 5 : ℝ)) := by
      -- Squeeze ζ^5 * (arctan(1/ζ) - 1/ζ + 1/(3ζ^3)) → 1/5
      have hA_lo : ∀ t : ℝ, 0 < t → 1 / t - 1 / (3 * t ^ 3) + 1 / (5 * t ^ 5) - 1 / (7 * t ^ 7) < Real.arctan (1 / t) := by
        let g : ℝ → ℝ := fun t => Real.arctan (1 / t) - (1 / t - 1 / (3 * t ^ 3) + 1 / (5 * t ^ 5) - 1 / (7 * t ^ 7))
        have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (-1 / (t ^ 8 * (t ^ 2 + 1))) t := by
          intro t ht
          have ht0 : t ≠ 0 := ne_of_gt ht
          have ht2 : t ^ 2 + 1 ≠ 0 := by positivity
          have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) / x) (-(1 / t ^ 2)) t := by
            simpa [one_div] using hasDerivAt_inv ht0
          have h3 : HasDerivAt (fun x : ℝ => (1 : ℝ) / (3 * x ^ 3)) (-(1 / t ^ 4)) t := by
            have h := ((hasDerivAt_pow 3 t).const_mul 3).inv (mul_ne_zero three_ne_zero (pow_ne_zero 3 ht0))
            convert h using 1
            · ext x; simp [one_div]
            · field_simp [ht0]; ring
          have h5 : HasDerivAt (fun x : ℝ => (1 : ℝ) / (5 * x ^ 5)) (-(1 / t ^ 6)) t := by
            have h := ((hasDerivAt_pow 5 t).const_mul 5).inv (mul_ne_zero (by norm_num) (pow_ne_zero 5 ht0))
            convert h using 1
            · ext x; simp [one_div]
            · field_simp [ht0]; ring
          have h7 : HasDerivAt (fun x : ℝ => (1 : ℝ) / (7 * x ^ 7)) (-(1 / t ^ 8)) t := by
            have h := ((hasDerivAt_pow 7 t).const_mul 7).inv (mul_ne_zero (by norm_num) (pow_ne_zero 7 ht0))
            convert h using 1
            · ext x; simp [one_div]
            · field_simp [ht0]; ring
          convert (hA_deriv t ht).sub (((h1.sub h3).add h5).sub h7) using 1
          field_simp [ht0, ht2]; ring
        have hanti : StrictAntiOn g (Set.Ioi (0 : ℝ)) :=
          strictAntiOn_of_deriv_neg (convex_Ioi 0)
            (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
            (fun t ht => by
              rw [interior_Ioi] at ht; rw [(hd t ht).deriv]
              exact div_neg_of_neg_of_pos (by norm_num) (by have : 0 < t := ht; positivity))
        have hpow0 : ∀ (m : ℕ) (c : ℝ), m ≠ 0 → c ≠ 0 → Tendsto (fun t : ℝ => (1 : ℝ) / (c * t ^ m)) atTop (𝓝 0) := by
          intro m c hm hc
          have : Tendsto (fun t : ℝ => c⁻¹ * (t⁻¹) ^ m) atTop (𝓝 0) := by
            simpa [zero_pow hm] using (tendsto_inv_atTop_zero.pow m).const_mul c⁻¹
          refine this.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          rw [inv_pow, ← mul_inv, one_div]
        have ht0 : Tendsto g atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => (1 : ℝ) / t) atTop (𝓝 0) := by simpa [one_div] using tendsto_inv_atTop_zero
          simpa [g] using hA_top.sub (((h1.sub (hpow0 3 3 three_ne_zero (by norm_num))).add
            (hpow0 5 5 (by norm_num) (by norm_num))).sub (hpow0 7 7 (by norm_num) (by norm_num)))
        intro t ht
        have := pos_of_strictAnti_of_tendsto_zero hanti ht0 ht
        dsimp only [g] at this; linarith
      have hA_hi : ∀ t : ℝ, 0 < t → Real.arctan (1 / t) < 1 / t - 1 / (3 * t ^ 3) + 1 / (5 * t ^ 5) := by
        let g : ℝ → ℝ := fun t => (1 / t - 1 / (3 * t ^ 3) + 1 / (5 * t ^ 5)) - Real.arctan (1 / t)
        have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (-1 / (t ^ 6 * (t ^ 2 + 1))) t := by
          intro t ht
          have ht0 : t ≠ 0 := ne_of_gt ht
          have ht2 : t ^ 2 + 1 ≠ 0 := by positivity
          have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) / x) (-(1 / t ^ 2)) t := by
            simpa [one_div] using hasDerivAt_inv ht0
          have h3 : HasDerivAt (fun x : ℝ => (1 : ℝ) / (3 * x ^ 3)) (-(1 / t ^ 4)) t := by
            have h := ((hasDerivAt_pow 3 t).const_mul 3).inv (mul_ne_zero three_ne_zero (pow_ne_zero 3 ht0))
            convert h using 1
            · ext x; simp [one_div]
            · field_simp [ht0]; ring
          have h5 : HasDerivAt (fun x : ℝ => (1 : ℝ) / (5 * x ^ 5)) (-(1 / t ^ 6)) t := by
            have h := ((hasDerivAt_pow 5 t).const_mul 5).inv (mul_ne_zero (by norm_num) (pow_ne_zero 5 ht0))
            convert h using 1
            · ext x; simp [one_div]
            · field_simp [ht0]; ring
          convert ((h1.sub h3).add h5).sub (hA_deriv t ht) using 1
          field_simp [ht0, ht2]; ring
        have hanti : StrictAntiOn g (Set.Ioi (0 : ℝ)) :=
          strictAntiOn_of_deriv_neg (convex_Ioi 0)
            (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
            (fun t ht => by
              rw [interior_Ioi] at ht; rw [(hd t ht).deriv]
              exact div_neg_of_neg_of_pos (by norm_num) (by have : 0 < t := ht; positivity))
        have hpow0 : ∀ (m : ℕ) (c : ℝ), m ≠ 0 → c ≠ 0 → Tendsto (fun t : ℝ => (1 : ℝ) / (c * t ^ m)) atTop (𝓝 0) := by
          intro m c hm hc
          have : Tendsto (fun t : ℝ => c⁻¹ * (t⁻¹) ^ m) atTop (𝓝 0) := by
            simpa [zero_pow hm] using (tendsto_inv_atTop_zero.pow m).const_mul c⁻¹
          refine this.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          rw [inv_pow, ← mul_inv, one_div]
        have ht0 : Tendsto g atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => (1 : ℝ) / t) atTop (𝓝 0) := by simpa [one_div] using tendsto_inv_atTop_zero
          simpa [g] using ((h1.sub (hpow0 3 3 three_ne_zero (by norm_num))).add
            (hpow0 5 5 (by norm_num) (by norm_num))).sub hA_top
        intro t ht
        have := pos_of_strictAnti_of_tendsto_zero hanti ht0 ht
        dsimp only [g] at this; linarith
      have hrem : Tendsto (fun t : ℝ => t ^ 5 * (Real.arctan (1 / t) - (1 / t - 1 / (3 * t ^ 3))))
          atTop (𝓝 (1 / 5 : ℝ)) := by
        have hlo_t : Tendsto (fun t : ℝ => (1 / 5 : ℝ) - (1 / 7 : ℝ) * (t⁻¹) ^ 2) atTop (𝓝 (1 / 5 : ℝ)) := by
          simpa using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.pow 2).const_mul (1 / 7 : ℝ))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have h := hA_lo t ht
          have hmul : t ^ 5 * (1 / (5 * t ^ 5) - 1 / (7 * t ^ 7)) = 1 / 5 - (1 / 7 : ℝ) * (t⁻¹) ^ 2 := by
            field_simp [ne_of_gt ht]
          nlinarith [pow_pos ht 5]
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have h := hA_hi t ht
          have hmul : t ^ 5 * (1 / (5 * t ^ 5)) = 1 / 5 := by field_simp [ne_of_gt ht]
          nlinarith [pow_pos ht 5]
      have ht : Tendsto (fun t : ℝ =>
          (2 + (t⁻¹) ^ 2) / 2 - (3 / 2 : ℝ) * (2 + (t⁻¹) ^ 2) * (1 + (t⁻¹) ^ 2) *
            (t ^ 5 * (Real.arctan (1 / t) - (1 / t - 1 / (3 * t ^ 3)))))
          atTop (𝓝 ((2 + 0 ^ 2) / 2 - (3 / 2 : ℝ) * (2 + 0 ^ 2) * (1 + 0 ^ 2) * (1 / 5))) :=
        ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.pow 2)).div_const 2).sub
          ((((tendsto_const_nhds.add (tendsto_inv_atTop_zero.pow 2)).const_mul (3 / 2 : ℝ)).mul
            (tendsto_const_nhds.add (tendsto_inv_atTop_zero.pow 2))).mul hrem)
      rw [show (2 + (0 : ℝ) ^ 2) / 2 - (3 / 2 : ℝ) * (2 + 0 ^ 2) * (1 + 0 ^ 2) * (1 / 5) = 2 / 5 by norm_num] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [eshelbyS1Oblate]; field_simp [ne_of_gt ht]; ring
    intro ζ hζ
    constructor
    · have hlt := hOb_anti hζ (show 0 < ζ + 1 by linarith) (by linarith)
      have hge : 2 / 5 ≤ eshelbyS1Oblate (ζ + 1) := by
        refine le_of_tendsto hOb_top ?_
        filter_upwards [eventually_gt_atTop (ζ + 1)] with t ht
        exact le_of_lt (hOb_anti (show 0 < ζ + 1 by linarith) (Set.mem_Ioi.mpr (by linarith)) ht)
      linarith
    · have hlt := hOb_anti (show 0 < ζ / 2 by linarith) hζ (by linarith)
      have hle : eshelbyS1Oblate (ζ / 2) ≤ 1 := by
        refine ge_of_tendsto hOb_zero ?_
        filter_upwards [Ioo_mem_nhdsGT (show 0 < ζ / 2 by linarith)] with t ht
        exact le_of_lt (hOb_anti ht.1 (show 0 < ζ / 2 by linarith) ht.2)
      linarith

/-- Theorem 2(C) (Eshelby polytope convexity bound on cavity viscosity): Unconditional proof that S_0, S_1, S_2 in [0, 1/2] with S_0 + 2*S_1 + 2*S_2 = 2 implies cavity viscosity lies in [-9/5, -5/3], strictly above -9/5 if S_0 > 0. -/
theorem thm2C_eshelby_polytope_convexity {S₀ S₁ S₂ : ℝ}
    (h0a : 0 ≤ S₀) (h0b : S₀ ≤ 1 / 2)
    (h1a : 0 ≤ S₁) (h1b : S₁ ≤ 1 / 2)
    (h2a : 0 ≤ S₂) (h2b : S₂ ≤ 1 / 2)
    (htr : S₀ + 2 * S₁ + 2 * S₂ = 2) :
    let μ_void := -((1 / 5 : ℝ) * ((1 - S₀)⁻¹ + 2 * (1 - S₁)⁻¹ + 2 * (1 - S₂)⁻¹));
    -(9 / 5 : ℝ) ≤ μ_void ∧ μ_void ≤ -(5 / 3 : ℝ) ∧
    (0 < S₀ → -(9 / 5 : ℝ) < μ_void) := by
  dsimp only
  have _ := h2a
  set u := 1 - S₀
  set v := 1 - S₁
  set w := 1 - S₂
  have hu_lo : 1 / 2 ≤ u := by linarith
  have hu_hi : u ≤ 1 := by linarith
  have hv_lo : 1 / 2 ≤ v := by linarith
  have hv_hi : v ≤ 1 := by linarith
  have hw_lo : 1 / 2 ≤ w := by linarith
  have hw_hi : w ≤ 1 := by linarith
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hw_pos : 0 < w := by linarith
  have hsum : u + 2 * v + 2 * w = 3 := by linarith
  have hconv : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 1 → t⁻¹ ≤ 3 - 2 * t := by
    intro t ht1 ht2
    have ht0 : 0 < t := by linarith
    have h1 : 0 ≤ (1 - t) * (2 * t - 1) := mul_nonneg (by linarith) (by linarith)
    rw [inv_le_iff_one_le_mul₀ ht0]; linarith
  have hconv_strict : ∀ t : ℝ, 1 / 2 < t → t < 1 → t⁻¹ < 3 - 2 * t := by
    intro t ht1 ht2
    have ht0 : 0 < t := by linarith
    have h1 : 0 < (1 - t) * (2 * t - 1) := mul_pos (by linarith) (by linarith)
    rw [inv_lt_iff_one_lt_mul₀ ht0]; linarith
  have hle9 : u⁻¹ + 2 * v⁻¹ + 2 * w⁻¹ ≤ 9 := by
    linarith [hconv u hu_lo hu_hi, hconv v hv_lo hv_hi, hconv w hw_lo hw_hi, hsum]
  have hge253 : 25 / 3 ≤ u⁻¹ + 2 * v⁻¹ + 2 * w⁻¹ := by
    have hcs : 0 ≤ 2 * (u - v) ^ 2 / (u * v) + 2 * (u - w) ^ 2 / (u * w) + 4 * (v - w) ^ 2 / (v * w) := by
      positivity
    have hid : (u + 2 * v + 2 * w) * (u⁻¹ + 2 * v⁻¹ + 2 * w⁻¹) - 25 =
        2 * (u - v) ^ 2 / (u * v) + 2 * (u - w) ^ 2 / (u * w) + 4 * (v - w) ^ 2 / (v * w) := by
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos, ne_of_gt hw_pos]; ring
    rw [hsum] at hid; linarith
  refine ⟨by linarith, by linarith, ?_⟩
  intro hS0
  have hu_lt : u < 1 := by linarith
  have hlt9 : u⁻¹ + 2 * v⁻¹ + 2 * w⁻¹ < 9 := by
    rcases eq_or_lt_of_le hu_lo with hu_half | hu_gt
    · have hvw : v + w = 5 / 4 := by linarith
      by_cases hv_strict : 1 / 2 < v ∧ v < 1
      · linarith [hconv u hu_lo hu_hi, hconv_strict v hv_strict.1 hv_strict.2, hconv w hw_lo hw_hi, hsum]
      · have hw_strict : 1 / 2 < w ∧ w < 1 := by
          rcases eq_or_lt_of_le hv_lo with hv1 | hv1
          · constructor <;> linarith
          · have hv2 : v = 1 := by
              by_contra hne; exact hv_strict ⟨hv1, lt_of_le_of_ne hv_hi hne⟩
            constructor <;> linarith
        linarith [hconv u hu_lo hu_hi, hconv v hv_lo hv_hi, hconv_strict w hw_strict.1 hw_strict.2, hsum]
    · linarith [hconv_strict u hu_gt hu_lt, hconv v hv_lo hv_hi, hconv w hw_lo hw_hi, hsum]
  linarith

/-- Theorem 2(C) (Prolate Legendre Q2 potential-flow viscosity bounds): Unconditional proof of prolateL < prolateRhi and muPot2 < 2 on (1, infty), endpoint limits muPot2 -> 5/3 (at infty) and 2 (at 1+), muPot0 -> 5/3 (at infty), and muPot0 - (prolateL - 3) -> 0 (at 1+). -/
theorem thm2C_prolate_potential_flow_bounds :
    (∀ ξ₀ : ℝ, 1 < ξ₀ → prolateL ξ₀ < prolateRhi ξ₀ ∧ muPot2 ξ₀ < 2) ∧
    Tendsto muPot2 atTop (𝓝 (5 / 3 : ℝ)) ∧
    Tendsto muPot2 (𝓝[>] 1) (𝓝 (2 : ℝ)) ∧
    Tendsto muPot0 atTop (𝓝 (5 / 3 : ℝ)) ∧
    Tendsto (fun ξ₀ => muPot0 ξ₀ - (prolateL ξ₀ - 3)) (𝓝[>] 1) (𝓝 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ξ₀ hξ
    have hLhi := prolateL_lt_prolateRhi hξ
    refine ⟨hLhi, ?_⟩
    have hx0 : 0 < ξ₀ := by linarith
    have hx2 : 0 < ξ₀ ^ 2 - 1 := by nlinarith
    set L := prolateL ξ₀
    set R := prolateRhi ξ₀
    let a : ℝ := 9 * ξ₀ ^ 3 * (ξ₀ ^ 2 - 1) ^ 3
    let Lv : ℝ := (6 * ξ₀ ^ 6 - 10 * ξ₀ ^ 4 + 11 * ξ₀ ^ 2 - 1) / (3 * ξ₀ ^ 3 * (ξ₀ ^ 2 - 1) ^ 2)
    let Q : ℝ → ℝ := fun y =>
      9 * ξ₀ ^ 3 * (ξ₀ ^ 2 - 1) ^ 3 * y ^ 2 -
      6 * (ξ₀ ^ 2 - 1) * (6 * ξ₀ ^ 6 - 10 * ξ₀ ^ 4 + 11 * ξ₀ ^ 2 - 1) * y +
      4 * ξ₀ * (9 * ξ₀ ^ 6 - 21 * ξ₀ ^ 4 + 37 * ξ₀ ^ 2 - 21)
    have ha_pos : 0 < a := by positivity
    have hLv_gt : R < Lv := by
      have hdiff : Lv - R = (13 * ξ₀ ^ 2 - 3) / (5 * ξ₀ ^ 3 * (ξ₀ ^ 2 - 1) ^ 2) := by
        simp only [Lv, R, prolateRhi]
        field_simp [ne_of_gt hx0, ne_of_gt hx2]; ring
      have hpos : 0 < (13 * ξ₀ ^ 2 - 3) / (5 * ξ₀ ^ 3 * (ξ₀ ^ 2 - 1) ^ 2) := by
        have : 0 < 13 * ξ₀ ^ 2 - 3 := by nlinarith
        positivity
      linarith
    have hQR_pos : 0 < Q R := by
      have heq : Q R = 8 * (12 * ξ₀ ^ 2 - 7) / (25 * ξ₀ ^ 3) := by
        simp only [Q, R, prolateRhi]
        field_simp [ne_of_gt hx0, ne_of_gt hx2]; ring
      rw [heq]
      have : 0 < 12 * ξ₀ ^ 2 - 7 := by nlinarith
      positivity
    have hQL_gt : Q R < Q L := by
      have hid : Q L - Q R = a * (R - L) * (2 * Lv - L - R) := by
        simp only [Q, a, Lv]
        field_simp [ne_of_gt hx0, ne_of_gt hx2]; ring
      have h1 : 0 < R - L := sub_pos.mpr hLhi
      have h2 : 0 < 2 * Lv - L - R := by linarith
      nlinarith [mul_pos (mul_pos ha_pos h1) h2]
    have hQL_pos : 0 < Q L := lt_trans hQR_pos hQL_gt
    have hid_main : 2 * ((ξ₀ ^ 2 - 1) * prolateQ22Deriv ξ₀) ^ 2 -
        24 * (2 * prolateQ2 ξ₀ / ξ₀ + 4 / (3 * (ξ₀ ^ 2 - 1) ^ 2)) =
        2 * Q L / (ξ₀ * (ξ₀ ^ 2 - 1)) := by
      simp only [Q, L, prolateQ22Deriv, prolateQ2]
      field_simp [ne_of_gt hx0, ne_of_gt hx2]; ring
    have hmain_pos : 0 < 2 * ((ξ₀ ^ 2 - 1) * prolateQ22Deriv ξ₀) ^ 2 -
        24 * (2 * prolateQ2 ξ₀ / ξ₀ + 4 / (3 * (ξ₀ ^ 2 - 1) ^ 2)) := by
      rw [hid_main]; positivity
    have hQ2_pos : 0 < prolateQ2 ξ₀ := by
      have hL5 := prolateL_gt_poly5 hξ
      have h2 : (3 * ξ₀ ^ 2 - 1) / 4 * (2 / ξ₀ + 2 / (3 * ξ₀ ^ 3) + 2 / (5 * ξ₀ ^ 5)) - (3 / 2 : ℝ) * ξ₀ =
          (4 * ξ₀ ^ 2 - 3) / (30 * ξ₀ ^ 5) := by field_simp [ne_of_gt hx0]; ring
      have h3 : 0 < 3 * ξ₀ ^ 2 - 1 := by nlinarith
      have h4 : 0 < (4 * ξ₀ ^ 2 - 3) / (30 * ξ₀ ^ 5) := by
        have : 0 < 4 * ξ₀ ^ 2 - 3 := by nlinarith
        positivity
      simp only [prolateQ2]; nlinarith
    have hden_pos : 0 < ((ξ₀ ^ 2 - 1) * prolateQ22Deriv ξ₀) ^ 2 := by
      have hpos2 : 0 < 24 * (2 * prolateQ2 ξ₀ / ξ₀ + 4 / (3 * (ξ₀ ^ 2 - 1) ^ 2)) := by positivity
      linarith
    simp only [muPot2]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    linarith
  · -- muPot2 atTop → 5/3
    have hQ2_top : Tendsto (fun x : ℝ => x ^ 3 * prolateQ2 x) atTop (𝓝 (2 / 15 : ℝ)) := by
      have ht : Tendsto (fun x : ℝ =>
          -(1 / 6 : ℝ) + (3 - (x⁻¹) ^ 2) / 4 * (x ^ 5 * (prolateL x - (2 / x + 2 / (3 * x ^ 3)))))
          atTop (𝓝 (-(1 / 6 : ℝ) + (3 - 0 ^ 2) / 4 * (2 / 5))) :=
        tendsto_const_nhds.add
          (((tendsto_const_nhds.sub (tendsto_inv_atTop_zero.pow 2)).div_const 4).mul tendsto_prolateL_rem5)
      rw [show -(1 / 6 : ℝ) + (3 - (0 : ℝ) ^ 2) / 4 * (2 / 5) = 2 / 15 by norm_num] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : x ≠ 0 := by linarith
      simp only [prolateQ2]; field_simp [hx0]; ring
    have hQ22_top : Tendsto (fun x : ℝ => x ^ 2 * ((x ^ 2 - 1) * prolateQ22Deriv x))
        atTop (𝓝 (-(24 / 5 : ℝ))) := by
      have ht : Tendsto (fun x : ℝ =>
          (-6 + 2 * (x⁻¹) ^ 2) / (1 - (x⁻¹) ^ 2) +
            3 * (1 - (x⁻¹) ^ 2) * (x ^ 5 * (prolateL x - (2 / x + 2 / (3 * x ^ 3)))))
          atTop (𝓝 ((-6 + 2 * 0 ^ 2) / (1 - 0 ^ 2) + 3 * (1 - 0 ^ 2) * (2 / 5))) :=
        ((tendsto_const_nhds.add ((tendsto_inv_atTop_zero.pow 2).const_mul 2)).div
          (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.pow 2)) (by norm_num)).add
          (((tendsto_const_nhds.sub (tendsto_inv_atTop_zero.pow 2)).const_mul 3).mul tendsto_prolateL_rem5)
      rw [show (-6 + 2 * (0 : ℝ) ^ 2) / (1 - 0 ^ 2) + 3 * (1 - 0 ^ 2) * (2 / 5) = -(24 / 5) by norm_num] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : x ≠ 0 := by linarith
      have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
      simp only [prolateQ22Deriv]; field_simp [hx0, hx2]; ring
    have hfac2 : Tendsto (fun x : ℝ => 4 / (3 * (1 - (x⁻¹) ^ 2) ^ 2)) atTop (𝓝 (4 / 3 : ℝ)) := by
      have h : Tendsto (fun x : ℝ => 4 / (3 * (1 - (x⁻¹) ^ 2) ^ 2)) atTop (𝓝 (4 / (3 * (1 - 0 ^ 2) ^ 2))) :=
        (tendsto_const_nhds (x := (4 : ℝ))).div
          ((((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.pow 2)).pow 2).const_mul (3 : ℝ)) (by norm_num)
      simpa using h
    have hnum := ((hQ2_top.const_mul 2).add hfac2).const_mul 24
    have hden := hQ22_top.pow 2
    have hq := hnum.div hden (by norm_num)
    rw [show 24 * (2 * (2 / 15 : ℝ) + 4 / 3) / (-(24 / 5)) ^ 2 = 5 / 3 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
    simp only [muPot2, Pi.div_apply]; field_simp [hx0, hx2]
  · -- muPot2 (𝓝[>] 1) → 2
    have hden_one : Tendsto (fun x : ℝ => (x ^ 2 - 1) ^ 2 * prolateQ22Deriv x) (𝓝[>] 1) (𝓝 (-4 : ℝ)) := by
      have h1 : Tendsto (fun x : ℝ => 3 * x * (x + 1) ^ 2 * (x - 1) * ((x - 1) * prolateL x) -
          (6 * x ^ 4 - 10 * x ^ 2 + 8)) (𝓝[>] 1)
          (𝓝 (3 * 1 * (1 + 1) ^ 2 * (1 - 1) * 0 - (6 * 1 ^ 4 - 10 * 1 ^ 2 + 8))) := by
        have hp : ContinuousAt (fun x : ℝ => 3 * x * (x + 1) ^ 2 * (x - 1)) 1 := by fun_prop
        have hq : ContinuousAt (fun x : ℝ => 6 * x ^ 4 - 10 * x ^ 2 + 8) 1 := by fun_prop
        exact ((hp.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_sub_one_mul_prolateL).sub
          (hq.tendsto.mono_left nhdsWithin_le_nhds)
      rw [show 3 * (1 : ℝ) * (1 + 1) ^ 2 * (1 - 1) * 0 - (6 * 1 ^ 4 - 10 * 1 ^ 2 + 8) = -4 by norm_num] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
      simp only [prolateQ22Deriv]; field_simp [hx2]; ring
    have hterm_one : Tendsto (fun x : ℝ => (x ^ 2 - 1) ^ 2 * (2 * prolateQ2 x / x)) (𝓝[>] 1) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ =>
          (x + 1) ^ 2 * (x - 1) * (3 * x ^ 2 - 1) / (2 * x) * ((x - 1) * prolateL x) -
            3 * (x ^ 2 - 1) ^ 2) (𝓝[>] 1)
          (𝓝 ((1 + 1) ^ 2 * (1 - 1) * (3 * 1 ^ 2 - 1) / (2 * 1) * 0 - 3 * (1 ^ 2 - 1) ^ 2)) := by
        have hp : ContinuousAt (fun x : ℝ => (x + 1) ^ 2 * (x - 1) * (3 * x ^ 2 - 1) / (2 * x)) 1 := by
          fun_prop (disch := norm_num)
        have hq : ContinuousAt (fun x : ℝ => 3 * (x ^ 2 - 1) ^ 2) 1 := by fun_prop
        exact ((hp.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_sub_one_mul_prolateL).sub
          (hq.tendsto.mono_left nhdsWithin_le_nhds)
      rw [show ((1 : ℝ) + 1) ^ 2 * (1 - 1) * (3 * 1 ^ 2 - 1) / (2 * 1) * 0 - 3 * (1 ^ 2 - 1) ^ 2 = 0 by norm_num] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      have hx0 : x ≠ 0 := by linarith
      simp only [prolateQ2]; field_simp [hx0]; ring
    have hq := ((hterm_one.add (tendsto_const_nhds (x := (4 / 3 : ℝ)))).const_mul 24).div
      (hden_one.pow 2) (by norm_num)
    rw [show 24 * ((0 : ℝ) + 4 / 3) / (-4) ^ 2 = 2 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
    simp only [muPot2, Pi.div_apply]; field_simp [hx2]
  · -- muPot0 atTop → 5/3
    have hQ2_top : Tendsto (fun x : ℝ => x ^ 3 * prolateQ2 x) atTop (𝓝 (2 / 15 : ℝ)) := by
      have ht : Tendsto (fun x : ℝ =>
          -(1 / 6 : ℝ) + (3 - (x⁻¹) ^ 2) / 4 * (x ^ 5 * (prolateL x - (2 / x + 2 / (3 * x ^ 3)))))
          atTop (𝓝 (-(1 / 6 : ℝ) + (3 - 0 ^ 2) / 4 * (2 / 5))) :=
        tendsto_const_nhds.add
          (((tendsto_const_nhds.sub (tendsto_inv_atTop_zero.pow 2)).div_const 4).mul tendsto_prolateL_rem5)
      rw [show -(1 / 6 : ℝ) + (3 - (0 : ℝ) ^ 2) / 4 * (2 / 5) = 2 / 15 by norm_num] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : x ≠ 0 := by linarith
      simp only [prolateQ2]; field_simp [hx0]; ring
    have hQ2d_top : Tendsto (fun x : ℝ => x ^ 2 * ((x ^ 2 - 1) * prolateQ2Deriv x))
        atTop (𝓝 (-(2 / 5 : ℝ))) := by
      have ht : Tendsto (fun x : ℝ =>
          -(1 : ℝ) + (3 / 2 : ℝ) * (1 - (x⁻¹) ^ 2) * (x ^ 5 * (prolateL x - (2 / x + 2 / (3 * x ^ 3)))))
          atTop (𝓝 (-(1 : ℝ) + (3 / 2 : ℝ) * (1 - 0 ^ 2) * (2 / 5))) :=
        tendsto_const_nhds.add
          (((tendsto_const_nhds.sub (tendsto_inv_atTop_zero.pow 2)).const_mul (3 / 2 : ℝ)).mul tendsto_prolateL_rem5)
      rw [show -(1 : ℝ) + (3 / 2 : ℝ) * (1 - (0 : ℝ) ^ 2) * (2 / 5) = -(2 / 5) by norm_num] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : x ≠ 0 := by linarith
      have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
      simp only [prolateQ2Deriv]; field_simp [hx0, hx2]; ring
    have hq := (hQ2_top.const_mul 2).div (hQ2d_top.pow 2) (by norm_num)
    rw [show 2 * (2 / 15 : ℝ) / (-(2 / 5)) ^ 2 = 5 / 3 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    simp only [muPot0, Pi.div_apply]; field_simp [hx0]
  · -- muPot0 ξ₀ - (prolateL ξ₀ - 3) → 0 as ξ₀ → 1⁺
    have hden_one : Tendsto (fun x : ℝ => (x ^ 2 - 1) * prolateQ2Deriv x) (𝓝[>] 1) (𝓝 (-1 : ℝ)) := by
      have h1 : Tendsto (fun x : ℝ => (3 / 2 : ℝ) * x * (x + 1) * ((x - 1) * prolateL x) - (3 * x ^ 2 - 2))
          (𝓝[>] 1) (𝓝 ((3 / 2 : ℝ) * 1 * (1 + 1) * 0 - (3 * 1 ^ 2 - 2))) := by
        have hp : ContinuousAt (fun x : ℝ => (3 / 2 : ℝ) * x * (x + 1)) 1 := by fun_prop
        have hq : ContinuousAt (fun x : ℝ => 3 * x ^ 2 - 2) 1 := by fun_prop
        exact ((hp.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_sub_one_mul_prolateL).sub
          (hq.tendsto.mono_left nhdsWithin_le_nhds)
      rw [show (3 / 2 : ℝ) * 1 * (1 + 1) * 0 - (3 * 1 ^ 2 - 2) = -1 by norm_num] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
      simp only [prolateQ2Deriv]; field_simp [hx2]; ring
    -- Write muPot0 x - (L - 3) = [(2*Q2/x - (L - 3)) - (L - 3)*(((x^2-1)*Q2')^2 - 1)] / ((x^2-1)*Q2')^2
    -- Note 2*Q2/x - (L - 3) = (3x + 1)/(2x) * ((x - 1)*L) → 0
    -- And (L - 3)*(((x^2-1)*Q2')^2 - 1) = (L - 3)*((x^2-1)*Q2' - 1)*((x^2-1)*Q2' + 1)
    -- where (x^2-1)*Q2' + 1 = (3/2)*x*(x+1)*((x-1)*L) - 3*(x+1)*(x-1)!
    -- So (L - 3)*((x^2-1)*Q2' + 1) has terms (x-1)*L^2, (x-1)*L, (x-1) → 0!!
    have hA : Tendsto (fun x : ℝ => (3 * x + 1) / (2 * x) * ((x - 1) * prolateL x)) (𝓝[>] 1) (𝓝 0) := by
      have hp : ContinuousAt (fun x : ℝ => (3 * x + 1) / (2 * x)) 1 := by fun_prop (disch := norm_num)
      simpa using (hp.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_sub_one_mul_prolateL
    have hB : Tendsto (fun x : ℝ => (prolateL x - 3) * ((x ^ 2 - 1) * prolateQ2Deriv x + 1)) (𝓝[>] 1) (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ =>
          (3 / 2 : ℝ) * x * (x + 1) * ((x - 1) * (prolateL x) ^ 2) -
          (9 / 2 * x * (x + 1) + 3 * (x + 1)) * ((x - 1) * prolateL x) +
          9 * (x + 1) * (x - 1)) (𝓝[>] 1)
          (𝓝 ((3 / 2 : ℝ) * 1 * (1 + 1) * 0 - (9 / 2 * 1 * (1 + 1) + 3 * (1 + 1)) * 0 + 9 * (1 + 1) * (1 - 1))) := by
        have hp1 : ContinuousAt (fun x : ℝ => (3 / 2 : ℝ) * x * (x + 1)) 1 := by fun_prop
        have hp2 : ContinuousAt (fun x : ℝ => 9 / 2 * x * (x + 1) + 3 * (x + 1)) 1 := by fun_prop
        have hp3 : ContinuousAt (fun x : ℝ => 9 * (x + 1) * (x - 1)) 1 := by fun_prop
        exact (((hp1.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_sub_one_mul_prolateL_sq).sub
          ((hp2.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_sub_one_mul_prolateL)).add
          (hp3.tendsto.mono_left nhdsWithin_le_nhds)
      rw [show (3 / 2 : ℝ) * 1 * (1 + 1) * 0 - (9 / 2 * 1 * (1 + 1) + 3 * (1 + 1)) * 0 + 9 * (1 + 1) * (1 - 1) = 0 by norm_num] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
      simp only [prolateQ2Deriv]; field_simp [hx2]; ring
    have hnum : Tendsto (fun x : ℝ =>
        (3 * x + 1) / (2 * x) * ((x - 1) * prolateL x) -
        ((prolateL x - 3) * ((x ^ 2 - 1) * prolateQ2Deriv x + 1)) * ((x ^ 2 - 1) * prolateQ2Deriv x - 1))
        (𝓝[>] 1) (𝓝 0) := by
      have h := hA.sub (hB.mul (hden_one.sub (tendsto_const_nhds (x := (1 : ℝ)))))
      simpa using h
    have hq := hnum.div (hden_one.pow 2) (by norm_num)
    rw [show (0 : ℝ) / (-1 : ℝ) ^ 2 = 0 by norm_num] at hq
    have hden_ne : ∀ᶠ x in 𝓝[>] (1 : ℝ), ((x ^ 2 - 1) * prolateQ2Deriv x) ^ 2 ≠ 0 := by
      filter_upwards [hden_one.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx
      exact pow_ne_zero 2 (ne_of_lt hx)
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hden_ne] with x (hx : 1 < x) hne
    have hx0 : x ≠ 0 := by linarith
    set D := (x ^ 2 - 1) * prolateQ2Deriv x
    have hD : D ≠ 0 := fun h => hne (by simp [D, h])
    simp only [muPot0, prolateQ2, Pi.div_apply]
    change ((3 * x + 1) / (2 * x) * ((x - 1) * prolateL x) -
      (prolateL x - 3) * (D + 1) * (D - 1)) / D ^ 2 =
      2 * ((3 * x ^ 2 - 1) / 4 * prolateL x - 3 / 2 * x) / (x * D ^ 2) - (prolateL x - 3)
    field_simp [hx0, hD]; ring

/-- Theorem 2(C) (Slender-rod r^2/(15*log(2r)) intrinsic viscosity asymptotic): Defining mu_ns(r) via the inverse-Eshelby formula (1/5)*(S_0^-1 + 2*S_1^-1 + 2*S_2^-1) at xi = r/sqrt(r^2 - 1), proves mu_ns(r) and mu_ns(r) - mu_ps(r) are asymptotic to r^2/(15*log(2r)) as r -> infty given -9/5 < mu_ps(r) <= 2/5 + (1/5)*muPot0(xi(r)). 3D exterior Stokes derivation of Eshelby/potential-flow inequalities is not formalized. -/
theorem thm2C_slender_rod_asymptotic
    (μ_ps : ℝ → ℝ)
    (h_lb : ∀ r : ℝ, 1 < r → -(9 / 5 : ℝ) < μ_ps r)
    (h_ub : ∀ r : ℝ, 1 < r → μ_ps r ≤ 2 / 5 + (1 / 5 : ℝ) * muPot0 (r / Real.sqrt (r ^ 2 - 1))) :
    let μ_ns : ℝ → ℝ := fun r =>
      let ξ := r / Real.sqrt (r ^ 2 - 1)
      (1 / 5 : ℝ) * ((eshelbyS0Prolate ξ)⁻¹ + 2 * (eshelbyS1Prolate ξ)⁻¹ +
        2 * (eshelbyS2Prolate ξ)⁻¹)
    Tendsto (fun r => μ_ns r / (r ^ 2 / (15 * Real.log (2 * r)))) atTop (𝓝 1) ∧
    Tendsto (fun r => (μ_ns r - μ_ps r) / (r ^ 2 / (15 * Real.log (2 * r)))) atTop (𝓝 1) := by
  dsimp only
  let ξ : ℝ → ℝ := fun r => r / Real.sqrt (r ^ 2 - 1)
  have hξ_gt1 : ∀ r : ℝ, 1 < r → 1 < ξ r := by
    intro r hr
    have hr2 : 0 < r ^ 2 - 1 := by nlinarith
    simp only [ξ]
    rw [one_lt_div (Real.sqrt_pos.mpr hr2), Real.sqrt_lt' (by linarith)]
    linarith
  have hξ_sq_sub : ∀ r : ℝ, 1 < r → (ξ r) ^ 2 - 1 = 1 / (r ^ 2 - 1) := by
    intro r hr
    have hr2 : 0 < r ^ 2 - 1 := by nlinarith
    simp only [ξ, div_pow, Real.sq_sqrt (le_of_lt hr2)]
    field_simp [ne_of_gt hr2]; ring
  have hξ_tend1 : Tendsto ξ atTop (𝓝[>] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun r : ℝ => (Real.sqrt (1 - (r⁻¹) ^ 2))⁻¹) atTop (𝓝 1) := by
        have hsub : Tendsto (fun r : ℝ => (1 : ℝ) - (r⁻¹) ^ 2) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.pow 2)
        have h := ((Real.continuous_sqrt.tendsto 1).comp hsub).inv₀ (by norm_num)
        simpa using h
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hr0 : 0 < r := by linarith
      have hr2 : 0 < r ^ 2 - 1 := by nlinarith
      simp only [ξ]
      have hsq : Real.sqrt (r ^ 2 - 1) = r * Real.sqrt (1 - (r⁻¹) ^ 2) := by
        conv_rhs => arg 1; rw [← Real.sqrt_sq (le_of_lt hr0)]
        rw [← Real.sqrt_mul (sq_nonneg r)]
        congr 1; field_simp [ne_of_gt hr0]
      rw [hsq, div_mul_eq_div_div, div_self (ne_of_gt hr0), one_div]
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      exact hξ_gt1 r hr
  -- prolateL (ξ r) = 2 * Real.log (r + √(r^2 - 1))
  have hL_eq : ∀ r : ℝ, 1 < r → prolateL (ξ r) = 2 * Real.log (r + Real.sqrt (r ^ 2 - 1)) := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hr2 : 0 < r ^ 2 - 1 := by nlinarith
    have hs_pos : 0 < Real.sqrt (r ^ 2 - 1) := Real.sqrt_pos.mpr hr2
    have hdiff_pos : 0 < r - Real.sqrt (r ^ 2 - 1) := by
      have : Real.sqrt (r ^ 2 - 1) < r := by rw [Real.sqrt_lt' hr0]; linarith
      linarith
    have hsum_pos : 0 < r + Real.sqrt (r ^ 2 - 1) := by positivity
    have hprod : (r + Real.sqrt (r ^ 2 - 1)) * (r - Real.sqrt (r ^ 2 - 1)) = 1 := by
      have hsq := Real.sq_sqrt (le_of_lt hr2)
      nlinarith
    have hquot : (ξ r + 1) / (ξ r - 1) = (r + Real.sqrt (r ^ 2 - 1)) ^ 2 := by
      simp only [ξ]
      have h1 : (r / Real.sqrt (r ^ 2 - 1) + 1) / (r / Real.sqrt (r ^ 2 - 1) - 1) =
          (r + Real.sqrt (r ^ 2 - 1)) / (r - Real.sqrt (r ^ 2 - 1)) := by
        field_simp [ne_of_gt hs_pos, ne_of_gt hdiff_pos]
      rw [h1, div_eq_iff (ne_of_gt hdiff_pos)]
      nlinarith [hprod]
    simp only [prolateL, hquot, Real.log_pow]; norm_num
  have hlog2r_top : Tendsto (fun r : ℝ => Real.log (2 * r)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have hL_div_log : Tendsto (fun r : ℝ => prolateL (ξ r) / (2 * Real.log (2 * r))) atTop (𝓝 1) := by
    have hrat : Tendsto (fun r : ℝ => Real.log ((1 + Real.sqrt (1 - (r⁻¹) ^ 2)) / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => (1 + Real.sqrt (1 - (r⁻¹) ^ 2)) / 2) atTop (𝓝 1) := by
        have hsub : Tendsto (fun r : ℝ => (1 : ℝ) - (r⁻¹) ^ 2) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.pow 2)
        have hs := (Real.continuous_sqrt.tendsto 1).comp hsub
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hs).div_const 2
        convert h using 2; simp; norm_num
      have h2 : Tendsto (fun r : ℝ => Real.log ((1 + Real.sqrt (1 - (r⁻¹) ^ 2)) / 2)) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      simpa [Real.log_one] using h2
    have hdiv0 : Tendsto (fun r : ℝ =>
        Real.log ((1 + Real.sqrt (1 - (r⁻¹) ^ 2)) / 2) / Real.log (2 * r)) atTop (𝓝 0) :=
      hrat.div_atTop hlog2r_top
    have ht : Tendsto (fun r : ℝ =>
        1 + Real.log ((1 + Real.sqrt (1 - (r⁻¹) ^ 2)) / 2) / Real.log (2 * r)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv0
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := by linarith
    have hr2 : 0 < r ^ 2 - 1 := by nlinarith
    have hlog_pos : 0 < Real.log (2 * r) := Real.log_pos (by linarith)
    have hsq : Real.sqrt (r ^ 2 - 1) = r * Real.sqrt (1 - (r⁻¹) ^ 2) := by
      conv_rhs => arg 1; rw [← Real.sqrt_sq (le_of_lt hr0)]
      rw [← Real.sqrt_mul (sq_nonneg r)]
      congr 1; field_simp [ne_of_gt hr0]
    have harg : r + Real.sqrt (r ^ 2 - 1) = (2 * r) * ((1 + Real.sqrt (1 - (r⁻¹) ^ 2)) / 2) := by
      rw [hsq]; ring
    have hpos1 : 0 < (1 + Real.sqrt (1 - (r⁻¹) ^ 2)) / 2 := by positivity
    rw [hL_eq r hr, harg, Real.log_mul (by positivity) (ne_of_gt hpos1),
      mul_div_mul_left _ _ two_ne_zero, one_add_div (ne_of_gt hlog_pos), add_comm]
  -- (r^2 / (3 * log(2r))) * S0(ξ r) → 1
  have hS0_asymp : Tendsto (fun r : ℝ => (r ^ 2 / (3 * Real.log (2 * r))) * eshelbyS0Prolate (ξ r))
      atTop (𝓝 1) := by
    have hfac1 : Tendsto (fun r : ℝ => r ^ 2 / (r ^ 2 - 1)) atTop (𝓝 1) := by
      have h : Tendsto (fun x : ℝ => (1 : ℝ) / (1 - (x⁻¹) ^ 2)) atTop (𝓝 ((1 : ℝ) / (1 - 0 ^ 2))) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.pow 2)) (by norm_num)
      rw [show (1 : ℝ) / (1 - (0 : ℝ) ^ 2) = 1 by norm_num] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hr0 : r ≠ 0 := by linarith
      have hr2 : r ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hr0, hr2]
    have hfac2 : Tendsto (fun r : ℝ => (2 * r ^ 2 + 1) / (r ^ 2 - 1)) atTop (𝓝 2) := by
      have h : Tendsto (fun x : ℝ => (2 + (x⁻¹) ^ 2) / (1 - (x⁻¹) ^ 2)) atTop (𝓝 ((2 + 0 ^ 2) / (1 - 0 ^ 2))) :=
        ((tendsto_const_nhds (x := (2 : ℝ))).add (tendsto_inv_atTop_zero.pow 2)).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.pow 2)) (by norm_num)
      rw [show (2 + (0 : ℝ) ^ 2) / (1 - 0 ^ 2) = 2 by norm_num] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hr0 : r ≠ 0 := by linarith
      have hr2 : r ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hr0, hr2]
    have hinvlog : Tendsto (fun r : ℝ => (Real.log (2 * r))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlog2r_top
    have hξ1 : Tendsto ξ atTop (𝓝 1) := hξ_tend1.mono_right nhdsWithin_le_nhds
    have ht : Tendsto (fun r : ℝ =>
        (r ^ 2 / (r ^ 2 - 1)) *
          (-(1 / 2 : ℝ) * (Real.log (2 * r))⁻¹ +
            (1 / 2 : ℝ) * ((2 * r ^ 2 + 1) / (r ^ 2 - 1)) *
              (ξ r * (prolateL (ξ r) / (2 * Real.log (2 * r))) - (Real.log (2 * r))⁻¹)))
        atTop (𝓝 (1 * (-(1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 * (1 * 1 - 0)))) :=
      hfac1.mul ((hinvlog.const_mul (-(1 / 2 : ℝ))).add
        ((hfac2.const_mul (1 / 2 : ℝ)).mul ((hξ1.mul hL_div_log).sub hinvlog)))
    rw [show (1 : ℝ) * (-(1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 * (1 * 1 - 0)) = 1 by norm_num] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hr2 : r ^ 2 - 1 ≠ 0 := by nlinarith
    have hlog_ne : Real.log (2 * r) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    have hξ2 : (ξ r) ^ 2 - 1 = 1 / (r ^ 2 - 1) := hξ_sq_sub r hr
    have hξsq : (ξ r) ^ 2 = r ^ 2 / (r ^ 2 - 1) := by
      have : (ξ r) ^ 2 = 1 + 1 / (r ^ 2 - 1) := by linarith
      rw [this]; field_simp [hr2]; ring
    simp only [eshelbyS0Prolate, prolateI12, prolateN1, hξsq]
    field_simp [hr2, hlog_ne]; ring
  -- Log^2 / r^2 → 0 and log / r^2 → 0
  have hlog_div_r2 : Tendsto (fun r : ℝ => Real.log (2 * r) / r ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => 4 * (2 : ℝ) ^ ((1 : ℝ) / 4) * r ^ (-(7 : ℝ) / 4)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hr0 : 0 < r := by linarith
      have hlog_pos : 0 < Real.log (2 * r) := Real.log_pos (by linarith)
      rw [Real.norm_eq_abs, abs_of_pos (div_pos hlog_pos (sq_pos_of_pos hr0))]
      have hle := log_le_four_rpow_quarter (show 0 < 2 * r by linarith)
      rw [Real.mul_rpow (by norm_num) (le_of_lt hr0)] at hle
      calc Real.log (2 * r) / r ^ 2
          ≤ (4 * (2 : ℝ) ^ ((1 : ℝ) / 4) * r ^ ((1 : ℝ) / 4)) / r ^ 2 := by
            gcongr; linarith
        _ = 4 * (2 : ℝ) ^ ((1 : ℝ) / 4) * r ^ (-(7 : ℝ) / 4) := by
            rw [mul_div_assoc, ← Real.rpow_natCast r 2, ← Real.rpow_sub hr0]; norm_num
    · have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 7 / 4 by norm_num)).const_mul (4 * (2 : ℝ) ^ ((1 : ℝ) / 4))
      simpa [show -((7 : ℝ) / 4) = -(7 : ℝ) / 4 by ring] using ht
  have hlog2_div_r2 : Tendsto (fun r : ℝ => (Real.log (2 * r)) ^ 2 / r ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => 16 * Real.sqrt 2 * r ^ (-(3 : ℝ) / 2)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hr0 : 0 < r := by linarith
      have hlog_pos : 0 < Real.log (2 * r) := Real.log_pos (by linarith)
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (sq_pos_of_pos hlog_pos) (sq_pos_of_pos hr0))]
      have hle := log_le_four_rpow_quarter (show 0 < 2 * r by linarith)
      have hsq : (Real.log (2 * r)) ^ 2 ≤ 16 * Real.sqrt 2 * r ^ ((1 : ℝ) / 2) := by
        have h1 := pow_le_pow_left₀ (le_of_lt hlog_pos) hle 2
        have h2 : (4 * (2 * r) ^ ((1 : ℝ) / 4)) ^ 2 = 16 * Real.sqrt 2 * r ^ ((1 : ℝ) / 2) := by
          rw [mul_pow, ← Real.rpow_natCast ((2 * r) ^ ((1 : ℝ) / 4)) 2,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * r),
            show ((1 : ℝ) / 4) * (2 : ℕ) = 1 / 2 by norm_num,
            Real.mul_rpow (by norm_num) (le_of_lt hr0), ← Real.sqrt_eq_rpow]
          norm_num; ring
        linarith
      calc (Real.log (2 * r)) ^ 2 / r ^ 2
          ≤ (16 * Real.sqrt 2 * r ^ ((1 : ℝ) / 2)) / r ^ 2 := by gcongr
        _ = 16 * Real.sqrt 2 * r ^ (-(3 : ℝ) / 2) := by
            rw [mul_div_assoc, ← Real.rpow_natCast r 2, ← Real.rpow_sub hr0]; norm_num
    · have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).const_mul (16 * Real.sqrt 2)
      simpa [show -((3 : ℝ) / 2) = -(3 : ℝ) / 2 by ring] using ht
  -- S1(ξ r) → 1/2 and S2(ξ r) → 1/2
  have hS1_lim : Tendsto (fun r : ℝ => eshelbyS1Prolate (ξ r)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hN1 : Tendsto (fun r : ℝ => prolateN1 (ξ r)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (x + 1) * (x / 2) * ((x - 1) * prolateL x) - (x ^ 2 - 1))
          (𝓝[>] 1) (𝓝 0) := by
        have hp : ContinuousAt (fun x : ℝ => (x + 1) * (x / 2)) 1 := by fun_prop
        have hq : ContinuousAt (fun x : ℝ => x ^ 2 - 1) 1 := by fun_prop
        have h := ((hp.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_sub_one_mul_prolateL).sub
          (hq.tendsto.mono_left nhdsWithin_le_nhds)
        simpa using h
      have hN1_1 : Tendsto prolateN1 (𝓝[>] 1) (𝓝 0) := h1.congr' (by filter_upwards with x; simp only [prolateN1]; ring)
      exact hN1_1.comp hξ_tend1
    have hξ1 : Tendsto ξ atTop (𝓝 1) := hξ_tend1.mono_right nhdsWithin_le_nhds
    have ht := (((hξ1.pow 2).const_mul (2 : ℝ)).sub (tendsto_const_nhds (x := (1 : ℝ)))).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hN1.const_mul (3 : ℝ))).div_const 2)
    rw [show (2 * (1 : ℝ) ^ 2 - 1) * ((1 - 3 * 0) / 2) = 1 / 2 by norm_num] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hξ2 : (ξ r) ^ 2 - 1 ≠ 0 := by nlinarith [hξ_gt1 r hr]
    simp only [eshelbyS1Prolate, prolateI12]; field_simp [hξ2]
  have hS2_lim : Tendsto (fun r : ℝ => eshelbyS2Prolate (ξ r)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hI12_0 : Tendsto (fun r : ℝ => prolateI12 (ξ r)) atTop (𝓝 0) := by
      have hξ1 : Tendsto ξ atTop (𝓝 1) := hξ_tend1.mono_right nhdsWithin_le_nhds
      have hrat0 : Tendsto (fun r : ℝ => ((ξ r) ^ 2 - 1) / (2 * (ξ r) ^ 2 - 1)) atTop (𝓝 0) := by
        have ht : Tendsto (fun r : ℝ => ((ξ r) ^ 2 - 1) / (2 * (ξ r) ^ 2 - 1)) atTop (𝓝 ((1 ^ 2 - 1) / (2 * 1 ^ 2 - 1))) :=
          ((hξ1.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))).div
            (((hξ1.pow 2).const_mul (2 : ℝ)).sub (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
        simpa using ht
      have h := hS1_lim.mul hrat0
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hξ2 : (ξ r) ^ 2 - 1 ≠ 0 := by nlinarith [hξ_gt1 r hr]
      have h2x : 2 * (ξ r) ^ 2 - 1 ≠ 0 := by nlinarith [hξ_gt1 r hr]
      simp only [eshelbyS1Prolate]; field_simp [hξ2, h2x]
    have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub hI12_0).div_const 2
    rw [show ((1 : ℝ) - 0) / 2 = 1 / 2 by norm_num] at ht
    exact ht
  -- Main limit 1: μ_ns r / (r^2 / (15 * log(2r))) → 1
  have hμns_lim : Tendsto (fun r : ℝ =>
      ((1 / 5 : ℝ) * ((eshelbyS0Prolate (ξ r))⁻¹ + 2 * (eshelbyS1Prolate (ξ r))⁻¹ +
        2 * (eshelbyS2Prolate (ξ r))⁻¹)) / (r ^ 2 / (15 * Real.log (2 * r)))) atTop (𝓝 1) := by
    have ht1 : Tendsto (fun r : ℝ => ((r ^ 2 / (3 * Real.log (2 * r))) * eshelbyS0Prolate (ξ r))⁻¹)
        atTop (𝓝 1) := by simpa using hS0_asymp.inv₀ one_ne_zero
    have ht2 : Tendsto (fun r : ℝ =>
        (3 * (2 * (eshelbyS1Prolate (ξ r))⁻¹ + 2 * (eshelbyS2Prolate (ξ r))⁻¹)) *
          (Real.log (2 * r) / r ^ 2)) atTop (𝓝 0) := by
      have hbd : Tendsto (fun r : ℝ => 3 * (2 * (eshelbyS1Prolate (ξ r))⁻¹ + 2 * (eshelbyS2Prolate (ξ r))⁻¹))
          atTop (𝓝 (3 * (2 * (1 / 2 : ℝ)⁻¹ + 2 * (1 / 2 : ℝ)⁻¹))) :=
        (((hS1_lim.inv₀ (by norm_num)).const_mul 2).add ((hS2_lim.inv₀ (by norm_num)).const_mul 2)).const_mul 3
      simpa using hbd.mul hlog_div_r2
    have hsum := ht1.add ht2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hr0 : r ≠ 0 := by linarith
    have hlog_ne : Real.log (2 * r) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    have hS0_ne : eshelbyS0Prolate (ξ r) ≠ 0 :=
      ne_of_gt (thm2C_eshelby_eigenvalue_bounds.1 (ξ r) (hξ_gt1 r hr)).2.1
    field_simp [hr0, hlog_ne, hS0_ne]; ring
  refine ⟨hμns_lim, ?_⟩
  -- Main limit 2: μ_ps r / (r^2 / (15 * log(2r))) → 0 by squeeze!
  have hμps_div : Tendsto (fun r : ℝ => μ_ps r / (r ^ 2 / (15 * Real.log (2 * r)))) atTop (𝓝 0) := by
    have hlo : Tendsto (fun r : ℝ => -(9 / 5 : ℝ) / (r ^ 2 / (15 * Real.log (2 * r)))) atTop (𝓝 0) := by
      have h := hlog_div_r2.const_mul (-27 : ℝ)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hr0 : r ≠ 0 := by linarith
      have hlog_ne : Real.log (2 * r) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
      field_simp [hr0, hlog_ne]; ring
    have hhi : Tendsto (fun r : ℝ => (2 / 5 + (1 / 5 : ℝ) * muPot0 (ξ r)) /
        (r ^ 2 / (15 * Real.log (2 * r)))) atTop (𝓝 0) := by
      have hpot_diff : Tendsto (fun r : ℝ => muPot0 (ξ r) - (prolateL (ξ r) - 3)) atTop (𝓝 0) :=
        thm2C_prolate_potential_flow_bounds.2.2.2.2.comp hξ_tend1
      have ht : Tendsto (fun r : ℝ =>
          (3 * (muPot0 (ξ r) - (prolateL (ξ r) - 3)) - 3) * (Real.log (2 * r) / r ^ 2) +
          6 * (prolateL (ξ r) / (2 * Real.log (2 * r))) * ((Real.log (2 * r)) ^ 2 / r ^ 2))
          atTop (𝓝 ((3 * 0 - 3) * 0 + 6 * 1 * 0)) :=
        (((hpot_diff.const_mul 3).sub tendsto_const_nhds).mul hlog_div_r2).add
          ((hL_div_log.const_mul 6).mul hlog2_div_r2)
      rw [show (3 * (0 : ℝ) - 3) * 0 + 6 * 1 * 0 = 0 by norm_num] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hr0 : r ≠ 0 := by linarith
      have hlog_ne : Real.log (2 * r) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
      field_simp [hr0, hlog_ne]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hden : 0 < r ^ 2 / (15 * Real.log (2 * r)) :=
        div_pos (sq_pos_of_pos (by linarith)) (mul_pos (by norm_num) (Real.log_pos (by linarith)))
      exact div_le_div_of_nonneg_right (le_of_lt (h_lb r hr)) (le_of_lt hden)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hden : 0 < r ^ 2 / (15 * Real.log (2 * r)) :=
        div_pos (sq_pos_of_pos (by linarith)) (mul_pos (by norm_num) (Real.log_pos (by linarith)))
      exact div_le_div_of_nonneg_right (h_ub r hr) (le_of_lt hden)
  have hsub := hμns_lim.sub hμps_div
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards with r
  rw [sub_div]

/-- Theorem 2(C) (Slender-rod O(r^2/log r) dilute advantage): Derives dilute superfluidity floor and efficiency scaling as phi -> 0+ at each fixed r > 1 with mu_ps_coeff(r) < mu_ns_coeff(r) and their O(r^2/log r) asymptotics as r -> infty from assumed dilute expansions and gap asymptotic. -/
theorem thm2C_slender_rod_dilute_advantage
    (μ_ns_coeff μ_ps_coeff : ℝ → ℝ)
    (hgap_asymp : Tendsto (fun r => (μ_ns_coeff r - μ_ps_coeff r) /
      (r ^ 2 / (15 * Real.log (2 * r)))) atTop (𝓝 1))
    (μ_ns μ_ps : ℝ → ℝ → ℝ)
    (h_dil_ns : ∀ r : ℝ, 1 < r →
      (fun φ => μ_ns r φ - (1 + μ_ns_coeff r * φ)) =o[𝓝[>] (0 : ℝ)] id)
    (h_dil_ps : ∀ r : ℝ, 1 < r →
      (fun φ => μ_ps r φ - (1 + μ_ps_coeff r * φ)) =o[𝓝[>] (0 : ℝ)] id) :
    (∀ r : ℝ, 1 < r → μ_ps_coeff r < μ_ns_coeff r →
      Tendsto (fun φ => φ * superfluidityFloor (μ_ns r φ) (μ_ps r φ))
        (𝓝[>] 0) (𝓝 ((μ_ns_coeff r - μ_ps_coeff r)⁻¹)) ∧
      Tendsto (fun φ => stokesCarnotCeiling (μ_ns r φ) (μ_ps r φ) / φ)
        (𝓝[>] 0) (𝓝 ((μ_ns_coeff r - μ_ps_coeff r) / 4))) ∧
    Tendsto (fun r => ((μ_ns_coeff r - μ_ps_coeff r)⁻¹) /
      (15 * Real.log (2 * r) / r ^ 2)) atTop (𝓝 1) ∧
    Tendsto (fun r => ((μ_ns_coeff r - μ_ps_coeff r) / 4) /
      (r ^ 2 / (60 * Real.log (2 * r)))) atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hlt
    have hf_div : Tendsto (fun φ => (μ_ns r φ - (1 + μ_ns_coeff r * φ)) / φ) (𝓝[>] 0) (𝓝 0) :=
      (h_dil_ns r hr).tendsto_div_nhds_zero
    have hg_div : Tendsto (fun φ => (μ_ps r φ - (1 + μ_ps_coeff r * φ)) / φ) (𝓝[>] 0) (𝓝 0) :=
      (h_dil_ps r hr).tendsto_div_nhds_zero
    have hφ0 : Tendsto (fun φ : ℝ => φ) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hf1 : Tendsto (μ_ns r) (𝓝[>] 0) (𝓝 1) := by
      have ht := ((tendsto_const_nhds (x := (1 : ℝ))).add (hφ0.const_mul (μ_ns_coeff r))).add (hφ0.mul hf_div)
      simp only [mul_zero, add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
      field_simp [ne_of_gt hφ]; ring
    have hg1 : Tendsto (μ_ps r) (𝓝[>] 0) (𝓝 1) := by
      have ht := ((tendsto_const_nhds (x := (1 : ℝ))).add (hφ0.const_mul (μ_ps_coeff r))).add (hφ0.mul hg_div)
      simp only [mul_zero, add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
      field_simp [ne_of_gt hφ]; ring
    have hdiff_div : Tendsto (fun φ => (μ_ns r φ - μ_ps r φ) / φ)
        (𝓝[>] 0) (𝓝 (μ_ns_coeff r - μ_ps_coeff r)) := by
      have ht := ((tendsto_const_nhds (x := μ_ns_coeff r - μ_ps_coeff r)).add hf_div).sub hg_div
      simp only [add_zero, sub_zero] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
      field_simp [ne_of_gt hφ]; ring
    have hf_pos : ∀ᶠ φ in 𝓝[>] (0 : ℝ), 0 < μ_ns r φ := hf1.eventually (Ioi_mem_nhds zero_lt_one)
    have hg_pos : ∀ᶠ φ in 𝓝[>] (0 : ℝ), 0 < μ_ps r φ := hg1.eventually (Ioi_mem_nhds zero_lt_one)
    constructor
    · have hnum : Tendsto (fun φ => (μ_ns r φ) ^ 2) (𝓝[>] 0) (𝓝 1) := by simpa using hf1.pow 2
      have hquot := hnum.div hdiff_div (ne_of_gt (sub_pos.mpr hlt))
      rw [one_div] at hquot
      refine hquot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
      simp only [superfluidityFloor, Pi.div_apply]; field_simp [ne_of_gt hφ]
    · have hden : Tendsto (fun φ => (Real.sqrt (μ_ns r φ) + Real.sqrt (μ_ps r φ)) ^ 2) (𝓝[>] 0) (𝓝 4) := by
        have ht := ((Real.continuous_sqrt.tendsto 1 |>.comp hf1).add
          (Real.continuous_sqrt.tendsto 1 |>.comp hg1)).pow 2
        convert ht using 2; simp; norm_num
      have hquot := hdiff_div.div hden (by norm_num)
      refine hquot.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hf_pos, hg_pos] with φ (hφ : 0 < φ) hfp hgp
      simp only [stokesCarnotCeiling, Pi.div_apply]
      have hs_pos : 0 < Real.sqrt (μ_ns r φ) + Real.sqrt (μ_ps r φ) :=
        add_pos (Real.sqrt_pos.mpr hfp) (Real.sqrt_pos.mpr hgp)
      have hsf : Real.sqrt (μ_ns r φ) ^ 2 = μ_ns r φ := Real.sq_sqrt (le_of_lt hfp)
      have hsg : Real.sqrt (μ_ps r φ) ^ 2 = μ_ps r φ := Real.sq_sqrt (le_of_lt hgp)
      field_simp [ne_of_gt hφ, ne_of_gt hs_pos]; nlinarith [hsf, hsg]
  · have hinv : Tendsto (fun r => ((μ_ns_coeff r - μ_ps_coeff r) /
        (r ^ 2 / (15 * Real.log (2 * r))))⁻¹) atTop (𝓝 1) := by
      simpa using hgap_asymp.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hr0 : r ≠ 0 := by linarith
    have hlog_ne : Real.log (2 * r) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    field_simp [hr0, hlog_ne]
  · refine hgap_asymp.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hr0 : r ≠ 0 := by linarith
    have hlog_ne : Real.log (2 * r) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    field_simp [hr0, hlog_ne]; ring

end StokesianActiveLaws
