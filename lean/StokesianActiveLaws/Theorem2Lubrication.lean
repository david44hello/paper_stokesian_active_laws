-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import StokesianActiveLaws.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace StokesianActiveLaws

open scoped Topology
open Matrix MeasureTheory Filter

/-!
# Theorem 2 (Part D): Bravais-Lattice Sums, Local Squeeze Integral & Concentration Optimum

Partial formalization of Theorem 2(D) of v1; see `CLAIM_MAP.tsv` and each
theorem's doc comment for exact scope and hypotheses.
-/

/-- Theorem 2(D), antipodal contact pairing identity:
`(u + c)² + (-u + c)² = 2u² + 2c² ≥ 2c²`, attained uniquely at `u = 0`. -/
theorem thm2D_antipodal_pairing (u c : ℝ) :
    (u + c) ^ 2 + (-u + c) ^ 2 = 2 * u ^ 2 + 2 * c ^ 2 ∧
    2 * c ^ 2 ≤ (u + c) ^ 2 + (-u + c) ^ 2 := by
  constructor
  · ring
  · nlinarith [sq_nonneg u]

private lemma quadForm_tracelessStrain (Exx Eyy Exy Eyz Ezx x y z : ℝ) :
    quadForm (tracelessStrain Exx Eyy Exy Eyz Ezx) ![x, y, z] =
      Exx * x ^ 2 + Eyy * y ^ 2 + (-(Exx + Eyy)) * z ^ 2 +
        2 * Exy * x * y + 2 * Eyz * y * z + 2 * Ezx * z * x := by
  simp [quadForm, tracelessStrain, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- Theorem 2(D) (SC, BCC, and FCC Bravais-lattice zero-velocity quadratic sums): Unconditional proof of exact SC, BCC, and FCC Bravais-lattice quadratic sums at zero relative particle velocities (in units of ((2+eps)a)^2), with FCC sum >= 2*|E|^2. The infimum over particle velocities is not in a compared theorem (thm2D_antipodal_pairing remains proved as a library helper). -/
theorem thm2D_bravais_lattice_coercivity (Exx Eyy Exy Eyz Ezx : ℝ) :
    let E := tracelessStrain Exx Eyy Exy Eyz Ezx
    let Ezz := -(Exx + Eyy)
    let q (v : Fin 3 → ℝ) := (quadForm E v) ^ 2
    -- SC: 3 axes e1, e2, e3
    (q ![1, 0, 0] + q ![0, 1, 0] + q ![0, 0, 1] = Exx ^ 2 + Eyy ^ 2 + Ezz ^ 2) ∧
    -- BCC: 4 unit body-diagonal directions (1, ±1, ±1)/√3 (doubled for 8 pairs in 2-sphere cell)
    (2 * (q ![(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹] +
          q ![(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹] +
          q ![(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹] +
          q ![(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹]) =
      (32 / 9 : ℝ) * (Exy ^ 2 + Eyz ^ 2 + Ezx ^ 2)) ∧
    -- FCC: 6 unit face-diagonal directions (quadrupled for 24 pairs in 4-sphere cell)
    (4 * (q ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0] +
          q ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0] +
          q ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] +
          q ![(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹] +
          q ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] +
          q ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]) =
      4 * ((1 / 2 : ℝ) * (Exx ^ 2 + Eyy ^ 2 + Ezz ^ 2) +
           2 * (Exy ^ 2 + Eyz ^ 2 + Ezx ^ 2))) ∧
    (2 * tracelessStrainNormSq Exx Eyy Exy Eyz Ezx ≤
      4 * ((1 / 2 : ℝ) * (Exx ^ 2 + Eyy ^ 2 + Ezz ^ 2) +
           2 * (Exy ^ 2 + Eyz ^ 2 + Ezx ^ 2))) := by
  dsimp only
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h24 : (Real.sqrt 2) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; norm_num
  have h34 : (Real.sqrt 3) ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h3]; norm_num
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [quadForm_tracelessStrain]; ring
  · simp only [quadForm_tracelessStrain]
    field_simp [h3ne]
    rw [h34]
    ring
  · simp only [quadForm_tracelessStrain]
    field_simp [h2ne]
    rw [h24]
    ring
  · simp only [tracelessStrainNormSq]
    nlinarith [sq_nonneg Exy, sq_nonneg Eyz, sq_nonneg Ezx]

/-- Theorem 2(D) (Leading-order parabolic-gap local lubrication squeeze integral): Unconditional evaluation of leading-order parabolic-gap improper integral 6*pi * int_0^infty r^3/(h + r^2/a)^3 dr = (3/2)*pi*a^2/h for a, h > 0. The paper's cutoff and spherical-gap correction are not in Lean. -/
theorem thm2D_local_neck_squeeze_integral {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    6 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 3 / (h + r ^ 2 / a) ^ 3 =
      (3 / 2 : ℝ) * Real.pi * a ^ 2 / h := by
  let F : ℝ → ℝ := fun r =>
    -(a ^ 2 / 2) * (h + r ^ 2 / a)⁻¹ + (a ^ 2 * h / 4) * ((h + r ^ 2 / a) ^ 2)⁻¹
  have hden_pos : ∀ r : ℝ, 0 < h + r ^ 2 / a := fun r => by positivity
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt F (r ^ 3 / (h + r ^ 2 / a) ^ 3) r := by
    intro r _
    have hpos : h + r ^ 2 / a ≠ 0 := ne_of_gt (hden_pos r)
    have h1 : HasDerivAt (fun x : ℝ => h + x ^ 2 / a) (2 * r / a) r := by
      have hd := ((hasDerivAt_pow 2 r).div_const a).const_add h
      simpa using hd
    have h2 : HasDerivAt (fun x : ℝ => (h + x ^ 2 / a)⁻¹)
        (-(2 * r / a) / (h + r ^ 2 / a) ^ 2) r := h1.inv hpos
    have h3 : HasDerivAt (fun x : ℝ => ((h + x ^ 2 / a) ^ 2)⁻¹)
        (-(2 * (h + r ^ 2 / a) * (2 * r / a)) / ((h + r ^ 2 / a) ^ 2) ^ 2) r := by
      have hsq : HasDerivAt (fun x : ℝ => (h + x ^ 2 / a) ^ 2)
          (2 * (h + r ^ 2 / a) * (2 * r / a)) r := by
        have hm := h1.mul h1
        convert hm using 1
        · ext x; simp only [Pi.mul_apply]; ring
        · ring
      exact hsq.inv (pow_ne_zero 2 hpos)
    have hcomb := (h2.const_mul (-(a ^ 2 / 2))).add (h3.const_mul (a ^ 2 * h / 4))
    convert hcomb using 1
    field_simp [hpos, ne_of_gt ha]
    ring
  have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r ^ 3 / (h + r ^ 2 / a) ^ 3 := fun r hr => by
    have : 0 < r := hr
    positivity
  have hden_atTop : Tendsto (fun r : ℝ => h + r ^ 2 / a) atTop atTop := by
    have hsq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have hdiv : Tendsto (fun r : ℝ => r ^ 2 / a) atTop atTop := hsq.atTop_div_const ha
    exact tendsto_atTop_add_const_left atTop h hdiv
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (h + r ^ 2 / a)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden_atTop
    have h2 : Tendsto (fun r : ℝ => ((h + r ^ 2 / a) ^ 2)⁻¹) atTop (𝓝 0) := by
      have hsq : Tendsto (fun r : ℝ => (h + r ^ 2 / a) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp hden_atTop
      exact tendsto_inv_atTop_zero.comp hsq
    have hsum := (h1.const_mul (-(a ^ 2 / 2))).add (h2.const_mul (a ^ 2 * h / 4))
    simpa [F] using hsum
  have hint : ∫ r in Set.Ioi (0 : ℝ), r ^ 3 / (h + r ^ 2 / a) ^ 3 = 0 - F 0 :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hF_tendsto
  rw [hint]
  simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
  field_simp [ne_of_gt hh]
  ring

/-- Theorem 2(D) (Interior concentration optimum existence): Given phi_max > 0, mu_0 > 0, continuous 0 < mu_ps < mu_ns on (0, phi_max), dilute 2/3 scaling (from Theorem 1(D)), and jamming divergence mu_ns/mu_0 -> infty, proves existence of phi_opt in (0, phi_max) minimizing normalized superfluidity floor. 3D lubrication PDE proof of jamming divergence is not formalized. -/
theorem thm2D_interior_concentration_optimum
    {φ_max μ₀ : ℝ} (hφmax : 0 < φ_max) (hμ₀ : 0 < μ₀)
    (μ_ns μ_ps : ℝ → ℝ)
    (hcont_ns : ContinuousOn μ_ns (Set.Ioo 0 φ_max))
    (hcont_ps : ContinuousOn μ_ps (Set.Ioo 0 φ_max))
    (hpos_ps : ∀ φ ∈ Set.Ioo 0 φ_max, 0 < μ_ps φ)
    (hgap : ∀ φ ∈ Set.Ioo 0 φ_max, μ_ps φ < μ_ns φ)
    (h_dilute : Tendsto (fun φ => φ * (superfluidityFloor (μ_ns φ) (μ_ps φ) / μ₀))
      (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)))
    (h_jam : Tendsto (fun φ => μ_ns φ / μ₀) (𝓝[<] φ_max) atTop) :
    ∃ φ_opt ∈ Set.Ioo 0 φ_max,
      IsMinOn (fun φ => superfluidityFloor (μ_ns φ) (μ_ps φ) / μ₀)
        (Set.Ioo 0 φ_max) φ_opt := by
  let g : ℝ → ℝ := fun φ => superfluidityFloor (μ_ns φ) (μ_ps φ) / μ₀
  have hg_cont : ContinuousOn g (Set.Ioo 0 φ_max) := by
    intro φ hφ
    exact (((hcont_ns.pow 2).div (hcont_ns.sub hcont_ps) (fun x hx =>
      sub_ne_zero.mpr (ne_of_gt (hgap x hx)))).div_const μ₀) φ hφ
  let φ_mid : ℝ := φ_max / 2
  have hmid_mem : φ_mid ∈ Set.Ioo 0 φ_max := ⟨by dsimp only [φ_mid]; linarith, by dsimp only [φ_mid]; linarith⟩
  let M : ℝ := g φ_mid
  have hg_zero : Tendsto g (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun φ : ℝ => φ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hprod : Tendsto (fun φ : ℝ => (φ * g φ) * φ⁻¹) (𝓝[>] 0) atTop :=
      Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3) h_dilute hinv
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ hφ
    have hφne : φ ≠ 0 := ne_of_gt hφ
    field_simp [hφne]
  have hg_max : Tendsto g (𝓝[<] φ_max) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] φ_max) ?_ h_jam
    have hmem : Set.Ioo 0 φ_max ∈ 𝓝[<] φ_max := Ioo_mem_nhdsLT hφmax
    filter_upwards [hmem] with φ hφ
    have hps := hpos_ps φ hφ
    have hns_gt := hgap φ hφ
    have hns_pos : 0 < μ_ns φ := lt_trans hps hns_gt
    have hdiff_pos : 0 < μ_ns φ - μ_ps φ := sub_pos.mpr hns_gt
    show μ_ns φ / μ₀ ≤ (μ_ns φ) ^ 2 / (μ_ns φ - μ_ps φ) / μ₀
    rw [div_le_div_iff_of_pos_right hμ₀, le_div_iff₀ hdiff_pos]
    nlinarith
  have hev0 : ∀ᶠ φ in 𝓝[>] 0, M ≤ g φ := hg_zero.eventually (eventually_ge_atTop M)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev0
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev0
  let a : ℝ := min (φ_mid / 2) (δ₁ / 2)
  have ha_pos : 0 < a := lt_min (by linarith [hmid_mem.1]) (by linarith)
  have ha_lt_mid : a < φ_mid := lt_of_le_of_lt (min_le_left _ _) (by linarith [hmid_mem.1])
  have ha_lt_δ₁ : a < δ₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hevmax : ∀ᶠ φ in 𝓝[<] φ_max, M ≤ g φ := hg_max.eventually (eventually_ge_atTop M)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevmax
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hevmax
  let b : ℝ := max ((φ_mid + φ_max) / 2) (φ_max - δ₂ / 2)
  have hb_gt_mid : φ_mid < b := lt_of_lt_of_le (by linarith [hmid_mem.2]) (le_max_left _ _)
  have hb_lt_max : b < φ_max := max_lt (by linarith [hmid_mem.2]) (by linarith)
  have hab : a ≤ b := le_of_lt (lt_trans ha_lt_mid hb_gt_mid)
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 φ_max := fun x hx =>
    ⟨lt_of_lt_of_le ha_pos hx.1, lt_of_le_of_lt hx.2 hb_lt_max⟩
  obtain ⟨φ_opt, hopt_mem, hopt_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab⟩ (hg_cont.mono hsub)
  refine ⟨φ_opt, hsub hopt_mem, ?_⟩
  intro φ hφ
  have hmid_in : φ_mid ∈ Set.Icc a b := ⟨le_of_lt ha_lt_mid, le_of_lt hb_gt_mid⟩
  have hopt_le_M : g φ_opt ≤ M := hopt_min hmid_in
  by_cases h1 : φ < a
  · refine le_trans hopt_le_M (hδ₁ ?_ hφ.1)
    rw [Real.dist_eq, sub_zero, abs_of_pos hφ.1]
    exact lt_trans h1 ha_lt_δ₁
  · by_cases h2 : b < φ
    · refine le_trans hopt_le_M (hδ₂ ?_ hφ.2)
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hφ.2)]
      have : φ_max - δ₂ / 2 ≤ b := le_max_right _ _
      linarith
    · exact hopt_min ⟨not_lt.mp h1, not_lt.mp h2⟩

/-- Theorem 2(D) (Dense tangential efficiency convergence to 1): Given mu_0, c_1, c_2 > 0 and eventual bounds c_1/eps <= mu_ns/mu_0 and 0 < mu_ps/mu_0 <= c_2*log(1/eps) for all sufficiently small positive eps, proves 1 - stokesCarnotCeiling <= 2*sqrt((c_2/c_1)*eps*log(1/eps)) eventually and limit 1 as eps -> 0+. -/
theorem thm2D_dense_efficiency_approaches_one
    {μ₀ c₁ c₂ : ℝ} (hμ₀ : 0 < μ₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (μ_ns μ_ps : ℝ → ℝ)
    (h_ns : ∀ᶠ ε : ℝ in 𝓝[>] 0, c₁ / ε ≤ μ_ns ε / μ₀)
    (h_ps_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < μ_ps ε)
    (h_ps_ub : ∀ᶠ ε : ℝ in 𝓝[>] 0, μ_ps ε / μ₀ ≤ c₂ * Real.log (1 / ε)) :
    (∀ᶠ ε : ℝ in 𝓝[>] 0,
      1 - stokesCarnotCeiling (μ_ns ε) (μ_ps ε) ≤
        2 * Real.sqrt ((c₂ / c₁) * ε * Real.log (1 / ε))) ∧
    Tendsto (fun ε => stokesCarnotCeiling (μ_ns ε) (μ_ps ε)) (𝓝[>] 0) (𝓝 1) := by
  have hlog_zero : Tendsto (fun ε : ℝ => ε * Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
    have hlog_div : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp := hlog_div.comp tendsto_inv_nhdsGT_zero
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply, one_div]
    field_simp [ne_of_gt hε]
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      1 - stokesCarnotCeiling (μ_ns ε) (μ_ps ε) ≤
        2 * Real.sqrt ((c₂ / c₁) * ε * Real.log (1 / ε)) := by
    have hlt1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) (fun _ h => h.2)
    filter_upwards [self_mem_nhdsWithin, hlt1, h_ns, h_ps_pos, h_ps_ub] with ε hε0 hε1 hns hps hpsub
    have hns_pos : 0 < μ_ns ε := by
      have : 0 < c₁ / ε := div_pos hc₁ hε0
      have : 0 < μ_ns ε / μ₀ := lt_of_lt_of_le this hns
      exact (div_pos_iff_of_pos_right hμ₀).mp this
    have hsqrt_ns : 0 < Real.sqrt (μ_ns ε) := Real.sqrt_pos.mpr hns_pos
    have hsqrt_ps : 0 < Real.sqrt (μ_ps ε) := Real.sqrt_pos.mpr hps
    have hsum_pos : 0 < Real.sqrt (μ_ns ε) + Real.sqrt (μ_ps ε) := add_pos hsqrt_ns hsqrt_ps
    have hid : 1 - stokesCarnotCeiling (μ_ns ε) (μ_ps ε) =
        2 * Real.sqrt (μ_ps ε) / (Real.sqrt (μ_ns ε) + Real.sqrt (μ_ps ε)) := by
      unfold stokesCarnotCeiling
      field_simp [ne_of_gt hsum_pos]
      ring
    rw [hid]
    have hstep1 : 2 * Real.sqrt (μ_ps ε) / (Real.sqrt (μ_ns ε) + Real.sqrt (μ_ps ε)) ≤
        2 * Real.sqrt (μ_ps ε) / Real.sqrt (μ_ns ε) := by
      gcongr
      linarith
    have hstep2 : 2 * Real.sqrt (μ_ps ε) / Real.sqrt (μ_ns ε) =
        2 * Real.sqrt ((μ_ps ε / μ₀) / (μ_ns ε / μ₀)) := by
      rw [div_div_div_cancel_right₀ (ne_of_gt hμ₀), Real.sqrt_div (le_of_lt hps), mul_div_assoc]
    have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
    have hratio : (μ_ps ε / μ₀) / (μ_ns ε / μ₀) ≤ (c₂ / c₁) * ε * Real.log (1 / ε) := by
      have h1 : (μ_ps ε / μ₀) / (μ_ns ε / μ₀) ≤ (c₂ * Real.log (1 / ε)) / (c₁ / ε) := by
        apply div_le_div₀ (by positivity) hpsub (div_pos hc₁ hε0) hns
      calc (μ_ps ε / μ₀) / (μ_ns ε / μ₀)
          ≤ (c₂ * Real.log (1 / ε)) / (c₁ / ε) := h1
        _ = (c₂ / c₁) * ε * Real.log (1 / ε) := by field_simp [ne_of_gt hc₁, ne_of_gt hε0]
    calc 2 * Real.sqrt (μ_ps ε) / (Real.sqrt (μ_ns ε) + Real.sqrt (μ_ps ε))
        ≤ 2 * Real.sqrt (μ_ps ε) / Real.sqrt (μ_ns ε) := hstep1
      _ = 2 * Real.sqrt ((μ_ps ε / μ₀) / (μ_ns ε / μ₀)) := hstep2
      _ ≤ 2 * Real.sqrt ((c₂ / c₁) * ε * Real.log (1 / ε)) := by gcongr
  refine ⟨hbound, ?_⟩
  have hrhs : Tendsto (fun ε : ℝ => 1 - 2 * Real.sqrt ((c₂ / c₁) * ε * Real.log (1 / ε)))
      (𝓝[>] 0) (𝓝 1) := by
    have hmul : Tendsto (fun ε : ℝ => (c₂ / c₁) * (ε * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlog_zero.const_mul (c₂ / c₁)
    have hmul' : Tendsto (fun ε : ℝ => (c₂ / c₁) * ε * Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_assoc] using hmul
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hmul'
    rw [Real.sqrt_zero] at hsq
    simpa using (tendsto_const_nhds.sub (hsq.const_mul 2))
  have hle1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, stokesCarnotCeiling (μ_ns ε) (μ_ps ε) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, h_ns, h_ps_pos] with ε hε0 hns hps
    have hns_pos : 0 < μ_ns ε := (div_pos_iff_of_pos_right hμ₀).mp (lt_of_lt_of_le (div_pos hc₁ hε0) hns)
    unfold stokesCarnotCeiling
    have hden : 0 < Real.sqrt (μ_ns ε) + Real.sqrt (μ_ps ε) := by positivity
    rw [div_le_one hden]
    linarith [Real.sqrt_nonneg (μ_ps ε)]
  have hge : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      1 - 2 * Real.sqrt ((c₂ / c₁) * ε * Real.log (1 / ε)) ≤
        stokesCarnotCeiling (μ_ns ε) (μ_ps ε) := by
    filter_upwards [hbound] with ε hε
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hrhs tendsto_const_nhds hge hle1

end StokesianActiveLaws
