-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import StokesianActiveLaws.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

namespace StokesianActiveLaws

open scoped Topology
open Filter

/-!
# Theorem 2 (Parts A & B): Rational Lamb `ℓ = 2` Cell Formulas & Scalar Hashin--Shtrikman Floor

Partial formalization of Theorem 2(A)--(B) of v1; see `CLAIM_MAP.tsv` and each
theorem's doc comment for exact scope and hypotheses.
-/

private lemma lamb_poly_pos_all {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < 6 * q ^ 9 + 6 * q ^ 8 + 6 * q ^ 7 + 31 * q ^ 6 + 31 * q ^ 5
        - 11 * q ^ 4 - 11 * q ^ 3 + 4 * q ^ 2 + 4 * q + 4 ∧
    0 < 48 * q ^ 10 + 200 * q ^ 7 - 336 * q ^ 5 + 225 * q ^ 3 + 38 ∧
    0 < 16 * q ^ 9 + 16 * q ^ 8 + 16 * q ^ 7 - 84 * q ^ 6 - 84 * q ^ 5
        + 84 * q ^ 4 + 84 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19 ∧
    0 < 3 * q ^ 10 + 5 * q ^ 7 - 3 * q ^ 3 + 2 ∧
    0 < 16 * q ^ 10 - 40 * q ^ 7 + 26 * q ^ 3 + 19 ∧
    0 < 19 * q ^ 9 + 19 * q ^ 8 + 19 * q ^ 7 - 56 * q ^ 6 - 56 * q ^ 5
        + 56 * q ^ 4 + 56 * q ^ 3 + 16 * q ^ 2 + 16 * q + 16 ∧
    0 < 38 * q ^ 10 + 225 * q ^ 7 - 336 * q ^ 5 + 200 * q ^ 3 + 48 ∧
    0 < 19 * q ^ 8 + 38 * q ^ 7 + 57 * q ^ 6 + q ^ 5 - 55 * q ^ 4
        + q ^ 3 + 57 * q ^ 2 + 38 * q + 19 ∧
    0 < 38 * q ^ 9 + 38 * q ^ 8 + 38 * q ^ 7 + 263 * q ^ 6 + 263 * q ^ 5
        - 73 * q ^ 4 - 73 * q ^ 3 + 57 * q ^ 2 + 57 * q + 57 := by
  let t : ℝ := (1 - q) / q
  have ht : 0 < t := div_pos (sub_pos.mpr hq1) hq0
  have h1t : 0 < 1 + t := by linarith
  have hq_eq : q = (1 + t)⁻¹ := by
    simp only [t]; field_simp [ne_of_gt hq0]; ring
  rw [hq_eq]
  have hpow : ∀ n : ℕ, 0 < (1 + t) ^ n := fun n => pow_pos h1t n
  have hne : 1 + t ≠ 0 := ne_of_gt h1t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine pos_of_mul_pos_right (a := (1 + t) ^ 9) ?_ (le_of_lt (hpow 9))
    rw [show (1 + t) ^ 9 * (6 * (1 + t)⁻¹ ^ 9 + 6 * (1 + t)⁻¹ ^ 8 + 6 * (1 + t)⁻¹ ^ 7 +
        31 * (1 + t)⁻¹ ^ 6 + 31 * (1 + t)⁻¹ ^ 5 - 11 * (1 + t)⁻¹ ^ 4 - 11 * (1 + t)⁻¹ ^ 3 +
        4 * (1 + t)⁻¹ ^ 2 + 4 * (1 + t)⁻¹ + 4) =
        4 * t ^ 9 + 40 * t ^ 8 + 180 * t ^ 7 + 465 * t ^ 6 + 735 * t ^ 5 +
        735 * t ^ 4 + 525 * t ^ 3 + 350 * t ^ 2 + 210 * t + 70 by field_simp [hne]; ring]
    positivity
  · refine pos_of_mul_pos_right (a := (1 + t) ^ 10) ?_ (le_of_lt (hpow 10))
    rw [show (1 + t) ^ 10 * (48 * (1 + t)⁻¹ ^ 10 + 200 * (1 + t)⁻¹ ^ 7 -
        336 * (1 + t)⁻¹ ^ 5 + 225 * (1 + t)⁻¹ ^ 3 + 38) =
        38 * t ^ 10 + 380 * t ^ 9 + 1710 * t ^ 8 + 4785 * t ^ 7 + 9555 * t ^ 6 +
        13965 * t ^ 5 + 14175 * t ^ 4 + 9275 * t ^ 3 + 3675 * t ^ 2 + 875 * t + 175 by
      field_simp [hne]; ring]
    positivity
  · refine pos_of_mul_pos_right (a := (1 + t) ^ 9) ?_ (le_of_lt (hpow 9))
    rw [show (1 + t) ^ 9 * (16 * (1 + t)⁻¹ ^ 9 + 16 * (1 + t)⁻¹ ^ 8 + 16 * (1 + t)⁻¹ ^ 7 -
        84 * (1 + t)⁻¹ ^ 6 - 84 * (1 + t)⁻¹ ^ 5 + 84 * (1 + t)⁻¹ ^ 4 + 84 * (1 + t)⁻¹ ^ 3 +
        19 * (1 + t)⁻¹ ^ 2 + 19 * (1 + t)⁻¹ + 19) =
        19 * t ^ 9 + 190 * t ^ 8 + 855 * t ^ 7 + 2345 * t ^ 6 + 4445 * t ^ 5 +
        5985 * t ^ 4 + 5425 * t ^ 3 + 2975 * t ^ 2 + 840 * t + 105 by
      field_simp [hne]; ring]
    positivity
  · refine pos_of_mul_pos_right (a := (1 + t) ^ 10) ?_ (le_of_lt (hpow 10))
    rw [show (1 + t) ^ 10 * (3 * (1 + t)⁻¹ ^ 10 + 5 * (1 + t)⁻¹ ^ 7 - 3 * (1 + t)⁻¹ ^ 3 + 2) =
        2 * t ^ 10 + 20 * t ^ 9 + 90 * t ^ 8 + 237 * t ^ 7 + 399 * t ^ 6 +
        441 * t ^ 5 + 315 * t ^ 4 + 140 * t ^ 3 + 42 * t ^ 2 + 14 * t + 7 by
      field_simp [hne]; ring]
    positivity
  · refine pos_of_mul_pos_right (a := (1 + t) ^ 10) ?_ (le_of_lt (hpow 10))
    rw [show (1 + t) ^ 10 * (16 * (1 + t)⁻¹ ^ 10 - 40 * (1 + t)⁻¹ ^ 7 + 26 * (1 + t)⁻¹ ^ 3 + 19) =
        19 * t ^ 10 + 190 * t ^ 9 + 855 * t ^ 8 + 2306 * t ^ 7 + 4172 * t ^ 6 +
        5334 * t ^ 5 + 4900 * t ^ 4 + 3150 * t ^ 3 + 1281 * t ^ 2 + 252 * t + 21 by
      field_simp [hne]; ring]
    positivity
  · refine pos_of_mul_pos_right (a := (1 + t) ^ 9) ?_ (le_of_lt (hpow 9))
    rw [show (1 + t) ^ 9 * (19 * (1 + t)⁻¹ ^ 9 + 19 * (1 + t)⁻¹ ^ 8 + 19 * (1 + t)⁻¹ ^ 7 -
        56 * (1 + t)⁻¹ ^ 6 - 56 * (1 + t)⁻¹ ^ 5 + 56 * (1 + t)⁻¹ ^ 4 + 56 * (1 + t)⁻¹ ^ 3 +
        16 * (1 + t)⁻¹ ^ 2 + 16 * (1 + t)⁻¹ + 16) =
        16 * t ^ 9 + 160 * t ^ 8 + 720 * t ^ 7 + 1960 * t ^ 6 + 3640 * t ^ 5 +
        4760 * t ^ 4 + 4200 * t ^ 3 + 2275 * t ^ 2 + 665 * t + 105 by
      field_simp [hne]; ring]
    positivity
  · refine pos_of_mul_pos_right (a := (1 + t) ^ 10) ?_ (le_of_lt (hpow 10))
    rw [show (1 + t) ^ 10 * (38 * (1 + t)⁻¹ ^ 10 + 225 * (1 + t)⁻¹ ^ 7 -
        336 * (1 + t)⁻¹ ^ 5 + 200 * (1 + t)⁻¹ ^ 3 + 48) =
        48 * t ^ 10 + 480 * t ^ 9 + 2160 * t ^ 8 + 5960 * t ^ 7 + 11480 * t ^ 6 +
        15960 * t ^ 5 + 15400 * t ^ 4 + 9625 * t ^ 3 + 3675 * t ^ 2 + 875 * t + 175 by
      field_simp [hne]; ring]
    positivity
  · refine pos_of_mul_pos_right (a := (1 + t) ^ 8) ?_ (le_of_lt (hpow 8))
    rw [show (1 + t) ^ 8 * (19 * (1 + t)⁻¹ ^ 8 + 38 * (1 + t)⁻¹ ^ 7 + 57 * (1 + t)⁻¹ ^ 6 +
        (1 + t)⁻¹ ^ 5 - 55 * (1 + t)⁻¹ ^ 4 + (1 + t)⁻¹ ^ 3 + 57 * (1 + t)⁻¹ ^ 2 +
        38 * (1 + t)⁻¹ + 19) =
        19 * t ^ 8 + 190 * t ^ 7 + 855 * t ^ 6 + 2205 * t ^ 5 + 3465 * t ^ 4 +
        3325 * t ^ 3 + 1925 * t ^ 2 + 700 * t + 175 by
      field_simp [hne]; ring]
    positivity
  · refine pos_of_mul_pos_right (a := (1 + t) ^ 9) ?_ (le_of_lt (hpow 9))
    rw [show (1 + t) ^ 9 * (38 * (1 + t)⁻¹ ^ 9 + 38 * (1 + t)⁻¹ ^ 8 + 38 * (1 + t)⁻¹ ^ 7 +
        263 * (1 + t)⁻¹ ^ 6 + 263 * (1 + t)⁻¹ ^ 5 - 73 * (1 + t)⁻¹ ^ 4 - 73 * (1 + t)⁻¹ ^ 3 +
        57 * (1 + t)⁻¹ ^ 2 + 57 * (1 + t)⁻¹ + 57) =
        57 * t ^ 9 + 570 * t ^ 8 + 2565 * t ^ 7 + 6710 * t ^ 6 + 11060 * t ^ 5 +
        11970 * t ^ 4 + 9100 * t ^ 3 + 5425 * t ^ 2 + 2520 * t + 665 by
      field_simp [hne]; ring]
    positivity

/-- Theorem 2(A) (Strict positivity of six Lamb l=2 cell viscosities): Unconditional strict positivity on (0, 1) of all six exact Lamb l=2 concentric-sphere rational cell viscosities muD_ns, muN_ns, muD_ps, muN_ps, muD_void, muN_void. -/
theorem thm2A_lamb_cell_positivity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < muD_ns q ∧ 0 < muN_ns q ∧
    0 < muD_ps q ∧ 0 < muN_ps q ∧
    0 < muD_void q ∧ 0 < muN_void q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := lamb_poly_pos_all hq0 hq1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold muD_ns; positivity
  · unfold muN_ns; positivity
  · unfold muD_ps; positivity
  · unfold muN_ps; positivity
  · unfold muD_void; positivity
  · unfold muN_void; positivity

/-- Theorem 2(A) (Exact 4x4 Lamb l=2 spherical-shell BVP derivation): Unconditional verification for all q in (0, 1) of explicit Lamb l=2 coefficients solving all six Dirichlet/Neumann x (ns/ps/void) boundary-value systems and matching the rational cell formulas. 3D Stokes PDE reduction to radial Lamb harmonics is not formalized. -/
theorem thm2A_lamb_bvp_derivation {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∃ c₁ c₂ c₃ c₄ : ℝ,
      let ur (r : ℝ) := 2 * (c₁ * r ^ 3 + c₂ * r + c₃ / r ^ 2 + c₄ / r ^ 4)
      let ut (r : ℝ) := -(5 * c₁ * r ^ 3 + 3 * c₂ * r - 2 * c₄ / r ^ 4)
      let srr (r : ℝ) := 2 * (-c₁ * r ^ 2 + 2 * c₂ - 6 * c₃ / r ^ 3 - 8 * c₄ / r ^ 5)
      let srt (r : ℝ) := -(16 * c₁ * r ^ 2 + 6 * c₂ + 6 * c₃ / r ^ 3 + 16 * c₄ / r ^ 5)
      ur q = 0 ∧ ut q = 0 ∧ ur 1 = 1 ∧ ut 1 = -(3 / 2 : ℝ) ∧
      (1 / 5 : ℝ) * ur 1 * srr 1 + (2 / 15 : ℝ) * ut 1 * srt 1 = muD_ns q) ∧
    (∃ c₁ c₂ c₃ c₄ : ℝ,
      let ur (r : ℝ) := 2 * (c₁ * r ^ 3 + c₂ * r + c₃ / r ^ 2 + c₄ / r ^ 4)
      let ut (r : ℝ) := -(5 * c₁ * r ^ 3 + 3 * c₂ * r - 2 * c₄ / r ^ 4)
      let srr (r : ℝ) := 2 * (-c₁ * r ^ 2 + 2 * c₂ - 6 * c₃ / r ^ 3 - 8 * c₄ / r ^ 5)
      let srt (r : ℝ) := -(16 * c₁ * r ^ 2 + 6 * c₂ + 6 * c₃ / r ^ 3 + 16 * c₄ / r ^ 5)
      ur q = 0 ∧ srt q = 0 ∧ ur 1 = 1 ∧ ut 1 = -(3 / 2 : ℝ) ∧
      (1 / 5 : ℝ) * ur 1 * srr 1 + (2 / 15 : ℝ) * ut 1 * srt 1 = muD_ps q) ∧
    (∃ c₁ c₂ c₃ c₄ : ℝ,
      let ur (r : ℝ) := 2 * (c₁ * r ^ 3 + c₂ * r + c₃ / r ^ 2 + c₄ / r ^ 4)
      let ut (r : ℝ) := -(5 * c₁ * r ^ 3 + 3 * c₂ * r - 2 * c₄ / r ^ 4)
      let srr (r : ℝ) := 2 * (-c₁ * r ^ 2 + 2 * c₂ - 6 * c₃ / r ^ 3 - 8 * c₄ / r ^ 5)
      let srt (r : ℝ) := -(16 * c₁ * r ^ 2 + 6 * c₂ + 6 * c₃ / r ^ 3 + 16 * c₄ / r ^ 5)
      srr q = 0 ∧ srt q = 0 ∧ ur 1 = 1 ∧ ut 1 = -(3 / 2 : ℝ) ∧
      (1 / 5 : ℝ) * ur 1 * srr 1 + (2 / 15 : ℝ) * ut 1 * srt 1 = muD_void q) ∧
    (∃ c₁ c₂ c₃ c₄ : ℝ,
      let ur (r : ℝ) := 2 * (c₁ * r ^ 3 + c₂ * r + c₃ / r ^ 2 + c₄ / r ^ 4)
      let ut (r : ℝ) := -(5 * c₁ * r ^ 3 + 3 * c₂ * r - 2 * c₄ / r ^ 4)
      let srr (r : ℝ) := 2 * (-c₁ * r ^ 2 + 2 * c₂ - 6 * c₃ / r ^ 3 - 8 * c₄ / r ^ 5)
      let srt (r : ℝ) := -(16 * c₁ * r ^ 2 + 6 * c₂ + 6 * c₃ / r ^ 3 + 16 * c₄ / r ^ 5)
      ur q = 0 ∧ ut q = 0 ∧ srr 1 = 2 ∧ srt 1 = -3 ∧
      ((1 / 5 : ℝ) * ur 1 * srr 1 + (2 / 15 : ℝ) * ut 1 * srt 1)⁻¹ = muN_ns q) ∧
    (∃ c₁ c₂ c₃ c₄ : ℝ,
      let ur (r : ℝ) := 2 * (c₁ * r ^ 3 + c₂ * r + c₃ / r ^ 2 + c₄ / r ^ 4)
      let ut (r : ℝ) := -(5 * c₁ * r ^ 3 + 3 * c₂ * r - 2 * c₄ / r ^ 4)
      let srr (r : ℝ) := 2 * (-c₁ * r ^ 2 + 2 * c₂ - 6 * c₃ / r ^ 3 - 8 * c₄ / r ^ 5)
      let srt (r : ℝ) := -(16 * c₁ * r ^ 2 + 6 * c₂ + 6 * c₃ / r ^ 3 + 16 * c₄ / r ^ 5)
      ur q = 0 ∧ srt q = 0 ∧ srr 1 = 2 ∧ srt 1 = -3 ∧
      ((1 / 5 : ℝ) * ur 1 * srr 1 + (2 / 15 : ℝ) * ut 1 * srt 1)⁻¹ = muN_ps q) ∧
    (∃ c₁ c₂ c₃ c₄ : ℝ,
      let ur (r : ℝ) := 2 * (c₁ * r ^ 3 + c₂ * r + c₃ / r ^ 2 + c₄ / r ^ 4)
      let ut (r : ℝ) := -(5 * c₁ * r ^ 3 + 3 * c₂ * r - 2 * c₄ / r ^ 4)
      let srr (r : ℝ) := 2 * (-c₁ * r ^ 2 + 2 * c₂ - 6 * c₃ / r ^ 3 - 8 * c₄ / r ^ 5)
      let srt (r : ℝ) := -(16 * c₁ * r ^ 2 + 6 * c₂ + 6 * c₃ / r ^ 3 + 16 * c₄ / r ^ 5)
      srr q = 0 ∧ srt q = 0 ∧ srr 1 = 2 ∧ srt 1 = -3 ∧
      ((1 / 5 : ℝ) * ur 1 * srr 1 + (2 / 15 : ℝ) * ut 1 * srt 1)⁻¹ = muN_void q) := by
  obtain ⟨_, h2, h3, _, h5, _, h7, h8, h9⟩ := lamb_poly_pos_all hq0 hq1
  have hqne : q ≠ 0 := ne_of_gt hq0
  have h1q : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  have hq1m : q - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- D_ns
    have hP : 4 * q ^ 6 + 16 * q ^ 5 + 40 * q ^ 4 + 55 * q ^ 3 + 40 * q ^ 2 + 16 * q + 4 ≠ 0 := by
      positivity
    refine ⟨15 * q ^ 3 * (q + 1) / (2 * ((q - 1) ^ 3 * (4 * q ^ 6 + 16 * q ^ 5 + 40 * q ^ 4 + 55 * q ^ 3 + 40 * q ^ 2 + 16 * q + 4))),
      -(25 * q ^ 6 + 25 * q ^ 5 + 4 * q ^ 4 + 4 * q ^ 3 + 4 * q ^ 2 + 4 * q + 4) / (2 * ((q - 1) ^ 3 * (4 * q ^ 6 + 16 * q ^ 5 + 40 * q ^ 4 + 55 * q ^ 3 + 40 * q ^ 2 + 16 * q + 4))),
      5 * q ^ 3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / ((q - 1) ^ 3 * (4 * q ^ 6 + 16 * q ^ 5 + 40 * q ^ 4 + 55 * q ^ 3 + 40 * q ^ 2 + 16 * q + 4)),
      -3 * q ^ 5 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / ((q - 1) ^ 3 * (4 * q ^ 6 + 16 * q ^ 5 + 40 * q ^ 4 + 55 * q ^ 3 + 40 * q ^ 2 + 16 * q + 4)), ?_⟩
    dsimp only [muD_ns]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [hqne, hq1m, h1q, hP]; ring)
  · -- D_ps
    have hP : 2 * q ^ 6 + 4 * q ^ 5 + 8 * q ^ 4 + 7 * q ^ 3 + 8 * q ^ 2 + 4 * q + 2 ≠ 0 := by
      positivity
    have hqp1 : q + 1 ≠ 0 := by positivity
    refine ⟨3 * q ^ 3 / (2 * ((q - 1) ^ 3 * (q + 1) * (2 * q ^ 6 + 4 * q ^ 5 + 8 * q ^ 4 + 7 * q ^ 3 + 8 * q ^ 2 + 4 * q + 2))),
      -(5 * q ^ 7 + 2) / (2 * ((q - 1) ^ 3 * (q + 1) * (2 * q ^ 6 + 4 * q ^ 5 + 8 * q ^ 4 + 7 * q ^ 3 + 8 * q ^ 2 + 4 * q + 2))),
      q ^ 3 * (5 * q ^ 7 + 2) / (2 * ((q - 1) ^ 3 * (q + 1) * (2 * q ^ 6 + 4 * q ^ 5 + 8 * q ^ 4 + 7 * q ^ 3 + 8 * q ^ 2 + 4 * q + 2))),
      -3 * q ^ 10 / (2 * ((q - 1) ^ 3 * (q + 1) * (2 * q ^ 6 + 4 * q ^ 5 + 8 * q ^ 4 + 7 * q ^ 3 + 8 * q ^ 2 + 4 * q + 2))), ?_⟩
    dsimp only [muD_ps]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [hqne, hq1m, h1q, hqp1, hP]; ring)
  · -- D_void
    set D := 38 * q ^ 10 + 225 * q ^ 7 - 336 * q ^ 5 + 200 * q ^ 3 + 48 with hD_def
    have hD : D ≠ 0 := ne_of_gt h7
    refine ⟨-60 * q ^ 3 * (q - 1) * (q + 1) / D,
      3 * (75 * q ^ 7 - 56 * q ^ 5 + 16) / (2 * D),
      5 * q ^ 3 * (19 * q ^ 7 + 16) / (2 * D),
      -3 * q ^ 5 * (19 * q ^ 5 + 16) / (2 * D), ?_⟩
    dsimp only [muD_void]
    rw [← hD_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hqne, hD]; ring
    · field_simp [hqne, hD]; ring
    · field_simp [hD]; rw [hD_def]; ring
    · field_simp [hD]; rw [hD_def]; ring
    · field_simp [hD]; rw [hD_def]; ring
  · -- N_ns
    set D := 48 * q ^ 10 + 200 * q ^ 7 - 336 * q ^ 5 + 225 * q ^ 3 + 38 with hD_def
    have hD : D ≠ 0 := ne_of_gt h2
    set Q := 16 * q ^ 9 + 16 * q ^ 8 + 16 * q ^ 7 - 84 * q ^ 6 - 84 * q ^ 5
        + 84 * q ^ 4 + 84 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19 with hQ_def
    have hQ : Q ≠ 0 := ne_of_gt h3
    refine ⟨-60 * q ^ 3 * (q - 1) * (q + 1) / D,
      (100 * q ^ 7 - 84 * q ^ 5 + 19) / D,
      -5 * q ^ 3 * (16 * q ^ 7 + 19) / (2 * D),
      3 * q ^ 5 * (16 * q ^ 5 + 19) / (2 * D), ?_⟩
    dsimp only [muN_ns]
    rw [← hD_def, ← hQ_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hqne, hD]; ring
    · field_simp [hqne, hD]; ring
    · field_simp [hD]; rw [hD_def]; ring
    · field_simp [hD]; rw [hD_def]; ring
    · have hinner : (1 / 5 : ℝ) * (2 * (-60 * q ^ 3 * (q - 1) * (q + 1) / D * 1 ^ 3 +
          (100 * q ^ 7 - 84 * q ^ 5 + 19) / D * 1 +
          -5 * q ^ 3 * (16 * q ^ 7 + 19) / (2 * D) / 1 ^ 2 +
          3 * q ^ 5 * (16 * q ^ 5 + 19) / (2 * D) / 1 ^ 4)) *
        (2 * (-(-60 * q ^ 3 * (q - 1) * (q + 1) / D) * 1 ^ 2 + 2 * ((100 * q ^ 7 - 84 * q ^ 5 + 19) / D) -
          6 * (-5 * q ^ 3 * (16 * q ^ 7 + 19) / (2 * D)) / 1 ^ 3 -
          8 * (3 * q ^ 5 * (16 * q ^ 5 + 19) / (2 * D)) / 1 ^ 5)) +
        (2 / 15 : ℝ) * (-(5 * (-60 * q ^ 3 * (q - 1) * (q + 1) / D) * 1 ^ 3 +
          3 * ((100 * q ^ 7 - 84 * q ^ 5 + 19) / D) * 1 -
          2 * (3 * q ^ 5 * (16 * q ^ 5 + 19) / (2 * D)) / 1 ^ 4)) *
        (-(16 * (-60 * q ^ 3 * (q - 1) * (q + 1) / D) * 1 ^ 2 + 6 * ((100 * q ^ 7 - 84 * q ^ 5 + 19) / D) +
          6 * (-5 * q ^ 3 * (16 * q ^ 7 + 19) / (2 * D)) / 1 ^ 3 +
          16 * (3 * q ^ 5 * (16 * q ^ 5 + 19) / (2 * D)) / 1 ^ 5)) =
        2 * (1 - q) * Q / D := by
        field_simp [hD]; rw [hD_def, hQ_def]; ring
      rw [hinner, inv_div]
  · -- N_ps
    set P := 24 * q ^ 9 + 24 * q ^ 8 + 24 * q ^ 7 + 64 * q ^ 6 + 64 * q ^ 5 +
      64 * q ^ 4 + 64 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19 with hP_def
    have hP : P ≠ 0 := by rw [hP_def]; positivity
    set Q := 16 * q ^ 10 - 40 * q ^ 7 + 26 * q ^ 3 + 19 with hQ_def
    have hQ : Q ≠ 0 := ne_of_gt h5
    set D := (q - 1) * P with hD_def
    have hD : D ≠ 0 := mul_ne_zero hq1m hP
    refine ⟨-12 * q ^ 3 / D,
      (40 * q ^ 7 - 19) / (2 * D),
      -q ^ 3 * (40 * q ^ 7 - 19) / (2 * D),
      12 * q ^ 10 / D, ?_⟩
    dsimp only [muN_ps]
    rw [← hP_def, ← hQ_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hqne, hD]; ring
    · field_simp [hqne, hD]; ring
    · field_simp [hD]; rw [hD_def, hP_def]; ring
    · field_simp [hD]; rw [hD_def, hP_def]; ring
    · have hinner : (1 / 5 : ℝ) * (2 * (-12 * q ^ 3 / D * 1 ^ 3 + (40 * q ^ 7 - 19) / (2 * D) * 1 +
          -q ^ 3 * (40 * q ^ 7 - 19) / (2 * D) / 1 ^ 2 + 12 * q ^ 10 / D / 1 ^ 4)) *
        (2 * (-(-12 * q ^ 3 / D) * 1 ^ 2 + 2 * ((40 * q ^ 7 - 19) / (2 * D)) -
          6 * (-q ^ 3 * (40 * q ^ 7 - 19) / (2 * D)) / 1 ^ 3 - 8 * (12 * q ^ 10 / D) / 1 ^ 5)) +
        (2 / 15 : ℝ) * (-(5 * (-12 * q ^ 3 / D) * 1 ^ 3 + 3 * ((40 * q ^ 7 - 19) / (2 * D)) * 1 -
          2 * (12 * q ^ 10 / D) / 1 ^ 4)) *
        (-(16 * (-12 * q ^ 3 / D) * 1 ^ 2 + 6 * ((40 * q ^ 7 - 19) / (2 * D)) +
          6 * (-q ^ 3 * (40 * q ^ 7 - 19) / (2 * D)) / 1 ^ 3 + 16 * (12 * q ^ 10 / D) / 1 ^ 5)) =
        Q / ((1 - q) * P) := by
        field_simp [hD, h1q, hP]; rw [hD_def, hP_def, hQ_def]; ring
      rw [hinner, inv_div]
  · -- N_void
    set P := 19 * q ^ 8 + 38 * q ^ 7 + 57 * q ^ 6 + q ^ 5 - 55 * q ^ 4 +
      q ^ 3 + 57 * q ^ 2 + 38 * q + 19 with hP_def
    have hP : P ≠ 0 := ne_of_gt h8
    set Q := 38 * q ^ 9 + 38 * q ^ 8 + 38 * q ^ 7 + 263 * q ^ 6 + 263 * q ^ 5
        - 73 * q ^ 4 - 73 * q ^ 3 + 57 * q ^ 2 + 57 * q + 57 with hQ_def
    have hQ : Q ≠ 0 := ne_of_gt h9
    set D := (q - 1) * P with hD_def
    have hD : D ≠ 0 := mul_ne_zero hq1m hP
    refine ⟨20 * q ^ 3 * (q + 1) / D,
      -(75 * q ^ 6 + 75 * q ^ 5 + 19 * q ^ 4 + 19 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19) / (2 * D),
      -95 * q ^ 3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / (6 * D),
      19 * q ^ 5 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / (2 * D), ?_⟩
    dsimp only [muN_void]
    rw [← hP_def, ← hQ_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hqne, hD]; ring
    · field_simp [hqne, hD]; ring
    · field_simp [hD]; rw [hD_def, hP_def]; ring
    · field_simp [hD]; rw [hD_def, hP_def]; ring
    · have hinner : (1 / 5 : ℝ) * (2 * (20 * q ^ 3 * (q + 1) / D * 1 ^ 3 +
          -(75 * q ^ 6 + 75 * q ^ 5 + 19 * q ^ 4 + 19 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19) / (2 * D) * 1 +
          -95 * q ^ 3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / (6 * D) / 1 ^ 2 +
          19 * q ^ 5 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / (2 * D) / 1 ^ 4)) *
        (2 * (-(20 * q ^ 3 * (q + 1) / D) * 1 ^ 2 +
          2 * (-(75 * q ^ 6 + 75 * q ^ 5 + 19 * q ^ 4 + 19 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19) / (2 * D)) -
          6 * (-95 * q ^ 3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / (6 * D)) / 1 ^ 3 -
          8 * (19 * q ^ 5 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / (2 * D)) / 1 ^ 5)) +
        (2 / 15 : ℝ) * (-(5 * (20 * q ^ 3 * (q + 1) / D) * 1 ^ 3 +
          3 * (-(75 * q ^ 6 + 75 * q ^ 5 + 19 * q ^ 4 + 19 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19) / (2 * D)) * 1 -
          2 * (19 * q ^ 5 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / (2 * D)) / 1 ^ 4)) *
        (-(16 * (20 * q ^ 3 * (q + 1) / D) * 1 ^ 2 +
          6 * (-(75 * q ^ 6 + 75 * q ^ 5 + 19 * q ^ 4 + 19 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19) / (2 * D)) +
          6 * (-95 * q ^ 3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / (6 * D)) / 1 ^ 3 +
          16 * (19 * q ^ 5 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / (2 * D)) / 1 ^ 5)) =
        Q / (3 * (1 - q) * P) := by
        field_simp [hD, h1q, hP]; rw [hD_def, hP_def, hQ_def]; ring
      rw [hinner, inv_div]

/-- Theorem 2(A) (Lamb cell dilute limits and thin-shell ratio 4): Unconditional proof of all six dilute q -> 0+ limits (5/2, 1, -5/3) and exact thin-shell ratio muD_ns(q)/muD_ps(q) -> 4 as q -> 1-. -/
theorem thm2A_lamb_dilute_and_thin_shell_limits :
    Tendsto (fun q => (muD_ns q - 1) / q ^ 3) (𝓝[>] 0) (𝓝 (5 / 2 : ℝ)) ∧
    Tendsto (fun q => (muN_ns q - 1) / q ^ 3) (𝓝[>] 0) (𝓝 (5 / 2 : ℝ)) ∧
    Tendsto (fun q => (muD_ps q - 1) / q ^ 3) (𝓝[>] 0) (𝓝 (1 : ℝ)) ∧
    Tendsto (fun q => (muN_ps q - 1) / q ^ 3) (𝓝[>] 0) (𝓝 (1 : ℝ)) ∧
    Tendsto (fun q => (muD_void q - 1) / q ^ 3) (𝓝[>] 0) (𝓝 (-(5 / 3 : ℝ))) ∧
    Tendsto (fun q => (muN_void q - 1) / q ^ 3) (𝓝[>] 0) (𝓝 (-(5 / 3 : ℝ))) ∧
    Tendsto (fun q => muD_ns q / muD_ps q) (𝓝[<] 1) (𝓝 (4 : ℝ)) := by
  have hIoo0 : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hIoo1 : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let f : ℝ → ℝ := fun q =>
      (10 * q ^ 6 + 10 * q ^ 5 + 10 * q ^ 4 + 10 * q ^ 3 + 10 * q ^ 2 + 10 * q + 10) /
      ((1 - q) ^ 3 * (4 * q ^ 6 + 16 * q ^ 5 + 40 * q ^ 4 + 55 * q ^ 3 + 40 * q ^ 2 + 16 * q + 4))
    have hf : Tendsto f (𝓝[>] 0) (𝓝 (5 / 2 : ℝ)) := by
      have hc : ContinuousAt f 0 := by dsimp only [f]; fun_prop (disch := norm_num)
      have hv : f 0 = 5 / 2 := by dsimp only [f]; norm_num
      rw [← hv]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hf.congr' ?_
    filter_upwards [hIoo0] with q hq
    have hqne : q ≠ 0 := ne_of_gt hq.1
    have h1q : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq.2)
    have hP : 4 * q ^ 6 + 16 * q ^ 5 + 40 * q ^ 4 + 55 * q ^ 3 + 40 * q ^ 2 + 16 * q + 4 ≠ 0 := by
      have := hq.1; positivity
    dsimp only [f, muD_ns]
    rw [div_sub_one (mul_ne_zero (pow_ne_zero 3 h1q) hP), div_div]
    field_simp [hqne, h1q, hP]; ring
  · let f : ℝ → ℝ := fun q =>
      (80 * q ^ 7 + 95) /
      (2 * (1 - q) * (16 * q ^ 9 + 16 * q ^ 8 + 16 * q ^ 7 - 84 * q ^ 6 - 84 * q ^ 5
        + 84 * q ^ 4 + 84 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19))
    have hf : Tendsto f (𝓝[>] 0) (𝓝 (5 / 2 : ℝ)) := by
      have hc : ContinuousAt f 0 := by dsimp only [f]; fun_prop (disch := norm_num)
      have hv : f 0 = 5 / 2 := by dsimp only [f]; norm_num
      rw [← hv]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hf.congr' ?_
    filter_upwards [hIoo0] with q hq
    have hqne : q ≠ 0 := ne_of_gt hq.1
    have h1q : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq.2)
    have hP := ne_of_gt (lamb_poly_pos_all hq.1 hq.2).2.2.1
    dsimp only [f, muN_ns]
    rw [div_sub_one (mul_ne_zero (mul_ne_zero two_ne_zero h1q) hP), div_div]
    field_simp [hqne, h1q, hP]; ring
  · let f : ℝ → ℝ := fun q =>
      (5 * q ^ 7 + 2) /
      ((1 - q) ^ 3 * (q + 1) * (2 * q ^ 6 + 4 * q ^ 5 + 8 * q ^ 4 + 7 * q ^ 3 + 8 * q ^ 2 + 4 * q + 2))
    have hf : Tendsto f (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      have hc : ContinuousAt f 0 := by dsimp only [f]; fun_prop (disch := norm_num)
      have hv : f 0 = 1 := by dsimp only [f]; norm_num
      rw [← hv]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hf.congr' ?_
    filter_upwards [hIoo0] with q hq
    have hqne : q ≠ 0 := ne_of_gt hq.1
    have h1q : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq.2)
    have hqp1 : q + 1 ≠ 0 := by linarith [hq.1]
    have hP : 2 * q ^ 6 + 4 * q ^ 5 + 8 * q ^ 4 + 7 * q ^ 3 + 8 * q ^ 2 + 4 * q + 2 ≠ 0 := by
      have := hq.1; positivity
    dsimp only [f, muD_ps]
    rw [div_sub_one (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h1q) hqp1) hP), div_div]
    field_simp [hqne, h1q, hqp1, hP]; ring
  · let f : ℝ → ℝ := fun q =>
      (-40 * q ^ 7 + 19) / (16 * q ^ 10 - 40 * q ^ 7 + 26 * q ^ 3 + 19)
    have hf : Tendsto f (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      have hc : ContinuousAt f 0 := by dsimp only [f]; fun_prop (disch := norm_num)
      have hv : f 0 = 1 := by dsimp only [f]; norm_num
      rw [← hv]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hf.congr' ?_
    filter_upwards [hIoo0] with q hq
    have hqne : q ≠ 0 := ne_of_gt hq.1
    have hP := ne_of_gt (lamb_poly_pos_all hq.1 hq.2).2.2.2.2.1
    dsimp only [f, muN_ps]
    rw [div_sub_one hP, div_div]
    field_simp [hqne, hP]; ring
  · let f : ℝ → ℝ := fun q =>
      (-95 * q ^ 7 - 80) /
      (38 * q ^ 10 + 225 * q ^ 7 - 336 * q ^ 5 + 200 * q ^ 3 + 48)
    have hf : Tendsto f (𝓝[>] 0) (𝓝 (-(5 / 3 : ℝ))) := by
      have hc : ContinuousAt f 0 := by dsimp only [f]; fun_prop (disch := norm_num)
      have hv : f 0 = -(5 / 3 : ℝ) := by dsimp only [f]; norm_num
      rw [← hv]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hf.congr' ?_
    filter_upwards [hIoo0] with q hq
    have hqne : q ≠ 0 := ne_of_gt hq.1
    have hP := ne_of_gt (lamb_poly_pos_all hq.1 hq.2).2.2.2.2.2.2.1
    dsimp only [f, muD_void]
    rw [div_sub_one hP, div_div]
    field_simp [hqne, hP]; ring
  · let f : ℝ → ℝ := fun q =>
      (-95 * q ^ 6 - 95 * q ^ 5 - 95 * q ^ 4 - 95 * q ^ 3 - 95 * q ^ 2 - 95 * q - 95) /
      (38 * q ^ 9 + 38 * q ^ 8 + 38 * q ^ 7 + 263 * q ^ 6 + 263 * q ^ 5
        - 73 * q ^ 4 - 73 * q ^ 3 + 57 * q ^ 2 + 57 * q + 57)
    have hf : Tendsto f (𝓝[>] 0) (𝓝 (-(5 / 3 : ℝ))) := by
      have hc : ContinuousAt f 0 := by dsimp only [f]; fun_prop (disch := norm_num)
      have hv : f 0 = -(5 / 3 : ℝ) := by dsimp only [f]; norm_num
      rw [← hv]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hf.congr' ?_
    filter_upwards [hIoo0] with q hq
    have hqne : q ≠ 0 := ne_of_gt hq.1
    have hP := ne_of_gt (lamb_poly_pos_all hq.1 hq.2).2.2.2.2.2.2.2.2
    dsimp only [f, muN_void]
    rw [div_sub_one hP, div_div]
    field_simp [hqne, hP]; ring
  · let f : ℝ → ℝ := fun q =>
      ((6 * q ^ 9 + 6 * q ^ 8 + 6 * q ^ 7 + 31 * q ^ 6 + 31 * q ^ 5
        - 11 * q ^ 4 - 11 * q ^ 3 + 4 * q ^ 2 + 4 * q + 4) *
        (q + 1) * (2 * q ^ 6 + 4 * q ^ 5 + 8 * q ^ 4 + 7 * q ^ 3 + 8 * q ^ 2 + 4 * q + 2)) /
      ((4 * q ^ 6 + 16 * q ^ 5 + 40 * q ^ 4 + 55 * q ^ 3 + 40 * q ^ 2 + 16 * q + 4) *
        (3 * q ^ 10 + 5 * q ^ 7 - 3 * q ^ 3 + 2))
    have hf : Tendsto f (𝓝[<] 1) (𝓝 (4 : ℝ)) := by
      have hc : ContinuousAt f 1 := by dsimp only [f]; fun_prop (disch := norm_num)
      have hv : f 1 = 4 := by dsimp only [f]; norm_num
      rw [← hv]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hf.congr' ?_
    filter_upwards [hIoo1] with q hq
    have h1q : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq.2)
    have hqp1 : q + 1 ≠ 0 := by linarith [hq.1]
    have hP1 : 4 * q ^ 6 + 16 * q ^ 5 + 40 * q ^ 4 + 55 * q ^ 3 + 40 * q ^ 2 + 16 * q + 4 ≠ 0 := by
      have := hq.1; positivity
    have hP2 : 2 * q ^ 6 + 4 * q ^ 5 + 8 * q ^ 4 + 7 * q ^ 3 + 8 * q ^ 2 + 4 * q + 2 ≠ 0 := by
      have := hq.1; positivity
    have hDps := ne_of_gt (lamb_poly_pos_all hq.1 hq.2).2.2.2.1
    dsimp only [f, muD_ns, muD_ps]
    field_simp [h1q, hqp1, hP1, hP2, hDps]

/-- Theorem 2(A) (Microstructure-independent cell efficiency and superfluidity ceilings): Monotonicity bounds on stokesCarnotCeiling and superfluidityFloor given any positive real numbers with mu_ns_LB <= mu_ns <= mu_ns_UB and mu_ps_LB <= mu_ps < mu_ns. The closed-form cell bounds muCellLB/muCellUB do not appear in the statement, and the 3D variational derivation of the cell inequalities is not formalized. -/
theorem thm2A_cell_microstructure_ceilings
    {μ₀ μ_ns μ_ps μ_ns_LB μ_ns_UB μ_ps_LB : ℝ}
    (hμ₀ : 0 < μ₀) (hps_LB : 0 < μ_ps_LB) (hns_LB : 0 < μ_ns_LB)
    (hns_le1 : μ_ns_LB ≤ μ_ns) (hns_le2 : μ_ns ≤ μ_ns_UB)
    (hps_le : μ_ps_LB ≤ μ_ps) (hgap : μ_ps < μ_ns) :
    0 < μ_ns_UB - μ_ps_LB ∧
    stokesCarnotCeiling μ_ns μ_ps ≤ stokesCarnotCeiling μ_ns_UB μ_ps_LB ∧
    μ_ns_LB ^ 2 / (μ₀ * (μ_ns_UB - μ_ps_LB)) ≤
      superfluidityFloor μ_ns μ_ps / μ₀ := by
  have hdiff_pos : 0 < μ_ns - μ_ps := sub_pos.mpr hgap
  have hdiff_ub : μ_ns - μ_ps ≤ μ_ns_UB - μ_ps_LB := by linarith
  have hdiff_ub_pos : 0 < μ_ns_UB - μ_ps_LB := lt_of_lt_of_le hdiff_pos hdiff_ub
  have hns_pos : 0 < μ_ns := lt_of_lt_of_le hns_LB hns_le1
  have hps_pos : 0 < μ_ps := lt_of_lt_of_le hps_LB hps_le
  have hns_ub_pos : 0 < μ_ns_UB := lt_of_lt_of_le hns_pos hns_le2
  refine ⟨hdiff_ub_pos, ?_, ?_⟩
  · unfold stokesCarnotCeiling
    have hd1 : 0 < Real.sqrt μ_ns + Real.sqrt μ_ps := by positivity
    have hd2 : 0 < Real.sqrt μ_ns_UB + Real.sqrt μ_ps_LB := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    have hsq1 : Real.sqrt μ_ns ≤ Real.sqrt μ_ns_UB := Real.sqrt_le_sqrt hns_le2
    have hsq2 : Real.sqrt μ_ps_LB ≤ Real.sqrt μ_ps := Real.sqrt_le_sqrt hps_le
    nlinarith [Real.sqrt_nonneg μ_ns, Real.sqrt_nonneg μ_ps,
      Real.sqrt_nonneg μ_ns_UB, Real.sqrt_nonneg μ_ps_LB]
  · unfold superfluidityFloor
    rw [div_div, mul_comm (μ_ns - μ_ps) μ₀]
    apply div_le_div₀ (by positivity)
    · exact pow_le_pow_left₀ (le_of_lt hns_LB) hns_le1 2
    · positivity
    · exact mul_le_mul_of_nonneg_left hdiff_ub (le_of_lt hμ₀)

/-- Theorem 2(B) (Hashin-Shtrikman isotropic deforming efficiency floor): Scalar reduction of isotropic passive tensors (M_ns = mu_ns I_5, M_void = mu_void I_5). Proves 0 < etaDefHSFloor phi <= stokesCarnotCeiling mu_ns mu_void for phi in (0, 1) and 0 <= mu_void given Hashin-Shtrikman bounds muHS_ns <= mu_ns and mu_void <= muHS_void. 3D Hashin-Shtrikman polarization proof and isotropic tensor reduction are not formalized. -/
theorem thm2B_hashin_shtrikman_deforming_floor
    {μ₀ φ μ_ns μ_void : ℝ} (hμ₀ : 0 < μ₀) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hvoid_nn : 0 ≤ μ_void)
    (hns : muHS_ns μ₀ φ ≤ μ_ns) (hvoid : μ_void ≤ muHS_void μ₀ φ) :
    0 < etaDefHSFloor φ ∧
    μ_void < μ_ns ∧
    etaDefHSFloor φ ≤ stokesCarnotCeiling μ_ns μ_void := by
  have h1φ : 0 < 1 - φ := sub_pos.mpr hφ1
  have h32 : 0 < 1 + (3 / 2 : ℝ) * φ := by linarith
  have h23 : 0 < 1 + (2 / 3 : ℝ) * φ := by linarith
  have hprod_gt : (1 - φ) ^ 2 < (1 + (3 / 2 : ℝ) * φ) * (1 + (2 / 3 : ℝ) * φ) := by nlinarith
  have hsqrt_gt : 1 - φ < Real.sqrt ((1 + (3 / 2 : ℝ) * φ) * (1 + (2 / 3 : ℝ) * φ)) := by
    rw [← Real.sqrt_sq (le_of_lt h1φ)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hprod_gt
  have heta_pos : 0 < etaDefHSFloor φ := by
    unfold etaDefHSFloor
    exact div_pos (sub_pos.mpr hsqrt_gt) (by linarith)
  have hhs_lt : muHS_void μ₀ φ < muHS_ns μ₀ φ := by
    unfold muHS_void muHS_ns
    rw [mul_lt_mul_iff_right₀ hμ₀, div_lt_div_iff₀ h23 h1φ]
    nlinarith
  have hgap : μ_void < μ_ns := lt_of_le_of_lt hvoid (lt_of_lt_of_le hhs_lt hns)
  refine ⟨heta_pos, hgap, ?_⟩
  have hhs_eq : stokesCarnotCeiling (muHS_ns μ₀ φ) (muHS_void μ₀ φ) = etaDefHSFloor φ := by
    unfold stokesCarnotCeiling muHS_ns muHS_void etaDefHSFloor
    let s : ℝ := Real.sqrt (μ₀ / ((1 - φ) * (1 + (2 / 3 : ℝ) * φ)))
    have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hA : Real.sqrt (μ₀ * ((1 + (3 / 2 : ℝ) * φ) / (1 - φ))) =
        s * Real.sqrt ((1 + (3 / 2 : ℝ) * φ) * (1 + (2 / 3 : ℝ) * φ)) := by
      dsimp only [s]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [ne_of_gt h1φ, ne_of_gt h23]
    have hB : Real.sqrt (μ₀ * ((1 - φ) / (1 + (2 / 3 : ℝ) * φ))) = s * (1 - φ) := by
      dsimp only [s]
      rw [← Real.sqrt_sq (le_of_lt h1φ), ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [ne_of_gt h1φ, ne_of_gt h23]
      exact Real.sq_sqrt (sq_nonneg (1 - φ))
    rw [hA, hB]
    have hden1 : 0 < Real.sqrt ((1 + (3 / 2 : ℝ) * φ) * (1 + (2 / 3 : ℝ) * φ)) + (1 - φ) := by
      linarith
    field_simp [ne_of_gt hs, ne_of_gt hden1]
  rw [← hhs_eq]
  unfold stokesCarnotCeiling
  have hhs_ns_pos : 0 < muHS_ns μ₀ φ := by unfold muHS_ns; positivity
  have hhs_void_pos : 0 < muHS_void μ₀ φ := by unfold muHS_void; positivity
  have hns_pos : 0 < μ_ns := lt_of_lt_of_le hhs_ns_pos hns
  have hd1 : 0 < Real.sqrt (muHS_ns μ₀ φ) + Real.sqrt (muHS_void μ₀ φ) := by positivity
  have hd2 : 0 < Real.sqrt μ_ns + Real.sqrt μ_void := by
    have : 0 < Real.sqrt μ_ns := Real.sqrt_pos.mpr hns_pos
    linarith [Real.sqrt_nonneg μ_void]
  rw [div_le_div_iff₀ hd1 hd2]
  have hsq1 : Real.sqrt (muHS_ns μ₀ φ) ≤ Real.sqrt μ_ns := Real.sqrt_le_sqrt hns
  have hsq2 : Real.sqrt μ_void ≤ Real.sqrt (muHS_void μ₀ φ) := Real.sqrt_le_sqrt hvoid
  have _ := hvoid_nn
  nlinarith [Real.sqrt_nonneg (muHS_ns μ₀ φ), Real.sqrt_nonneg (muHS_void μ₀ φ),
    Real.sqrt_nonneg μ_ns, Real.sqrt_nonneg μ_void]

/-- Theorem 2(B) (Hashin-Shtrikman homogenized limit efficiency floor): Scalar reduction of isotropic passive tensors. Given two convergent real sequences whose limits satisfy muHS_ns <= mu_ns_lim and 0 <= mu_void_lim <= muHS_void (explicitly covering mu_void_lim = 0; nothing is asked of the sequence members), proves convergence of stokesCarnotCeiling to a limit >= etaDefHSFloor phi. 3D homogenization and tensor reduction are not formalized. -/
theorem thm2B_hashin_shtrikman_homogenized_limit
    {μ₀ φ μ_ns_lim μ_void_lim : ℝ} (hμ₀ : 0 < μ₀) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hvoid_nn : 0 ≤ μ_void_lim)
    (hns_lim : muHS_ns μ₀ φ ≤ μ_ns_lim) (hvoid_lim : μ_void_lim ≤ muHS_void μ₀ φ)
    (μ_ns_seq μ_void_seq : ℕ → ℝ)
    (ht_ns : Tendsto μ_ns_seq atTop (𝓝 μ_ns_lim))
    (ht_void : Tendsto μ_void_seq atTop (𝓝 μ_void_lim)) :
    Tendsto (fun n => stokesCarnotCeiling (μ_ns_seq n) (μ_void_seq n))
      atTop (𝓝 (stokesCarnotCeiling μ_ns_lim μ_void_lim)) ∧
    etaDefHSFloor φ ≤ stokesCarnotCeiling μ_ns_lim μ_void_lim := by
  have hfloor := thm2B_hashin_shtrikman_deforming_floor hμ₀ hφ0 hφ1 hvoid_nn hns_lim hvoid_lim
  refine ⟨?_, hfloor.2.2⟩
  unfold stokesCarnotCeiling
  have hns_pos : 0 < μ_ns_lim := lt_of_lt_of_le (by unfold muHS_ns; positivity) hns_lim
  have hsq_ns : Tendsto (fun n => Real.sqrt (μ_ns_seq n)) atTop (𝓝 (Real.sqrt μ_ns_lim)) :=
    (Real.continuous_sqrt.tendsto μ_ns_lim).comp ht_ns
  have hsq_void : Tendsto (fun n => Real.sqrt (μ_void_seq n)) atTop (𝓝 (Real.sqrt μ_void_lim)) :=
    (Real.continuous_sqrt.tendsto μ_void_lim).comp ht_void
  have hden_pos : 0 < Real.sqrt μ_ns_lim + Real.sqrt μ_void_lim := by
    have : 0 < Real.sqrt μ_ns_lim := Real.sqrt_pos.mpr hns_pos
    linarith [Real.sqrt_nonneg μ_void_lim]
  exact (hsq_ns.sub hsq_void).div (hsq_ns.add hsq_void) (ne_of_gt hden_pos)

end StokesianActiveLaws
