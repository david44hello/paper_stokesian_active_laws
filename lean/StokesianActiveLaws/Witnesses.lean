-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import StokesianActiveLaws.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace StokesianActiveLaws

open scoped RealInnerProductSpace MatrixOrder
open Matrix

/-!
# Concrete Examples

Four concrete examples on nontrivial Euclidean spaces and matrices illustrating
selected hypotheses and identities from Theorems 1(A)--(B), 2(B), 4(2), and 5(A).
-/

/-- Concrete example for Theorem 1(A)--(B): in `ℝ³`, nested subspaces
`V_ns = {0} ≤ V_ps = span {e₂} ≤ V_void = span {e₁, e₂}` with nonzero driving
`u₀ = (1, 1, 1)` satisfy `V_ns ≤ V_ps ≤ V_void`, `u₀ ≠ 0`, and `dissipation u₀ = 3`. -/
theorem witness_thm1_nested_subspaces :
    let H := EuclideanSpace ℝ (Fin 3)
    let u0 : H := WithLp.toLp 2 ![1, 1, 1]
    let V_ns : Submodule ℝ H := ⊥
    let V_ps : Submodule ℝ H := Submodule.span ℝ {WithLp.toLp 2 ![0, 1, 0]}
    let V_void : Submodule ℝ H :=
      Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]}
    V_ns ≤ V_ps ∧ V_ps ≤ V_void ∧
    u0 ≠ 0 ∧
    dissipation u0 = 3 := by
  refine ⟨bot_le, Submodule.span_mono (by simp), ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0) h
    norm_num at h0
  · simp [dissipation, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num

/-- Concrete example for Theorem 2(B): at `φ = 1/5`, `μ₀ = 1`, `μ_ns = 2`, `μ_void = 1/2`,
verifies the two weak Hashin--Shtrikman inequalities `muHS_ns 1 (1/5) ≤ 2` and
`1/2 ≤ muHS_void 1 (1/5)` together with `0 < etaDefHSFloor (1/5)` (no strict ceiling comparison). -/
theorem witness_thm2B_hs :
    muHS_ns 1 (1 / 5) ≤ 2 ∧
    (1 / 2 : ℝ) ≤ muHS_void 1 (1 / 5) ∧
    0 < etaDefHSFloor (1 / 5) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold muHS_ns; norm_num
  · unfold muHS_void; norm_num
  · unfold etaDefHSFloor
    have h1 : (1 - (1 / 5 : ℝ)) ^ 2 < (1 + 3 / 2 * (1 / 5 : ℝ)) * (1 + 2 / 3 * (1 / 5 : ℝ)) := by
      norm_num
    have h2 : (1 - (1 / 5 : ℝ)) <
        Real.sqrt ((1 + 3 / 2 * (1 / 5 : ℝ)) * (1 + 2 / 3 * (1 / 5 : ℝ))) := by
      have hnn : (0 : ℝ) ≤ 1 - 1 / 5 := by norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (1 + 3 / 2 * (1 / 5 : ℝ)) * (1 + 2 / 3 * (1 / 5 : ℝ)) by norm_num),
        Real.sqrt_nonneg ((1 + 3 / 2 * (1 / 5 : ℝ)) * (1 + 2 / 3 * (1 / 5 : ℝ)))]
    exact div_pos (by linarith) (by linarith)

/-- Concrete matrix example for Theorem 4(2): for `A = diag(1, 0, 1)`,
`H = [[1, 1, 0], [1, 1, 0], [0, 0, 0]]`, `U = (1, 0, 0)`, and `F_def = (1, -1, 0)`,
checks the action `A.mulVec F_def = U` and the two quadratic forms `quadForm H F_def = 0`
and `quadForm H U = 1`. -/
theorem witness_thm4_singular_psd :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 1]
    let H : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 0; 0, 0, 0]
    let U : Fin 3 → ℝ := ![1, 0, 0]
    let F_def : Fin 3 → ℝ := ![1, -1, 0]
    A.mulVec F_def = U ∧
    quadForm H F_def = 0 ∧
    quadForm H U = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [quadForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [quadForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Concrete example for the Theorem 5(A) Hilbert-sphere balance: in `ℝ²`,
`g = (1/2, 1/2)` and `g₀ = (1, 0)` satisfy `g ≠ 0`, `g ≠ g₀`, and `‖g‖² = ⟪g, g₀⟫`
(no speed identity is stated). -/
theorem witness_thm5_hilbert_sphere :
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    g ≠ 0 ∧ g ≠ g₀ ∧
    ‖g‖ ^ 2 = @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ g g₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) h
    norm_num at h0
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) h
    norm_num at h0
  · simp [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    norm_num

end StokesianActiveLaws
