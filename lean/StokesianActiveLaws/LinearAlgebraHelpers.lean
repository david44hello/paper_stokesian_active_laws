-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import StokesianActiveLaws.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace StokesianActiveLaws

open scoped RealInnerProductSpace MatrixOrder
open Matrix

/-!
# Linear Algebra, Spectral & Hilbert-Space Helpers

Reusable finite-dimensional symmetric PSD, Moore--Penrose pseudoinverse,
spectral-norm, and rank-two Hilbert-space Riesz eigenvalue lemmas used
across Theorems 1, 3, 4, and 5.
-/

/-- Quadratic form of a Gram matrix equals the squared norm of the linear combination. -/
theorem quadForm_gramMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : Type*} [Fintype n] (v : n → H) (x : n → ℝ) :
    quadForm (gramMatrix v) x = ‖∑ i : n, x i • v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [quadForm, gramMatrix, dotProduct, Matrix.mulVec, Matrix.of_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (v j) (v i)]
  ring

/-- The Gram matrix of any finite family in a real inner product space is symmetric
positive semidefinite. -/
theorem gramMatrix_posSemidef {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : Type*} [Fintype n] (v : n → H) :
    (gramMatrix v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, gramMatrix, Matrix.of_apply, star_trivial]
    exact real_inner_comm (v i) (v j)
  · intro x
    simp only [star_trivial]
    change 0 ≤ quadForm (gramMatrix v) x
    rw [quadForm_gramMatrix]
    positivity

private lemma spectral_decomp_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    A = U * Matrix.diagonal hA.eigenvalues * Uᵀ ∧
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 := by
  dsimp only
  have h1 : (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 : (hA.eigenvectorUnitary : Matrix n n ℝ) * (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h3 : A = (hA.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
  exact ⟨h3, h1, h2⟩

private lemma conj_diag_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (hUtU : Uᵀ * U = 1) (d₁ d₂ : n → ℝ) :
    (U * Matrix.diagonal d₁ * Uᵀ) * (U * Matrix.diagonal d₂ * Uᵀ) =
      U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᵀ := by
  calc (U * Matrix.diagonal d₁ * Uᵀ) * (U * Matrix.diagonal d₂ * Uᵀ)
      = U * Matrix.diagonal d₁ * (Uᵀ * U) * Matrix.diagonal d₂ * Uᵀ := by simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᵀ := by
        rw [hUtU, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]

private lemma conj_diag_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (d : n → ℝ) :
    (U * Matrix.diagonal d * Uᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma dotProduct_mulVec_transpose {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (x y : n → ℝ) :
    dotProduct x (M.mulVec y) = dotProduct (Mᵀ.mulVec x) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma quadForm_conj_diag {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (d : n → ℝ) (x : n → ℝ) :
    quadForm (U * Matrix.diagonal d * Uᵀ) x = ∑ i : n, d i * (Uᵀ.mulVec x i) ^ 2 := by
  simp only [quadForm]
  have h1 : (U * Matrix.diagonal d * Uᵀ).mulVec x =
      U.mulVec ((Matrix.diagonal d).mulVec (Uᵀ.mulVec x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1, dotProduct_mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma eigenvalues_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (i : n) :
    0 ≤ hA.isHermitian.eigenvalues i := by
  obtain ⟨hspec, hUtU, _⟩ := spectral_decomp_real hA.isHermitian
  let U : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let e : n → ℝ := Pi.single i (1 : ℝ)
  let x : n → ℝ := U.mulVec e
  have hnn : 0 ≤ quadForm A x := by
    have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
    simpa [quadForm] using this
  have hUtx : Uᵀ.mulVec x = e := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
  have hq : quadForm A x = quadForm (U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ) x := by
    rw [← hspec]
  rw [hq, quadForm_conj_diag, hUtx] at hnn
  have hsum : (∑ j : n, hA.isHermitian.eigenvalues j * (e j) ^ 2) =
      hA.isHermitian.eigenvalues i := by
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji; simp [e, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  linarith

private lemma eigenvalues_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (i : n) :
    0 < hA.isHermitian.eigenvalues i := by
  obtain ⟨hspec, hUtU, _⟩ := spectral_decomp_real hA.isHermitian
  let U : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let e : n → ℝ := Pi.single i (1 : ℝ)
  let x : n → ℝ := U.mulVec e
  have hUtx : Uᵀ.mulVec x = e := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
  have hxne : x ≠ 0 := by
    intro hx0
    have h0 : Uᵀ.mulVec x = 0 := by rw [hx0, Matrix.mulVec_zero]
    rw [hUtx] at h0
    have := congr_fun h0 i
    simp [e] at this
  have hpos : 0 < quadForm A x := by
    have := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hxne
    simpa [quadForm] using this
  have hq : quadForm A x = quadForm (U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ) x := by
    rw [← hspec]
  rw [hq, quadForm_conj_diag, hUtx] at hpos
  have hsum : (∑ j : n, hA.isHermitian.eigenvalues j * (e j) ^ 2) =
      hA.isHermitian.eigenvalues i := by
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji; simp [e, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  linarith

private lemma moorePenroseSymm_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    moorePenroseSymm A = (hA.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun i => if hA.eigenvalues i = 0 then 0 else (hA.eigenvalues i)⁻¹) *
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  simp only [moorePenroseSymm, hA, ↓reduceDIte]

private lemma symmRangeProj_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    symmRangeProj A = (hA.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun i => if hA.eigenvalues i = 0 then 0 else 1) *
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  simp only [symmRangeProj, hA, ↓reduceDIte]

/-- For a symmetric matrix `A`, `moorePenroseSymm A` is symmetric (`IsHermitian`). -/
theorem moorePenroseSymm_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (moorePenroseSymm A).IsHermitian := by
  rw [moorePenroseSymm_eq hA]
  exact conj_diag_isHermitian _ _

/-- `A * A⁺ = symmRangeProj A` and `A⁺ * A = symmRangeProj A` for symmetric `A`. -/
theorem mul_moorePenroseSymm_eq_rangeProj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A * moorePenroseSymm A = symmRangeProj A ∧
    moorePenroseSymm A * A = symmRangeProj A := by
  obtain ⟨hspec, hUtU, _⟩ := spectral_decomp_real hA
  let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  let lam : n → ℝ := hA.eigenvalues
  have hMP : moorePenroseSymm A = U * Matrix.diagonal (fun i => if lam i = 0 then 0 else (lam i)⁻¹) * Uᵀ :=
    moorePenroseSymm_eq hA
  have hP : symmRangeProj A = U * Matrix.diagonal (fun i => if lam i = 0 then 0 else 1) * Uᵀ :=
    symmRangeProj_eq hA
  have hAeq : A = U * Matrix.diagonal lam * Uᵀ := hspec
  constructor
  · rw [hMP, hP, hAeq, conj_diag_mul U hUtU]
    congr 2; congr 1; ext i; by_cases hi : lam i = 0 <;> simp [hi]
  · rw [hMP, hP, hAeq, conj_diag_mul U hUtU]
    congr 2; congr 1; ext i; by_cases hi : lam i = 0 <;> simp [hi]

/-- First Penrose identity: `A * A⁺ * A = A` for symmetric `A`. -/
theorem mul_moorePenroseSymm_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A * moorePenroseSymm A * A = A := by
  obtain ⟨hspec, hUtU, _⟩ := spectral_decomp_real hA
  let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  let lam : n → ℝ := hA.eigenvalues
  have hP : symmRangeProj A = U * Matrix.diagonal (fun i => if lam i = 0 then 0 else 1) * Uᵀ :=
    symmRangeProj_eq hA
  have hAeq : A = U * Matrix.diagonal lam * Uᵀ := hspec
  rw [(mul_moorePenroseSymm_eq_rangeProj hA).1, hP, hAeq, conj_diag_mul U hUtU]
  congr 2; congr 1; ext i; by_cases hi : lam i = 0 <;> simp [hi]

/-- Second Penrose identity: `A⁺ * A * A⁺ = A⁺` for symmetric `A`. -/
theorem moorePenroseSymm_mul_self_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    moorePenroseSymm A * A * moorePenroseSymm A = moorePenroseSymm A := by
  obtain ⟨_, hUtU, _⟩ := spectral_decomp_real hA
  let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  let lam : n → ℝ := hA.eigenvalues
  have hMP : moorePenroseSymm A = U * Matrix.diagonal (fun i => if lam i = 0 then 0 else (lam i)⁻¹) * Uᵀ :=
    moorePenroseSymm_eq hA
  have hP : symmRangeProj A = U * Matrix.diagonal (fun i => if lam i = 0 then 0 else 1) * Uᵀ :=
    symmRangeProj_eq hA
  rw [(mul_moorePenroseSymm_eq_rangeProj hA).2, hP, hMP, conj_diag_mul U hUtU]
  congr 2; congr 1; ext i; by_cases hi : lam i = 0 <;> simp [hi]

/-- For symmetric `A`, `symmRangeProj A` is symmetric, idempotent, and fixes `range A`. -/
theorem symmRangeProj_props {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (symmRangeProj A).IsHermitian ∧
    symmRangeProj A * symmRangeProj A = symmRangeProj A ∧
    (∀ v ∈ LinearMap.range A.mulVecLin, (symmRangeProj A).mulVec v = v) ∧
    (∀ v, A.mulVec v = 0 → (symmRangeProj A).mulVec v = 0) := by
  obtain ⟨_, hUtU, _⟩ := spectral_decomp_real hA
  let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  let lam : n → ℝ := hA.eigenvalues
  have hP : symmRangeProj A = U * Matrix.diagonal (fun i => if lam i = 0 then 0 else 1) * Uᵀ :=
    symmRangeProj_eq hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hP]; exact conj_diag_isHermitian _ _
  · rw [hP, conj_diag_mul U hUtU]
    congr 2; congr 1; ext i; by_cases hi : lam i = 0 <;> simp [hi]
  · rintro v ⟨x, rfl⟩
    simp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, ← (mul_moorePenroseSymm_eq_rangeProj hA).1,
      mul_moorePenroseSymm_mul hA]
  · intro v hv
    rw [← (mul_moorePenroseSymm_eq_rangeProj hA).2, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- For symmetric positive-semidefinite `A`, `moorePenroseSymm A` is positive semidefinite. -/
theorem moorePenroseSymm_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (moorePenroseSymm A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨moorePenroseSymm_isHermitian hA.isHermitian, ?_⟩
  intro x
  simp only [star_trivial]
  change 0 ≤ quadForm (moorePenroseSymm A) x
  rw [moorePenroseSymm_eq hA.isHermitian, quadForm_conj_diag]
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
  split_ifs with h0
  · exact le_rfl
  · exact inv_nonneg.mpr (eigenvalues_nonneg_of_posSemidef hA i)

/-- For symmetric positive-definite `A`, `moorePenroseSymm A = A⁻¹`. -/
theorem moorePenroseSymm_eq_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    moorePenroseSymm A = A⁻¹ := by
  obtain ⟨_, _, hUUt⟩ := spectral_decomp_real hA.isHermitian
  have hmul : A * moorePenroseSymm A = 1 := by
    rw [(mul_moorePenroseSymm_eq_rangeProj hA.isHermitian).1, symmRangeProj_eq hA.isHermitian]
    have hd : Matrix.diagonal (fun i => if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1; ext i; simp [ne_of_gt (eigenvalues_pos_of_posDef hA i)]
    rw [hd, Matrix.mul_one, hUUt]
  exact (Matrix.inv_eq_right_inv hmul).symm

/-- For symmetric `A` and `v = A *ᵥ x`, `vᵀ A⁺ v = xᵀ A x`. -/
theorem quadForm_moorePenroseSymm_of_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {x v : n → ℝ} (hvx : A.mulVec x = v) :
    quadForm (moorePenroseSymm A) v = quadForm A x := by
  subst hvx
  simp only [quadForm]
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  calc (A.mulVec x) ⬝ᵥ (moorePenroseSymm A).mulVec (A.mulVec x)
      = dotProduct (Aᵀ.mulVec ((moorePenroseSymm A).mulVec (A.mulVec x))) x := by
          rw [dotProduct_comm, dotProduct_mulVec_transpose, dotProduct_comm]
    _ = dotProduct x (Aᵀ.mulVec ((moorePenroseSymm A).mulVec (A.mulVec x))) := dotProduct_comm _ _
    _ = x ⬝ᵥ (A * moorePenroseSymm A * A).mulVec x := by
          rw [hAt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ A.mulVec x := by rw [mul_moorePenroseSymm_mul hA]

/-- Dual quadratic representation of the Moore--Penrose quadratic form:
for `A.PosSemidef` and `v ∈ range A.mulVecLin`,
`2 * (w ⬝ᵥ v) - wᵀ A w ≤ vᵀ A⁺ v` for all `w`, with equality at `w = A⁺ *ᵥ v`. -/
theorem quadForm_moorePenroseSymm_dual {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {v : n → ℝ}
    (hv : v ∈ LinearMap.range A.mulVecLin) :
    (∀ w : n → ℝ, 2 * dotProduct w v - quadForm A w ≤ quadForm (moorePenroseSymm A) v) ∧
    (2 * dotProduct ((moorePenroseSymm A).mulVec v) v -
      quadForm A ((moorePenroseSymm A).mulVec v) = quadForm (moorePenroseSymm A) v) := by
  let w₀ := (moorePenroseSymm A).mulVec v
  have hAw0 : A.mulVec w₀ = v := by
    dsimp only [w₀]
    rw [Matrix.mulVec_mulVec, (mul_moorePenroseSymm_eq_rangeProj hA.isHermitian).1]
    exact (symmRangeProj_props hA.isHermitian).2.2.1 v hv
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hq0 : quadForm A w₀ = quadForm (moorePenroseSymm A) v :=
    (quadForm_moorePenroseSymm_of_mulVec hA.isHermitian hAw0).symm
  have hdot0 : dotProduct w₀ v = quadForm (moorePenroseSymm A) v := by
    calc dotProduct w₀ v = dotProduct w₀ (A.mulVec w₀) := by rw [hAw0]
      _ = quadForm A w₀ := rfl
      _ = quadForm (moorePenroseSymm A) v := hq0
  constructor
  · intro w
    have hnn : 0 ≤ quadForm A (w - w₀) := by
      have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (w - w₀)
      simpa [quadForm] using this
    have hsym : dotProduct w₀ (A.mulVec w) = dotProduct w v := by
      calc dotProduct w₀ (A.mulVec w)
          = dotProduct (Aᵀ.mulVec w₀) w := dotProduct_mulVec_transpose A w₀ w
        _ = dotProduct v w := by rw [hAt, hAw0]
        _ = dotProduct w v := dotProduct_comm v w
    have hexp : quadForm A (w - w₀) = quadForm A w - 2 * dotProduct w v + quadForm (moorePenroseSymm A) v := by
      change dotProduct (w - w₀) (A.mulVec (w - w₀)) =
        dotProduct w (A.mulVec w) - 2 * dotProduct w v + quadForm (moorePenroseSymm A) v
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hAw0, hsym, hdot0]
      ring
    linarith
  · rw [show (moorePenroseSymm A).mulVec v = w₀ from rfl, hdot0, hq0]; ring

/-- Cauchy--Schwarz characterization of range membership and Moore--Penrose floor:
for `A.PosSemidef` and `c ≥ 0`, if `|v ⬝ᵥ e| ≤ √(c * eᵀ A e)` for all `e`,
then `v ∈ range A.mulVecLin` and `vᵀ A⁺ v ≤ c`. -/
theorem posSemidef_range_and_pinv_le_of_cauchy_schwarz {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {v : n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hcs : ∀ e : n → ℝ, |dotProduct v e| ≤ Real.sqrt (c * quadForm A e)) :
    v ∈ LinearMap.range A.mulVecLin ∧ quadForm (moorePenroseSymm A) v ≤ c := by
  obtain ⟨hspec, hUtU, hUUt⟩ := spectral_decomp_real hA.isHermitian
  let U : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let lam : n → ℝ := hA.isHermitian.eigenvalues
  have hv_mem : v ∈ LinearMap.range A.mulVecLin := by
    refine ⟨(moorePenroseSymm A).mulVec v, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, (mul_moorePenroseSymm_eq_rangeProj hA.isHermitian).1,
      symmRangeProj_eq hA.isHermitian]
    have hdiag : (Matrix.diagonal (fun i => if lam i = 0 then (0 : ℝ) else 1)).mulVec
        (Uᵀ.mulVec v) = Uᵀ.mulVec v := by
      ext i
      simp only [Matrix.mulVec_diagonal]
      by_cases hi : lam i = 0
      · simp only [hi, ↓reduceIte, zero_mul]
        let ei : n → ℝ := Pi.single i (1 : ℝ)
        let e : n → ℝ := U.mulVec ei
        have hAe : quadForm A e = 0 := by
          have hUte : Uᵀ.mulVec e = ei := by
            dsimp only [e]; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
          have hq : quadForm A e = quadForm (U * Matrix.diagonal lam * Uᵀ) e := by rw [← hspec]
          rw [hq, quadForm_conj_diag, hUte]
          rw [Finset.sum_eq_single i]
          · simp [ei, hi]
          · intro j _ hji; simp [ei, Pi.single_eq_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        have h0 := hcs e
        rw [hAe, mul_zero, Real.sqrt_zero, abs_nonpos_iff] at h0
        have hve : dotProduct v e = Uᵀ.mulVec v i := by
          dsimp only [e, ei]
          rw [dotProduct_mulVec_transpose, dotProduct_single, mul_one]
        linarith
      · simp [hi]
    change ((U * Matrix.diagonal (fun i => if lam i = 0 then (0 : ℝ) else 1)) * Uᵀ).mulVec v = v
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag,
      Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  refine ⟨hv_mem, ?_⟩
  let e := (moorePenroseSymm A).mulVec v
  have hAe : A.mulVec e = v := by
    dsimp only [e]
    rw [Matrix.mulVec_mulVec, (mul_moorePenroseSymm_eq_rangeProj hA.isHermitian).1]
    exact (symmRangeProj_props hA.isHermitian).2.2.1 v hv_mem
  have hq : quadForm A e = quadForm (moorePenroseSymm A) v :=
    (quadForm_moorePenroseSymm_of_mulVec hA.isHermitian hAe).symm
  have hq_nn : 0 ≤ quadForm (moorePenroseSymm A) v := by
    have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (moorePenroseSymm_posSemidef hA)).2 v
    simpa [quadForm] using this
  have hbound := hcs e
  rw [hq] at hbound
  have hve : dotProduct v e = quadForm (moorePenroseSymm A) v := rfl
  rw [hve, abs_of_nonneg hq_nn] at hbound
  have hsq : (quadForm (moorePenroseSymm A) v) ^ 2 ≤ c * quadForm (moorePenroseSymm A) v := by
    calc (quadForm (moorePenroseSymm A) v) ^ 2
        ≤ (Real.sqrt (c * quadForm (moorePenroseSymm A) v)) ^ 2 :=
          pow_le_pow_left₀ hq_nn hbound 2
      _ = c * quadForm (moorePenroseSymm A) v := Real.sq_sqrt (mul_nonneg hc hq_nn)
  rcases eq_or_lt_of_le hq_nn with h0 | hpos
  · linarith
  · nlinarith

private lemma posSemidef_cauchy_schwarz {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (x e : n → ℝ) :
    |dotProduct (A.mulVec x) e| ≤ Real.sqrt (quadForm A x * quadForm A e) := by
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hqx : 0 ≤ quadForm A x := by
    simpa [quadForm] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
  have hqe : 0 ≤ quadForm A e := by
    simpa [quadForm] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 e
  have hsym : dotProduct e (A.mulVec x) = dotProduct x (A.mulVec e) := by
    calc dotProduct e (A.mulVec x)
        = dotProduct (Aᵀ.mulVec e) x := dotProduct_mulVec_transpose A e x
      _ = dotProduct x (A.mulVec e) := by rw [hAt, dotProduct_comm]
  have hquad : ∀ t : ℝ, 0 ≤ quadForm A x + 2 * t * dotProduct (A.mulVec x) e + t ^ 2 * quadForm A e := by
    intro t
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (x + t • e)
    simp only [star_trivial] at hnn
    have hexp : dotProduct (x + t • e) (A.mulVec (x + t • e)) =
        quadForm A x + 2 * t * dotProduct (A.mulVec x) e + t ^ 2 * quadForm A e := by
      simp only [quadForm, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm (A.mulVec x) e, hsym]
      ring
    linarith
  have hsq : (dotProduct (A.mulVec x) e) ^ 2 ≤ quadForm A x * quadForm A e := by
    by_cases hqe0 : quadForm A e = 0
    · have hlin : ∀ t : ℝ, 0 ≤ quadForm A x + 2 * t * dotProduct (A.mulVec x) e := by
        intro t; have := hquad t; rw [hqe0, mul_zero, add_zero] at this; exact this
      by_contra hne
      have hdot_ne : dotProduct (A.mulVec x) e ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hne; exact hne (mul_nonneg hqx hqe)
      have hbad := hlin (-(quadForm A x + 1) / (2 * dotProduct (A.mulVec x) e))
      have : 2 * (-(quadForm A x + 1) / (2 * dotProduct (A.mulVec x) e)) *
          dotProduct (A.mulVec x) e = -(quadForm A x + 1) := by field_simp [hdot_ne]
      linarith
    · have hqe_pos : 0 < quadForm A e := lt_of_le_of_ne hqe (Ne.symm hqe0)
      have hmin := hquad (-(dotProduct (A.mulVec x) e) / quadForm A e)
      have hcalc : quadForm A x + 2 * (-(dotProduct (A.mulVec x) e) / quadForm A e) *
          dotProduct (A.mulVec x) e + (-(dotProduct (A.mulVec x) e) / quadForm A e) ^ 2 *
          quadForm A e = (quadForm A x * quadForm A e - (dotProduct (A.mulVec x) e) ^ 2) /
          quadForm A e := by field_simp [ne_of_gt hqe_pos]; ring
      rw [hcalc, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma posSemidef_mulVec_eq_zero_of_quadForm_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) {f : n → ℝ} (hf : quadForm H f = 0) :
    H.mulVec f = 0 := by
  ext i
  have hcs := posSemidef_cauchy_schwarz hH f (Pi.single i 1)
  rw [hf, zero_mul, Real.sqrt_zero, abs_nonpos_iff] at hcs
  simpa [dotProduct_single] using hcs

/-- Monotonicity and exact equality criterion for Moore--Penrose quadratic forms:
if `A.PosSemidef`, `H.PosSemidef`, and `B = A + H`, then:
(1) `range A ⊆ range B`;
(2) for every `v ∈ range A`, `vᵀ B⁺ v ≤ vᵀ A⁺ v`;
(3) for every `v ∈ range A`, `vᵀ B⁺ v = vᵀ A⁺ v ↔ ∃ f, A *ᵥ f = v ∧ fᵀ H f = 0`. -/
theorem quadForm_moorePenroseSymm_anti_and_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A H : Matrix n n ℝ} (hA : A.PosSemidef) (hH : H.PosSemidef) :
    (LinearMap.range A.mulVecLin ≤ LinearMap.range (A + H).mulVecLin) ∧
    (∀ v ∈ LinearMap.range A.mulVecLin,
      quadForm (moorePenroseSymm (A + H)) v ≤ quadForm (moorePenroseSymm A) v) ∧
    (∀ v ∈ LinearMap.range A.mulVecLin,
      quadForm (moorePenroseSymm (A + H)) v = quadForm (moorePenroseSymm A) v ↔
      ∃ f : n → ℝ, A.mulVec f = v ∧ quadForm H f = 0) := by
  have hB : (A + H).PosSemidef := hA.add hH
  have hrange_and_le : ∀ v ∈ LinearMap.range A.mulVecLin,
      v ∈ LinearMap.range (A + H).mulVecLin ∧
      quadForm (moorePenroseSymm (A + H)) v ≤ quadForm (moorePenroseSymm A) v := by
    rintro v ⟨x, rfl⟩
    simp only [Matrix.mulVecLin_apply]
    have hqx : 0 ≤ quadForm A x := by
      simpa [quadForm] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
    have hcs : ∀ e : n → ℝ, |dotProduct (A.mulVec x) e| ≤ Real.sqrt (quadForm A x * quadForm (A + H) e) := by
      intro e
      have h1 := posSemidef_cauchy_schwarz hA x e
      have hHe : 0 ≤ quadForm H e := by
        simpa [quadForm] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH).2 e
      have hBe : quadForm (A + H) e = quadForm A e + quadForm H e := by
        simp [quadForm, Matrix.add_mulVec, dotProduct_add]
      exact le_trans h1 (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hqx))
    have hres := posSemidef_range_and_pinv_le_of_cauchy_schwarz hB hqx hcs
    rw [quadForm_moorePenroseSymm_of_mulVec hA.isHermitian rfl]
    exact hres
  refine ⟨fun v hv => (hrange_and_le v hv).1, fun v hv => (hrange_and_le v hv).2, ?_⟩
  intro v hv
  constructor
  · intro heq
    let f := (moorePenroseSymm (A + H)).mulVec v
    have hBf : (A + H).mulVec f = v := by
      dsimp only [f]
      rw [Matrix.mulVec_mulVec, (mul_moorePenroseSymm_eq_rangeProj hB.isHermitian).1]
      exact (symmRangeProj_props hB.isHermitian).2.2.1 v (hrange_and_le v hv).1
    have hqBf : quadForm (A + H) f = quadForm (moorePenroseSymm (A + H)) v :=
      (quadForm_moorePenroseSymm_of_mulVec hB.isHermitian hBf).symm
    have hfv : dotProduct f v = quadForm (moorePenroseSymm (A + H)) v := by
      simpa [quadForm, hBf] using hqBf
    have hdual := (quadForm_moorePenroseSymm_dual hA hv).1 f
    have hsplit : quadForm (A + H) f = quadForm A f + quadForm H f := by
      simp [quadForm, Matrix.add_mulVec, dotProduct_add]
    have hHf_nn : 0 ≤ quadForm H f := by
      simpa [quadForm] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH).2 f
    have hHf0 : quadForm H f = 0 := by linarith
    have hHvec0 : H.mulVec f = 0 := posSemidef_mulVec_eq_zero_of_quadForm_eq_zero hH hHf0
    have hAf : A.mulVec f = v := by
      rw [Matrix.add_mulVec, hHvec0, add_zero] at hBf; exact hBf
    exact ⟨f, hAf, hHf0⟩
  · rintro ⟨f, hAf, hHf0⟩
    have hHvec0 : H.mulVec f = 0 := posSemidef_mulVec_eq_zero_of_quadForm_eq_zero hH hHf0
    have hBf : (A + H).mulVec f = v := by rw [Matrix.add_mulVec, hAf, hHvec0, add_zero]
    rw [quadForm_moorePenroseSymm_of_mulVec hB.isHermitian hBf,
      quadForm_moorePenroseSymm_of_mulVec hA.isHermitian hAf]
    simp [quadForm, Matrix.add_mulVec, hHvec0]

/-- For a symmetric matrix `A` on a nonempty finite index type,
`xᵀ A x ≤ symmMaxEig A * (x ⬝ᵥ x)` for all `x`. -/
theorem quadForm_le_symmMaxEig {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    quadForm A x ≤ symmMaxEig A * dotProduct x x := by
  obtain ⟨hspec, _, hUUt⟩ := spectral_decomp_real hA
  let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  let lam : n → ℝ := hA.eigenvalues
  have hmax : symmMaxEig A = Finset.univ.sup' Finset.univ_nonempty lam := by
    simp only [symmMaxEig, hA, ↓reduceDIte]; rfl
  have hq : quadForm A x = quadForm (U * Matrix.diagonal lam * Uᵀ) x := by rw [← hspec]
  rw [hmax, hq, quadForm_conj_diag]
  have hnorm : (∑ i : n, (Uᵀ.mulVec x i) ^ 2) = dotProduct x x := by
    have h1 : dotProduct (Uᵀ.mulVec x) (Uᵀ.mulVec x) = dotProduct x x := by
      calc dotProduct (Uᵀ.mulVec x) (Uᵀ.mulVec x)
          = dotProduct ((Uᵀ)ᵀ.mulVec (Uᵀ.mulVec x)) x := by
              rw [dotProduct_comm, dotProduct_mulVec_transpose, dotProduct_comm]
        _ = dotProduct x ((U * Uᵀ).mulVec x) := by
              rw [dotProduct_comm, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
        _ = dotProduct x x := by rw [hUUt, Matrix.one_mulVec]
    rw [← h1]
    simp only [dotProduct, sq]
  rw [← hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.le_sup' lam (Finset.mem_univ i)) (sq_nonneg _)

/-- For positive-definite `R`, `symmInvSqrt R` is symmetric and satisfies
`symmInvSqrt R * R * symmInvSqrt R = 1` and `symmInvSqrt R * symmInvSqrt R = R⁻¹`. -/
theorem symmInvSqrt_mul_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) :
    (symmInvSqrt R).IsHermitian ∧
    symmInvSqrt R * R * symmInvSqrt R = 1 ∧
    symmInvSqrt R * symmInvSqrt R = R⁻¹ := by
  obtain ⟨hspec, hUtU, hUUt⟩ := spectral_decomp_real hR.isHermitian
  let U : Matrix n n ℝ := (hR.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let lam : n → ℝ := hR.isHermitian.eigenvalues
  have hpos : ∀ i, 0 < lam i := eigenvalues_pos_of_posDef hR
  have hIS : symmInvSqrt R = U * Matrix.diagonal (fun i => if lam i ≤ 0 then 0 else (Real.sqrt (lam i))⁻¹) * Uᵀ := by
    simp only [symmInvSqrt, hR.isHermitian, ↓reduceDIte]; rfl
  have hReq : R = U * Matrix.diagonal lam * Uᵀ := hspec
  refine ⟨?_, ?_, ?_⟩
  · rw [hIS]; exact conj_diag_isHermitian _ _
  · rw [hIS, hReq, conj_diag_mul U hUtU, conj_diag_mul U hUtU]
    have hd : Matrix.diagonal (fun i =>
        (if lam i ≤ 0 then (0 : ℝ) else (Real.sqrt (lam i))⁻¹) * lam i *
        (if lam i ≤ 0 then (0 : ℝ) else (Real.sqrt (lam i))⁻¹)) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1; ext i
      have hi := hpos i
      have hnl : ¬ lam i ≤ 0 := not_le.mpr hi
      simp only [hnl, ↓reduceIte]
      have hsq : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hi)
      field_simp [hsq]
      exact (Real.sq_sqrt (le_of_lt hi)).symm
    rw [hd, Matrix.mul_one, hUUt]
  · rw [← moorePenroseSymm_eq_inv_of_posDef hR, hIS, moorePenroseSymm_eq hR.isHermitian]
    change (U * Matrix.diagonal (fun i => if lam i ≤ 0 then 0 else (Real.sqrt (lam i))⁻¹) * Uᵀ) *
      (U * Matrix.diagonal (fun i => if lam i ≤ 0 then 0 else (Real.sqrt (lam i))⁻¹) * Uᵀ) =
      U * Matrix.diagonal (fun i => if lam i = 0 then 0 else (lam i)⁻¹) * Uᵀ
    rw [conj_diag_mul U hUtU]
    congr 2; congr 1; ext i
    have hi := hpos i
    have hnl : ¬ lam i ≤ 0 := not_le.mpr hi
    have hne0 : lam i ≠ 0 := ne_of_gt hi
    simp only [hnl, hne0, ↓reduceIte]
    rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hi)]

/-- Exact extremal eigenvalues of the symmetrized rank-two operator
`u ↦ (1/2) (⟪u, φ₀⟫ φ_f + ⟪u, φ_f⟫ φ₀)` on any real inner product space `E`:
for every `u : E`,
`(1/2)(⟪φ₀, φ_f⟫ - ‖φ₀‖‖φ_f‖)‖u‖² ≤ ⟪u, φ₀⟫⟪u, φ_f⟫ ≤ (1/2)(⟪φ₀, φ_f⟫ + ‖φ₀‖‖φ_f‖)‖u‖²`,
with attainment in `span {φ₀, φ_f}` whenever `φ₀, φ_f` are linearly independent. -/
theorem rank_two_riesz_eigenvalue_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (φ₀ φf : E) :
    (∀ u : E,
      (1 / 2 : ℝ) * (@inner ℝ E _ φ₀ φf - ‖φ₀‖ * ‖φf‖) * ‖u‖ ^ 2 ≤
        @inner ℝ E _ u φ₀ * @inner ℝ E _ u φf ∧
      @inner ℝ E _ u φ₀ * @inner ℝ E _ u φf ≤
        (1 / 2 : ℝ) * (@inner ℝ E _ φ₀ φf + ‖φ₀‖ * ‖φf‖) * ‖u‖ ^ 2) ∧
    (φ₀ ≠ 0 → (∀ c : ℝ, φf ≠ c • φ₀) →
      (∃ u : E, u ≠ 0 ∧
        @inner ℝ E _ u φ₀ * @inner ℝ E _ u φf =
          (1 / 2 : ℝ) * (@inner ℝ E _ φ₀ φf + ‖φ₀‖ * ‖φf‖) * ‖u‖ ^ 2) ∧
      (∃ u : E, u ≠ 0 ∧
        @inner ℝ E _ u φ₀ * @inner ℝ E _ u φf =
          (1 / 2 : ℝ) * (@inner ℝ E _ φ₀ φf - ‖φ₀‖ * ‖φf‖) * ‖u‖ ^ 2)) := by
  constructor
  · intro u
    by_cases h0 : φ₀ = 0
    · subst h0; simp
    by_cases hf : φf = 0
    · subst hf; simp
    have ha : 0 < ‖φ₀‖ := norm_pos_iff.mpr h0
    have hb : 0 < ‖φf‖ := norm_pos_iff.mpr hf
    let e₀ : E := ‖φ₀‖⁻¹ • φ₀
    let ef : E := ‖φf‖⁻¹ • φf
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, inv_mul_cancel₀ (ne_of_gt ha)]
    have hef : ‖ef‖ = 1 := by simp [ef, norm_smul, inv_mul_cancel₀ (ne_of_gt hb)]
    have hpol : 4 * (@inner ℝ E _ u e₀ * @inner ℝ E _ u ef) =
        (@inner ℝ E _ u (e₀ + ef)) ^ 2 - (@inner ℝ E _ u (e₀ - ef)) ^ 2 := by
      rw [inner_add_right, inner_sub_right]; ring
    have hcs_add : (@inner ℝ E _ u (e₀ + ef)) ^ 2 ≤ ‖u‖ ^ 2 * ‖e₀ + ef‖ ^ 2 := by
      have h := abs_real_inner_le_norm u (e₀ + ef)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs, mul_pow] using hsq
    have hcs_sub : (@inner ℝ E _ u (e₀ - ef)) ^ 2 ≤ ‖u‖ ^ 2 * ‖e₀ - ef‖ ^ 2 := by
      have h := abs_real_inner_le_norm u (e₀ - ef)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs, mul_pow] using hsq
    have hnorm_add : ‖e₀ + ef‖ ^ 2 = 2 + 2 * @inner ℝ E _ e₀ ef := by
      rw [norm_add_sq_real, he₀, hef]; ring
    have hnorm_sub : ‖e₀ - ef‖ ^ 2 = 2 - 2 * @inner ℝ E _ e₀ ef := by
      rw [norm_sub_sq_real, he₀, hef]; ring
    have hscale : @inner ℝ E _ u φ₀ * @inner ℝ E _ u φf =
        ‖φ₀‖ * ‖φf‖ * (@inner ℝ E _ u e₀ * @inner ℝ E _ u ef) := by
      simp only [e₀, ef, inner_smul_right]
      field_simp [ne_of_gt ha, ne_of_gt hb]
    have hsc_in : @inner ℝ E _ φ₀ φf = ‖φ₀‖ * ‖φf‖ * @inner ℝ E _ e₀ ef := by
      simp only [e₀, ef, inner_smul_left, inner_smul_right, conj_trivial]
      field_simp [ne_of_gt ha, ne_of_gt hb]
    rw [hscale, hsc_in]
    constructor
    · have h1 : -4 * (@inner ℝ E _ u e₀ * @inner ℝ E _ u ef) ≤ ‖u‖ ^ 2 * (2 - 2 * @inner ℝ E _ e₀ ef) := by
        nlinarith [sq_nonneg (@inner ℝ E _ u (e₀ + ef)), hpol, hcs_sub, hnorm_sub]
      nlinarith [mul_pos ha hb]
    · have h2 : 4 * (@inner ℝ E _ u e₀ * @inner ℝ E _ u ef) ≤ ‖u‖ ^ 2 * (2 + 2 * @inner ℝ E _ e₀ ef) := by
        nlinarith [sq_nonneg (@inner ℝ E _ u (e₀ - ef)), hpol, hcs_add, hnorm_add]
      nlinarith [mul_pos ha hb]
  · intro h0 hind
    have hf : φf ≠ 0 := by intro h; exact hind 0 (by simp [h])
    have ha : 0 < ‖φ₀‖ := norm_pos_iff.mpr h0
    have hb : 0 < ‖φf‖ := norm_pos_iff.mpr hf
    constructor
    · refine ⟨‖φf‖ • φ₀ + ‖φ₀‖ • φf, ?_, ?_⟩
      · intro hzero
        have h1 : ‖φ₀‖ • φf = -(‖φf‖ • φ₀) := eq_neg_of_add_eq_zero_right hzero
        have h2 : φf = (-(‖φf‖ / ‖φ₀‖)) • φ₀ := by
          calc φf = ‖φ₀‖⁻¹ • (‖φ₀‖ • φf) := (inv_smul_smul₀ (ne_of_gt ha) φf).symm
            _ = ‖φ₀‖⁻¹ • (-(‖φf‖ • φ₀)) := by rw [h1]
            _ = (-(‖φf‖ / ‖φ₀‖)) • φ₀ := by
                rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
        exact hind (-(‖φf‖ / ‖φ₀‖)) h2
      · rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
          inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          norm_add_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg (le_of_lt ha), Real.norm_of_nonneg (le_of_lt hb),
          inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_comm φf φ₀]
        ring
    · refine ⟨‖φf‖ • φ₀ - ‖φ₀‖ • φf, ?_, ?_⟩
      · intro hzero
        have h1 : ‖φ₀‖ • φf = ‖φf‖ • φ₀ := (sub_eq_zero.mp hzero).symm
        have h2 : φf = (‖φf‖ / ‖φ₀‖) • φ₀ := by
          calc φf = ‖φ₀‖⁻¹ • (‖φ₀‖ • φf) := (inv_smul_smul₀ (ne_of_gt ha) φf).symm
            _ = ‖φ₀‖⁻¹ • (‖φf‖ • φ₀) := by rw [h1]
            _ = (‖φf‖ / ‖φ₀‖) • φ₀ := by rw [smul_smul]; congr 1; ring
        exact hind (‖φf‖ / ‖φ₀‖) h2
      · rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
          inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg (le_of_lt ha), Real.norm_of_nonneg (le_of_lt hb),
          inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_comm φf φ₀]
        ring

end StokesianActiveLaws
