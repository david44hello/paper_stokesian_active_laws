-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace StokesianActiveLaws

open scoped RealInnerProductSpace MatrixOrder
open Matrix

/-!
# Shared Definitions for Theorems 1--5

All shared definitions used by the compared statements of
*Active Stokesian Suspensions Obey a Carnot-Like Efficiency Ceiling as Tight Tubes
Raise Spherical Confined-Drag Efficiency Limits Sixfold* (v1).
-/

/-! ## General Linear Algebra & Spectral Helpers -/

/-- Moore--Penrose pseudoinverse of a real symmetric (`IsHermitian`) matrix, defined via
spectral decomposition (`0` outside symmetric matrices). -/
noncomputable def moorePenroseSymm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Matrix n n ℝ :=
  open Classical in
  if hA : A.IsHermitian then
    let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    let D : Matrix n n ℝ :=
      Matrix.diagonal (fun i => if hA.eigenvalues i = 0 then 0 else (hA.eigenvalues i)⁻¹)
    U * D * Uᵀ
  else 0

/-- Orthogonal projector onto the range (orthogonal complement of the kernel) of a real
symmetric matrix (`0` outside symmetric matrices). -/
noncomputable def symmRangeProj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Matrix n n ℝ :=
  open Classical in
  if hA : A.IsHermitian then
    let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    let D : Matrix n n ℝ :=
      Matrix.diagonal (fun i => if hA.eigenvalues i = 0 then 0 else 1)
    U * D * Uᵀ
  else 0

/-- Largest eigenvalue of a real symmetric matrix on a nonempty finite index type
(`0` outside symmetric matrices). -/
noncomputable def symmMaxEig {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) : ℝ :=
  open Classical in
  if hA : A.IsHermitian then
    Finset.univ.sup' Finset.univ_nonempty (fun i => hA.eigenvalues i)
  else 0

/-- Symmetric positive-semidefinite square root of a real symmetric matrix
(`0` outside symmetric matrices). -/
noncomputable def symmSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Matrix n n ℝ :=
  open Classical in
  if hA : A.IsHermitian then
    let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    let D : Matrix n n ℝ := Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i))
    U * D * Uᵀ
  else 0

/-- Symmetric inverse square root of a real symmetric matrix on its positive eigenspace
(`0` on zero/non-positive eigenvalues or outside symmetric matrices). -/
noncomputable def symmInvSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Matrix n n ℝ :=
  open Classical in
  if hA : A.IsHermitian then
    let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    let D : Matrix n n ℝ :=
      Matrix.diagonal (fun i => if hA.eigenvalues i ≤ 0 then 0 else (Real.sqrt (hA.eigenvalues i))⁻¹)
    U * D * Uᵀ
  else 0

/-- Gram matrix of a finite family of vectors in a real inner product space. -/
def gramMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : Type*} (v : n → H) : Matrix n n ℝ :=
  Matrix.of (fun i j => @inner ℝ H _ (v i) (v j))

/-- Quadratic form `xᵀ A x` for a real matrix `A` and vector `x`. -/
def quadForm {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  dotProduct x (A.mulVec x)

/-! ## Theorem 1: Active Suspensions, Superfluidity Floor & Stokes--Carnot Ceiling -/

/-- Dissipation functional `Φ(u) = ‖u‖²` on a Stokes dissipation Hilbert space. -/
def dissipation {H : Type*} [NormedAddCommGroup H] (u : H) : ℝ :=
  ‖u‖ ^ 2

/-- Unique minimum-dissipation passive reference flow in the affine space `u0 + W`:
`u_ref = u0 - proj_W(u0)`. -/
noncomputable def passiveRefFlow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Submodule ℝ H) [W.HasOrthogonalProjection] (u0 : H) : H :=
  u0 - W.starProjection u0

/-- Stokes--Carnot mechanical work-extraction efficiency ceiling
`(√Φ_ns - √Φ_ref) / (√Φ_ns + √Φ_ref)`. -/
noncomputable def stokesCarnotCeiling (Φ_ns Φ_ref : ℝ) : ℝ :=
  (Real.sqrt Φ_ns - Real.sqrt Φ_ref) / (Real.sqrt Φ_ns + Real.sqrt Φ_ref)

/-- Superfluidity active-dissipation floor `Φ_ns² / (Φ_ns - Φ_ref)`. -/
noncomputable def superfluidityFloor (Φ_ns Φ_ref : ℝ) : ℝ :=
  Φ_ns ^ 2 / (Φ_ns - Φ_ref)

/-- Superfluidity active-input-power floor `Φ_ns * Φ_ref / (Φ_ns - Φ_ref)`. -/
noncomputable def superfluidityInputFloor (Φ_ns Φ_ref : ℝ) : ℝ :=
  Φ_ns * Φ_ref / (Φ_ns - Φ_ref)

/-- Optimal active-flow amplitude `α* = √Φ_ns / (√Φ_ns - √Φ_ref)`. -/
noncomputable def optimalAlpha (Φ_ns Φ_ref : ℝ) : ℝ :=
  Real.sqrt Φ_ns / (Real.sqrt Φ_ns - Real.sqrt Φ_ref)

/-- Periodic-cell `5 × 5` symmetric viscosity operator `M_bc` induced by a linear
macroscopic driving map `u0_map : (Fin 5 → ℝ) →ₗ[ℝ] H`, closed homogeneous subspace `W`,
and cell volume `V`: `(M_bc)_{ij} = (2V)⁻¹ ⟪u_bc(e_i), u_bc(e_j)⟫`. -/
noncomputable def periodicViscosityMatrix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (u0_map : (Fin 5 → ℝ) →ₗ[ℝ] H) (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (V : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  (2 * V)⁻¹ • gramMatrix (fun i : Fin 5 => passiveRefFlow W (u0_map (Pi.single i 1)))

/-- Periodic-cell `5`-component deviatoric active stress vector
`(Σ_act^dev)_i = V⁻¹ ⟪u_ns(e_i), u_act⟫`. -/
noncomputable def activeStressVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u0_map : (Fin 5 → ℝ) →ₗ[ℝ] H) (V_ns : Submodule ℝ H) [V_ns.HasOrthogonalProjection]
    (V : ℝ) (u_act : H) : Fin 5 → ℝ :=
  fun i => V⁻¹ * @inner ℝ H _ (passiveRefFlow V_ns (u0_map (Pi.single i 1))) u_act

/-- Concentric-shell degree-two radial streamfunction `f(r) = 3r⁵ - 7r³ + 7 - 3r⁻²`
(used in `thm1B_zero_gap_shell_witness` for `f(1) = f'(1) = f''(1) = 0` and `f(2) ≠ 0`;
`ΔΦ = 0` and `Φ_ps > 0` are not stated in Lean). -/
noncomputable def zeroGapShellF (r : ℝ) : ℝ :=
  3 * r ^ 5 - 7 * r ^ 3 + 7 - 3 * r ^ (-2 : ℤ)

/-! ## Theorem 2: Lamb Cell Bounds, Hashin--Shtrikman, Spheroids & Lubrication -/

/-- Exact Lamb `ℓ = 2` Dirichlet concentric-sphere cell viscosity (no-slip inner sphere). -/
noncomputable def muD_ns (q : ℝ) : ℝ :=
  (6 * q ^ 9 + 6 * q ^ 8 + 6 * q ^ 7 + 31 * q ^ 6 + 31 * q ^ 5
    - 11 * q ^ 4 - 11 * q ^ 3 + 4 * q ^ 2 + 4 * q + 4) /
  ((1 - q) ^ 3 * (4 * q ^ 6 + 16 * q ^ 5 + 40 * q ^ 4 + 55 * q ^ 3 + 40 * q ^ 2 + 16 * q + 4))

/-- Exact Lamb `ℓ = 2` Neumann concentric-sphere cell viscosity (no-slip inner sphere). -/
noncomputable def muN_ns (q : ℝ) : ℝ :=
  (48 * q ^ 10 + 200 * q ^ 7 - 336 * q ^ 5 + 225 * q ^ 3 + 38) /
  (2 * (1 - q) * (16 * q ^ 9 + 16 * q ^ 8 + 16 * q ^ 7 - 84 * q ^ 6 - 84 * q ^ 5
    + 84 * q ^ 4 + 84 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19))

/-- Exact Lamb `ℓ = 2` Dirichlet concentric-sphere cell viscosity (perfect-slip inner sphere). -/
noncomputable def muD_ps (q : ℝ) : ℝ :=
  (3 * q ^ 10 + 5 * q ^ 7 - 3 * q ^ 3 + 2) /
  ((1 - q) ^ 3 * (q + 1) * (2 * q ^ 6 + 4 * q ^ 5 + 8 * q ^ 4 + 7 * q ^ 3 + 8 * q ^ 2 + 4 * q + 2))

/-- Exact Lamb `ℓ = 2` Neumann concentric-sphere cell viscosity (perfect-slip inner sphere). -/
noncomputable def muN_ps (q : ℝ) : ℝ :=
  ((1 - q) * (24 * q ^ 9 + 24 * q ^ 8 + 24 * q ^ 7 + 64 * q ^ 6 + 64 * q ^ 5
    + 64 * q ^ 4 + 64 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19)) /
  (16 * q ^ 10 - 40 * q ^ 7 + 26 * q ^ 3 + 19)

/-- Exact Lamb `ℓ = 2` Dirichlet concentric-sphere cell viscosity (constant-pressure cavity). -/
noncomputable def muD_void (q : ℝ) : ℝ :=
  (3 * (1 - q) * (19 * q ^ 9 + 19 * q ^ 8 + 19 * q ^ 7 - 56 * q ^ 6 - 56 * q ^ 5
    + 56 * q ^ 4 + 56 * q ^ 3 + 16 * q ^ 2 + 16 * q + 16)) /
  (38 * q ^ 10 + 225 * q ^ 7 - 336 * q ^ 5 + 200 * q ^ 3 + 48)

/-- Exact Lamb `ℓ = 2` Neumann concentric-sphere cell viscosity (constant-pressure cavity). -/
noncomputable def muN_void (q : ℝ) : ℝ :=
  (3 * (1 - q) * (19 * q ^ 8 + 38 * q ^ 7 + 57 * q ^ 6 + q ^ 5 - 55 * q ^ 4
    + q ^ 3 + 57 * q ^ 2 + 38 * q + 19)) /
  (38 * q ^ 9 + 38 * q ^ 8 + 38 * q ^ 7 + 263 * q ^ 6 + 263 * q ^ 5
    - 73 * q ^ 4 - 73 * q ^ 3 + 57 * q ^ 2 + 57 * q + 57)

/-- Keller--Rubenfeld--Molyneux lower cell viscosity bound `μ₀ (1 - ψ + ψ / μ_N)⁻¹`. -/
noncomputable def muCellLB (μ₀ ψ μN : ℝ) : ℝ :=
  μ₀ * (1 - ψ + ψ / μN)⁻¹

/-- Keller--Rubenfeld--Molyneux upper cell viscosity bound `μ₀ (1 - ψ + ψ μ_D)`. -/
noncomputable def muCellUB (μ₀ ψ μD : ℝ) : ℝ :=
  μ₀ * (1 - ψ + ψ * μD)

/-- Hashin--Shtrikman lower bound on isotropic no-slip viscosity `μ₀ (1 + 3φ/2)/(1 - φ)`. -/
noncomputable def muHS_ns (μ₀ φ : ℝ) : ℝ :=
  μ₀ * ((1 + (3 / 2 : ℝ) * φ) / (1 - φ))

/-- Hashin--Shtrikman upper bound on isotropic cavity viscosity `μ₀ (1 - φ)/(1 + 2φ/3)`. -/
noncomputable def muHS_void (μ₀ φ : ℝ) : ℝ :=
  μ₀ * ((1 - φ) / (1 + (2 / 3 : ℝ) * φ))

/-- Universal Hashin--Shtrikman lower bound on isotropic optimal deforming efficiency. -/
noncomputable def etaDefHSFloor (φ : ℝ) : ℝ :=
  (Real.sqrt ((1 + (3 / 2 : ℝ) * φ) * (1 + (2 / 3 : ℝ) * φ)) - (1 - φ)) /
  (Real.sqrt ((1 + (3 / 2 : ℝ) * φ) * (1 + (2 / 3 : ℝ) * φ)) + (1 - φ))

/-- Prolate spheroidal log factor `L(ξ₀) = ln((ξ₀ + 1) / (ξ₀ - 1))`. -/
noncomputable def prolateL (ξ₀ : ℝ) : ℝ :=
  Real.log ((ξ₀ + 1) / (ξ₀ - 1))

/-- Prolate Eshelby depolarization factor `n₁(ξ₀) = (ξ₀² - 1)(ξ₀ L(ξ₀)/2 - 1)`. -/
noncomputable def prolateN1 (ξ₀ : ℝ) : ℝ :=
  (ξ₀ ^ 2 - 1) * (ξ₀ * prolateL ξ₀ / 2 - 1)

/-- Prolate Eshelby integral product `I₁₂(ξ₀) = (ξ₀² - 1)((1 - 3 n₁)/2)`. -/
noncomputable def prolateI12 (ξ₀ : ℝ) : ℝ :=
  (ξ₀ ^ 2 - 1) * ((1 - 3 * prolateN1 ξ₀) / 2)

/-- Prolate incompressible Eshelby eigenvalues `S₀, S₁, S₂` as functions of `ξ₀ > 1`. -/
noncomputable def eshelbyS0Prolate (ξ₀ : ℝ) : ℝ :=
  1 - (3 * ξ₀ ^ 2 - 1) / (ξ₀ ^ 2 - 1) * prolateI12 ξ₀

noncomputable def eshelbyS1Prolate (ξ₀ : ℝ) : ℝ :=
  (2 * ξ₀ ^ 2 - 1) / (ξ₀ ^ 2 - 1) * prolateI12 ξ₀

noncomputable def eshelbyS2Prolate (ξ₀ : ℝ) : ℝ :=
  (1 - prolateI12 ξ₀) / 2

/-- Oblate incompressible `m = 1` Eshelby eigenvalue `S₁(ζ)` for `ζ = r / √(1 - r²) > 0`. -/
noncomputable def eshelbyS1Oblate (ζ : ℝ) : ℝ :=
  (2 * ζ ^ 2 + 1) * (3 * (1 + ζ ^ 2) * (1 - ζ * Real.arctan (1 / ζ)) - 1) / 2

/-- Prolate Legendre function of the second kind `Q₂(ξ₀)` and its derivatives. -/
noncomputable def prolateQ2 (ξ₀ : ℝ) : ℝ :=
  (3 * ξ₀ ^ 2 - 1) / 4 * prolateL ξ₀ - (3 / 2 : ℝ) * ξ₀

noncomputable def prolateQ2Deriv (ξ₀ : ℝ) : ℝ :=
  (3 / 2 : ℝ) * ξ₀ * prolateL ξ₀ - (3 * ξ₀ ^ 2 - 2) / (ξ₀ ^ 2 - 1)

noncomputable def prolateQ22Deriv (ξ₀ : ℝ) : ℝ :=
  3 * ξ₀ * prolateL ξ₀ - (6 * ξ₀ ^ 4 - 10 * ξ₀ ^ 2 + 8) / (ξ₀ ^ 2 - 1) ^ 2

/-- Exact prolate potential-flow intrinsic viscosities `[μ_pot]₀(ξ₀)` and `[μ_pot]₂(ξ₀)`. -/
noncomputable def muPot0 (ξ₀ : ℝ) : ℝ :=
  2 * prolateQ2 ξ₀ / (ξ₀ * ((ξ₀ ^ 2 - 1) * prolateQ2Deriv ξ₀) ^ 2)

noncomputable def muPot2 (ξ₀ : ℝ) : ℝ :=
  24 / ((ξ₀ ^ 2 - 1) * prolateQ22Deriv ξ₀) ^ 2 *
    (2 * prolateQ2 ξ₀ / ξ₀ + 4 / (3 * (ξ₀ ^ 2 - 1) ^ 2))

/-- Rational upper bound `R_hi(ξ₀) = 2/ξ₀ + 2/(3ξ₀³) + 2/(5ξ₀³(ξ₀² - 1))` on `L(ξ₀)`. -/
noncomputable def prolateRhi (ξ₀ : ℝ) : ℝ :=
  2 / ξ₀ + 2 / (3 * ξ₀ ^ 3) + 2 / (5 * ξ₀ ^ 3 * (ξ₀ ^ 2 - 1))

/-- Symmetric traceless `3 × 3` strain-rate matrix parameterized by
`(Exx, Eyy, Exy, Eyz, Ezx)` with `Ezz = -(Exx + Eyy)`. -/
def tracelessStrain (Exx Eyy Exy Eyz Ezx : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Exx, Exy, Ezx;
     Exy, Eyy, Eyz;
     Ezx, Eyz, -(Exx + Eyy)]

/-- Frobenius norm squared `|E|²` of `tracelessStrain`. -/
def tracelessStrainNormSq (Exx Eyy Exy Eyz Ezx : ℝ) : ℝ :=
  Exx ^ 2 + Eyy ^ 2 + (-(Exx + Eyy)) ^ 2 + 2 * (Exy ^ 2 + Eyz ^ 2 + Ezx ^ 2)

/-! ## Theorem 3: Collective `6N × 6N` Confinement, Capillary & Ciliary Pumps -/

/-- Capillary neck trial streamfunction profile `g_ns(t) = 3t² - 2t³`. -/
def capillaryG_ns (t : ℝ) : ℝ :=
  3 * t ^ 2 - 2 * t ^ 3

/-- Capillary neck trial streamfunction profile `g_ps(t) = (3/2)t² - (1/2)t³`. -/
noncomputable def capillaryG_ps (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t ^ 3

/-- Ciliary-pump efficiency ceiling `(√R_ns - √R_slip) / (√R_ns + √R_slip)`. -/
noncomputable def pumpEfficiencyCeiling (R_ns R_slip : ℝ) : ℝ :=
  (Real.sqrt R_ns - Real.sqrt R_slip) / (Real.sqrt R_ns + Real.sqrt R_slip)

/-- 2D parallel-plate channel Poiseuille no-slip profile `u_x^ns(y)`. -/
noncomputable def poiseuilleNS (dp μ₀ L H y : ℝ) : ℝ :=
  dp / (2 * μ₀ * L) * y * (H - y)

/-- 2D parallel-plate channel one-wall stress-free profile `u_x^slip(y)`. -/
noncomputable def poiseuilleSlip (dp μ₀ L H y : ℝ) : ℝ :=
  dp / (2 * μ₀ * L) * (H ^ 2 - y ^ 2)

/-! ## Theorem 4: Deforming Swimmers & Broadside Thin Disk -/

/-- Planar-screen Hankel compliance integrand `((sin k - k cos k) / k³)²`. -/
noncomputable def planarScreenIntegrand (k : ℝ) : ℝ :=
  ((Real.sin k - k * Real.cos k) / k ^ 3) ^ 2

/-! ## Theorem 5: All-Péclet Phoretic Propulsion & Global Nonlinear Stability -/

/-- Axisymmetric Janus Dirichlet energy coefficient sum
`S_dir(a) = ∑' l, a_l² / ((2l + 1)(l + 1))`. -/
noncomputable def janusSdir (a : ℕ → ℝ) : ℝ :=
  ∑' l : ℕ, (a l) ^ 2 / ((2 * (l : ℝ) + 1) * ((l : ℝ) + 1))

/-- Legendre expansion coefficients of the half-coated sphere `1_{cos θ > 0}`:
`a_0 = 1/2`, `a_1 = 3/4`, `a_{2m+1} = (-1)^m (4m+3)/2 * (2m)! / (2^{2m+1} m! (m+1)!)`,
and `a_{2m} = 0` for `m ≥ 1`. -/
noncomputable def halfCoatedCoeff : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 3 / 4
  | n + 2 =>
    if n % 2 = 1 then
      let m : ℕ := (n + 1) / 2
      ((-1 : ℝ) ^ m) * ((4 * (m : ℝ) + 3) / 2) *
        ((Nat.choose (2 * m) m : ℝ) / ((2 : ℝ) ^ (2 * m + 1) * ((m : ℝ) + 1)))
    else 0

/-- Legendre expansion coefficients of the antisymmetric zero-net-emission sphere
`sgn(cos θ)` (`a_0 = 0`, `a_l = 2 * halfCoatedCoeff l` for `l ≥ 1`). -/
noncomputable def antisymCoeff : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * halfCoatedCoeff (n + 1)

/-- Rational auxiliary function `X_ℓ = ℓ(28ℓ² + 52ℓ + 21) / ((2ℓ - 1)(2ℓ + 1)(2ℓ + 3))`. -/
noncomputable def stabilityX (l : ℝ) : ℝ :=
  l * (28 * l ^ 2 + 52 * l + 21) / ((2 * l - 1) * (2 * l + 1) * (2 * l + 3))

/-- Unbounded positive-`Pe` modal global stability threshold `Pe_glob^{(ℓ)}(∞)`. -/
noncomputable def peGlobInf (l : ℝ) : ℝ :=
  8 * (l + 1) / (1 + Real.sqrt (stabilityX l))

/-- Unbounded negative-`Pe` modal global stability threshold `Pe_glob^{(ℓ),-}(∞)`. -/
noncomputable def peGlobNegInf (l : ℝ) : ℝ :=
  -(8 * (l + 1) / (Real.sqrt (stabilityX l) - 1))

/-- Unbounded Stokes radial velocity kernel `f_ℓ(ρ)` for `ℓ ≥ 2`. -/
noncomputable def stokesRadialKernel (l : ℕ) (ρ : ℝ) : ℝ :=
  ((l : ℝ) * ((l : ℝ) + 1) / 2) * (ρ ^ (-(l : ℤ)) - ρ ^ (-(l : ℤ) - 2))

/-- Unbounded radial Riesz representer `φ_0(ρ) = ρ^{-(ℓ+1)} / (ℓ + 1)`. -/
noncomputable def rieszPhi0Inf (l : ℕ) (ρ : ℝ) : ℝ :=
  ρ ^ (-(l : ℤ) - 1) / ((l : ℝ) + 1)

/-- Unbounded radial Riesz representer `φ_f(ρ)` for `ℓ ≥ 2`. -/
noncomputable def rieszPhifInf (l : ℕ) (ρ : ℝ) : ℝ :=
  (((l : ℝ) + 1) / 4) * ρ ^ (-(l : ℤ))
    - ((l : ℝ) * (2 * (l : ℝ) + 3) / (4 * ((l : ℝ) + 1))) * ρ ^ (-(l : ℤ) - 1)
    + ((l : ℝ) / 4) * ρ ^ (-(l : ℤ) - 2)

/-- Bounded co-moving shell `ℓ = 1` Riesz Gram entries and stability threshold `Pe_glob^{(1)}(ρ_R)`. -/
noncomputable def l1ShellInner (ρR : ℝ) : ℝ :=
  (ρR - 1) ^ 3 * (ρR + 1) / (2 * ρR * (2 * ρR ^ 3 + 1))

noncomputable def l1ShellPhi0NormSq (ρR : ℝ) : ℝ :=
  (ρR ^ 3 - 1) / (2 * ρR ^ 3 + 1)

noncomputable def l1ShellPhifNormSq (ρR : ℝ) : ℝ :=
  (ρR - 1) ^ 5 * (40 * ρR ^ 4 + 47 * ρR ^ 3 + 15 * ρR ^ 2 + 5 * ρR + 1) /
    (180 * ρR ^ 5 * (2 * ρR ^ 3 + 1))

noncomputable def peGlobL1Shell (ρR : ℝ) : ℝ :=
  2 / (l1ShellInner ρR + Real.sqrt (l1ShellPhi0NormSq ρR * l1ShellPhifNormSq ρR))

end StokesianActiveLaws
