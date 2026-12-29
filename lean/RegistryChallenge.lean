-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Comparison Statements — Stokesian Active Laws (Version 1)

Comparison statements for Theorems 1--5 of Version 1 of *Active Stokesian Suspensions Obey a
Carnot-Like Efficiency Ceiling as Tight Tubes Raise Spherical Confined-Drag Efficiency Limits
Sixfold*. The 56 open proof placeholders are intentional comparator targets proved in
`StokesianActiveLaws` and verified via `RegistrySolution`. All 61 definitions below match
`StokesianActiveLaws/Defs.lean` in identical order.
-/

@[expose] public section

namespace StokesianActiveLaws

open scoped RealInnerProductSpace MatrixOrder
open Matrix MeasureTheory Filter Topology Asymptotics

noncomputable def moorePenroseSymm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Matrix n n ℝ :=
  open Classical in
  if hA : A.IsHermitian then
    let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    let D : Matrix n n ℝ :=
      Matrix.diagonal (fun i => if hA.eigenvalues i = 0 then 0 else (hA.eigenvalues i)⁻¹)
    U * D * Uᵀ
  else 0
noncomputable def symmRangeProj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Matrix n n ℝ :=
  open Classical in
  if hA : A.IsHermitian then
    let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    let D : Matrix n n ℝ :=
      Matrix.diagonal (fun i => if hA.eigenvalues i = 0 then 0 else 1)
    U * D * Uᵀ
  else 0
noncomputable def symmMaxEig {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) : ℝ :=
  open Classical in
  if hA : A.IsHermitian then
    Finset.univ.sup' Finset.univ_nonempty (fun i => hA.eigenvalues i)
  else 0
noncomputable def symmSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Matrix n n ℝ :=
  open Classical in
  if hA : A.IsHermitian then
    let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    let D : Matrix n n ℝ := Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i))
    U * D * Uᵀ
  else 0
noncomputable def symmInvSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Matrix n n ℝ :=
  open Classical in
  if hA : A.IsHermitian then
    let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    let D : Matrix n n ℝ :=
      Matrix.diagonal (fun i => if hA.eigenvalues i ≤ 0 then 0 else (Real.sqrt (hA.eigenvalues i))⁻¹)
    U * D * Uᵀ
  else 0
def gramMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : Type*} (v : n → H) : Matrix n n ℝ :=
  Matrix.of (fun i j => @inner ℝ H _ (v i) (v j))
def quadForm {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : n → ℝ) : ℝ := dotProduct x (A.mulVec x)
def dissipation {H : Type*} [NormedAddCommGroup H] (u : H) : ℝ := ‖u‖ ^ 2
noncomputable def passiveRefFlow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Submodule ℝ H) [W.HasOrthogonalProjection] (u0 : H) : H :=
  u0 - W.starProjection u0
noncomputable def stokesCarnotCeiling (Φ_ns Φ_ref : ℝ) : ℝ :=
  (Real.sqrt Φ_ns - Real.sqrt Φ_ref) / (Real.sqrt Φ_ns + Real.sqrt Φ_ref)
noncomputable def superfluidityFloor (Φ_ns Φ_ref : ℝ) : ℝ := Φ_ns ^ 2 / (Φ_ns - Φ_ref)
noncomputable def superfluidityInputFloor (Φ_ns Φ_ref : ℝ) : ℝ := Φ_ns * Φ_ref / (Φ_ns - Φ_ref)
noncomputable def optimalAlpha (Φ_ns Φ_ref : ℝ) : ℝ := Real.sqrt Φ_ns / (Real.sqrt Φ_ns - Real.sqrt Φ_ref)
noncomputable def periodicViscosityMatrix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (u0_map : (Fin 5 → ℝ) →ₗ[ℝ] H) (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (V : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  (2 * V)⁻¹ • gramMatrix (fun i : Fin 5 => passiveRefFlow W (u0_map (Pi.single i 1)))
noncomputable def activeStressVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u0_map : (Fin 5 → ℝ) →ₗ[ℝ] H) (V_ns : Submodule ℝ H) [V_ns.HasOrthogonalProjection]
    (V : ℝ) (u_act : H) : Fin 5 → ℝ :=
  fun i => V⁻¹ * @inner ℝ H _ (passiveRefFlow V_ns (u0_map (Pi.single i 1))) u_act
noncomputable def zeroGapShellF (r : ℝ) : ℝ := 3 * r ^ 5 - 7 * r ^ 3 + 7 - 3 * r ^ (-2 : ℤ)
noncomputable def muD_ns (q : ℝ) : ℝ :=
  (6 * q ^ 9 + 6 * q ^ 8 + 6 * q ^ 7 + 31 * q ^ 6 + 31 * q ^ 5
    - 11 * q ^ 4 - 11 * q ^ 3 + 4 * q ^ 2 + 4 * q + 4) /
  ((1 - q) ^ 3 * (4 * q ^ 6 + 16 * q ^ 5 + 40 * q ^ 4 + 55 * q ^ 3 + 40 * q ^ 2 + 16 * q + 4))
noncomputable def muN_ns (q : ℝ) : ℝ :=
  (48 * q ^ 10 + 200 * q ^ 7 - 336 * q ^ 5 + 225 * q ^ 3 + 38) /
  (2 * (1 - q) * (16 * q ^ 9 + 16 * q ^ 8 + 16 * q ^ 7 - 84 * q ^ 6 - 84 * q ^ 5
    + 84 * q ^ 4 + 84 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19))
noncomputable def muD_ps (q : ℝ) : ℝ :=
  (3 * q ^ 10 + 5 * q ^ 7 - 3 * q ^ 3 + 2) /
  ((1 - q) ^ 3 * (q + 1) * (2 * q ^ 6 + 4 * q ^ 5 + 8 * q ^ 4 + 7 * q ^ 3 + 8 * q ^ 2 + 4 * q + 2))
noncomputable def muN_ps (q : ℝ) : ℝ :=
  ((1 - q) * (24 * q ^ 9 + 24 * q ^ 8 + 24 * q ^ 7 + 64 * q ^ 6 + 64 * q ^ 5
    + 64 * q ^ 4 + 64 * q ^ 3 + 19 * q ^ 2 + 19 * q + 19)) /
  (16 * q ^ 10 - 40 * q ^ 7 + 26 * q ^ 3 + 19)
noncomputable def muD_void (q : ℝ) : ℝ :=
  (3 * (1 - q) * (19 * q ^ 9 + 19 * q ^ 8 + 19 * q ^ 7 - 56 * q ^ 6 - 56 * q ^ 5
    + 56 * q ^ 4 + 56 * q ^ 3 + 16 * q ^ 2 + 16 * q + 16)) /
  (38 * q ^ 10 + 225 * q ^ 7 - 336 * q ^ 5 + 200 * q ^ 3 + 48)
noncomputable def muN_void (q : ℝ) : ℝ :=
  (3 * (1 - q) * (19 * q ^ 8 + 38 * q ^ 7 + 57 * q ^ 6 + q ^ 5 - 55 * q ^ 4
    + q ^ 3 + 57 * q ^ 2 + 38 * q + 19)) /
  (38 * q ^ 9 + 38 * q ^ 8 + 38 * q ^ 7 + 263 * q ^ 6 + 263 * q ^ 5
    - 73 * q ^ 4 - 73 * q ^ 3 + 57 * q ^ 2 + 57 * q + 57)
noncomputable def muCellLB (μ₀ ψ μN : ℝ) : ℝ := μ₀ * (1 - ψ + ψ / μN)⁻¹
noncomputable def muCellUB (μ₀ ψ μD : ℝ) : ℝ := μ₀ * (1 - ψ + ψ * μD)
noncomputable def muHS_ns (μ₀ φ : ℝ) : ℝ := μ₀ * ((1 + (3 / 2 : ℝ) * φ) / (1 - φ))
noncomputable def muHS_void (μ₀ φ : ℝ) : ℝ := μ₀ * ((1 - φ) / (1 + (2 / 3 : ℝ) * φ))
noncomputable def etaDefHSFloor (φ : ℝ) : ℝ :=
  (Real.sqrt ((1 + (3 / 2 : ℝ) * φ) * (1 + (2 / 3 : ℝ) * φ)) - (1 - φ)) /
  (Real.sqrt ((1 + (3 / 2 : ℝ) * φ) * (1 + (2 / 3 : ℝ) * φ)) + (1 - φ))
noncomputable def prolateL (ξ₀ : ℝ) : ℝ := Real.log ((ξ₀ + 1) / (ξ₀ - 1))
noncomputable def prolateN1 (ξ₀ : ℝ) : ℝ := (ξ₀ ^ 2 - 1) * (ξ₀ * prolateL ξ₀ / 2 - 1)
noncomputable def prolateI12 (ξ₀ : ℝ) : ℝ := (ξ₀ ^ 2 - 1) * ((1 - 3 * prolateN1 ξ₀) / 2)
noncomputable def eshelbyS0Prolate (ξ₀ : ℝ) : ℝ := 1 - (3 * ξ₀ ^ 2 - 1) / (ξ₀ ^ 2 - 1) * prolateI12 ξ₀
noncomputable def eshelbyS1Prolate (ξ₀ : ℝ) : ℝ := (2 * ξ₀ ^ 2 - 1) / (ξ₀ ^ 2 - 1) * prolateI12 ξ₀
noncomputable def eshelbyS2Prolate (ξ₀ : ℝ) : ℝ := (1 - prolateI12 ξ₀) / 2
noncomputable def eshelbyS1Oblate (ζ : ℝ) : ℝ := (2 * ζ ^ 2 + 1) * (3 * (1 + ζ ^ 2) * (1 - ζ * Real.arctan (1 / ζ)) - 1) / 2
noncomputable def prolateQ2 (ξ₀ : ℝ) : ℝ := (3 * ξ₀ ^ 2 - 1) / 4 * prolateL ξ₀ - (3 / 2 : ℝ) * ξ₀
noncomputable def prolateQ2Deriv (ξ₀ : ℝ) : ℝ := (3 / 2 : ℝ) * ξ₀ * prolateL ξ₀ - (3 * ξ₀ ^ 2 - 2) / (ξ₀ ^ 2 - 1)
noncomputable def prolateQ22Deriv (ξ₀ : ℝ) : ℝ := 3 * ξ₀ * prolateL ξ₀ - (6 * ξ₀ ^ 4 - 10 * ξ₀ ^ 2 + 8) / (ξ₀ ^ 2 - 1) ^ 2
noncomputable def muPot0 (ξ₀ : ℝ) : ℝ := 2 * prolateQ2 ξ₀ / (ξ₀ * ((ξ₀ ^ 2 - 1) * prolateQ2Deriv ξ₀) ^ 2)
noncomputable def muPot2 (ξ₀ : ℝ) : ℝ :=
  24 / ((ξ₀ ^ 2 - 1) * prolateQ22Deriv ξ₀) ^ 2 *
    (2 * prolateQ2 ξ₀ / ξ₀ + 4 / (3 * (ξ₀ ^ 2 - 1) ^ 2))
noncomputable def prolateRhi (ξ₀ : ℝ) : ℝ := 2 / ξ₀ + 2 / (3 * ξ₀ ^ 3) + 2 / (5 * ξ₀ ^ 3 * (ξ₀ ^ 2 - 1))
def tracelessStrain (Exx Eyy Exy Eyz Ezx : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Exx, Exy, Ezx;
     Exy, Eyy, Eyz;
     Ezx, Eyz, -(Exx + Eyy)]
def tracelessStrainNormSq (Exx Eyy Exy Eyz Ezx : ℝ) : ℝ :=
  Exx ^ 2 + Eyy ^ 2 + (-(Exx + Eyy)) ^ 2 + 2 * (Exy ^ 2 + Eyz ^ 2 + Ezx ^ 2)
def capillaryG_ns (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3
noncomputable def capillaryG_ps (t : ℝ) : ℝ := (3 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t ^ 3
noncomputable def pumpEfficiencyCeiling (R_ns R_slip : ℝ) : ℝ :=
  (Real.sqrt R_ns - Real.sqrt R_slip) / (Real.sqrt R_ns + Real.sqrt R_slip)
noncomputable def poiseuilleNS (dp μ₀ L H y : ℝ) : ℝ := dp / (2 * μ₀ * L) * y * (H - y)
noncomputable def poiseuilleSlip (dp μ₀ L H y : ℝ) : ℝ := dp / (2 * μ₀ * L) * (H ^ 2 - y ^ 2)
noncomputable def planarScreenIntegrand (k : ℝ) : ℝ := ((Real.sin k - k * Real.cos k) / k ^ 3) ^ 2
noncomputable def janusSdir (a : ℕ → ℝ) : ℝ := ∑' l : ℕ, (a l) ^ 2 / ((2 * (l : ℝ) + 1) * ((l : ℝ) + 1))
noncomputable def halfCoatedCoeff : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 3 / 4
  | n + 2 =>
    if n % 2 = 1 then
      let m : ℕ := (n + 1) / 2
      ((-1 : ℝ) ^ m) * ((4 * (m : ℝ) + 3) / 2) *
        ((Nat.choose (2 * m) m : ℝ) / ((2 : ℝ) ^ (2 * m + 1) * ((m : ℝ) + 1)))
    else 0
noncomputable def antisymCoeff : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * halfCoatedCoeff (n + 1)
noncomputable def stabilityX (l : ℝ) : ℝ := l * (28 * l ^ 2 + 52 * l + 21) / ((2 * l - 1) * (2 * l + 1) * (2 * l + 3))
noncomputable def peGlobInf (l : ℝ) : ℝ := 8 * (l + 1) / (1 + Real.sqrt (stabilityX l))
noncomputable def peGlobNegInf (l : ℝ) : ℝ := -(8 * (l + 1) / (Real.sqrt (stabilityX l) - 1))
noncomputable def stokesRadialKernel (l : ℕ) (ρ : ℝ) : ℝ :=
  ((l : ℝ) * ((l : ℝ) + 1) / 2) * (ρ ^ (-(l : ℤ)) - ρ ^ (-(l : ℤ) - 2))
noncomputable def rieszPhi0Inf (l : ℕ) (ρ : ℝ) : ℝ := ρ ^ (-(l : ℤ) - 1) / ((l : ℝ) + 1)
noncomputable def rieszPhifInf (l : ℕ) (ρ : ℝ) : ℝ :=
  (((l : ℝ) + 1) / 4) * ρ ^ (-(l : ℤ))
    - ((l : ℝ) * (2 * (l : ℝ) + 3) / (4 * ((l : ℝ) + 1))) * ρ ^ (-(l : ℤ) - 1)
    + ((l : ℝ) / 4) * ρ ^ (-(l : ℤ) - 2)
noncomputable def l1ShellInner (ρR : ℝ) : ℝ := (ρR - 1) ^ 3 * (ρR + 1) / (2 * ρR * (2 * ρR ^ 3 + 1))
noncomputable def l1ShellPhi0NormSq (ρR : ℝ) : ℝ := (ρR ^ 3 - 1) / (2 * ρR ^ 3 + 1)
noncomputable def l1ShellPhifNormSq (ρR : ℝ) : ℝ :=
  (ρR - 1) ^ 5 * (40 * ρR ^ 4 + 47 * ρR ^ 3 + 15 * ρR ^ 2 + 5 * ρR + 1) /
    (180 * ρR ^ 5 * (2 * ρR ^ 3 + 1))
noncomputable def peGlobL1Shell (ρR : ℝ) : ℝ :=
  2 / (l1ShellInner ρR + Real.sqrt (l1ShellPhi0NormSq ρR * l1ShellPhifNormSq ρR))

/-- Theorem 1(A) (Passive reference dissipation ordering): Abstract Hilbert-space orthogonal projection ordering 0 <= Phi_void <= Phi_ps <= Phi_ns for nested closed subspaces V_ns <= V_ps <= V_void. 3D Sobolev space construction and Stokes PDE Lax-Milgram existence are not formalized. -/
theorem thm1A_passive_ordering {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V_ns V_ps V_void : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ps.HasOrthogonalProjection] [V_void.HasOrthogonalProjection]
    (h1 : V_ns ≤ V_ps) (h2 : V_ps ≤ V_void) (u0 : H) : 0 ≤ dissipation (passiveRefFlow V_void u0) ∧
    dissipation (passiveRefFlow V_void u0) ≤ dissipation (passiveRefFlow V_ps u0) ∧
    dissipation (passiveRefFlow V_ps u0) ≤ dissipation (passiveRefFlow V_ns u0) := by sorry
/-- Theorem 1(A) (Kinematic finite-Re dissipation floor): Abstract Hilbert-space Pythagorean floor Phi(u) >= Phi(u_ref) with strict equality iff u = u_ref for u - u0 in W. 3D Navier-Stokes PDE energy balance is not formalized. -/
theorem thm1A_kinematic_floor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Submodule ℝ H) [W.HasOrthogonalProjection] (u0 u : H) (hu : u - u0 ∈ W) :
    dissipation u = dissipation (passiveRefFlow W u0) + dissipation (u - passiveRefFlow W u0) ∧
    dissipation (passiveRefFlow W u0) ≤ dissipation u ∧
    (dissipation u = dissipation (passiveRefFlow W u0) ↔ u = passiveRefFlow W u0) := by sorry
/-- Theorem 1(A) (Periodic 5x5 viscosity matrix ordering): Abstract Hilbert-space PSD ordering 0 <= M_void <= M_ps <= M_ns for periodic 5x5 viscosity Gram matrices (V > 0). 3D periodic Stokes PDE derivation is not formalized. -/
theorem thm1A_periodic_matrix_ordering {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u0_map : (Fin 5 → ℝ) →ₗ[ℝ] H) (V_ns V_ps V_void : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ps.HasOrthogonalProjection] [V_void.HasOrthogonalProjection]
    (h1 : V_ns ≤ V_ps) (h2 : V_ps ≤ V_void) {V : ℝ} (hV : 0 < V) :
    let M_void := periodicViscosityMatrix u0_map V_void V
    let M_ps := periodicViscosityMatrix u0_map V_ps V
    let M_ns := periodicViscosityMatrix u0_map V_ns V
    M_void.PosSemidef ∧ (M_ps - M_void).PosSemidef ∧ (M_ns - M_ps).PosSemidef := by sorry
/-- Theorem 1(A) (Periodic no-slip viscosity floor mu0/(1-phi)): Measure-theoretic Cauchy-Schwarz floor 2*mu0*V*|E|^2/(1-phi) <= 2*mu0*int |e|^2 from mu0 > 0, V > 0, 0 <= phi < 1, fluid volume (1-phi)*V, componentwise integrability and square-integrability of e, and mean-strain constraint hmean. 3D periodic Stokes strain-rate derivation is not formalized. -/
theorem thm1A_periodic_noslip_floor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {μ₀ V φ : ℝ} (hμ₀ : 0 < μ₀) (hV : 0 < V) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hvol : μ Set.univ = ENNReal.ofReal ((1 - φ) * V))
    (e : X → Fin 5 → ℝ) (E : Fin 5 → ℝ) (hint : ∀ i : Fin 5, Integrable (fun x => e x i) μ)
    (hint2 : ∀ i : Fin 5, Integrable (fun x => (e x i) ^ 2) μ) (hmean : ∀ i : Fin 5, ∫ x, e x i ∂μ = V * E i) :
    2 * μ₀ * V / (1 - φ) * dotProduct E E ≤ 2 * μ₀ * ∫ x, dotProduct (e x) (e x) ∂μ := by sorry
/-- Theorem 1(B) (Zero-gap rigidity P_ext = Phi_ns): Abstract Hilbert-space zero-gap rigidity: when Phi_ns = Phi_ref and u_act in V_ref, P_ext = Phi_ns identically. -/
theorem thm1B_zero_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V_ns V_ref : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ref.HasOrthogonalProjection] (hle : V_ns ≤ V_ref) (u0 u_act : H) (hact : u_act ∈ V_ref)
    (hgap0 : dissipation (passiveRefFlow V_ns u0) = dissipation (passiveRefFlow V_ref u0)) :
    @inner ℝ H _ (passiveRefFlow V_ns u0) (passiveRefFlow V_ns u0 + u_act) = dissipation (passiveRefFlow V_ns u0) := by sorry
/-- Theorem 1(B) (Master parabola, superfluidity floors, and Stokes-Carnot ceiling): Abstract Hilbert-space master parabola (Phi_ns > Phi_ref), superfluidity active-dissipation/input floors (Phi_ns > Phi_ref and P_ext <= 0), and sharp Stokes-Carnot efficiency ceiling, unique active optimizer u_act^* = alpha^*(u_ref - u_ns), and attainment (all for Phi_ns > Phi_ref > 0, with P_out > 0 for the efficiency comparison). Derivation of Phi_ref > 0 from Delta Phi > 0, 3D Stokes PDE, and surface-slip quotient derivation are not formalized. -/
theorem thm1B_master_parabola_superfluidity_carnot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V_ns V_ref : Submodule ℝ H) [V_ns.HasOrthogonalProjection] [V_ref.HasOrthogonalProjection] (hle : V_ns ≤ V_ref) (u0 : H)
    (hgap : 0 < dissipation (passiveRefFlow V_ns u0) - dissipation (passiveRefFlow V_ref u0)) :
    let u_ns := passiveRefFlow V_ns u0
    let u_ref := passiveRefFlow V_ref u0
    let Φ_ns := dissipation u_ns
    let Φ_ref := dissipation u_ref
    let ΔΦ := Φ_ns - Φ_ref
    (∀ u_act ∈ V_ref,
      let u := u_ns + u_act
      let P_ext := @inner ℝ H _ u_ns u
      let P_in := dissipation u - P_ext
      let P_out := -P_ext
      |P_ext - Φ_ns| ≤ Real.sqrt (dissipation u_act * ΔΦ) ∧ Φ_ref + (P_ext - Φ_ref) ^ 2 / ΔΦ ≤ dissipation u ∧
      (P_ext - Φ_ns) * (P_ext - Φ_ref) / ΔΦ ≤ P_in ∧ (P_ext ≤ 0 → superfluidityFloor Φ_ns Φ_ref ≤ dissipation u_act ∧
        superfluidityInputFloor Φ_ns Φ_ref ≤ P_in) ∧ (0 < P_out → 0 < Φ_ref → 0 < P_in ∧
        P_out / P_in ≤ stokesCarnotCeiling Φ_ns Φ_ref ∧ (P_out / P_in = stokesCarnotCeiling Φ_ns Φ_ref ↔
          u_act = optimalAlpha Φ_ns Φ_ref • (u_ref - u_ns)))) ∧ (0 < Φ_ref →
      let u_act_star := optimalAlpha Φ_ns Φ_ref • (u_ref - u_ns)
      let u_star := u_ns + u_act_star
      let P_out_star := -@inner ℝ H _ u_ns u_star
      let P_in_star := dissipation u_star + P_out_star
      u_act_star ∈ V_ref ∧ P_out_star = Real.sqrt (Φ_ns * Φ_ref) ∧
      P_out_star / P_in_star = stokesCarnotCeiling Φ_ns Φ_ref) := by sorry
/-- Theorem 1(B) (Periodic 5x5 deviatoric active-stress Moore-Penrose floor): Abstract Hilbert-space 5x5 deviatoric active-stress feasibility Sigma_act in Ran(M_ns - M_ref), Moore-Penrose dissipation floor, and full deviatoric superfluidity floor. Batchelor 3D stress identity is not formalized. -/
theorem thm1B_periodic_deviatoric_moore_penrose {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u0_map : (Fin 5 → ℝ) →ₗ[ℝ] H) (V_ns V_ref : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ref.HasOrthogonalProjection]
    (hle : V_ns ≤ V_ref) {V : ℝ} (hV : 0 < V) (u_act : H) (hact : u_act ∈ V_ref) :
    let M_ns := periodicViscosityMatrix u0_map V_ns V
    let M_ref := periodicViscosityMatrix u0_map V_ref V
    let Sigma_act := activeStressVec u0_map V_ns V u_act
    Sigma_act ∈ LinearMap.range (M_ns - M_ref).mulVecLin ∧
    (V / 2) * quadForm (moorePenroseSymm (M_ns - M_ref)) Sigma_act ≤ dissipation u_act ∧
    (∀ E : Fin 5 → ℝ, Sigma_act = -((2 : ℝ) • M_ns.mulVec E) → M_ns.mulVec E ∈ LinearMap.range (M_ns - M_ref).mulVecLin ∧
      2 * V * quadForm (M_ns * moorePenroseSymm (M_ns - M_ref) * M_ns) E ≤ dissipation u_act) := by sorry
/-- Theorem 1(B) (Concentric-shell zero-gap streamfunction witness): Unconditional verification that f(r) = 3r^5 - 7r^3 + 7 - 3r^-2 satisfies f(1) = f'(1) = f''(1) = 0 and f(2) != 0. Neither Delta Phi = 0 nor Phi_ps > 0 is stated in Lean. -/
theorem thm1B_zero_gap_shell_witness : zeroGapShellF 1 = 0 ∧ deriv zeroGapShellF 1 = 0 ∧ deriv (deriv zeroGapShellF) 1 = 0 ∧
    zeroGapShellF 2 ≠ 0 := by sorry
/-- Theorem 1(C)(i) (Probability/finite-window averaged laws and a.e. equality): Probability-measure averaged parabola, superfluidity floors (P_ext_bar <= 0), zero-reference strict ceiling < 1 (for P_out_bar > 0, Phi_ref_bar = 0), and Stokes-Carnot ceiling with a.e. equality iff (requiring positive mean gap, P_out_bar > 0, and Phi_ref_bar > 0) from a.e. orthogonality and integrability. 3D Stokes PDE orthogonality is not formalized. -/
theorem thm1C_probability_average_laws {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u_ns u_ref u_act : Ω → H)
    (horth_act : ∀ᵐ t ∂μ, @inner ℝ H _ (u_ref t) (u_act t) = 0)
    (horth_diff : ∀ᵐ t ∂μ, @inner ℝ H _ (u_ref t) (u_ns t - u_ref t) = 0)
    (h_ns : Integrable (fun t => dissipation (u_ns t)) μ) (h_ref : Integrable (fun t => dissipation (u_ref t)) μ)
    (h_act : Integrable (fun t => dissipation (u_act t)) μ)
    (h_cross : Integrable (fun t => @inner ℝ H _ (u_ns t) (u_act t)) μ)
    (hgap : ∫ t, dissipation (u_ref t) ∂μ < ∫ t, dissipation (u_ns t) ∂μ) :
    let Phi_ns_bar := ∫ t, dissipation (u_ns t) ∂μ
    let Phi_ref_bar := ∫ t, dissipation (u_ref t) ∂μ
    let Phi_act_bar := ∫ t, dissipation (u_act t) ∂μ
    let Phi_tot_bar := ∫ t, dissipation (u_ns t + u_act t) ∂μ
    let P_ext_bar := ∫ t, @inner ℝ H _ (u_ns t) (u_ns t + u_act t) ∂μ
    let P_in_bar := Phi_tot_bar - P_ext_bar
    let P_out_bar := -P_ext_bar
    let Delta_bar := Phi_ns_bar - Phi_ref_bar
    |P_ext_bar - Phi_ns_bar| ≤ Real.sqrt (Phi_act_bar * Delta_bar) ∧
    Phi_ref_bar + (P_ext_bar - Phi_ref_bar) ^ 2 / Delta_bar ≤ Phi_tot_bar ∧
    (P_ext_bar - Phi_ns_bar) * (P_ext_bar - Phi_ref_bar) / Delta_bar ≤ P_in_bar ∧ (P_ext_bar ≤ 0 →
      superfluidityFloor Phi_ns_bar Phi_ref_bar ≤ Phi_act_bar ∧ superfluidityInputFloor Phi_ns_bar Phi_ref_bar ≤ P_in_bar) ∧
    (0 < P_out_bar → 0 < Phi_ref_bar →
      let alpha_bar := optimalAlpha Phi_ns_bar Phi_ref_bar
      0 < P_in_bar ∧ P_in_bar - ((Real.sqrt Phi_ns_bar + Real.sqrt Phi_ref_bar) /
        (Real.sqrt Phi_ns_bar - Real.sqrt Phi_ref_bar)) * P_out_bar =
        ∫ t, dissipation (u_act t - alpha_bar • (u_ref t - u_ns t)) ∂μ ∧
      P_out_bar / P_in_bar ≤ stokesCarnotCeiling Phi_ns_bar Phi_ref_bar ∧
      (P_out_bar / P_in_bar = stokesCarnotCeiling Phi_ns_bar Phi_ref_bar ↔
        (∀ᵐ t ∂μ, u_act t = alpha_bar • (u_ref t - u_ns t)))) ∧
    (0 < P_out_bar → Phi_ref_bar = 0 → 0 < P_in_bar ∧ P_out_bar / P_in_bar < 1) := by sorry
/-- Theorem 1(C) (Probability-averaged 5x5 deviatoric Moore-Penrose floor): Probability-averaged PSD ordering, range feasibility, and Moore-Penrose dissipation floor from V > 0, a.e. nonnegative Phi_act, a.e. instantaneous PSD ordering M_ns - M_ref >= 0, a.e. Cauchy-Schwarz stress bound hinst, and integrability. -/
theorem thm1C_averaged_deviatoric_moore_penrose {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V : ℝ} (hV : 0 < V) (Φ_act : Ω → ℝ) (Sigma_act : Ω → Fin 5 → ℝ) (M_ns M_ref : Ω → Matrix (Fin 5) (Fin 5) ℝ)
    (hΦ_nn : ∀ᵐ t ∂μ, 0 ≤ Φ_act t) (hM_diff : ∀ᵐ t ∂μ, (M_ns t - M_ref t).PosSemidef) (hinst : ∀ E : Fin 5 → ℝ, ∀ᵐ t ∂μ,
      |V * dotProduct (Sigma_act t) E| ≤ Real.sqrt (Φ_act t * (2 * V * quadForm (M_ns t - M_ref t) E)))
    (hΦ_int : Integrable Φ_act μ) (hSigma_int : ∀ i : Fin 5, Integrable (fun t => Sigma_act t i) μ)
    (hM_ns_int : ∀ i j : Fin 5, Integrable (fun t => M_ns t i j) μ)
    (hM_ref_int : ∀ i j : Fin 5, Integrable (fun t => M_ref t i j) μ) :
    let Phi_act_bar := ∫ t, Φ_act t ∂μ
    let Sigma_act_bar : Fin 5 → ℝ := fun i => ∫ t, Sigma_act t i ∂μ
    let M_ns_bar : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of (fun i j => ∫ t, M_ns t i j ∂μ)
    let M_ref_bar : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of (fun i j => ∫ t, M_ref t i j ∂μ)
    (M_ns_bar - M_ref_bar).PosSemidef ∧ Sigma_act_bar ∈ LinearMap.range (M_ns_bar - M_ref_bar).mulVecLin ∧
    (V / 2) * quadForm (moorePenroseSymm (M_ns_bar - M_ref_bar)) Sigma_act_bar ≤ Phi_act_bar := by sorry
/-- Theorem 1(C)(ii) (Infinite-time Cesaro averaged laws and mean-square equality): Infinite-time Cesaro averaged parabola, superfluidity floors (P_ext_bar <= 0), and Stokes-Carnot ceiling with Cesaro mean-square equality iff (requiring positive mean gap, P_out_bar > 0, and Phi_ref_bar > 0) from pointwise orthogonality, local interval integrability, and the stated Cesaro limits (no zero-reference strict ceiling). -/
theorem thm1C_cesaro_average_laws {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u_ns u_ref u_act : ℝ → H)
    {Phi_ns_bar Phi_ref_bar Phi_act_bar P_ext_bar : ℝ} (horth_act : ∀ t : ℝ, 0 ≤ t → @inner ℝ H _ (u_ref t) (u_act t) = 0)
    (horth_diff : ∀ t : ℝ, 0 ≤ t → @inner ℝ H _ (u_ref t) (u_ns t - u_ref t) = 0)
    (hloc_ns : ∀ T : ℝ, 0 < T → IntervalIntegrable (fun t => dissipation (u_ns t)) volume 0 T)
    (hloc_ref : ∀ T : ℝ, 0 < T → IntervalIntegrable (fun t => dissipation (u_ref t)) volume 0 T)
    (hloc_act : ∀ T : ℝ, 0 < T → IntervalIntegrable (fun t => dissipation (u_act t)) volume 0 T)
    (hloc_cross : ∀ T : ℝ, 0 < T → IntervalIntegrable (fun t => @inner ℝ H _ (u_ns t) (u_act t)) volume 0 T)
    (ht_ns : Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T, dissipation (u_ns t)) atTop (𝓝 Phi_ns_bar))
    (ht_ref : Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T, dissipation (u_ref t)) atTop (𝓝 Phi_ref_bar))
    (ht_act : Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T, dissipation (u_act t)) atTop (𝓝 Phi_act_bar))
    (ht_ext : Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T, @inner ℝ H _ (u_ns t) (u_ns t + u_act t)) atTop (𝓝 P_ext_bar))
    (hgap : Phi_ref_bar < Phi_ns_bar) :
    let Phi_tot_bar := 2 * P_ext_bar - Phi_ns_bar + Phi_act_bar
    let P_in_bar := Phi_tot_bar - P_ext_bar
    let P_out_bar := -P_ext_bar
    let Delta_bar := Phi_ns_bar - Phi_ref_bar
    0 ≤ Phi_ref_bar ∧ 0 ≤ Phi_act_bar ∧ |P_ext_bar - Phi_ns_bar| ≤ Real.sqrt (Phi_act_bar * Delta_bar) ∧
    Phi_ref_bar + (P_ext_bar - Phi_ref_bar) ^ 2 / Delta_bar ≤ Phi_tot_bar ∧
    (P_ext_bar - Phi_ns_bar) * (P_ext_bar - Phi_ref_bar) / Delta_bar ≤ P_in_bar ∧ (P_ext_bar ≤ 0 →
      superfluidityFloor Phi_ns_bar Phi_ref_bar ≤ Phi_act_bar ∧ superfluidityInputFloor Phi_ns_bar Phi_ref_bar ≤ P_in_bar) ∧
    (0 < P_out_bar → 0 < Phi_ref_bar →
      let alpha_bar := optimalAlpha Phi_ns_bar Phi_ref_bar
      0 < P_in_bar ∧ P_out_bar / P_in_bar ≤ stokesCarnotCeiling Phi_ns_bar Phi_ref_bar ∧
      (P_out_bar / P_in_bar = stokesCarnotCeiling Phi_ns_bar Phi_ref_bar ↔ Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T,
          dissipation (u_act t - alpha_bar • (u_ref t - u_ns t))) atTop (𝓝 0))) := by sorry
/-- Theorem 1(D) (Dilute sphere 25/9 deformation gain asymptotics): Derives exact 3/8, 25/24, 25/9, 2/3, 6/25, and 9/25 dilute limits as phi -> 0+ from first-order expansions mu_ns = 1 + 5/2*phi + o(phi), mu_ps = 1 + phi + o(phi), mu_void = 1 - 5/3*phi + o(phi). -/
theorem thm1D_dilute_25_over_9_asymptotics (μ_ns μ_ps μ_void : ℝ → ℝ)
    (h_ns : (fun φ => μ_ns φ - (1 + (5 / 2 : ℝ) * φ)) =o[𝓝[>] (0 : ℝ)] id)
    (h_ps : (fun φ => μ_ps φ - (1 + φ)) =o[𝓝[>] (0 : ℝ)] id)
    (h_void : (fun φ => μ_void φ - (1 - (5 / 3 : ℝ) * φ)) =o[𝓝[>] (0 : ℝ)] id) :
    Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) (μ_ps φ) / φ) (𝓝[>] 0) (𝓝 (3 / 8 : ℝ)) ∧
    Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) (μ_void φ) / φ) (𝓝[>] 0) (𝓝 (25 / 24 : ℝ)) ∧
    Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) (μ_void φ) /
      stokesCarnotCeiling (μ_ns φ) (μ_ps φ)) (𝓝[>] 0) (𝓝 (25 / 9 : ℝ)) ∧
    Tendsto (fun φ => φ * superfluidityFloor (μ_ns φ) (μ_ps φ)) (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)) ∧
    Tendsto (fun φ => φ * superfluidityFloor (μ_ns φ) (μ_void φ)) (𝓝[>] 0) (𝓝 (6 / 25 : ℝ)) ∧
    Tendsto (fun φ => superfluidityFloor (μ_ns φ) (μ_void φ) /
      superfluidityFloor (μ_ns φ) (μ_ps φ)) (𝓝[>] 0) (𝓝 (9 / 25 : ℝ)) := by sorry
/-- Theorem 1(D) (Augmented interfacial-dissipation monotonicity): Abstract Hilbert-space monotonicity Phi_ref <= Phi_aug <= Phi_ns on WithLp 2 (H x K) given V_ns x {0} <= D_aug and first-coordinate projection of D_aug into V_ref, plus Carnot ceiling monotonicity for Phi_ref > 0. 3D Boussinesq-Scriven surface Korn closure is not formalized. -/
theorem thm1D_interfacial_dissipation_monotonicity {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (V_ns V_ref : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ref.HasOrthogonalProjection] (hle : V_ns ≤ V_ref)
    (D_aug : Submodule ℝ (WithLp 2 (H × K))) [D_aug.HasOrthogonalProjection]
    (hD_contains_ns : ∀ v ∈ V_ns, WithLp.toLp 2 (v, (0 : K)) ∈ D_aug) (hD_proj_ref : ∀ p ∈ D_aug, (WithLp.ofLp p).1 ∈ V_ref)
    (u0 : H) :
    let p0 : WithLp 2 (H × K) := WithLp.toLp 2 (u0, 0)
    let p_aug := passiveRefFlow D_aug p0
    let Φ_ref := dissipation (passiveRefFlow V_ref u0)
    let Φ_aug := dissipation p_aug
    let Φ_ns := dissipation (passiveRefFlow V_ns u0)
    Φ_ref ≤ Φ_aug ∧ Φ_aug ≤ Φ_ns ∧ (0 < Φ_ref → stokesCarnotCeiling Φ_ns Φ_aug ≤ stokesCarnotCeiling Φ_ns Φ_ref) := by sorry
/-- Theorem 1(D) (Taylor viscous-droplet efficiency asymptotics): Given lam >= 0 and dilute first-order expansions for mu_ns and Taylor droplet viscosity mu_drop, derives dilute efficiency asymptotics 3/(8*(lam+1)) and 5/8. -/
theorem thm1D_taylor_viscous_droplet_asymptotics {lam : ℝ} (hlam : 0 ≤ lam) (μ_ns μ_drop : ℝ → ℝ)
    (h_ns : (fun φ => μ_ns φ - (1 + (5 / 2 : ℝ) * φ)) =o[𝓝[>] (0 : ℝ)] id)
    (h_drop : (fun φ => μ_drop φ - (1 + (5 * lam + 2) / (2 * (lam + 1)) * φ)) =o[𝓝[>] (0 : ℝ)] id) :
    Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) (μ_drop φ) / φ) (𝓝[>] 0) (𝓝 (3 / (8 * (lam + 1)))) ∧
    Tendsto (fun φ => stokesCarnotCeiling (μ_ns φ) 1 / φ) (𝓝[>] 0) (𝓝 (5 / 8 : ℝ)) := by sorry
/-- Theorem 1(D) (Bacterial-gear efficiency ceiling): Abstract Hilbert-space rotor gear efficiency ceiling (tau_load * Omega_g)/P_in <= stokesCarnotCeiling Gamma_ns Gamma_ref given Omega_g != 0, 0 < Gamma_ref < Gamma_ns, matching passive rotational-drag dissipation identities, and tau_load * Omega_g > 0. -/
theorem thm1D_bacterial_gear_ceiling {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V_ns V_ref : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_ref.HasOrthogonalProjection] (hle : V_ns ≤ V_ref) (u0 u_act : H) (hact : u_act ∈ V_ref)
    {Γ_ns Γ_ref Ω_g τ_load : ℝ} (hΩ : Ω_g ≠ 0) (hΓref : 0 < Γ_ref) (hΓgap : Γ_ref < Γ_ns)
    (hns_eq : dissipation (passiveRefFlow V_ns u0) = Γ_ns * Ω_g ^ 2)
    (href_eq : dissipation (passiveRefFlow V_ref u0) = Γ_ref * Ω_g ^ 2)
    (hload : τ_load * Ω_g = -@inner ℝ H _ (passiveRefFlow V_ns u0) (passiveRefFlow V_ns u0 + u_act))
    (hload_pos : 0 < τ_load * Ω_g) :
    let P_in := dissipation (passiveRefFlow V_ns u0 + u_act) + τ_load * Ω_g
    0 < P_in ∧ (τ_load * Ω_g) / P_in ≤ stokesCarnotCeiling Γ_ns Γ_ref := by sorry
/-- Theorem 2(A) (Strict positivity of six Lamb l=2 cell viscosities): Unconditional strict positivity on (0, 1) of all six exact Lamb l=2 concentric-sphere rational cell viscosities muD_ns, muN_ns, muD_ps, muN_ps, muD_void, muN_void. -/
theorem thm2A_lamb_cell_positivity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < muD_ns q ∧ 0 < muN_ns q ∧
    0 < muD_ps q ∧ 0 < muN_ps q ∧ 0 < muD_void q ∧ 0 < muN_void q := by sorry
/-- Theorem 2(A) (Exact 4x4 Lamb l=2 spherical-shell BVP derivation): Unconditional verification for all q in (0, 1) of explicit Lamb l=2 coefficients solving all six Dirichlet/Neumann x (ns/ps/void) boundary-value systems and matching the rational cell formulas. 3D Stokes PDE reduction to radial Lamb harmonics is not formalized. -/
theorem thm2A_lamb_bvp_derivation {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : (∃ c₁ c₂ c₃ c₄ : ℝ,
      let ur (r : ℝ) := 2 * (c₁ * r ^ 3 + c₂ * r + c₃ / r ^ 2 + c₄ / r ^ 4)
      let ut (r : ℝ) := -(5 * c₁ * r ^ 3 + 3 * c₂ * r - 2 * c₄ / r ^ 4)
      let srr (r : ℝ) := 2 * (-c₁ * r ^ 2 + 2 * c₂ - 6 * c₃ / r ^ 3 - 8 * c₄ / r ^ 5)
      let srt (r : ℝ) := -(16 * c₁ * r ^ 2 + 6 * c₂ + 6 * c₃ / r ^ 3 + 16 * c₄ / r ^ 5)
      ur q = 0 ∧ ut q = 0 ∧ ur 1 = 1 ∧ ut 1 = -(3 / 2 : ℝ) ∧
      (1 / 5 : ℝ) * ur 1 * srr 1 + (2 / 15 : ℝ) * ut 1 * srt 1 = muD_ns q) ∧ (∃ c₁ c₂ c₃ c₄ : ℝ,
      let ur (r : ℝ) := 2 * (c₁ * r ^ 3 + c₂ * r + c₃ / r ^ 2 + c₄ / r ^ 4)
      let ut (r : ℝ) := -(5 * c₁ * r ^ 3 + 3 * c₂ * r - 2 * c₄ / r ^ 4)
      let srr (r : ℝ) := 2 * (-c₁ * r ^ 2 + 2 * c₂ - 6 * c₃ / r ^ 3 - 8 * c₄ / r ^ 5)
      let srt (r : ℝ) := -(16 * c₁ * r ^ 2 + 6 * c₂ + 6 * c₃ / r ^ 3 + 16 * c₄ / r ^ 5)
      ur q = 0 ∧ srt q = 0 ∧ ur 1 = 1 ∧ ut 1 = -(3 / 2 : ℝ) ∧
      (1 / 5 : ℝ) * ur 1 * srr 1 + (2 / 15 : ℝ) * ut 1 * srt 1 = muD_ps q) ∧ (∃ c₁ c₂ c₃ c₄ : ℝ,
      let ur (r : ℝ) := 2 * (c₁ * r ^ 3 + c₂ * r + c₃ / r ^ 2 + c₄ / r ^ 4)
      let ut (r : ℝ) := -(5 * c₁ * r ^ 3 + 3 * c₂ * r - 2 * c₄ / r ^ 4)
      let srr (r : ℝ) := 2 * (-c₁ * r ^ 2 + 2 * c₂ - 6 * c₃ / r ^ 3 - 8 * c₄ / r ^ 5)
      let srt (r : ℝ) := -(16 * c₁ * r ^ 2 + 6 * c₂ + 6 * c₃ / r ^ 3 + 16 * c₄ / r ^ 5)
      srr q = 0 ∧ srt q = 0 ∧ ur 1 = 1 ∧ ut 1 = -(3 / 2 : ℝ) ∧
      (1 / 5 : ℝ) * ur 1 * srr 1 + (2 / 15 : ℝ) * ut 1 * srt 1 = muD_void q) ∧ (∃ c₁ c₂ c₃ c₄ : ℝ,
      let ur (r : ℝ) := 2 * (c₁ * r ^ 3 + c₂ * r + c₃ / r ^ 2 + c₄ / r ^ 4)
      let ut (r : ℝ) := -(5 * c₁ * r ^ 3 + 3 * c₂ * r - 2 * c₄ / r ^ 4)
      let srr (r : ℝ) := 2 * (-c₁ * r ^ 2 + 2 * c₂ - 6 * c₃ / r ^ 3 - 8 * c₄ / r ^ 5)
      let srt (r : ℝ) := -(16 * c₁ * r ^ 2 + 6 * c₂ + 6 * c₃ / r ^ 3 + 16 * c₄ / r ^ 5)
      ur q = 0 ∧ ut q = 0 ∧ srr 1 = 2 ∧ srt 1 = -3 ∧
      ((1 / 5 : ℝ) * ur 1 * srr 1 + (2 / 15 : ℝ) * ut 1 * srt 1)⁻¹ = muN_ns q) ∧ (∃ c₁ c₂ c₃ c₄ : ℝ,
      let ur (r : ℝ) := 2 * (c₁ * r ^ 3 + c₂ * r + c₃ / r ^ 2 + c₄ / r ^ 4)
      let ut (r : ℝ) := -(5 * c₁ * r ^ 3 + 3 * c₂ * r - 2 * c₄ / r ^ 4)
      let srr (r : ℝ) := 2 * (-c₁ * r ^ 2 + 2 * c₂ - 6 * c₃ / r ^ 3 - 8 * c₄ / r ^ 5)
      let srt (r : ℝ) := -(16 * c₁ * r ^ 2 + 6 * c₂ + 6 * c₃ / r ^ 3 + 16 * c₄ / r ^ 5)
      ur q = 0 ∧ srt q = 0 ∧ srr 1 = 2 ∧ srt 1 = -3 ∧
      ((1 / 5 : ℝ) * ur 1 * srr 1 + (2 / 15 : ℝ) * ut 1 * srt 1)⁻¹ = muN_ps q) ∧ (∃ c₁ c₂ c₃ c₄ : ℝ,
      let ur (r : ℝ) := 2 * (c₁ * r ^ 3 + c₂ * r + c₃ / r ^ 2 + c₄ / r ^ 4)
      let ut (r : ℝ) := -(5 * c₁ * r ^ 3 + 3 * c₂ * r - 2 * c₄ / r ^ 4)
      let srr (r : ℝ) := 2 * (-c₁ * r ^ 2 + 2 * c₂ - 6 * c₃ / r ^ 3 - 8 * c₄ / r ^ 5)
      let srt (r : ℝ) := -(16 * c₁ * r ^ 2 + 6 * c₂ + 6 * c₃ / r ^ 3 + 16 * c₄ / r ^ 5)
      srr q = 0 ∧ srt q = 0 ∧ srr 1 = 2 ∧ srt 1 = -3 ∧
      ((1 / 5 : ℝ) * ur 1 * srr 1 + (2 / 15 : ℝ) * ut 1 * srt 1)⁻¹ = muN_void q) := by sorry
/-- Theorem 2(A) (Lamb cell dilute limits and thin-shell ratio 4): Unconditional proof of all six dilute q -> 0+ limits (5/2, 1, -5/3) and exact thin-shell ratio muD_ns(q)/muD_ps(q) -> 4 as q -> 1-. -/
theorem thm2A_lamb_dilute_and_thin_shell_limits : Tendsto (fun q => (muD_ns q - 1) / q ^ 3) (𝓝[>] 0) (𝓝 (5 / 2 : ℝ)) ∧
    Tendsto (fun q => (muN_ns q - 1) / q ^ 3) (𝓝[>] 0) (𝓝 (5 / 2 : ℝ)) ∧
    Tendsto (fun q => (muD_ps q - 1) / q ^ 3) (𝓝[>] 0) (𝓝 (1 : ℝ)) ∧
    Tendsto (fun q => (muN_ps q - 1) / q ^ 3) (𝓝[>] 0) (𝓝 (1 : ℝ)) ∧
    Tendsto (fun q => (muD_void q - 1) / q ^ 3) (𝓝[>] 0) (𝓝 (-(5 / 3 : ℝ))) ∧
    Tendsto (fun q => (muN_void q - 1) / q ^ 3) (𝓝[>] 0) (𝓝 (-(5 / 3 : ℝ))) ∧
    Tendsto (fun q => muD_ns q / muD_ps q) (𝓝[<] 1) (𝓝 (4 : ℝ)) := by sorry
/-- Theorem 2(A) (Microstructure-independent cell efficiency and superfluidity ceilings): Monotonicity bounds on stokesCarnotCeiling and superfluidityFloor given any positive real numbers with mu_ns_LB <= mu_ns <= mu_ns_UB and mu_ps_LB <= mu_ps < mu_ns. The closed-form cell bounds muCellLB/muCellUB do not appear in the statement, and the 3D variational derivation of the cell inequalities is not formalized. -/
theorem thm2A_cell_microstructure_ceilings {μ₀ μ_ns μ_ps μ_ns_LB μ_ns_UB μ_ps_LB : ℝ}
    (hμ₀ : 0 < μ₀) (hps_LB : 0 < μ_ps_LB) (hns_LB : 0 < μ_ns_LB) (hns_le1 : μ_ns_LB ≤ μ_ns) (hns_le2 : μ_ns ≤ μ_ns_UB)
    (hps_le : μ_ps_LB ≤ μ_ps) (hgap : μ_ps < μ_ns) : 0 < μ_ns_UB - μ_ps_LB ∧
    stokesCarnotCeiling μ_ns μ_ps ≤ stokesCarnotCeiling μ_ns_UB μ_ps_LB ∧ μ_ns_LB ^ 2 / (μ₀ * (μ_ns_UB - μ_ps_LB)) ≤
      superfluidityFloor μ_ns μ_ps / μ₀ := by sorry
/-- Theorem 2(B) (Hashin-Shtrikman isotropic deforming efficiency floor): Scalar reduction of isotropic passive tensors (M_ns = mu_ns I_5, M_void = mu_void I_5). Proves 0 < etaDefHSFloor phi <= stokesCarnotCeiling mu_ns mu_void for phi in (0, 1) and 0 <= mu_void given Hashin-Shtrikman bounds muHS_ns <= mu_ns and mu_void <= muHS_void. 3D Hashin-Shtrikman polarization proof and isotropic tensor reduction are not formalized. -/
theorem thm2B_hashin_shtrikman_deforming_floor {μ₀ φ μ_ns μ_void : ℝ} (hμ₀ : 0 < μ₀) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hvoid_nn : 0 ≤ μ_void) (hns : muHS_ns μ₀ φ ≤ μ_ns) (hvoid : μ_void ≤ muHS_void μ₀ φ) : 0 < etaDefHSFloor φ ∧
    μ_void < μ_ns ∧ etaDefHSFloor φ ≤ stokesCarnotCeiling μ_ns μ_void := by sorry
/-- Theorem 2(B) (Hashin-Shtrikman homogenized limit efficiency floor): Scalar reduction of isotropic passive tensors. Given two convergent real sequences whose limits satisfy muHS_ns <= mu_ns_lim and 0 <= mu_void_lim <= muHS_void (explicitly covering mu_void_lim = 0; nothing is asked of the sequence members), proves convergence of stokesCarnotCeiling to a limit >= etaDefHSFloor phi. 3D homogenization and tensor reduction are not formalized. -/
theorem thm2B_hashin_shtrikman_homogenized_limit {μ₀ φ μ_ns_lim μ_void_lim : ℝ} (hμ₀ : 0 < μ₀) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hvoid_nn : 0 ≤ μ_void_lim) (hns_lim : muHS_ns μ₀ φ ≤ μ_ns_lim) (hvoid_lim : μ_void_lim ≤ muHS_void μ₀ φ)
    (μ_ns_seq μ_void_seq : ℕ → ℝ) (ht_ns : Tendsto μ_ns_seq atTop (𝓝 μ_ns_lim))
    (ht_void : Tendsto μ_void_seq atTop (𝓝 μ_void_lim)) : Tendsto (fun n => stokesCarnotCeiling (μ_ns_seq n) (μ_void_seq n))
      atTop (𝓝 (stokesCarnotCeiling μ_ns_lim μ_void_lim)) ∧
    etaDefHSFloor φ ≤ stokesCarnotCeiling μ_ns_lim μ_void_lim := by sorry
/-- Theorem 2(C) (Spheroid m=1 cavity rotational boundary matching): Unconditional algebraic verification for a != 0, b != 0, a^2 != b^2 that rigid spin Omega_star cancels normal velocity of longitudinal m=1 cavity flow on the spheroid boundary. 3D Stokes PDE exterior solution is not formalized. -/
theorem thm2C_m1_cavity_rotational_matching {a b K Ω_in x y z : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2) :
    let Ω_star := Ω_in + K * (a ^ 2 + b ^ 2) / (a ^ 2 - b ^ 2)
    let ux := K * z + Ω_in * z - Ω_star * z
    let uz := K * x - Ω_in * x + Ω_star * x
    ux * (x / b ^ 2) + 0 * (y / b ^ 2) + uz * (z / a ^ 2) = 0 := by sorry
/-- Theorem 2(C) (Punctured r -> 1 limits -5/3 and -1/15 from assumed mode limits): Defining mu_1 := -(1 - S_1)^-1 and mu_iso := (mu_0 + 2*mu_1 + 2*mu_2)/5, proves punctured limits mu_1 -> -5/3 and mu_iso -> -1/15 as r -> 1 given assumed limits S_1 -> 2/5, mu_0 -> 1, mu_2 -> 1. Identification of mu_1 with physical perfect-slip viscosity, value +1 at r = 1, and 3D Piola-pullback continuity are not formalized. -/
theorem thm2C_discontinuous_jump_at_sphere (S₁ μ₀ μ₂ : ℝ → ℝ) (hS₁ : Tendsto S₁ (𝓝[≠] (1 : ℝ)) (𝓝 (2 / 5 : ℝ)))
    (hμ₀ : Tendsto μ₀ (𝓝[≠] (1 : ℝ)) (𝓝 (1 : ℝ))) (hμ₂ : Tendsto μ₂ (𝓝[≠] (1 : ℝ)) (𝓝 (1 : ℝ))) :
    let μ₁ : ℝ → ℝ := fun r => -((1 - S₁ r)⁻¹)
    let μ_iso : ℝ → ℝ := fun r => (μ₀ r + 2 * μ₁ r + 2 * μ₂ r) / 5
    Tendsto μ₁ (𝓝[≠] (1 : ℝ)) (𝓝 (-(5 / 3 : ℝ))) ∧ Tendsto μ_iso (𝓝[≠] (1 : ℝ)) (𝓝 (-(1 / 15 : ℝ))) := by sorry
/-- Theorem 2(C) (Exact prolate and oblate Eshelby eigenvalue bounds): Unconditional proof for the closed forms of prolate trace sum = 2 and strict bounds S0 in (0, 2/5), S1, S2 in (0, 1/2) for xi0 > 1, and oblate S1 in (2/5, 1) for zeta > 0 (oblate S0, S2 and oblate trace are not stated). -/
theorem thm2C_eshelby_eigenvalue_bounds : (∀ ξ₀ : ℝ, 1 < ξ₀ →
      eshelbyS0Prolate ξ₀ + 2 * eshelbyS1Prolate ξ₀ + 2 * eshelbyS2Prolate ξ₀ = 2 ∧
      0 < eshelbyS0Prolate ξ₀ ∧ eshelbyS0Prolate ξ₀ < 2 / 5 ∧ 0 < eshelbyS1Prolate ξ₀ ∧ eshelbyS1Prolate ξ₀ < 1 / 2 ∧
      0 < eshelbyS2Prolate ξ₀ ∧ eshelbyS2Prolate ξ₀ < 1 / 2) ∧ (∀ ζ : ℝ, 0 < ζ →
      2 / 5 < eshelbyS1Oblate ζ ∧ eshelbyS1Oblate ζ < 1) := by sorry
/-- Theorem 2(C) (Eshelby polytope convexity bound on cavity viscosity): Unconditional proof that S_0, S_1, S_2 in [0, 1/2] with S_0 + 2*S_1 + 2*S_2 = 2 implies cavity viscosity lies in [-9/5, -5/3], strictly above -9/5 if S_0 > 0. -/
theorem thm2C_eshelby_polytope_convexity {S₀ S₁ S₂ : ℝ} (h0a : 0 ≤ S₀) (h0b : S₀ ≤ 1 / 2) (h1a : 0 ≤ S₁) (h1b : S₁ ≤ 1 / 2)
    (h2a : 0 ≤ S₂) (h2b : S₂ ≤ 1 / 2) (htr : S₀ + 2 * S₁ + 2 * S₂ = 2) :
    let μ_void := -((1 / 5 : ℝ) * ((1 - S₀)⁻¹ + 2 * (1 - S₁)⁻¹ + 2 * (1 - S₂)⁻¹));
    -(9 / 5 : ℝ) ≤ μ_void ∧ μ_void ≤ -(5 / 3 : ℝ) ∧ (0 < S₀ → -(9 / 5 : ℝ) < μ_void) := by sorry
/-- Theorem 2(C) (Prolate Legendre Q2 potential-flow viscosity bounds): Unconditional proof of prolateL < prolateRhi and muPot2 < 2 on (1, infty), endpoint limits muPot2 -> 5/3 (at infty) and 2 (at 1+), muPot0 -> 5/3 (at infty), and muPot0 - (prolateL - 3) -> 0 (at 1+). -/
theorem thm2C_prolate_potential_flow_bounds : (∀ ξ₀ : ℝ, 1 < ξ₀ → prolateL ξ₀ < prolateRhi ξ₀ ∧ muPot2 ξ₀ < 2) ∧
    Tendsto muPot2 atTop (𝓝 (5 / 3 : ℝ)) ∧ Tendsto muPot2 (𝓝[>] 1) (𝓝 (2 : ℝ)) ∧ Tendsto muPot0 atTop (𝓝 (5 / 3 : ℝ)) ∧
    Tendsto (fun ξ₀ => muPot0 ξ₀ - (prolateL ξ₀ - 3)) (𝓝[>] 1) (𝓝 0) := by sorry
/-- Theorem 2(C) (Slender-rod r^2/(15*log(2r)) intrinsic viscosity asymptotic): Defining mu_ns(r) via the inverse-Eshelby formula (1/5)*(S_0^-1 + 2*S_1^-1 + 2*S_2^-1) at xi = r/sqrt(r^2 - 1), proves mu_ns(r) and mu_ns(r) - mu_ps(r) are asymptotic to r^2/(15*log(2r)) as r -> infty given -9/5 < mu_ps(r) <= 2/5 + (1/5)*muPot0(xi(r)). 3D exterior Stokes derivation of Eshelby/potential-flow inequalities is not formalized. -/
theorem thm2C_slender_rod_asymptotic (μ_ps : ℝ → ℝ) (h_lb : ∀ r : ℝ, 1 < r → -(9 / 5 : ℝ) < μ_ps r)
    (h_ub : ∀ r : ℝ, 1 < r → μ_ps r ≤ 2 / 5 + (1 / 5 : ℝ) * muPot0 (r / Real.sqrt (r ^ 2 - 1))) :
    let μ_ns : ℝ → ℝ := fun r =>
      let ξ := r / Real.sqrt (r ^ 2 - 1)
      (1 / 5 : ℝ) * ((eshelbyS0Prolate ξ)⁻¹ + 2 * (eshelbyS1Prolate ξ)⁻¹ + 2 * (eshelbyS2Prolate ξ)⁻¹)
    Tendsto (fun r => μ_ns r / (r ^ 2 / (15 * Real.log (2 * r)))) atTop (𝓝 1) ∧
    Tendsto (fun r => (μ_ns r - μ_ps r) / (r ^ 2 / (15 * Real.log (2 * r)))) atTop (𝓝 1) := by sorry
/-- Theorem 2(C) (Slender-rod O(r^2/log r) dilute advantage): Derives dilute superfluidity floor and efficiency scaling as phi -> 0+ at each fixed r > 1 with mu_ps_coeff(r) < mu_ns_coeff(r) and their O(r^2/log r) asymptotics as r -> infty from assumed dilute expansions and gap asymptotic. -/
theorem thm2C_slender_rod_dilute_advantage (μ_ns_coeff μ_ps_coeff : ℝ → ℝ)
    (hgap_asymp : Tendsto (fun r => (μ_ns_coeff r - μ_ps_coeff r) / (r ^ 2 / (15 * Real.log (2 * r)))) atTop (𝓝 1))
    (μ_ns μ_ps : ℝ → ℝ → ℝ) (h_dil_ns : ∀ r : ℝ, 1 < r → (fun φ => μ_ns r φ - (1 + μ_ns_coeff r * φ)) =o[𝓝[>] (0 : ℝ)] id)
    (h_dil_ps : ∀ r : ℝ, 1 < r → (fun φ => μ_ps r φ - (1 + μ_ps_coeff r * φ)) =o[𝓝[>] (0 : ℝ)] id) :
    (∀ r : ℝ, 1 < r → μ_ps_coeff r < μ_ns_coeff r → Tendsto (fun φ => φ * superfluidityFloor (μ_ns r φ) (μ_ps r φ))
        (𝓝[>] 0) (𝓝 ((μ_ns_coeff r - μ_ps_coeff r)⁻¹)) ∧ Tendsto (fun φ => stokesCarnotCeiling (μ_ns r φ) (μ_ps r φ) / φ)
        (𝓝[>] 0) (𝓝 ((μ_ns_coeff r - μ_ps_coeff r) / 4))) ∧ Tendsto (fun r => ((μ_ns_coeff r - μ_ps_coeff r)⁻¹) /
      (15 * Real.log (2 * r) / r ^ 2)) atTop (𝓝 1) ∧ Tendsto (fun r => ((μ_ns_coeff r - μ_ps_coeff r) / 4) /
      (r ^ 2 / (60 * Real.log (2 * r)))) atTop (𝓝 1) := by sorry
/-- Theorem 2(D) (SC, BCC, and FCC Bravais-lattice zero-velocity quadratic sums): Unconditional proof of exact SC, BCC, and FCC Bravais-lattice quadratic sums at zero relative particle velocities (in units of ((2+eps)a)^2), with FCC sum >= 2*|E|^2. The infimum over particle velocities is not in a compared theorem (thm2D_antipodal_pairing remains proved as a library helper). -/
theorem thm2D_bravais_lattice_coercivity (Exx Eyy Exy Eyz Ezx : ℝ) :
    let E := tracelessStrain Exx Eyy Exy Eyz Ezx
    let Ezz := -(Exx + Eyy)
    let q (v : Fin 3 → ℝ) := (quadForm E v) ^ 2
    (q ![1, 0, 0] + q ![0, 1, 0] + q ![0, 0, 1] = Exx ^ 2 + Eyy ^ 2 + Ezz ^ 2) ∧
    (2 * (q ![(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹] + q ![(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹] +
          q ![(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹] +
          q ![(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹]) = (32 / 9 : ℝ) * (Exy ^ 2 + Eyz ^ 2 + Ezx ^ 2)) ∧
    (4 * (q ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0] + q ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0] +
          q ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] + q ![(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹] +
          q ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] + q ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]) =
      4 * ((1 / 2 : ℝ) * (Exx ^ 2 + Eyy ^ 2 + Ezz ^ 2) + 2 * (Exy ^ 2 + Eyz ^ 2 + Ezx ^ 2))) ∧
    (2 * tracelessStrainNormSq Exx Eyy Exy Eyz Ezx ≤ 4 * ((1 / 2 : ℝ) * (Exx ^ 2 + Eyy ^ 2 + Ezz ^ 2) +
           2 * (Exy ^ 2 + Eyz ^ 2 + Ezx ^ 2))) := by sorry
/-- Theorem 2(D) (Leading-order parabolic-gap local lubrication squeeze integral): Unconditional evaluation of leading-order parabolic-gap improper integral 6*pi * int_0^infty r^3/(h + r^2/a)^3 dr = (3/2)*pi*a^2/h for a, h > 0. The paper's cutoff and spherical-gap correction are not in Lean. -/
theorem thm2D_local_neck_squeeze_integral {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    6 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 3 / (h + r ^ 2 / a) ^ 3 = (3 / 2 : ℝ) * Real.pi * a ^ 2 / h := by sorry
/-- Theorem 2(D) (Interior concentration optimum existence): Given phi_max > 0, mu_0 > 0, continuous 0 < mu_ps < mu_ns on (0, phi_max), dilute 2/3 scaling (from Theorem 1(D)), and jamming divergence mu_ns/mu_0 -> infty, proves existence of phi_opt in (0, phi_max) minimizing normalized superfluidity floor. 3D lubrication PDE proof of jamming divergence is not formalized. -/
theorem thm2D_interior_concentration_optimum {φ_max μ₀ : ℝ} (hφmax : 0 < φ_max) (hμ₀ : 0 < μ₀) (μ_ns μ_ps : ℝ → ℝ)
    (hcont_ns : ContinuousOn μ_ns (Set.Ioo 0 φ_max)) (hcont_ps : ContinuousOn μ_ps (Set.Ioo 0 φ_max))
    (hpos_ps : ∀ φ ∈ Set.Ioo 0 φ_max, 0 < μ_ps φ) (hgap : ∀ φ ∈ Set.Ioo 0 φ_max, μ_ps φ < μ_ns φ)
    (h_dilute : Tendsto (fun φ => φ * (superfluidityFloor (μ_ns φ) (μ_ps φ) / μ₀)) (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)))
    (h_jam : Tendsto (fun φ => μ_ns φ / μ₀) (𝓝[<] φ_max) atTop) : ∃ φ_opt ∈ Set.Ioo 0 φ_max,
      IsMinOn (fun φ => superfluidityFloor (μ_ns φ) (μ_ps φ) / μ₀) (Set.Ioo 0 φ_max) φ_opt := by sorry
/-- Theorem 2(D) (Dense tangential efficiency convergence to 1): Given mu_0, c_1, c_2 > 0 and eventual bounds c_1/eps <= mu_ns/mu_0 and 0 < mu_ps/mu_0 <= c_2*log(1/eps) for all sufficiently small positive eps, proves 1 - stokesCarnotCeiling <= 2*sqrt((c_2/c_1)*eps*log(1/eps)) eventually and limit 1 as eps -> 0+. -/
theorem thm2D_dense_efficiency_approaches_one {μ₀ c₁ c₂ : ℝ} (hμ₀ : 0 < μ₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (μ_ns μ_ps : ℝ → ℝ)
    (h_ns : ∀ᶠ ε : ℝ in 𝓝[>] 0, c₁ / ε ≤ μ_ns ε / μ₀) (h_ps_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < μ_ps ε)
    (h_ps_ub : ∀ᶠ ε : ℝ in 𝓝[>] 0, μ_ps ε / μ₀ ≤ c₂ * Real.log (1 / ε)) : (∀ᶠ ε : ℝ in 𝓝[>] 0,
      1 - stokesCarnotCeiling (μ_ns ε) (μ_ps ε) ≤ 2 * Real.sqrt ((c₂ / c₁) * ε * Real.log (1 / ε))) ∧
    Tendsto (fun ε => stokesCarnotCeiling (μ_ns ε) (μ_ps ε)) (𝓝[>] 0) (𝓝 1) := by sorry
/-- Theorem 3(A) (Collective 6N x 6N confined grand-resistance dissipation floor): Abstract Hilbert-space 6N x 6N Moore-Penrose dissipation floor V^T D_perp^+ V with symmetry-axis kernel projection P = symmRangeProj R_ps and unique optimizer u_star, given R_ns > 0, hcross, D_perp > 0 on Ran(R_ps), V in Ran(R_ps), and both active-flow orthogonality conditions. 3D Stokes PDE construction of grand resistance matrices is not formalized. -/
theorem thm3A_collective_6N_grand_resistance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (u_ns u_ps : (Fin (6 * N) → ℝ) →ₗ[ℝ] H)
    (hRns_pd : (gramMatrix (fun i : Fin (6 * N) => u_ns (Pi.single i 1))).PosDef) (hcross : ∀ W₁ W₂ : Fin (6 * N) → ℝ,
      @inner ℝ H _ (u_ns W₁) (u_ps W₂) = @inner ℝ H _ (u_ps W₁) (u_ps W₂)) (hDperp_pd :
      let R_ns := gramMatrix (fun i : Fin (6 * N) => u_ns (Pi.single i 1))
      let R_ps := gramMatrix (fun i : Fin (6 * N) => u_ps (Pi.single i 1))
      let P := symmRangeProj R_ps
      let D_perp := P * (moorePenroseSymm R_ps - R_ns⁻¹) * P
      ∀ A ∈ LinearMap.range R_ps.mulVecLin, A ≠ 0 → 0 < quadForm D_perp A) (V : Fin (6 * N) → ℝ)
    (hV : V ∈ LinearMap.range (gramMatrix (fun i : Fin (6 * N) => u_ps (Pi.single i 1))).mulVecLin) :
    let R_ns := gramMatrix (fun i : Fin (6 * N) => u_ns (Pi.single i 1))
    let R_ps := gramMatrix (fun i : Fin (6 * N) => u_ps (Pi.single i 1))
    let P := symmRangeProj R_ps
    let D_perp := P * (moorePenroseSymm R_ps - R_ns⁻¹) * P
    let A_star := (moorePenroseSymm D_perp).mulVec V
    let u_star := u_ps ((moorePenroseSymm R_ps).mulVec A_star) - u_ns (R_ns⁻¹.mulVec A_star)
    (∀ u : H, (∀ W : Fin (6 * N) → ℝ, @inner ℝ H _ u (u_ns W) = 0) →
      (∀ W : Fin (6 * N) → ℝ, @inner ℝ H _ (u - u_ps V) (u_ps W) = 0) →
      quadForm (moorePenroseSymm D_perp) V ≤ dissipation u ∧
      (dissipation u = quadForm (moorePenroseSymm D_perp) V ↔ u = u_star)) ∧
    (∀ W : Fin (6 * N) → ℝ, @inner ℝ H _ u_star (u_ns W) = 0) ∧
    (∀ W : Fin (6 * N) → ℝ, @inner ℝ H _ (u_star - u_ps V) (u_ps W) = 0) ∧
    dissipation u_star = quadForm (moorePenroseSymm D_perp) V := by sorry
/-- Theorem 3(B) (Tight-capillary neck trial profiles and bending integrals): Unconditional verification of boundary conditions and exact bending-energy integrals 12 and 3 for capillary trial profiles g_ns, g_ps on [0, 1]. -/
theorem thm3B_capillary_trial_profiles : capillaryG_ns 0 = 0 ∧ deriv capillaryG_ns 0 = 0 ∧
    capillaryG_ns 1 = 1 ∧ deriv capillaryG_ns 1 = 0 ∧ capillaryG_ps 0 = 0 ∧ deriv capillaryG_ps 0 = 0 ∧
    capillaryG_ps 1 = 1 ∧ deriv (deriv capillaryG_ps) 1 = 0 ∧ (∫ t in (0 : ℝ)..1, (deriv (deriv capillaryG_ns) t) ^ 2) = 12 ∧
    (∫ t in (0 : ℝ)..1, (deriv (deriv capillaryG_ps) t) ^ 2) = 3 := by sorry
/-- Theorem 3(B) (Exact tight-capillary neck improper integral): Unconditional evaluation of exact improper integral int_R (eps + z^2/2)^(-3) dz = 3*sqrt(2)*pi/(8*eps^(5/2)) for eps > 0. -/
theorem thm3B_capillary_neck_integral {ε : ℝ} (hε : 0 < ε) : (∫ z : ℝ, (ε + z ^ 2 / 2) ^ (-3 : ℤ)) =
      3 * Real.sqrt 2 * Real.pi / (8 * ε ^ ((5 : ℝ) / 2)) := by sorry
/-- Theorem 3(B) (Axial Castigliano force-balance ODE and zero-stress radius): Unconditional verification of axial force balance -p0' + r^-1 d/dr(r * tau_rz) = 0 (for r != 0) and tau_rz(r_s) = 0 (for r_s != 0). The radial balance with s_rr is not in Lean. -/
theorem thm3B_castigliano_stress_equilibrium (p₀' r_s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    let τ_rz : ℝ → ℝ := fun ρ => p₀' * (ρ ^ 2 - r_s ^ 2) / (2 * ρ);
    -p₀' + r⁻¹ * deriv (fun ρ => ρ * τ_rz ρ) r = 0 ∧ (r_s ≠ 0 → τ_rz r_s = 0) := by sorry
/-- Theorem 3(B) (Sixfold tight-capillary amplification limit D_ns/D_ps -> 4, eta_L^max -> 3): Given mu_0 > 0, R > 0, and assumed eps^(-5/2) drag asymptotics with leading coefficients (9*pi^2*sqrt(2)/4)*mu_0*R and (9*pi^2*sqrt(2)/16)*mu_0*R (ratio 4; hypotheses hns, hps), derives D_ns/D_ps -> 4 and D_ns/D_ps - 1 -> 3 as eps -> 0+. This paper's own Section 4 curved-sphere Castigliano/variational upper and lower tight-capillary PDE derivations of D_ns(eps) and D_ps(eps) are NOT formalized. -/
theorem thm3B_sixfold_capillary_amplification {μ₀ R : ℝ} (hμ₀ : 0 < μ₀) (hR : 0 < R) (D_ns D_ps : ℝ → ℝ)
    (hns : Tendsto (fun ε => D_ns ε / ((9 * Real.pi ^ 2 * Real.sqrt 2 / 4) * μ₀ * R * ε ^ (-(5 : ℝ) / 2))) (𝓝[>] 0) (𝓝 1))
    (hps : Tendsto (fun ε => D_ps ε / ((9 * Real.pi ^ 2 * Real.sqrt 2 / 16) * μ₀ * R * ε ^ (-(5 : ℝ) / 2))) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun ε => D_ns ε / D_ps ε) (𝓝[>] 0) (𝓝 4) ∧ Tendsto (fun ε => D_ns ε / D_ps ε - 1) (𝓝[>] 0) (𝓝 3) := by sorry
/-- Theorem 3(C) (Active ciliary-pump efficiency ceiling and attainment): Abstract Hilbert-space ciliary-pump efficiency ceiling, exact attainment for R_slip > 0, and approach to 1 for R_slip = 0 (uniqueness of the optimizer is not stated), assuming our port-work identity Q*Delta P = -<u_ns, u> and both passive dissipation identities. 3D conduit Stokes PDE port formulation is not formalized. -/
theorem thm3C_ciliary_pump_ceiling {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V_ns V_slip : Submodule ℝ H)
    [V_ns.HasOrthogonalProjection] [V_slip.HasOrthogonalProjection] (hle : V_ns ≤ V_slip) (u0 : H)
    {Q R_ns R_slip : ℝ} (hQ : 0 < Q) (hRslip_nn : 0 ≤ R_slip) (hRgap : R_slip < R_ns)
    (hns_eq : dissipation (passiveRefFlow V_ns u0) = R_ns * Q ^ 2)
    (hslip_eq : dissipation (passiveRefFlow V_slip u0) = R_slip * Q ^ 2) :
    let u_ns := passiveRefFlow V_ns u0
    let u_slip := passiveRefFlow V_slip u0
    (∀ u_act ∈ V_slip, ∀ ΔP : ℝ, 0 < ΔP → Q * ΔP = -@inner ℝ H _ u_ns (u_ns + u_act) →
      let P_act := dissipation (u_ns + u_act) + Q * ΔP
      0 < P_act ∧ Q * ΔP / P_act ≤ pumpEfficiencyCeiling R_ns R_slip ∧ (R_slip = 0 →
        Q * ΔP / P_act ≤ (1 + ΔP / (Q * R_ns))⁻¹ ∧ Q * ΔP / P_act < 1)) ∧ (0 < R_slip →
      let α_star := optimalAlpha (R_ns * Q ^ 2) (R_slip * Q ^ 2)
      let u_act_star := α_star • (u_slip - u_ns)
      let ΔP_star := Q * Real.sqrt (R_ns * R_slip)
      let P_act_star := dissipation (u_ns + u_act_star) + Q * ΔP_star
      u_act_star ∈ V_slip ∧ Q * ΔP_star = -@inner ℝ H _ u_ns (u_ns + u_act_star) ∧
      Q * ΔP_star / P_act_star = pumpEfficiencyCeiling R_ns R_slip) ∧ (R_slip = 0 → (∀ ΔP : ℝ, 0 < ΔP →
        let α := 1 + ΔP / (Q * R_ns)
        let u_act := α • (u_slip - u_ns)
        let P_act := dissipation (u_ns + u_act) + Q * ΔP
        u_act ∈ V_slip ∧ Q * ΔP = -@inner ℝ H _ u_ns (u_ns + u_act) ∧ Q * ΔP / P_act = (1 + ΔP / (Q * R_ns))⁻¹) ∧
      Tendsto (fun x : ℝ => (1 + x)⁻¹) (𝓝[>] 0) (𝓝 1)) := by sorry
/-- Theorem 3(C) (One-wall ciliated 2D channel Poiseuille resistances and pumpEfficiencyCeiling = 1/3): Unconditional Poiseuille integration proving R_ns = 12*mu0*L/H^3, R_slip = 3*mu0*L/H^3, and pumpEfficiencyCeiling R_ns R_slip = 1/3 for all dp, mu0, L, H > 0. -/
theorem thm3C_one_wall_ciliated_channel {dp μ₀ L H : ℝ} (hdp : 0 < dp) (hμ₀ : 0 < μ₀) (hL : 0 < L) (hH : 0 < H) :
    let Q_ns := ∫ y in (0 : ℝ)..H, poiseuilleNS dp μ₀ L H y
    let Q_slip := ∫ y in (0 : ℝ)..H, poiseuilleSlip dp μ₀ L H y
    let R_ns := dp / Q_ns
    let R_slip := dp / Q_slip
    R_ns = 12 * μ₀ * L / H ^ 3 ∧ R_slip = 3 * μ₀ * L / H ^ 3 ∧ pumpEfficiencyCeiling R_ns R_slip = 1 / 3 := by sorry
/-- Theorem 3(C) (Long cylindrical pipe active-wall fraction pumpEfficiencyCeiling + O(R/L)): Unconditionally verifies pipe stress-equilibrium ODEs and Hagen-Poiseuille integral 8/(pi*R^4), and proves pumpEfficiencyCeiling = (1 - sqrt(1-f))/(1 + sqrt(1-f)) + O(R/L) from assumed R_slip/R_ns = (1-f) + O(R/L). This paper's own finite-pipe O(R/L) resistance-ratio PDE derivation is not formalized. -/
theorem thm3C_long_pipe_active_fraction {f R : ℝ} (hf0 : 0 < f) (hf1 : f < 1) (hR : 0 < R) : (∀ p₀' p₀'' r : ℝ, r ≠ 0 →
      -p₀' + r⁻¹ * deriv (fun ρ => ρ * (p₀' * ρ / 2)) r = 0 ∧
      r⁻¹ * deriv (fun ρ => ρ * (-p₀'' * ρ ^ 2 / 6)) r + p₀'' * r / 2 = 0) ∧
    ((2 : ℝ) / (∫ r in (0 : ℝ)..R, 2 * (r / 2) ^ 2 * (2 * Real.pi * r)) = 8 / (Real.pi * R ^ 4)) ∧ (∀ R_ns R_slip : ℝ → ℝ,
      (∀ᶠ L : ℝ in atTop, 0 < R_ns L ∧ 0 < R_slip L) → (fun L => R_slip L / R_ns L - (1 - f)) =O[atTop] (fun L => R / L) →
      (fun L => pumpEfficiencyCeiling (R_ns L) (R_slip L) -
        (1 - Real.sqrt (1 - f)) / (1 + Real.sqrt (1 - f))) =O[atTop] (fun L => R / L)) := by sorry
/-- Theorem 4(1)-(2) (Deforming-swimmer centroid-compliance floor and sphere-rigidity iff): Abstract Hilbert-space three-coordinate (Fin 3) matrix ordering C_cm >= M_ps >= M_ns (given M_ns > 0), range inclusion, Moore-Penrose deforming floor with unique attainment (given active-flow orthogonality to all u_ns_tf F and prescribed-velocity range conditions), deforming <= tangential ordering, and exact force/velocity zero-gain iff criteria. 3D normal-linear-traction Stokes BVP is not formalized. -/
theorem thm4_deforming_swimmer_and_rigidity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u_cm : Fin 3 → H)
    (u_ns_tf u_ps_tf : (Fin 3 → ℝ) →ₗ[ℝ] H) (hMns_pd : (gramMatrix (fun k : Fin 3 => u_ns_tf (Pi.single k 1))).PosDef)
    (hcm_ns : ∀ (k : Fin 3) (F : Fin 3 → ℝ), @inner ℝ H _ (u_cm k) (u_ns_tf F) =
        ((gramMatrix (fun j : Fin 3 => u_ns_tf (Pi.single j 1))).mulVec F) k) (hcm_ps : ∀ (k : Fin 3) (F : Fin 3 → ℝ),
      @inner ℝ H _ (u_cm k) (u_ps_tf F) = ((gramMatrix (fun j : Fin 3 => u_ps_tf (Pi.single j 1))).mulVec F) k)
    (hns_ps : ∀ F₁ F₂ : Fin 3 → ℝ, @inner ℝ H _ (u_ns_tf F₁) (u_ps_tf F₂) = @inner ℝ H _ (u_ns_tf F₁) (u_ns_tf F₂)) :
    let C_cm := gramMatrix u_cm
    let M_ns := gramMatrix (fun k : Fin 3 => u_ns_tf (Pi.single k 1))
    let M_ps := gramMatrix (fun k : Fin 3 => u_ps_tf (Pi.single k 1))
    let G_def := C_cm - M_ns
    let G_tang := M_ps - M_ns
    (C_cm - M_ps).PosSemidef ∧ G_tang.PosSemidef ∧ G_def.PosSemidef ∧ (G_def - G_tang).PosSemidef ∧
    LinearMap.range G_tang.mulVecLin ≤ LinearMap.range G_def.mulVecLin ∧
    (∀ u : H, (∀ F : Fin 3 → ℝ, @inner ℝ H _ u (u_ns_tf F) = 0) →
      let U_cm : Fin 3 → ℝ := fun k => @inner ℝ H _ u (u_cm k)
      let A_star := (moorePenroseSymm G_def).mulVec U_cm
      let u_star := ∑ k : Fin 3, A_star k • (u_cm k - u_ns_tf (Pi.single k 1))
      U_cm ∈ LinearMap.range G_def.mulVecLin ∧ quadForm (moorePenroseSymm G_def) U_cm ≤ dissipation u ∧
      (dissipation u = quadForm (moorePenroseSymm G_def) U_cm ↔ u = u_star)) ∧ (∀ U_cm ∈ LinearMap.range G_def.mulVecLin,
      let A_star := (moorePenroseSymm G_def).mulVec U_cm
      let u_star := ∑ k : Fin 3, A_star k • (u_cm k - u_ns_tf (Pi.single k 1))
      (∀ F : Fin 3 → ℝ, @inner ℝ H _ u_star (u_ns_tf F) = 0) ∧ (∀ k : Fin 3, @inner ℝ H _ u_star (u_cm k) = U_cm k) ∧
      dissipation u_star = quadForm (moorePenroseSymm G_def) U_cm) ∧ (∀ U_cm ∈ LinearMap.range G_tang.mulVecLin,
      quadForm (moorePenroseSymm G_def) U_cm ≤ quadForm (moorePenroseSymm G_tang) U_cm) ∧ (∀ F : Fin 3 → ℝ,
      quadForm C_cm F = quadForm M_ps F ↔ u_ps_tf F = ∑ k : Fin 3, F k • u_cm k) ∧
    (∀ U_cm ∈ LinearMap.range G_tang.mulVecLin,
      quadForm (moorePenroseSymm G_def) U_cm = quadForm (moorePenroseSymm G_tang) U_cm ↔
        ∃ F : Fin 3 → ℝ, G_tang.mulVec F = U_cm ∧ quadForm (C_cm - M_ps) F = 0) := by sorry
/-- Theorem 4(2) (Unbounded sphere equal efficiencies with C_cm := M_ps): Unbounded sphere (mu_0 > 0, a > 0, U != 0): with M_ns = (6*pi*mu0*a)^-1 I and C_cm set equal to M_ps = (4*pi*mu0*a)^-1 I by definition, proves equal optimal Lighthill efficiencies 1/2. The proof that C_cm = M_ps (for both the sphere and the concentric shell) and the concentric shell are not in Lean. -/
theorem thm4_2_sphere_and_shell_zero_gain {μ₀ a : ℝ} (hμ₀ : 0 < μ₀) (ha : 0 < a) {U : Fin 3 → ℝ} (hU : U ≠ 0) :
    let M_ns : Matrix (Fin 3) (Fin 3) ℝ := (6 * Real.pi * μ₀ * a)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let M_ps : Matrix (Fin 3) (Fin 3) ℝ := (4 * Real.pi * μ₀ * a)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let C_cm : Matrix (Fin 3) (Fin 3) ℝ := M_ps
    let G_def := C_cm - M_ns
    let G_tang := M_ps - M_ns
    quadForm M_ns⁻¹ U / quadForm (moorePenroseSymm G_def) U = 1 / 2 ∧
    quadForm M_ns⁻¹ U / quadForm (moorePenroseSymm G_tang) U = 1 / 2 := by sorry
/-- Theorem 4(3) (Exact planar-screen Hankel integral pi/15 and screen efficiency 1/5): Unconditional evaluation of exact improper Hankel integral int_0^infty ((sin k - k cos k)/k^3)^2 dk = pi/15 and the arithmetic turning pi/15 into C_screen = 3/(40*mu0*a) and eta_def_screen = 1/5. The J_0 Bessel transform and Parseval step are not in Lean. -/
theorem thm4_3_planar_screen_hankel_integral : (∫ k in Set.Ioi (0 : ℝ), planarScreenIntegrand k) = Real.pi / 15 ∧
    (∀ μ₀ a : ℝ, 0 < μ₀ → 0 < a →
      let C_screen := (4 * Real.pi ^ 2) / (8 * Real.pi * μ₀ * a) *
        ((3 / (2 * Real.pi)) ^ 2 * (Real.pi / 15))
      let M_ns_disk := (16 * μ₀ * a)⁻¹
      C_screen = 3 / (40 * μ₀ * a) ∧ M_ns_disk⁻¹ / (C_screen - M_ns_disk)⁻¹ = 1 / 5) := by sorry
/-- Theorem 4(3) (Broadside thin-disk separation eta_tang -> 0 vs liminf eta_def >= 1/5): Derives eta_tang -> 0 and liminf eta_def >= 1/5 as beta -> 0+ given mu_0, a > 0, eventual ordering 0 < M_ns_zz < M_ps_zz <= C_cm_zz, Oberbeck's cited no-slip limit h_ns, and assumed perfect-slip and compliance limits (h_ps, h_cm). This paper's own Section 5 broadside oblate-disk perfect-slip convergence and planar-screen compliance lower-bound derivation are NOT formalized. -/
theorem thm4_3_broadside_thin_disk_separation {μ₀ a : ℝ} (hμ₀ : 0 < μ₀) (ha : 0 < a) (M_ns_zz M_ps_zz C_cm_zz : ℝ → ℝ)
    (h_order : ∀ᶠ β : ℝ in 𝓝[>] 0, 0 < M_ns_zz β ∧ M_ns_zz β < M_ps_zz β ∧ M_ps_zz β ≤ C_cm_zz β)
    (h_ns : Tendsto M_ns_zz (𝓝[>] 0) (𝓝 ((16 * μ₀ * a)⁻¹))) (h_ps : Tendsto M_ps_zz (𝓝[>] 0) (𝓝 ((16 * μ₀ * a)⁻¹)))
    (h_cm : ∀ c : ℝ, c < 3 / (40 * μ₀ * a) → ∀ᶠ β : ℝ in 𝓝[>] 0, c ≤ C_cm_zz β) :
    let η_tang : ℝ → ℝ := fun β => (M_ps_zz β - M_ns_zz β) / M_ns_zz β
    let η_def : ℝ → ℝ := fun β => (C_cm_zz β - M_ns_zz β) / M_ns_zz β
    Tendsto η_tang (𝓝[>] 0) (𝓝 0) ∧ (∀ c : ℝ, c < (1 / 5 : ℝ) → ∀ᶠ β : ℝ in 𝓝[>] 0, c ≤ η_def β) := by sorry
/-- Theorem 5(A) (Steady advection-annihilation Hilbert-sphere equivalence): Unconditional inner-product equivalence ||g||^2 = <g, g0> iff ||g - (1/2)g0|| = (1/2)||g0|| in any real inner product space. 3D advection-diffusion PDE derivation of ||nabla c||^2 = <nabla c, nabla c_diff> is not formalized. -/
theorem thm5A_hilbert_sphere_steady {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g g₀ : E) :
    ‖g‖ ^ 2 = @inner ℝ E _ g g₀ ↔ ‖g - (1 / 2 : ℝ) • g₀‖ = (1 / 2 : ℝ) * ‖g₀‖ := by sorry
/-- Theorem 5(A) (Time-averaged Cesaro Hilbert-sphere identity): Given D > 0, M >= 0, bounded nonnegative variance V with pointwise HasDerivAt derivative D(<g, g0> - ||g||^2) at every t >= 0, continuity, and local interval integrability, proves the Cesaro Hilbert-sphere identity. 3D Reynolds transport is not formalized. -/
theorem thm5A_hilbert_sphere_time_averaged {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D M : ℝ} (hD : 0 < D) (hM : 0 ≤ M) (V : ℝ → ℝ) (g g₀ : ℝ → E) (hV_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ V t)
    (hV_ub : ∀ t : ℝ, 0 ≤ t → V t ≤ M) (hV_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt V (D * (@inner ℝ E _ (g t) (g₀ t) - ‖g t‖ ^ 2)) t)
    (hcont_bal : ContinuousOn (fun t => @inner ℝ E _ (g t) (g₀ t) - ‖g t‖ ^ 2) (Set.Ici 0))
    (hint_g0 : ∀ T : ℝ, 0 < T → IntervalIntegrable (fun t => ‖g₀ t‖ ^ 2) volume 0 T) (hint_dev : ∀ T : ℝ, 0 < T →
      IntervalIntegrable (fun t => ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) volume 0 T) : Tendsto
      (fun T => T⁻¹ * (∫ t in (0 : ℝ)..T, ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) -
        (1 / 4 : ℝ) * (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖g₀ t‖ ^ 2)) atTop (𝓝 0) := by sorry
/-- Theorem 5(B) (All-Peclet steady directional speed ceiling): Abstract Hilbert-space speed ceiling |e . R_ns (U - (1/2)U0)| <= (1/2)*||g0||*||psi_e|| from Hilbert-sphere balance and reciprocity identities. -/
theorem thm5B_steady_speed_ceiling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g g₀ ψ_e : E) (R_ns : Matrix (Fin 3) (Fin 3) ℝ) (e U U₀ : Fin 3 → ℝ) (hbal : ‖g‖ ^ 2 = @inner ℝ E _ g g₀)
    (hU : dotProduct e (R_ns.mulVec U) = -@inner ℝ E _ g ψ_e) (hU₀ : dotProduct e (R_ns.mulVec U₀) = -@inner ℝ E _ g₀ ψ_e) :
    |dotProduct e (R_ns.mulVec (U - (1 / 2 : ℝ) • U₀))| ≤ (1 / 2 : ℝ) * ‖g₀‖ * ‖ψ_e‖ := by sorry
/-- Theorem 5(B) (Unsteady matrix RMS all-Peclet speed ceiling): Abstract Hilbert-space pointwise speed bound from PosDef R_ns(t), reciprocity, and symmMaxEig <= Lambda, and Cesaro RMS bound Ubar <= (1/4)*Lambda*g0bar from local integrability, speed-average limit Ubar, and assuming our Part (A) limit (1/4)*g0bar again with g0bar a free scalar (no limsup version). -/
theorem thm5B_unsteady_matrix_rms_ceiling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g g₀ : ℝ → E) (ψ : ℝ → Fin 3 → E) (R_ns : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (U U₀ : ℝ → Fin 3 → ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hR_pd : ∀ t : ℝ, 0 ≤ t → (R_ns t).PosDef) (hrec : ∀ t : ℝ, 0 ≤ t → ∀ j : Fin 3,
      ((R_ns t).mulVec (U t - (1 / 2 : ℝ) • U₀ t)) j = -@inner ℝ E _ (g t - (1 / 2 : ℝ) • g₀ t) (ψ t j))
    (hspec : ∀ t : ℝ, 0 ≤ t → symmMaxEig ((R_ns t)⁻¹ * gramMatrix (ψ t) * (R_ns t)⁻¹) ≤ Λ) : (∀ t : ℝ, 0 ≤ t →
      dotProduct (U t - (1 / 2 : ℝ) • U₀ t) (U t - (1 / 2 : ℝ) • U₀ t) ≤ Λ * ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) ∧
    (∀ {Ubar g0bar : ℝ}, (∀ T : ℝ, 0 < T → IntervalIntegrable (fun t => dotProduct (U t - (1 / 2 : ℝ) • U₀ t)
          (U t - (1 / 2 : ℝ) • U₀ t)) volume 0 T) → (∀ T : ℝ, 0 < T →
        IntervalIntegrable (fun t => ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) volume 0 T) → Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T,
        dotProduct (U t - (1 / 2 : ℝ) • U₀ t) (U t - (1 / 2 : ℝ) • U₀ t)) atTop (𝓝 Ubar) →
      Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T, ‖g t - (1 / 2 : ℝ) • g₀ t‖ ^ 2) atTop (𝓝 ((1 / 4 : ℝ) * g0bar)) →
      Ubar ≤ (1 / 4 : ℝ) * Λ * g0bar) := by sorry
/-- Theorem 5(C)(i) (Isotropic autophoretic sphere ceiling and distant-wall chaotic RMS limit): Proves steady ceiling |U| <= |M*A0|/(sqrt(6)*D) assuming our explicit sphere diffusion-energy and Gram formulas (alongside Hilbert-sphere, orthogonality, and reciprocity hypotheses), and distant-wall limsup bound from assumed triangle-inequality, RMS, Lambda within (1+C1*sqrt(delta))^2, g0-energy, and U0 = O(sqrt(delta)) estimates. This paper's own Section 6 domain-comparison, Cattabriga regularity, and trace distant-wall PDE estimates are NOT formalized. -/
theorem thm5C_isotropic_steady_and_distant_wall_rms {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ₀ a M A₀ D : ℝ} (hμ₀ : 0 < μ₀) (ha : 0 < a) (hD : 0 < D) : (∀ (g g₀ : E) (ψ : Fin 3 → E) (U : Fin 3 → ℝ),
      ‖g‖ ^ 2 = @inner ℝ E _ g g₀ → ‖g₀‖ ^ 2 = 4 * Real.pi * a ^ 3 * A₀ ^ 2 / D ^ 2 →
      (∀ j : Fin 3, @inner ℝ E _ g₀ (ψ j) = 0) → (∀ i j : Fin 3, @inner ℝ E _ (ψ i) (ψ j) =
        if i = j then 6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a else 0) →
      (∀ j : Fin 3, (6 * Real.pi * μ₀ * a) * U j = -@inner ℝ E _ g (ψ j)) →
      Real.sqrt (dotProduct U U) ≤ |M * A₀| / (Real.sqrt 6 * D)) ∧
    (∀ (Urms Udev_rms U0_sup Λ_sup g0_bar : ℝ → ℝ) (C₁ C₂ : ℝ), 0 ≤ C₁ → 0 ≤ C₂ → (∀ᶠ δ : ℝ in 𝓝[>] 0,
        0 ≤ Urms δ ∧ 0 ≤ Udev_rms δ ∧ 0 ≤ U0_sup δ ∧ 0 ≤ g0_bar δ ∧ Urms δ ≤ Udev_rms δ + (1 / 2 : ℝ) * U0_sup δ ∧
        (Udev_rms δ) ^ 2 ≤ (1 / 4 : ℝ) * Λ_sup δ * g0_bar δ ∧
        Λ_sup δ ≤ (6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a) / (6 * Real.pi * μ₀ * a) ^ 2 * (1 + C₁ * Real.sqrt δ) ^ 2 ∧
        g0_bar δ ≤ 4 * Real.pi * a ^ 3 * A₀ ^ 2 / D ^ 2 ∧ U0_sup δ ≤ C₂ * Real.sqrt δ * |M * A₀| / D) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ δ : ℝ in 𝓝[>] 0, Urms δ ≤ |M * A₀| / (Real.sqrt 6 * D) + ε) := by sorry
/-- Theorem 5(C)(ii) (Steady purely dipolar Janus two-sided law [0, 1]): Abstract Hilbert-space two-sided bound 0 <= <g, psi>/<g0, psi> <= 1 (attained at g = g0), assuming our dipole collinearity g0 = alpha*psi with alpha != 0, psi != 0, and ||g||^2 = <g, g0>. -/
theorem thm5C_dipolar_janus_two_sided {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g g₀ ψ : E) {α : ℝ} (hα : α ≠ 0) (hψ : ψ ≠ 0) (hg₀ : g₀ = α • ψ) (hbal : ‖g‖ ^ 2 = @inner ℝ E _ g g₀) :
    0 ≤ @inner ℝ E _ g ψ / @inner ℝ E _ g₀ ψ ∧ @inner ℝ E _ g ψ / @inner ℝ E _ g₀ ψ ≤ 1 ∧
    @inner ℝ E _ g₀ ψ / @inner ℝ E _ g₀ ψ = 1 := by sorry
/-- Theorem 5(C)(iii) (Axisymmetric Janus multipole envelope and certified numerical brackets): Proves general multipole envelope assuming our explicit diffusion-energy and projected inner-product formulas (with 0 < S1 <= S_dir, c != 0, ||psi|| != 0, and ||g||^2 = <g, g0>), and unconditionally proves summability and certified numerical brackets (-0.4718, 1.4718) (half-coated) and (-0.0270, 1.0270) (antisymmetric). 3D H^(-1/2) regularization convergence is not formalized. -/
theorem thm5C_axisymmetric_janus_and_certified_envelopes : (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (g g₀ ψ : E) (S_dir S₁ : ℝ) (c : ℝ), 0 < S₁ → S₁ ≤ S_dir → c ≠ 0 → ‖ψ‖ ≠ 0 → ‖g‖ ^ 2 = @inner ℝ E _ g g₀ →
      ‖g₀‖ ^ 2 = c ^ 2 * S_dir → |@inner ℝ E _ g₀ ψ| = |c| * Real.sqrt S₁ * ‖ψ‖ →
      (1 - Real.sqrt (S_dir / S₁)) / 2 ≤ @inner ℝ E _ g ψ / @inner ℝ E _ g₀ ψ ∧
      @inner ℝ E _ g ψ / @inner ℝ E _ g₀ ψ ≤ (1 + Real.sqrt (S_dir / S₁)) / 2) ∧
    (Summable (fun l : ℕ => (halfCoatedCoeff l) ^ 2 / ((2 * (l : ℝ) + 1) * ((l : ℝ) + 1))) ∧
     -(0.4718 : ℝ) < (1 - Real.sqrt (janusSdir halfCoatedCoeff / (3 / 32 : ℝ))) / 2 ∧
     (1 + Real.sqrt (janusSdir halfCoatedCoeff / (3 / 32 : ℝ))) / 2 < (1.4718 : ℝ)) ∧
    (Summable (fun l : ℕ => (antisymCoeff l) ^ 2 / ((2 * (l : ℝ) + 1) * ((l : ℝ) + 1))) ∧
     -(0.0270 : ℝ) < (1 - Real.sqrt (janusSdir antisymCoeff / (3 / 8 : ℝ))) / 2 ∧
     (1 + Real.sqrt (janusSdir antisymCoeff / (3 / 8 : ℝ))) / 2 < (1.0270 : ℝ)) := by sorry
/-- Theorem 5(D) (Chemical Dirichlet-energy ratio and uniform-mobility sphere bound): Given reciprocity, D > 0, g != 0, positive-definite R_ns, proves Phi_ns/Phi_sol <= D^-1 * symmMaxEig(R^-1/2 G_psi R^-1/2) and, for the sphere, mu0*M^2/(D*a^2) assuming the stated resistance and our explicit sphere Gram formula. -/
theorem thm5D_chemical_dirichlet_ratio {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : ℝ} (hD : 0 < D) (g : E) (hg : g ≠ 0) (ψ : Fin 3 → E)
    (R_ns : Matrix (Fin 3) (Fin 3) ℝ) (hR : R_ns.PosDef) (U : Fin 3 → ℝ)
    (hrec : ∀ j : Fin 3, (R_ns.mulVec U) j = -@inner ℝ E _ g (ψ j)) :
    let Φ_ns := quadForm R_ns U
    let Φ_sol := D * ‖g‖ ^ 2
    let G_psi := gramMatrix ψ
    let R_inv_sqrt := symmInvSqrt R_ns
    Φ_ns / Φ_sol ≤ D⁻¹ * symmMaxEig (R_inv_sqrt * G_psi * R_inv_sqrt) ∧ (∀ μ₀ a M : ℝ, 0 < μ₀ → 0 < a →
      R_ns = (6 * Real.pi * μ₀ * a) • (1 : Matrix (Fin 3) (Fin 3) ℝ) →
      G_psi = (6 * Real.pi * μ₀ ^ 2 * M ^ 2 / a) • (1 : Matrix (Fin 3) (Fin 3) ℝ) →
      Φ_ns / Φ_sol ≤ μ₀ * M ^ 2 / (D * a ^ 2)) := by sorry
/-- Theorem 5(D) (Unbounded radial Riesz Sturm-Liouville ODEs and improper integrals for l >= 2): Unconditional verification for all integers l >= 2 of radial Riesz ODEs, boundary values at rho = 1, exact improper integral int_1^infty phi_f * f, and closed-form peGlobInf l. -/
theorem thm5D_unbounded_radial_riesz_ode_and_integrals (l : ℕ) (hl : 2 ≤ l) :
    let φ₀ := rieszPhi0Inf l
    let φf := rieszPhifInf l
    let f := stokesRadialKernel l
    (∀ ρ : ℝ, 1 < ρ → -deriv (fun r => r ^ 2 * deriv φ₀ r) ρ + (l : ℝ) * ((l : ℝ) + 1) * φ₀ ρ = 0 ∧
      -deriv (fun r => r ^ 2 * deriv φf r) ρ + (l : ℝ) * ((l : ℝ) + 1) * φf ρ = f ρ) ∧ (-deriv φ₀ 1 = 1) ∧ (deriv φf 1 = 0) ∧
    (φ₀ 1 = 1 / ((l : ℝ) + 1)) ∧ (φf 1 = 1 / (4 * ((l : ℝ) + 1))) ∧
    ((1 / ((l : ℝ) + 1)) * (∫ ρ in Set.Ioi (1 : ℝ), φf ρ * f ρ) = stabilityX (l : ℝ) / (16 * ((l : ℝ) + 1) ^ 2)) ∧
    (2 / (φf 1 + Real.sqrt (φ₀ 1 * ∫ ρ in Set.Ioi (1 : ℝ), φf ρ * f ρ)) = peGlobInf (l : ℝ)) := by sorry
/-- Theorem 5(D) (Strict monotonicity of unbounded stability thresholds and exact l=2 minima): Unconditional proof of stabilityX > 1, deriv stabilityX < 0 on [2, infty), strict monotonicity of peGlobInf and |peGlobNegInf|, exact l=2 signed closed forms peGlobInf 2 = (8*sqrt(5530) - 280)/41 and peGlobNegInf 2 = -(8*sqrt(5530) + 280)/41 (magnitudes (8*sqrt(5530) +- 280)/41), and numerical brackets (7.68077, 7.68078) and (-21.34, -21.339). -/
theorem thm5D_pe_glob_strict_mono_and_l2_minima : (∀ l : ℝ, 2 ≤ l → 1 < stabilityX l ∧ deriv stabilityX l < 0) ∧
    StrictMonoOn peGlobInf (Set.Ici (2 : ℝ)) ∧ StrictMonoOn (fun l => |peGlobNegInf l|) (Set.Ici (2 : ℝ)) ∧
    peGlobInf 2 = (8 * Real.sqrt 5530 - 280) / 41 ∧ peGlobNegInf 2 = -((8 * Real.sqrt 5530 + 280) / 41) ∧
    (7.68077 : ℝ) < peGlobInf 2 ∧ peGlobInf 2 < (7.68078 : ℝ) ∧
    (-(21.34 : ℝ) < peGlobNegInf 2 ∧ peGlobNegInf 2 < -(21.339 : ℝ)) := by sorry
/-- Theorem 5(D) (Unbounded L^2-energy decay and exclusion of non-translating shakers): Given D > 0, peGlobNegInf 2 < Pe < peGlobInf 2, E >= 0, continuous G > 0, our perturbation energy balance as pointwise HasDerivAt at every t >= 0, and modal bounds, proves strict decay of scalar energy E, finite-window estimate int_0^T G <= E(0)/(2*D*alpha), and strict nonreturn E(T) != E(0) for every T > 0. This paper's own Section 6 3D spherical-harmonic decomposition, even-parity invariance, and modal radial Riesz bounds are NOT formalized. -/
theorem thm5D_unbounded_l2_decay_and_no_shakers {D Pe : ℝ} (hD : 0 < D)
    (hPe_lo : peGlobNegInf 2 < Pe) (hPe_hi : Pe < peGlobInf 2) (E G P : ℝ → ℝ) (hE_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ E t)
    (hG_pos : ∀ t : ℝ, 0 ≤ t → 0 < G t) (hG_cont : ContinuousOn G (Set.Ici 0))
    (hbal : ∀ t : ℝ, 0 ≤ t → HasDerivAt E (-2 * D * (G t - Pe * P t)) t) (hmodal : ∀ t : ℝ, 0 ≤ t →
      (peGlobNegInf 2)⁻¹ * G t ≤ P t ∧ P t ≤ (peGlobInf 2)⁻¹ * G t) :
    let α := 1 - max (Pe / peGlobInf 2) (Pe / peGlobNegInf 2)
    0 < α ∧ (∀ t : ℝ, 0 ≤ t → deriv E t ≤ -2 * D * α * G t ∧ deriv E t < 0) ∧ StrictAntiOn E (Set.Ici 0) ∧
    (∀ T : ℝ, 0 < T → ∫ t in (0 : ℝ)..T, G t ≤ E 0 / (2 * D * α)) ∧ (∀ T : ℝ, 0 < T → E T ≠ E 0) := by sorry
/-- Theorem 5(D) (Bounded-shell l=1 asymptotic, crossing bracket, and global exponential L^2 decay): Unconditionally proves peGlobL1Shell(rho_R)*sqrt(rho_R) -> 6*sqrt(2), crossing bracket peGlobL1Shell 3 < peGlobInf 2 < peGlobL1Shell (29/10), and unbounded threshold comparison peGlobInf 2 <= peGlobInf l for l >= 2 (no finite-shell domain monotonicity); proves scalar exponential bound for 0 <= Pe < Pe_all given free Pe_all > 0, positive D, lam_1, nonnegative energy, pointwise energy balance, Poincare and modal bounds. The l=1 shell BVP behind peGlobL1Shell and this paper's own Section 6 3D finite-shell domain monotonicity and modal PDE bounds are NOT formalized. -/
theorem thm5D_bounded_shell_l1_and_exponential_decay :
    (Tendsto (fun ρR => peGlobL1Shell ρR * Real.sqrt ρR) atTop (𝓝 (6 * Real.sqrt 2)) ∧
     peGlobL1Shell 3 < peGlobInf 2 ∧ peGlobInf 2 < peGlobL1Shell (29 / 10 : ℝ)) ∧
    (∀ (l : ℕ), 2 ≤ l → peGlobInf 2 ≤ peGlobInf (l : ℝ)) ∧ (∀ {D lam₁ Pe_all Pe : ℝ}, 0 < D → 0 < lam₁ → 0 < Pe_all →
      0 ≤ Pe → Pe < Pe_all → ∀ (E G P : ℝ → ℝ), (∀ t : ℝ, 0 ≤ t → 0 ≤ E t) → (∀ t : ℝ, 0 ≤ t → lam₁ * E t ≤ G t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt E (-2 * D * (G t - Pe * P t)) t) → (∀ t : ℝ, 0 ≤ t → P t ≤ Pe_all⁻¹ * G t) →
      ∀ t : ℝ, 0 ≤ t → E t ≤ E 0 * Real.exp (-2 * D * (1 - Pe / Pe_all) * lam₁ * t)) := by sorry

end StokesianActiveLaws
