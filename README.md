# Active Stokesian Suspensions Obey a Carnot-Like Efficiency Ceiling as Tight Tubes Raise Spherical Confined-Drag Efficiency Limits Sixfold

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/RDFHQ.NCWTW  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25697834  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25697833

## Abstract

Using Helmholtz–Lorentz orthogonal decompositions across admissible three-dimensional configurations of mutually disjoint bounded Lipschitz particles separated by positive clearance with connected fluid complement, we prove five exact non-perturbative laws of active hydrodynamics. First, for force- and torque-free tangential-swimmer suspensions, total dissipation obeys the kinematic floor $`\Phi_{\mathrm{tot}} \ge \Phi_{\mathrm{ps}}`$ at all Reynolds numbers $`\mathrm{Re} \ge 0`$; under steady Stokes dynamics ($`\Phi_{\mathrm{ns}} > \Phi_{\mathrm{ps}}`$), superfluidity ($`P_{\mathrm{ext}} \le 0`$) requires active dissipation $`\Phi_{\mathrm{act}} \ge \Phi_{\mathrm{ns}}^2/(\Phi_{\mathrm{ns}} - \Phi_{\mathrm{ps}})`$ and work extraction ($`P_{\mathrm{out}} > 0`$) obeys the sharp Stokes–Carnot ceiling $`\eta_{\mathrm{mech}} \le (\sqrt{\Phi_{\mathrm{ns}}} - \sqrt{\Phi_{\mathrm{ps}}})/(\sqrt{\Phi_{\mathrm{ns}}} + \sqrt{\Phi_{\mathrm{ps}}})`$, extending to finite-window, ensemble, and infinite-time Cesàro averages (with distinct attainment criteria). Volume-preserving normal deformation replaces $`\Phi_{\mathrm{ps}}`$ by $`\Phi_{\mathrm{void}}`$, lowering the dilute non-clustered spherical superfluidity floor by the exact factor $25/9$ despite yielding zero gain for an isolated sphere. Second, closed-form cell bounds, isotropic Hashin–Shtrikman bounds (for isotropic periodic cells and homogenized limits), an exact spheroid longitudinal-shear cavity identity inducing a discontinuous orientation-averaged viscosity jump from $+1$ to $-1/15$ as $`r \to 1^\pm`$, and coercive near-contact lubrication prove an $`O(r^2/\ln r)`$ dilute non-clustered slender-rod advantage ($`\phi \to 0^+`$ at fixed $r$, then $`r \to \infty`$) and an interior concentration optimum along continuous coercive near-jamming periodic-sphere families under fixed strain. Third, collective $`6N \times 6N`$ confined-swimming bounds prove that zero-flux tight-tube confinement drives a coaxial spherical tangential squirmer's confined-drag Lighthill ceiling to the exact asymptotic limit $`300\%`$ ($`D_{\mathrm{ns}}/D_{\mathrm{ps}} \to 4`$, sixfold the unbounded $`50\%`$ limit, with spectral numerics exceeding $`300\%`$ on sampled $`a/R \in [0.84, 0.95]`$), while active ciliary pumps obey $`\eta_{\mathrm{pump}} \le (\sqrt{R_{\mathrm{hyd}}^{\mathrm{ns}}} - \sqrt{R_{\mathrm{hyd}}^{\mathrm{slip}}})/(\sqrt{R_{\mathrm{hyd}}^{\mathrm{ns}}} + \sqrt{R_{\mathrm{hyd}}^{\mathrm{slip}}})`$ ($1/3$ for a one-wall ciliated parallel-plate channel under periodic or parallel-flow ports). Fourth, volume-preserving deforming swimmers obey a sharp centroid-compliance floor with zero gain over tangential squirming if and only if a matching passive perfect-slip flow exerts affine normal traction (exact for spheres in $`\mathbb{R}^3`$ or concentric shells), whereas broadside thin disks satisfy $`\lim_{\beta\to 0^+}\eta_L^{\mathrm{tang},*}(\beta) = 0`$ and $`\liminf_{\beta\to 0^+}\eta_L^{\mathrm{def},*}(\beta) \ge 1/5`$. Fifth, for regular finite-energy steady Oseen-class nonlinear three-dimensional phoretic solutions at all $`\mathrm{Pe} \ge 0`$, an advection-annihilation Hilbert-sphere identity yields $`|\mathbf{U}(\mathrm{Pe})| \le |MA_0|/(\sqrt{6}D)`$ for uniform-mobility isotropic spheres (and the same asymptotic RMS ceiling for distant-wall bounded-bath chaotic trajectories), $`0 \le U_z(\mathrm{Pe})/U_z(0) \le 1`$ for steady dipolar Janus spheres, and steady multipole envelopes for regularized half-coated swimmers. Separately, for $`L^2 \cap \dot{H}^1`$ perturbations of the isotropic base state, rank-two radial Riesz analysis proves global nonlinear $`L^2`$-stability thresholds: monotone decay on $(-21.339, 7.68077)$ in the invariant even-parity subspace, and all-mode exponential decay in bounded co-moving concentration shells (coupled to unbounded Stokes kernels) for $`0 \le \mathrm{Pe} < \mathrm{Pe}_{\mathrm{glob}}^{\mathrm{all}}(R/a)`$. Direct three-dimensional numerical tests and 17 published benchmarks (1 direct test, 11 predictions/extrapolations, 5 reference benchmarks) accompany the proofs.

## Contents

- `paper/stokesian_active_laws_v1.pdf`: the paper (v1, 47 pages).
- `paper/stokesian_active_laws_v1.tex`: its LaTeX source.
- `paper/fig1_active_suspensions.pdf, paper/fig2_spheroids_and_deforming.pdf, paper/fig3_capillary_and_ciliary_pump.pdf, paper/fig4_nonlinear_phoretic_pe.pdf`: the figures.
- `lean/`: partial Lean 4.37.1 formalization (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_stokesian_active_laws/tree/main/lean

**Partial formalization.** Lean 4 and nanoda checked the proofs. `lake comparator` matched all 56 proved declarations to their Lean statements. Eighteen are direct. Thirty-eight are conditional, including steps of this paper's own proof taken as hypotheses. Theorems 1–5 each have selected deductions in Lean. None is formalized in full. No custom Lean axioms are used. See [the proof guide](lean/README.md) for the assumptions and omissions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stokesian_active_laws/

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 21:16:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981890** (`2026-12-27 21:45:01 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](timestamps/lean_v1/SHA256SUMS.txt) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
