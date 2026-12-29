# Pressure-Stable 3D Hanging Drops Strictly Beat Tate's 1864 Law and Hydrophobic Cylindrical Pores Obey Path-Independent Wetting-Barrier Bounds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/XLTPZ.CMCLQ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25700491  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25700490

## Abstract

Equilibrium capillary phenomena—superomniphobic breakthrough, Cassie-to-Wenzel barriers, sessile and pendant drops, capillary bridges, and droplet pinning—obey the three-dimensional Gauss–Capillary functional, yet classical criteria assume axial symmetry, small slopes, or heuristic pathways. We prove five non-perturbative three-dimensional variational and stability theorems without symmetry or small-slope assumptions (with exact regularity and domain hypotheses stated in Theorems 1–5). First, for $`C^2`$ menisci trapping gas pockets at $`p_{\mathrm{top}}>0`$ under smooth-facet or two-facet-ridge contact-point admissibility, we prove non-graph overhang necessity ($`\sup_\Sigma(\theta_Y^+ + \psi_+) > \pi`$), a universal horizontal-projection traction bound ($`|(\mathbf{m}_M\cdot\mathbf{e}_z)\,ds| \le d\sigma_{xy}`$) giving sharp local Tier II–III smooth-facet ceilings at $`g=0`$, and a rigid-transport pore-throat ceiling ($`\Delta p \le 2\gamma/R_{\mathrm{throat}}`$ at $`g=0`$ with prescribed liquid and gas reservoirs). Second, at $`g=0`$ in vertical cylindrical pores $`D_0\times(-H,0)`$ with hydrophobic floors ($`\theta_b\in[\pi/2,\pi]`$, proved sharp by a two-wedge counterexample), BV vertical rearrangement, Bregman calibration around a regular pinned meniscus ($`\delta_{\mathrm{pin}}\ge 0`$), and coarea reduction prove three-dimensional floor-free ($`a_B=0`$) Cassie uniqueness ($`\theta_w\in(\pi/2,\pi]`$, $`0\le\Delta p<\Delta p_{\mathrm{crit}}`$, $`d_{\max}<H`$), a path-independent one-dimensional Beltrami minimax floor on the three-dimensional nucleation barrier ($`\theta_w\in[\pi/2,\pi]`$), and conditional strict barrier positivity $`\Delta E^\ddagger>0`$ under $`\theta_w\in(\pi/2,\pi]`$, $`0\le\Delta p<\Delta p_{\mathrm{crit}}`$, $`h_C\in W^{1,\infty}`$ ($`\delta_{\mathrm{pin}}\ge 0`$), and positive floor clearance. Third, on homogeneous flat plates with free contact lines (the vertical virial holding pinned or patterned), we prove all-Bond-number three-dimensional sessile equipartition $`U_{\mathrm{grav}}=\mathcal{F}_{\mathrm{cap}}-\frac{3}{2}\gamma\int_M(1-\nu_z^2)\,d\mathcal{H}^2<\mathcal{F}_{\mathrm{cap}}`$, with $`U_{\mathrm{grav}}/\mathcal{F}_{\mathrm{cap}}\to 1`$ and $`h_{\mathrm{eff}}/h_\infty\to 1`$ for fixed-$`\theta_Y`$ global minimizers as $`\mathrm{Bo}\to\infty`$. Fourth, for Dirichlet (fixed-contact-line) pressure-stable three-dimensional pendant drops, testing $`\phi=z`$ cancels gravity against the vertical virial to prove $`p_0 V\ge\gamma\int_M|A_M|^2 z^2\,d\mathcal{H}^2>0`$ (exact at the $`g=0`$ hemisphere $`\theta=\pi/2`$), strictly improving Tate's 1864 law ($`A_0>0`$); on homogeneous free ceilings we prove exact $`2`$-to-$`1`$ duality ($`|U_{\mathrm{grav}}|<\frac{1}{2}\mathcal{F}_{\mathrm{cap}}\iff p_0>0`$), $`p_0>0`$ for all $`\theta_Y\in[\pi/2,\pi)`$, and hydrophobic quadratic ceilings ($`g>0`$). Fifth, we prove a gravity-included three-dimensional bridge pull-off virial, single-global-volume-constraint $`g=0`$ Rayleigh–Plateau ceilings (Dirichlet, and flat-plate Neumann under $`C^1`$ adhesion with $`\theta_Y=\pi/2`$ and vanishing normal adhesion gradient), sharp flat-plate Furmidge retention bounds ($`k\le 1`$ over measurable profiles on $`\mathbf{e}`$-convex footprints; $`k_{\mathrm{aff}}=A_0/(wL)`$ for endpoint-normalized affine-in-$`x`$ $`\cos\theta(x)`$) plus rough-pocket and $`g_\perp=0`$ narrow-stripe escapes, and a $`Y`$-periodic finite-perimeter Poisson wetting-energy identity. Sharp-interface numerical benchmarks and comparisons against 94 primary-source experimental records (plus 6 contextual friction pairs) test the theory.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_capillary_wetting_laws/tree/main/lean

**Partial formalization.** Lean 4 proves parts of all five main theorems in version 1. All five remain incomplete. Of the 58 compared statements, 20 are direct and 38 are conditional. The assumptions include cited results and steps of this paper's own proof, including geometric estimates, scaling stationarity and stability conditions. The hanging-drop pressure bound uses the stated surface and stability hypotheses. The wetting-barrier result assumes a common positive lower bound on an auxiliary energy where each path crosses a specified distance threshold.

Lean 4 and nanoda checked the proofs. The tool `lake comparator` matched them to the 58 statements in `lean/RegistryChallenge.lean`. The proofs use only Lean's three standard axioms. No computer checks are assumed. See [the Lean README](lean/README.md) and [the guide](lean/WHAT_TO_READ.md) for the detailed inputs and omissions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_capillary_wetting_laws/

## Contents

- `paper/capillary_wetting_laws_v1.pdf`: the paper (v1, 39 pages).
- `paper/capillary_wetting_laws_v1.tex`: its LaTeX source.
- `paper/figs/fig1_omniphobic_tiers.pdf, paper/figs/fig2_nucleation_barriers.pdf, paper/figs/fig3_sessile_equipartition.pdf, paper/figs/fig4_pendant_duality_tate.pdf, paper/figs/fig5_bridges_and_pinning.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_capillary_wetting_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_capillary_wetting_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 23:55:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981910** (`2026-12-28 00:15:05 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_capillary_wetting_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_capillary_wetting_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (21 files: lean/) | RFC 3161 (DigiCert): `2026-12-29 00:54:58 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 00:54 UTC`)
- **`lean_v1_rev2`** — [`timestamps/lean_v1_rev2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_capillary_wetting_laws/blob/main/timestamps/lean_v1_rev2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1_rev2/SHA256SUMS.txt`](https://github.com/david44hello/paper_capillary_wetting_laws/blob/main/timestamps/lean_v1_rev2/SHA256SUMS.txt) (20 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 05:14:13 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
