# Maxwell's (1879) Slip Law Never Overestimates Slow Duct Flow or Underestimates Drag, However Rarefied the Gas

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/WKDCJ.ZNRSQ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25766891  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25766890

## Abstract

Around aerosol particles, in microchannels and in vacuum gaps a gas is neither a continuous fluid nor a beam of free molecules, and its transport is described by the Boltzmann equation. The slip formulas of Maxwell (1879) and Smoluchowski (1898) were derived for a nearly continuous gas. We prove that they give one-sided bounds at every finite Knudsen number, for three-dimensional geometries of any shape. The setting is the steady linearized Boltzmann equation for a monatomic gas with hard-sphere, cutoff hard-potential or cutoff Maxwell collisions, or with the BGK, ES-BGK or linearized Shakhov model. We assume that solutions with finite dissipation exist and, for the slip formulas, that the walls scatter as Maxwell assumed. (1) A pair of minimum and maximum principles turns every admissible trial function into an upper or a lower bound; earlier three-dimensional principles for gases were stationary or of minimax type. (2) Stokes flow with Maxwell slip is a lower bound for the flow through every straight duct and for the permeability of every periodic porous medium. In the BGK model, an explicit upper bound proves that the flow through a circular pipe with diffuse walls has the minimum that Knudsen observed in 1909, more than 7.28 percent below the free-molecular value; the last step is a finite sum evaluated by computer. (3) Stokes drag with slip is an upper bound for the drag on a body of any shape, and for a sphere we also give an explicit lower bound. For convex bodies with $C^{1,1}$ surface, Epstein's free-molecular drag, with a weight that depends on the collision operator, is an asymptotic upper bound at large Knudsen number. (4) Fourier conduction with a temperature jump is an upper bound for the heat flow between two walls of uniform temperature, and for parallel plates it is exact in both limits. (5) Two-sided matrix bounds hold for the coupled flow of mass and heat along a duct, and the force on an unevenly heated body, as in Crookes's radiometer, is bounded in terms of its drag and its wall temperatures. Published kinetic data and our own numerical solutions are consistent with the bounds.

## Contents

- `paper/rarefied_gas_slip_bounds_v1.pdf`: the paper (v1, 41 pages).
- `paper/rarefied_gas_slip_bounds_v1.tex`: its LaTeX source.
- `paper/fig1_ducts_knudsen.pdf, paper/fig2_aerosol_drag.pdf, paper/fig4_onsager_crookes.pdf, paper/fig3_heat_porous.pdf`: the figures.
- `lean/`: Lean 4 (`v4.37.1`) formalization (`RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, `scripts/check.sh`).
- `LICENSE`: copyright and licensing terms.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_rarefied_gas_slip_bounds/tree/main/lean

The `lean/` folder contains a Lean 4 (`v4.37.1`) formalization of 32 compared statements (`5` direct and `27` conditional, no custom axioms) from Theorems 1–5 of the paper, checked with Lean 4, `nanoda`, and `lake comparator` (`RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, and `scripts/check.sh`). These statements are proved in an abstract Hilbert-space and Lebesgue-integration setting; the complete concrete 3D kinetic-PDE statements of Theorems 1–5 remain unproved in Lean. Cited kinetic-theory and continuum-PDE assumptions as well as concrete trial-evaluation and reduction steps of this paper's own proof are supplied as explicit typed hypotheses and structure fields rather than proved in this repository (summarized in [`lean/README.md`](https://github.com/david44hello/paper_rarefied_gas_slip_bounds/blob/main/lean/README.md) and [`lean/WHAT_TO_READ.md`](https://github.com/david44hello/paper_rarefied_gas_slip_bounds/blob/main/lean/WHAT_TO_READ.md); read each Lean declaration and its referenced definitions for every hypothesis).

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](https://github.com/david44hello/paper_rarefied_gas_slip_bounds/blob/main/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_rarefied_gas_slip_bounds/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_rarefied_gas_slip_bounds/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 19:59:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982210** (`2026-12-29 20:41:32 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_rarefied_gas_slip_bounds/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_rarefied_gas_slip_bounds/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (25 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-29 22:38:41 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 22:38 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
