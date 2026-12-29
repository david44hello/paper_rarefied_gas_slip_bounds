<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Thirty-two statements from Theorems 1–5 of the paper are proved in an abstract Hilbert-space and Lebesgue-integration setting, given cited kinetic-theory/continuum-PDE assumptions and paper-derived concrete trial-evaluation and reduction steps of this paper's own proof (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | the proofs are checked by Lean's own kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 32 compared theorems match their stated Lean declarations in RegistryChallenge.lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_rarefied_gas_slip_bounds/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Maxwell's (1879) Slip Law Never Overestimates Slow Duct Flow or Underestimates Drag, However Rarefied the Gas

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_rarefied_gas_slip_bounds).

## Summary of Formalized Results

This folder contains the Lean 4.37.1 formalization of 32 compared statements from Theorems 1–5 (`RegistryChallenge.lean` / `RegistrySolution.lean`, mapped row by row in `CLAIM_MAP.tsv`), supported by 19 unconditionally proved 3D Gaussian, half-range, and transverse-speed moments (`RarefiedGasSlip/Proofs/Moments.lean`) and three compiled non-vacuous witnesses (`RarefiedGasSlip/Proofs/Witnesses.lean`).

- **Theorem 1 (`thm:master`) — Abstract Master Complementary Extremum Principle:**
  - `thm1a_cayley_operator`, `thm1a_maxwell_cayley_collapse`: invertibility of `1 + K` and `(1 - K) + P0`, self-adjointness of `M` and `M⁻¹`, nonnegativity and kernel `ker(M⁻¹) = ran(P0)`, quadratic-form bounds `[δ_K/(2 - δ_K), (2 - δ_K)/δ_K]` on `ker(P0)`, equivalence of wall BC (3.11) with both decoupled Cayley forms (4.2), and constant-`α` Maxwell 3-eigenspace collapse.
  - `thm1b_entropy_production_identity`: exact bulk-plus-boundary entropy-production identity (4.3) in the abstract `ParityKineticSystem` setting.
  - `thm1c1_bulk_odd_extremum`, `thm1c2_wall_odd_extremum`, `thm1c3_wall_even_extremum`, `thm1c_equality_characterization`: all three pure-parity complementary primal–dual extremum principles (4.6)–(4.8) with unconditional attainment at `(hp, hm)`; vanishing odd residual forces exact odd boundary trace match and zero bulk collision dissipation of the differences, and vanishing even residual forces `trP hp - trP ψp ∈ ran P0` and zero bulk collision dissipation of the differences.
- **Theorem 2 (`thm:duct`) — Duct Poiseuille, Kramers Bracket, Knudsen Minimum, and Porous Klinkenberg:**
  - `thm2a_duct_maxwell_slip_lower_bound`: Eq. (5.2), given the Stokes–Robin trial evaluation and comparison with all plug shifts, using the proved half-range moment `⟨ξ₁, ξ₁⟩_{H_+} = (√(2π))⁻¹`.
  - `thm2a_porous_klinkenberg_loewner`, `thm2a_porous_klinkenberg_monotone`: Eq. (5.3) (`0 ⪯ K_Darcy ⪯ K_SR ⪯ K_app`) from directional Stokes–Robin and Darcy trial evaluations and zero-permeability vanishing given a hydrostatic potential `ψ0`; global Klinkenberg monotonicity `K_app(δ₂) ⪯ K_app(δ₁)` for `0 < δ₁ ≤ δ₂` derived directly from scaled bulk solutions `IsScaledBulkSolution` via Theorem 1(c)(1).
  - `thm2b_kramers_slip_bracket`: Eqs. (5.4)–(5.5), given both finite-`δ` bounds on `G_P(δ)` and the continuum asymptotic expansion, using the proved half-range moment `⟨ξ₀ ξ₂, ξ₀ ξ₂⟩_{H_+} = √(2/π)`.
  - `thm2c_duct_radial_weight_opt`: 1D Cauchy–Schwarz lower bound `4 / I ≤ ∫ (A + B u + C u²) w(u)² u³ e^(-u²/2) du` and exact normalization and attainment `= 4 / I` at `w*(u) = (2/I)/(A + B u + C u²)`, assuming integrability and normalization of `w`.
  - `thm2c_knudsen_minimum_1909`: proves **unconditionally inside Lean's kernel** (without any external computer check) that `pipeUpperBound (1/4) 1 < 1.394884 < 1.504505 < pipeFM 1`, relative depth `> 7.28%`, and `Tendsto (fun δ => pipeUpperBound δ α) (𝓝[>] 0) (𝓝 (pipeFM α))` for all `α ∈ (0, 1]`; and proves continuity and interior global minimum attainment of `G_P` given `hlsc`, `husc`, both bounds of (5.9), and the free-molecular limit `hlim`.
- **Theorem 3 (`thm:drag`) — Aerosol Drag Enclosure (Stokes to Epstein):**
  - `thm3a_drag_stokes_robin_upper_bound`, `thm3a_drag_basset_sphere_identity`, `thm3a_drag_enclosure_power_upper_bound`: Eq. (6.1) and Eq. (6.3) from Stokes–Robin and no-slip trial evaluations and variational minimality, plus the algebraic Basset (1888) sphere slip identity in Eq. (6.2).
  - `thm3b_epstein_weight_operator`, `thm3b_drag_epstein_sphere_constant`, `thm3b_drag_epstein_asymptotic_upper_bound`: Epstein weight operator `W_κ(K̃)` identities (`W_1 = I + K̃`, `W_κ(P0 x) = 2κ P0 x`), Loewner bound `W_κ ⪯ κ(I + K̃)`, and exact attained ray-profile minimization; exact Epstein 1924 sphere drag constant from proved half-range moments; and the `O(Kn_S^(-1/2))` remainder algebra from assumed Minkowski, ray, and exterior Hodge bounds.
  - `thm3c_drag_stress_lower_bound`, `thm3c_drag_sphere_millikan_lower_bound`: abstract compliance bound `U / F_D ≤ (c0 / p0) E₊[ψ0; 0, 0]` of Eq. (6.5) and the sphere Millikan–Cunningham lower bound Eq. (6.7) (specializing to BGK Eq. (6.6)) given the dual coercivity and evaluated sphere compliance bounds.
- **Theorem 4 (`thm:heat`) — Rarefied Heat Transfer, Smoluchowski Floor, and Concentric Spheres:**
  - `thm4a_heat_fourier_robin_upper_bound`, `thm4a_heat_parallel_plate_endpoints`, `thm4a_heat_smoluchowski_floor`: Eq. (7.2) from Fourier–Robin and Dirichlet trial evaluations and minimality; exact parallel-plate limits (7.3) given the upper and lower plate bounds; and Smoluchowski floor (7.4) given the Robin–Fourier bound and continuum expansion, using proved `⟨e_T, e_T⟩_{H_+} = √(2/π)`.
  - `thm4b_heat_divfree_lower_bound`, `thm4b_heat_parallel_plate_twomode_gap`, `thm4b_heat_concentric_spheres_enclosure`: abstract resistance bound `1 / Q_H ≤ (T0 / (p0 c0)) E₋[φ0; 0]` of Eq. (7.5); unconditional verification that `plateBulkGram`, `plateBdryGram`, and `plateWorkVec` match exact 3D Gaussian/half-range integrals and that the two explicit formulas `plateUpperBGK 1 1` and `plateTwoModeLower 1 1` have gap `< 10.05%` and ratio `< 11.17%`; and 3D concentric-spheres enclosure (7.6) given the Robin–Fourier and divergence-free bounds, deriving `36 / (125 π)`, `‖Π_stress P_sph‖² = ⟨Q_sph, P_sph⟩² / ⟨Q_sph, Q_sph⟩ = 12`, and `(7 + 2 Pr)/9 ≤ 1` directly from proved 3D Gaussian moments.
- **Theorem 5 (`thm:onsager_crookes`) — 2×2 Onsager–Schur Loewner Bounds and 3D Crookes Ceiling:**
  - `thm5a_onsager_loewner_sandwich`, `thm5a_onsager_schur_elliptope_ceilings`: Onsager reciprocity `L_PT = L_TP`, 2×2 Loewner sandwich (8.1), `Llow.PosDef → L.PosDef`, 2×2 Weyl determinant monotonicity, and all four Schur-complement and Loewner-elliptope ceilings (8.2).
  - `thm5b_crookes_reciprocity_and_ceilings`, `thm5b_crookes_anisotropic_and_maxwell`, `thm5b_crookes_shift_invariance_and_counterexample`: Takata–Cayley reciprocity (8.3), strict dissipation orthogonality, and force and speed ceilings (8.4)–(8.5); anisotropic 3×3 drag-tensor velocity ceiling (given the directional ceiling along `v`) and constant-`α` Maxwell `D_wall` factor in (8.6); exact temperature-shift sharpening iff criterion, involution sufficiency derived directly from reflected `IsSolution` and Theorem 1(b), and evaluation of the collisionless asymmetric-prism force formula using proved `⟨ξ₀, e_T⟩_{H_+} = 1/4`.

## Explicit Hypotheses, Own Steps Assumed, and Omissions

No custom Lean axioms are declared anywhere in this formalization (every audited declaration uses only Lean's standard foundations). Five compared declarations (`thm2c_duct_radial_weight_opt`, `thm3a_drag_basset_sphere_identity`, `thm3b_drag_epstein_sphere_constant`, `thm4b_heat_parallel_plate_twomode_gap`, `thm5a_onsager_schur_elliptope_ceilings`), the 19 velocity-space moment theorems in `RarefiedGasSlip/Proofs/Moments.lean`, and the numerical/asymptotic pipe-bound conjuncts of `thm2c_knudsen_minimum_1909` require no kinetic or PDE hypotheses (some still take real integrability, positivity, or matrix-order conditions).

The remaining compared declarations take both cited assumptions and steps of this paper's own proof as explicit typed hypotheses:

1. **Abstract kinetic system (`ScatteringData`, `ParityKineticSystem`):** Encodes reciprocal scattering contraction (Darrozes & Guiraud 1966; Cercignani 1988), symmetric nonnegative collision operators with range in linear orthogonality subspaces and form-space pseudoinverses (Grad 1963), parity-split Green's identity (3.16) (Arlotti & Lods 2019; on exterior domains encoding far-field condition (3.15)), and steady solution existence (`IsSolution`, as assumed in the paper). Unlike the paper's kinetic graph space `X(Ω)` on Lipschitz and exterior domains, `ParityKineticSystem` assumes `Xp` and `Xm` are closed under `L`, `L⁺`, and `T` with total bilinear pairings and a universal Green's identity, and does not encode a spectral gap for `L`. Concrete compiled witnesses (`maxwellWitness`, `slabWitness`, `dragHeatWitness`) confirm consistency with strictly positive bulk, drag, and heat responses.
2. **Steps of this paper's own proof taken as explicit typed hypotheses:** Kinetic admissibility and Boltzmann-to-continuum evaluations of concrete PDE trial fields (`hval_SR, hSR_max` in `thm2a_duct_maxwell_slip_lower_bound`, `hdir` in `thm2a_porous_klinkenberg_loewner`, `hSR_val, hSt_val, hSR_min` in `thm3a_drag_stokes_robin_upper_bound`, `hPSR, hPSt, hSR_min` in `thm3a_drag_enclosure_power_upper_bound`, `hFR_val, hDir_val, hFR_min` in `thm4a_heat_fourier_robin_upper_bound`, `hunit_force` in `thm3c_drag_stress_lower_bound`, `hunit_flux` in `thm4b_heat_divfree_lower_bound`, `hcomp, hdual` in `thm3c_drag_sphere_millikan_lower_bound`, `hFR, hdiv` in `thm4b_heat_concentric_spheres_enclosure`, building on continuum PDE results of Galdi 2011, Evans 2010, and Gilbarg & Trudinger 2001); finite-`δ` and finite-`d` bounds and limits (`hlo, hhi` in `thm2b_kramers_slip_bracket`, `hlsc, husc, hlo, hhi, hlim` in `thm2c_knudsen_minimum_1909`, `hub, hfm_lo, hcont_lo` in `thm4a_heat_parallel_plate_endpoints`, `hub` in `thm4a_heat_smoluchowski_floor`, together with standard continuum slip/jump expansions of Sone 2007 and Sharipov & Seleznev 1998); Minkowski, ray, and exterior Hodge estimates (`hMink, hray_le, hHodge_le` in `thm3b_drag_epstein_asymptotic_upper_bound`); the directional ceiling along `v` in `thm5b_crookes_anisotropic_and_maxwell`; and the collisionless prism force formula in `thm5b_crookes_shift_invariance_and_counterexample`.
3. **Not formalized in Lean:** Remark 1 (wholly specular limit); strict convexity, Killing-field uniqueness (`φ⁻ = h⁻`, `ψ⁺ = h⁺ + C`), and explicit `Γ_spec` wall condition in Theorem 1(c); spatially varying `α(x)` in Maxwell collapse and Eq. (8.6); duct reductions Eqs. (5.6)–(5.9) from `Eplus`, ES-BGK and constant-weight duct versions, and the covering-space construction of zero-winding `ψ0` in Theorem 2; the drag inequality in Eq. (6.2), rigid-rotation torque bound, Eq. (6.4) with `W_κ` directly and `limsup F_D ≤ F_Epstein`, explicit right-hand side of Eq. (6.5), and the `m_γ` integral in Theorem 3; explicit right-hand side of Eq. (7.5), 1-mode plate lower bound, linking `plateTwoModeLower`/`plateUpperBGK` to `Q_H`, and the ES-BGK sphere bound in Theorem 4; `3×3` drag tensor construction `D ≻ 0`, Eq. (8.6) as a force bound, the `inf_{T̄}` ceiling, and the bounded-enclosure joint shift in Theorem 5; and Section 9 published-data and discrete-velocity numerical comparisons.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a module-by-module reading guide and full description of the proofs and verification checks.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (the toolchain `leanprover/lean4:v4.37.1` is pinned in `lean-toolchain`), then run from this directory:

```bash
./scripts/check.sh && lake --no-cache comparator
```

Expected final lines:
- `PASS: RarefiedGasSlip and RegistrySolution build cleanly, source policy passes, and all audited declarations use only Lean's standard foundations.`
- `Your solution is okay!`

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See `LICENSE` in the repository root.
