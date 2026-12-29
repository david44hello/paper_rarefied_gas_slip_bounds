-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Core Definitions: Rarefied Gas Slip Bounds

All definitions used by the statements of Theorems 1–5 of
*Maxwell's (1879) Slip Law Never Overestimates Slow Duct Flow or Underestimates Drag,
However Rarefied the Gas* (version 1).

No custom Lean axioms are introduced here: both cited kinetic-theory and continuum-PDE
assumptions (Grad coercivity, Darrozes–Guiraud scattering gap, Arlotti–Lods kinetic Green's
identity, continuum Robin–Stokes / Robin–Fourier existence, exterior Neumann Poisson regularity,
and asymptotic slip/jump expansions) and paper-derived concrete trial-evaluation and reduction
steps of this paper's own proof appear strictly as explicit typed hypotheses in the
corresponding structures and theorem statements.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology BigOperators Matrix

namespace RarefiedGasSlip

/-! ## 1. Velocity space, standard 3D Maxwellian, and physical length scales -/

/-- Three-dimensional dimensionless molecular velocity space `ℝ³`. -/
abbrev Vel3 : Type := Fin 3 → ℝ

/-- Squared Euclidean speed `|ξ|² = ξ₀² + ξ₁² + ξ₂²`. -/
def velNormSq (ξ : Vel3) : ℝ :=
  (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2

/-- Standard 1D Gaussian density `(2π)^(-1/2) exp(-x²/2)`. -/
def maxwellian1D (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

/-- Standard 3D Maxwellian density `M(ξ) = (2π)^(-3/2) exp(-|ξ|²/2)` in product form. -/
def maxwellian3D (ξ : Vel3) : ℝ :=
  maxwellian1D (ξ 0) * maxwellian1D (ξ 1) * maxwellian1D (ξ 2)

/-- Centered energy collision invariant `E₅(ξ) = |ξ|²/2 - 5/2`. -/
def E5 (ξ : Vel3) : ℝ :=
  (1 / 2 : ℝ) * velNormSq ξ - 5 / 2

/-- Wall-centered thermal velocity function `e_T(ξ) = |ξ|²/2 - 2 = E₅(ξ) + 1/2`. -/
def eT (ξ : Vel3) : ℝ :=
  (1 / 2 : ℝ) * velNormSq ξ - 2

/-- Spherical-shell quadratic stress harmonic `Q_sph(ξ) = ξ₀² + ξ₁² - 2 ξ₂²`. -/
def Qsph (ξ : Vel3) : ℝ :=
  (ξ 0) ^ 2 + (ξ 1) ^ 2 - 2 * (ξ 2) ^ 2

/-- Spherical-shell Burnett polynomial `P_sph(ξ) = (ξ₀² + ξ₁² - 2 ξ₂²) E₅(ξ)`. -/
def Psph (ξ : Vel3) : ℝ :=
  Qsph ξ * E5 ξ

/-- Velocity-space Maxwellian inner product `⟨f, g⟩_{ℝ³} = ∫_{ℝ³} f(ξ) g(ξ) M(ξ) dξ`. -/
def velInner (f g : Vel3 → ℝ) : ℝ :=
  ∫ ξ : Vel3, f ξ * g ξ * maxwellian3D ξ

/-- Half-range wall-flux inner product on `H_+ = {ξ₀ > 0}` with measure `ξ₀ M(ξ) dξ`. -/
def halfRangeInner (f g : Vel3 → ℝ) : ℝ :=
  ∫ ξ in {ξ : Vel3 | 0 < ξ 0}, f ξ * g ξ * ξ 0 * maxwellian3D ξ

/-- Sharipov equivalent mean free path `ℓ_S = √2 μ c₀ / p₀`. -/
def ellS (μ c0 p0 : ℝ) : ℝ :=
  Real.sqrt 2 * μ * c0 / p0

/-- Maxwell mean free path `λ_M = √(π/2) μ c₀ / p₀`. -/
def lambdaM (μ c0 p0 : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) * μ * c0 / p0

/-- Maxwell slip length `ℓ_M(α) = ((2 - α)/α) λ_M`. -/
def ellM (α μ c0 p0 : ℝ) : ℝ :=
  ((2 - α) / α) * lambdaM μ c0 p0

/-- Monatomic Prandtl number `Pr = (5/2) (c₀² / T₀) (μ / κ)`. -/
def prandtl (c0 T0 μ κ : ℝ) : ℝ :=
  (5 / 2 : ℝ) * (c0 ^ 2 / T0) * (μ / κ)

/-- Circular-pipe BGK denominator integral in Eq. (5.9) of Theorem 2(c):
`I(δ, α) = ∫_0^∞ (u³ e^(-u²/2)) / (δ/8 + (2√2/(3π))((2-α)/α) u + u²/(4δ)) du`. -/
def pipeDenomIntegral (δ α : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ),
    (u ^ 3 * Real.exp (-(u ^ 2) / 2)) /
      (δ / 8 + (2 * Real.sqrt 2 / (3 * Real.pi)) * ((2 - α) / α) * u + u ^ 2 / (4 * δ))

/-- Circular-pipe BGK optimal radial-weight upper bound `4 / I(δ, α) - 1 / δ` in Eq. (5.9). -/
def pipeUpperBound (δ α : ℝ) : ℝ :=
  4 / pipeDenomIntegral δ α - 1 / δ

/-- Free-molecular diffuse–specular circular-pipe conductance `G_FM(α) = ((2-α)/α) (8/(3√π))`. -/
def pipeFM (α : ℝ) : ℝ :=
  ((2 - α) / α) * (8 / (3 * Real.sqrt Real.pi))

/-! ## 2. Reciprocal gas–surface scattering `(H2)` and Cayley operator `M_{∂Ω}` -/

/-- Hypothesis `(H2)` on a real Hilbert space `Hb` (modelling `L²(Γ_acc × H_+, dμ_n dS)`):
a self-adjoint orthogonal projection `P0` onto wall constants `Π₀` and a self-adjoint scattering
contraction `K` fixing `Π₀` with uniform strict spectral gap `δK ∈ (0, 1]` on `Π₀⊥`. -/
structure ScatteringData (Hb : Type*)
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb] where
  /-- Orthogonal projection `Π₀` onto velocity-constant traces on `Γ_acc`. -/
  P0 : Hb →L[ℝ] Hb
  /-- Reciprocal scattering operator `K̃ = J K` on `Γ_acc`. -/
  K : Hb →L[ℝ] Hb
  /-- Uniform strict contractivity gap `δ_K ∈ (0, 1]` on `Π₀⊥`. -/
  δK : ℝ
  hδK_pos : 0 < δK
  hδK_le : δK ≤ 1
  P0_idem : P0.comp P0 = P0
  P0_sa : IsSelfAdjoint P0
  K_sa : IsSelfAdjoint K
  K_P0 : K.comp P0 = P0
  K_contract : ∀ x : Hb, P0 x = 0 → ‖K x‖ ≤ (1 - δK) * ‖x‖

namespace ScatteringData

variable {Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]

/-- Projection `Π₀⊥ = I - Π₀` onto zero-mean traces. -/
def Pperp (S : ScatteringData Hb) : Hb →L[ℝ] Hb :=
  1 - S.P0

/-- Inverse Cayley operator `M⁻¹ = (I - K)(I + K)⁻¹` on all of `Hb` (with `M⁻¹ Π₀ = 0`). -/
def cayleyInv (S : ScatteringData Hb) : Hb →L[ℝ] Hb :=
  (1 - S.K).comp (Ring.inverse (1 + S.K))

/-- Cayley operator `M = (I + K)(I - K)⁻¹` on `Π₀⊥`, extended by `0` on `Π₀`. -/
def cayleyOp (S : ScatteringData Hb) : Hb →L[ℝ] Hb :=
  ((1 + S.K).comp (Ring.inverse ((1 - S.K) + S.P0))).comp S.Pperp

/-- Weighted Epstein boundary operator `W_κ(K̃) = κ (I + K̃) [((κ+1)/2) I - ((κ-1)/2) K̃]⁻¹`
of Theorem 3(b), Eq. (6.4). -/
def epsteinWeightOp (S : ScatteringData Hb) (κ : ℝ) : Hb →L[ℝ] Hb :=
  (κ • (1 + S.K)).comp
    (Ring.inverse (((κ + 1) / 2) • (1 : Hb →L[ℝ] Hb) - ((κ - 1) / 2) • S.K))

end ScatteringData

/-- Maxwell diffuse–specular scattering operator `A_α = (1 - α) T_n + α Π₀` for a self-adjoint
tangential-inversion involution `Tn` fixing `Π₀` and uniform accommodation `α ∈ (0, 1]`. -/
def maxwellOperator {Hb : Type*}
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (P0 Tn : Hb →L[ℝ] Hb) (α : ℝ) : Hb →L[ℝ] Hb :=
  (1 - α) • Tn + α • P0

/-! ## 3. Parity-split linearized Boltzmann system `(H1)–(H3)` (Theorem 1) -/

/-- Parity-split steady linearized Boltzmann system satisfying `(H1)–(H3)`:
even and odd bulk spaces `Xp, Xm` with symmetric bilinear pairings `ipP, ipM`,
self-adjoint nonnegative collision operators `Lp, Lm` with range in the linear orthogonality
subspaces `inPerpP, inPerpM` (`N⊥`) and form-space pseudoinverses `Lp_pinv, Lm_pinv`,
streaming operators `Tmp : Xm → Xp` and `Tpm : Xp → Xm`, accommodating boundary trace space `Hb`
with `ScatteringData`, optional specular-wall subspaces `specP, specM`, and parity-split
Green's identity `(3.16)`. -/
structure ParityKineticSystem (Xp Xm Hb : Type*)
    [AddCommGroup Xp] [Module ℝ Xp]
    [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb] where
  /-- Bulk even-parity pairing `⟨·, ·⟩_Ω` on `X⁺(Ω)`. -/
  ipP : Xp →ₗ[ℝ] Xp →ₗ[ℝ] ℝ
  /-- Bulk odd-parity pairing `⟨·, ·⟩_Ω` on `X⁻(Ω)`. -/
  ipM : Xm →ₗ[ℝ] Xm →ₗ[ℝ] ℝ
  ipP_symm : ∀ f g : Xp, ipP f g = ipP g f
  ipM_symm : ∀ f g : Xm, ipM f g = ipM g f
  /-- Collision operator `L` on even functions. -/
  Lp : Xp →ₗ[ℝ] Xp
  /-- Collision operator `L` on odd functions. -/
  Lm : Xm →ₗ[ℝ] Xm
  Lp_symm : ∀ f g : Xp, ipP f (Lp g) = ipP (Lp f) g
  Lm_symm : ∀ f g : Xm, ipM f (Lm g) = ipM (Lm f) g
  Lp_nonneg : ∀ f : Xp, 0 ≤ ipP f (Lp f)
  Lm_nonneg : ∀ f : Xm, 0 ≤ ipM f (Lm f)
  /-- Orthogonality to even collision invariants `N⁺ = span{1, E₅}`. -/
  inPerpP : Xp → Prop
  /-- Orthogonality to odd collision invariants `N⁻ = span{ξ₁, ξ₂, ξ₃}`. -/
  inPerpM : Xm → Prop
  Lp_range_inPerp : ∀ f : Xp, inPerpP (Lp f)
  Lm_range_inPerp : ∀ g : Xm, inPerpM (Lm g)
  inPerpP_add : ∀ {f g : Xp}, inPerpP f → inPerpP g → inPerpP (f + g)
  inPerpP_smul : ∀ (c : ℝ) {f : Xp}, inPerpP f → inPerpP (c • f)
  inPerpM_add : ∀ {f g : Xm}, inPerpM f → inPerpM g → inPerpM (f + g)
  inPerpM_smul : ∀ (c : ℝ) {f : Xm}, inPerpM f → inPerpM (c • f)
  /-- Form-space pseudoinverse `L⁺` on even functions orthogonal to `N⁺`. -/
  Lp_pinv : Xp →ₗ[ℝ] Xp
  /-- Form-space pseudoinverse `L⁺` on odd functions orthogonal to `N⁻`. -/
  Lm_pinv : Xm →ₗ[ℝ] Xm
  Lp_pinv_spec : ∀ g : Xp, inPerpP g → ∀ v : Xp, ipP v (Lp (Lp_pinv g)) = ipP v g
  Lm_pinv_spec : ∀ g : Xm, inPerpM g → ∀ v : Xm, ipM v (Lm (Lm_pinv g)) = ipM v g
  /-- Streaming operator `T` from odd to even parity. -/
  Tmp : Xm →ₗ[ℝ] Xp
  /-- Streaming operator `T` from even to odd parity. -/
  Tpm : Xp →ₗ[ℝ] Xm
  /-- Boundary scattering data `(H2)` on `Γ_acc`. -/
  scat : ScatteringData Hb
  /-- Even-parity trace on `Γ_acc`. -/
  trP : Xp →ₗ[ℝ] Hb
  /-- Odd-parity trace on `Γ_acc`. -/
  trM : Xm →ₗ[ℝ] Hb
  /-- Specular-wall admissibility on `Γ_spec` (`Π_o ψ⁺ = 0`; trivially `True` if `Γ_spec = ∅`). -/
  specP : Xp → Prop
  /-- Specular-wall admissibility on `Γ_spec` (`φ⁻ ∈ Π_o`; trivially `True` if `Γ_spec = ∅`). -/
  specM : Xm → Prop
  specP_zero : specP 0
  specM_zero : specM 0
  specP_add : ∀ {f g : Xp}, specP f → specP g → specP (f + g)
  specM_add : ∀ {f g : Xm}, specM f → specM g → specM (f + g)
  specP_smul : ∀ (c : ℝ) {f : Xp}, specP f → specP (c • f)
  specM_smul : ∀ (c : ℝ) {f : Xm}, specM f → specM (c • f)
  /-- Parity-split kinetic Green's identity `(H3)`, Eq. (3.16). -/
  green_parity : ∀ f : Xp, ∀ g : Xm, specP f → specM g →
    ipP f (Tmp g) + ipM (Tpm f) g = 2 * ⟪trP f, trM g⟫

namespace ParityKineticSystem

variable {Xp Xm Hb : Type*}
  [AddCommGroup Xp] [Module ℝ Xp]
  [AddCommGroup Xm] [Module ℝ Xm]
  [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]

/-- A pair `(hp, hm)` solves the parity-split LBE (A.2) and wall scattering condition (3.11)
for sources `(Sp, Sm)` and wall data `(uw_xi, τw_eT)`. -/
def IsSolution (sys : ParityKineticSystem Xp Xm Hb)
    (Sp : Xp) (Sm : Xm) (uw_xi τw_eT : Hb) (hp : Xp) (hm : Xm) : Prop :=
  sys.specP hp ∧ sys.specM hm ∧
  sys.Tmp hm + sys.Lp hp = Sp ∧
  sys.Tpm hp + sys.Lm hm = Sm ∧
  sys.trP hp - sys.trM hm =
    sys.scat.K (sys.trP hp + sys.trM hm) + (1 - sys.scat.K) τw_eT - (1 + sys.scat.K) uw_xi

/-- A pair `(hp, hm)` solves the collision-frequency scaled system `L_δ = δ L_1` under pure bulk
odd forcing `Sm` and stationary isothermal walls (`Sp = 0`, `uw_xi = 0`, `τw_eT = 0`). -/
def IsScaledBulkSolution (sys1 : ParityKineticSystem Xp Xm Hb) (δ : ℝ)
    (Sm : Xm) (hp : Xp) (hm : Xm) : Prop :=
  sys1.specP hp ∧ sys1.specM hm ∧
  sys1.Tmp hm + δ • sys1.Lp hp = 0 ∧
  sys1.Tpm hp + δ • sys1.Lm hm = Sm ∧
  sys1.trP hp - sys1.trM hm = sys1.scat.K (sys1.trP hp + sys1.trM hm)

/-- Total bulk-plus-boundary entropy production `D[h]` of Eq. (4.3). -/
def entropyProd (sys : ParityKineticSystem Xp Xm Hb)
    (uw_xi : Hb) (hp : Xp) (hm : Xm) : ℝ :=
  sys.ipP hp (sys.Lp hp) + sys.ipM hm (sys.Lm hm) +
    2 * ⟪sys.trM hm - uw_xi, sys.scat.cayleyOp (sys.trM hm - uw_xi)⟫

/-- Odd-parity admissible trial set `A_odd(u_w)` of Eq. (4.4). -/
def AdmissibleOdd (sys : ParityKineticSystem Xp Xm Hb)
    (uw_xi : Hb) (φm : Xm) : Prop :=
  sys.specM φm ∧ sys.inPerpP (sys.Tmp φm) ∧ sys.scat.P0 (sys.trM φm - uw_xi) = 0

/-- Even-parity admissible trial set `A_even(S⁻)` of Eq. (4.5). -/
def AdmissibleEven (sys : ParityKineticSystem Xp Xm Hb)
    (Sm : Xm) (ψp : Xp) : Prop :=
  sys.specP ψp ∧ sys.inPerpM (Sm - sys.Tpm ψp)

/-- Convex odd-parity dissipation functional `E₋[φ⁻; u_w]` of Theorem 1(c). -/
def Eminus (sys : ParityKineticSystem Xp Xm Hb)
    (uw_xi : Hb) (φm : Xm) : ℝ :=
  sys.ipM φm (sys.Lm φm) + sys.ipP (sys.Tmp φm) (sys.Lp_pinv (sys.Tmp φm)) +
    2 * ⟪sys.trM φm - uw_xi, sys.scat.cayleyOp (sys.trM φm - uw_xi)⟫

/-- Polarized symmetric bilinear form `E₋[φ_a⁻, φ_b⁻]` (for `u_w = 0`). -/
def EminusBilin (sys : ParityKineticSystem Xp Xm Hb) (φa φb : Xm) : ℝ :=
  sys.ipM φa (sys.Lm φb) + sys.ipP (sys.Tmp φa) (sys.Lp_pinv (sys.Tmp φb)) +
    2 * ⟪sys.trM φa, sys.scat.cayleyOp (sys.trM φb)⟫

/-- Convex even-parity dissipation functional `E₊[ψ⁺; S⁻, τ_w]` of Theorem 1(c). -/
def Eplus (sys : ParityKineticSystem Xp Xm Hb)
    (Sm : Xm) (τw_eT : Hb) (ψp : Xp) : ℝ :=
  sys.ipP ψp (sys.Lp ψp) + sys.ipM (Sm - sys.Tpm ψp) (sys.Lm_pinv (Sm - sys.Tpm ψp)) +
    2 * ⟪sys.trP ψp - τw_eT, sys.scat.cayleyInv (sys.trP ψp - τw_eT)⟫

/-- Jointly polarized bilinear form `E₊[ψ_a⁺, ψ_b⁺; S_a⁻, S_b⁻]` (for `τ_w = 0`). -/
def EplusBilin (sys : ParityKineticSystem Xp Xm Hb)
    (Sa Sb : Xm) (ψa ψb : Xp) : ℝ :=
  sys.ipP ψa (sys.Lp ψb) + sys.ipM (Sa - sys.Tpm ψa) (sys.Lm_pinv (Sb - sys.Tpm ψb)) +
    2 * ⟪sys.trP ψa, sys.scat.cayleyInv (sys.trP ψb)⟫

end ParityKineticSystem

/-! ## 4. Symmetric 2×2 and 3×3 matrix Loewner order (Theorems 2 & 5) -/

/-- Real `2 × 2` symmetric matrix stored by its three entries `(a, b, d) ↔ [[a, b], [b, d]]`. -/
structure Sym2x2 where
  a : ℝ
  b : ℝ
  d : ℝ

namespace Sym2x2

/-- Quadratic form `xᵀ M x = a x₁² + 2 b x₁ x₂ + d x₂²`. -/
def quad (M : Sym2x2) (x1 x2 : ℝ) : ℝ :=
  M.a * x1 ^ 2 + 2 * M.b * x1 * x2 + M.d * x2 ^ 2

/-- Determinant `a d - b²`. -/
def det (M : Sym2x2) : ℝ :=
  M.a * M.d - M.b ^ 2

/-- Strict positive definiteness `0 < a ∧ 0 < det M`. -/
def PosDef (M : Sym2x2) : Prop :=
  0 < M.a ∧ 0 < M.det

/-- Loewner order `A ⪯ B` (`∀ x₁ x₂, xᵀ A x ≤ xᵀ B x`). -/
def le (A B : Sym2x2) : Prop :=
  ∀ x1 x2 : ℝ, A.quad x1 x2 ≤ B.quad x1 x2

/-- `B G⁻¹ Bᵀ` for a `2 × 2` overlap matrix `B = [[b11, b12], [b21, b22]]` and invertible
`Sym2x2` matrix `G` (with `det G ≠ 0`). -/
def congruenceInv (b11 b12 b21 b22 : ℝ) (G : Sym2x2) : Sym2x2 where
  a := (G.d * b11 ^ 2 - 2 * G.b * b11 * b12 + G.a * b12 ^ 2) / G.det
  b := (G.d * b11 * b21 - G.b * (b11 * b22 + b12 * b21) + G.a * b12 * b22) / G.det
  d := (G.d * b21 ^ 2 - 2 * G.b * b21 * b22 + G.a * b22 ^ 2) / G.det

end Sym2x2

/-- Loewner order on `3 × 3` real symmetric matrices: `A ⪯ B` iff `∀ v, vᵀ A v ≤ vᵀ B v`. -/
def LoewnerLe3 (A B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ v : Fin 3 → ℝ, dotProduct v (A.mulVec v) ≤ dotProduct v (B.mulVec v)

/-! ## 5. Two-mode parallel-plate Gram matrices (Theorem 4(b), Eq. (D.1)) -/

/-- Exact `2 × 2` bulk Gram matrix `K` for modes `φ₁⁻ = ξ₀ E₅`, `φ₂⁻ = sgn(ξ₀) e_T`. -/
def plateBulkGram : Sym2x2 where
  a := 5 / 2
  b := 2 * Real.sqrt (2 / Real.pi)
  d := 7 / 4

/-- Exact `2 × 2` half-range boundary Gram matrix `B` for the two parallel-plate modes. -/
def plateBdryGram : Sym2x2 where
  a := 13 * Real.sqrt 2 / (4 * Real.sqrt Real.pi)
  b := 5 / 4
  d := Real.sqrt (2 / Real.pi)

/-- Exact work half-vector `(b₁, b₂) = (5/4, √(2/π))` for the two parallel-plate modes. -/
def plateWorkVec : ℝ × ℝ :=
  (5 / 4, Real.sqrt (2 / Real.pi))

/-- Two-mode BGK parallel-plate dimensionless conductance lower bound
`4 bᵀ (√2 δ K + 4 ((2 - α)/α) B)⁻¹ b` from Step 4.2. -/
def plateTwoModeLower (δ α : ℝ) : ℝ :=
  let s := Real.sqrt 2 * δ
  let t := 4 * ((2 - α) / α)
  let A : Sym2x2 :=
    { a := s * plateBulkGram.a + t * plateBdryGram.a
      b := s * plateBulkGram.b + t * plateBdryGram.b
      d := s * plateBulkGram.d + t * plateBdryGram.d }
  let b1 := plateWorkVec.1
  let b2 := plateWorkVec.2
  4 * (A.d * b1 ^ 2 - 2 * A.b * b1 * b2 + A.a * b2 ^ 2) / A.det

/-- Robin–Fourier parallel-plate dimensionless conductance upper bound
`(2 √2 δ / 5 + √(π/2) ((2 - α)/α))⁻¹` for BGK (`Pr = 1`). -/
def plateUpperBGK (δ α : ℝ) : ℝ :=
  ((2 * Real.sqrt 2 * δ) / 5 + Real.sqrt (Real.pi / 2) * ((2 - α) / α))⁻¹

end RarefiedGasSlip

end
