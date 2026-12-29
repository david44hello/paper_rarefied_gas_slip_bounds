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


/-! ## 6. Main Theorem Statements (Theorems 1–5) -/
/-- Theorem 1(a) (Cayley boundary operator invertibility, self-adjointness, positivity, spectral
bounds, kernel, and wall boundary-condition equivalence, Eqs. (3.11) and (4.1)–(4.2)): for any
real Hilbert space `Hb` and reciprocal scattering data `S : ScatteringData Hb` with `0 < S.δK ≤ 1`,
`1 + S.K` and `(1 - S.K) + S.P0` are units, `S.cayleyOp` and `S.cayleyInv` are self-adjoint,
`S.cayleyInv` is nonnegative on `Hb` with `ker(S.cayleyInv) = ran(S.P0)`, `S.cayleyOp` satisfies
the quadratic-form bracket `[δK/(2-δK), (2-δK)/δK]` on `ker(S.P0)`, and wall BC (3.11) is
equivalent to both decoupled Cayley forms (4.2). -/
theorem thm1a_cayley_operator
    {Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (S : ScatteringData Hb) :
    IsUnit (1 + S.K) ∧
    IsUnit ((1 - S.K) + S.P0) ∧
    IsSelfAdjoint S.cayleyOp ∧
    IsSelfAdjoint S.cayleyInv ∧
    (∀ x : Hb, 0 ≤ ⟪x, S.cayleyInv x⟫) ∧
    (∀ x : Hb, S.P0 x = 0 →
      (S.δK / (2 - S.δK)) * ‖x‖ ^ 2 ≤ ⟪x, S.cayleyOp x⟫ ∧
      ⟪x, S.cayleyOp x⟫ ≤ ((2 - S.δK) / S.δK) * ‖x‖ ^ 2) ∧
    (∀ x : Hb, S.cayleyInv x = 0 ↔ S.P0 x = x) ∧
    (∀ hp hm uw_xi τw_eT : Hb,
      (hp - hm = S.K (hp + hm) + (1 - S.K) τw_eT - (1 + S.K) uw_xi) ↔
        (S.P0 (hm - uw_xi) = 0 ∧ S.Pperp (hp - τw_eT) = S.cayleyOp (hm - uw_xi))) ∧
    (∀ hp hm uw_xi τw_eT : Hb,
      (hp - hm = S.K (hp + hm) + (1 - S.K) τw_eT - (1 + S.K) uw_xi) ↔
        (hm - uw_xi = S.cayleyInv (hp - τw_eT))) := by sorry
/-- Theorem 1(a) (Maxwell 3-eigenspace collapse): for any `S : ScatteringData Hb`, bounded
operator `Tn`, and uniform accommodation `0 < α ≤ 1` with `S.K = maxwellOperator S.P0 Tn α`,
`S.cayleyOp` has eigenvalue `(2 - α) / α` on `ker(S.P0) ∩ fix(Tn)` and `α / (2 - α)` on
`ker(S.P0) ∩ fix(-Tn)`, with reciprocal eigenvalues for `S.cayleyInv`. -/
theorem thm1a_maxwell_cayley_collapse
    {Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (S : ScatteringData Hb) (Tn : Hb →L[ℝ] Hb) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : S.K = maxwellOperator S.P0 Tn α) :
    (∀ x : Hb, S.P0 x = 0 → Tn x = x →
      S.cayleyOp x = ((2 - α) / α) • x ∧ S.cayleyInv x = (α / (2 - α)) • x) ∧
    (∀ x : Hb, S.P0 x = 0 → Tn x = -x →
      S.cayleyOp x = (α / (2 - α)) • x ∧ S.cayleyInv x = ((2 - α) / α) • x) := by sorry
/-- Theorem 1(b) (Exact entropy-production identity, Eq. (4.3)): for any `sys : ParityKineticSystem`
and solution `(hp, hm)` with sources `(Sp, Sm)` and wall data `(uw_xi, τw_eT)`, total
bulk-plus-boundary entropy production equals total thermodynamic work plus `2 ⟪τw_eT, uw_xi⟫`. -/
theorem thm1b_entropy_production_identity
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (Sp : Xp) (Sm : Xm) (uw_xi τw_eT : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution Sp Sm uw_xi τw_eT hp hm) :
    sys.entropyProd uw_xi hp hm =
      sys.ipP hp Sp + sys.ipM hm Sm - 2 * ⟪uw_xi, sys.trP hp⟫ -
        2 * ⟪τw_eT, sys.trM hm⟫ + 2 * ⟪τw_eT, uw_xi⟫ := by sorry
/-- Theorem 1(c)(1) (Pure bulk odd driving extremum principle, Eq. (4.6)): for any `sys` and
solution `(hp, hm)` with `Sp = 0`, `uw_xi = 0`, `τw_eT = 0`, and bulk odd source `Sm`, the
response `Q = ⟨hm, Sm⟩` equals `D[h] ≥ 0`, is bounded below by `2 ⟨Sm, φm⟩ - E₋[φm; 0]` for all
`φm ∈ A_odd(0)` and above by `E₊[ψp; Sm, 0]` for all `ψp ∈ A_even(Sm)`, with attainment at `hm`
and `hp`. -/
theorem thm1c1_bulk_odd_extremum
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb) (Sm : Xm) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 Sm 0 0 hp hm) :
    let Q := sys.ipM hm Sm
    Q = sys.entropyProd 0 hp hm ∧ 0 ≤ Q ∧
    (∀ φm : Xm, sys.AdmissibleOdd 0 φm → 2 * sys.ipM Sm φm - sys.Eminus 0 φm ≤ Q) ∧
    (∀ ψp : Xp, sys.AdmissibleEven Sm ψp → Q ≤ sys.Eplus Sm 0 ψp) ∧
    (sys.AdmissibleOdd 0 hm ∧ 2 * sys.ipM Sm hm - sys.Eminus 0 hm = Q) ∧
    (sys.AdmissibleEven Sm hp ∧ sys.Eplus Sm 0 hp = Q) := by sorry
/-- Theorem 1(c)(2) (Pure wall odd driving extremum principle, Eq. (4.7)): for any `sys` and
solution `(hp, hm)` with `Sp = 0`, `Sm = 0`, `τw_eT = 0`, and wall velocity data `uw_xi`,
`Q = -2 ⟪uw_xi, trP hp⟫` equals `D[h] ≥ 0`, is bounded below by `-4 ⟪uw_xi, trP ψp⟫ - E₊[ψp; 0, 0]`
for all `ψp ∈ A_even(0)` and above by `E₋[φm; uw_xi]` for all `φm ∈ A_odd(uw_xi)`, with
attainment at `hm` and `hp`. -/
theorem thm1c2_wall_odd_extremum
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb) (uw_xi : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 0 uw_xi 0 hp hm) :
    let Q := -2 * ⟪uw_xi, sys.trP hp⟫
    Q = sys.entropyProd uw_xi hp hm ∧ 0 ≤ Q ∧
    (∀ ψp : Xp, sys.AdmissibleEven 0 ψp → -4 * ⟪uw_xi, sys.trP ψp⟫ - sys.Eplus 0 0 ψp ≤ Q) ∧
    (∀ φm : Xm, sys.AdmissibleOdd uw_xi φm → Q ≤ sys.Eminus uw_xi φm) ∧
    (sys.AdmissibleOdd uw_xi hm ∧ sys.Eminus uw_xi hm = Q) ∧
    (sys.AdmissibleEven 0 hp ∧ -4 * ⟪uw_xi, sys.trP hp⟫ - sys.Eplus 0 0 hp = Q) := by sorry
/-- Theorem 1(c)(3) (Pure wall even driving extremum principle, Eq. (4.8)): for any `sys` and
solution `(hp, hm)` with `Sp = 0`, `Sm = 0`, `uw_xi = 0`, and wall temperature data `τw_eT`,
`Q = -2 ⟪τw_eT, trM hm⟫` equals `D[h] ≥ 0`, is bounded below by `-4 ⟪τw_eT, trM φm⟫ - E₋[φm; 0]`
for all `φm ∈ A_odd(0)` and above by `E₊[ψp; 0, τw_eT]` for all `ψp ∈ A_even(0)`, with
attainment at `hm` and `hp`. -/
theorem thm1c3_wall_even_extremum
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb) (τw_eT : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 0 0 τw_eT hp hm) :
    let Q := -2 * ⟪τw_eT, sys.trM hm⟫
    Q = sys.entropyProd 0 hp hm ∧ 0 ≤ Q ∧
    (∀ φm : Xm, sys.AdmissibleOdd 0 φm → -4 * ⟪τw_eT, sys.trM φm⟫ - sys.Eminus 0 φm ≤ Q) ∧
    (∀ ψp : Xp, sys.AdmissibleEven 0 ψp → Q ≤ sys.Eplus 0 τw_eT ψp) ∧
    (sys.AdmissibleOdd 0 hm ∧ -4 * ⟪τw_eT, sys.trM hm⟫ - sys.Eminus 0 hm = Q) ∧
    (sys.AdmissibleEven 0 hp ∧ sys.Eplus 0 τw_eT hp = Q) := by sorry
/-- Theorem 1(c) (Residual vanishing characterization): for any `sys` and solution `(hp, hm)` with
`Sp = 0`, vanishing odd residual forces `trM hm = trM φm` and zero bulk collision dissipation of
`hm - φm` and `hp + Lp_pinv (Tmp φm)`; vanishing even residual forces `trP hp - trP ψp ∈ ran P0`
and zero bulk collision dissipation of `hp - ψp` and `hm - Lm_pinv (Sm - Tpm ψp)`. -/
theorem thm1c_equality_characterization
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (Sm : Xm) (uw_xi τw_eT : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 Sm uw_xi τw_eT hp hm) :
    (∀ φm : Xm, sys.AdmissibleOdd uw_xi φm →
      sys.entropyProd uw_xi hp hm + sys.Eminus uw_xi φm -
        2 * (sys.ipM Sm φm - 2 * ⟪τw_eT, sys.trM φm - uw_xi⟫ - 2 * ⟪sys.trP hp, uw_xi⟫) = 0 →
      sys.trM hm = sys.trM φm ∧
      sys.ipM (hm - φm) (sys.Lm (hm - φm)) = 0 ∧
      sys.ipP (hp + sys.Lp_pinv (sys.Tmp φm)) (sys.Lp (hp + sys.Lp_pinv (sys.Tmp φm))) = 0) ∧
    (∀ ψp : Xp, sys.AdmissibleEven Sm ψp →
      sys.entropyProd uw_xi hp hm + sys.Eplus Sm τw_eT ψp -
        2 * (sys.ipM hm Sm - 2 * ⟪sys.trM hm, τw_eT⟫ - 2 * ⟪uw_xi, sys.trP ψp - τw_eT⟫) = 0 →
      sys.scat.P0 (sys.trP hp - sys.trP ψp) = sys.trP hp - sys.trP ψp ∧
      sys.ipP (hp - ψp) (sys.Lp (hp - ψp)) = 0 ∧
      sys.ipM (hm - sys.Lm_pinv (Sm - sys.Tpm ψp))
        (sys.Lm (hm - sys.Lm_pinv (Sm - sys.Tpm ψp))) = 0) := by sorry
/-- Theorem 2(a) (Maxwell-slip Stokes lower bound, Eq. (5.2)): given `sys`, positive
`G, p0, c0, perimWeight`, a bulk-driven solution `(hp, hm)` with `hQP`, an admissible trial
`φ_SR` with `hval_SR`, and maximality `hSR_max` over uniform plug shifts `c : ℝ`, proves
`Q_SR ≤ QP` and `Q_St + (G c0 / p0) √(π/2) (area² / perimWeight) ≤ Q_SR` via proved
`⟨ξ₁, ξ₁⟩_{H_+} = (√(2π))⁻¹`. -/
theorem thm2a_duct_maxwell_slip_lower_bound
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (G p0 c0 area perimWeight : ℝ)
    (hG : 0 < G) (hp0 : 0 < p0) (hc0 : 0 < c0) (hperim : 0 < perimWeight)
    (Sm : Xm) (hp : Xp) (hm : Xm) (hsol : sys.IsSolution 0 Sm 0 0 hp hm)
    (QP Q_SR Q_St : ℝ) (hQP : sys.ipM hm Sm = (G / (p0 * c0)) * QP)
    (φ_SR : Xm) (hadm_SR : sys.AdmissibleOdd 0 φ_SR)
    (hval_SR : 2 * sys.ipM Sm φ_SR - sys.Eminus 0 φ_SR = (G / (p0 * c0)) * Q_SR)
    (hSR_max : ∀ c : ℝ,
      (G / (p0 * c0)) * Q_St + (2 * G / (p0 * c0)) * (c * area) -
        (2 * halfRangeInner (fun ξ => ξ 1) (fun ξ => ξ 1) / c0 ^ 2) *
          (c ^ 2 * perimWeight) ≤ (G / (p0 * c0)) * Q_SR) :
    Q_SR ≤ QP ∧
    Q_St + (G * c0 / p0) * Real.sqrt (Real.pi / 2) * (area ^ 2 / perimWeight) ≤ Q_SR := by sorry
/-- Theorem 2(a) (Periodic porous Klinkenberg Loewner inequality, Eq. (5.3), and zero-winding
vanishing): for `sys`, positive `μ, p0, c0, vol`, and directional correspondence `hdir` with
admissible Stokes–Robin and Darcy trials satisfying `0 ≤ Darcy ≤ SR`, proves
`0 ⪯ K_Darcy ⪯ K_SR ⪯ K_app`; any direction admitting a zero-collision hydrostatic potential `ψ0`
has zero directional permeability across all three tensors. -/
theorem thm2a_porous_klinkenberg_loewner
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (μ p0 c0 vol : ℝ) (hμ : 0 < μ) (hp0 : 0 < p0) (hc0 : 0 < c0) (hvol : 0 < vol)
    (K_app K_SR K_Darcy : Matrix (Fin 3) (Fin 3) ℝ)
    (hdir : ∀ G : Fin 3 → ℝ,
      ∃ (Sm : Xm) (hp : Xp) (hm : Xm) (φ_SR φ_Darcy : Xm),
        sys.IsSolution 0 Sm 0 0 hp hm ∧ sys.AdmissibleOdd 0 φ_SR ∧ sys.AdmissibleOdd 0 φ_Darcy ∧
        2 * sys.ipM Sm φ_Darcy - sys.Eminus 0 φ_Darcy ≤
          2 * sys.ipM Sm φ_SR - sys.Eminus 0 φ_SR ∧
        0 ≤ 2 * sys.ipM Sm φ_Darcy - sys.Eminus 0 φ_Darcy ∧
        dotProduct G (K_app.mulVec G) = (μ * p0 * c0 / vol) * sys.ipM hm Sm ∧
        dotProduct G (K_SR.mulVec G) =
          (μ * p0 * c0 / vol) * (2 * sys.ipM Sm φ_SR - sys.Eminus 0 φ_SR) ∧
        dotProduct G (K_Darcy.mulVec G) =
          (μ * p0 * c0 / vol) * (2 * sys.ipM Sm φ_Darcy - sys.Eminus 0 φ_Darcy)) :
    (LoewnerLe3 K_SR K_app ∧ LoewnerLe3 K_Darcy K_SR ∧ LoewnerLe3 0 K_Darcy) ∧
    (∀ (G : Fin 3 → ℝ) (Sm : Xm) (hp : Xp) (hm : Xm),
      sys.IsSolution 0 Sm 0 0 hp hm →
      dotProduct G (K_app.mulVec G) = (μ * p0 * c0 / vol) * sys.ipM hm Sm →
      ∀ ψ0 : Xp, sys.AdmissibleEven Sm ψ0 → sys.Lp ψ0 = 0 → sys.Tpm ψ0 = Sm →
        sys.scat.P0 (sys.trP ψ0) = sys.trP ψ0 →
        dotProduct G (K_app.mulVec G) = 0 ∧
        dotProduct G (K_SR.mulVec G) = 0 ∧
        dotProduct G (K_Darcy.mulVec G) = 0) := by sorry
/-- Theorem 2(a) (Global Klinkenberg scaling monotonicity): given a unit-collision system `sys1`,
positive `μ1, p0, c0, vol`, `0 < δ1 ≤ δ2`, a directional source map `Sm : (Fin 3 → ℝ) → Xm`,
and scaled bulk solutions `hsol1` at `δ1` and `hsol2` at `δ2` defining `K1, K2`, proves directly
via rescaling `φ₁ = (δ1 / δ2) • hm2` in Theorem 1(c)(1) that `K2 ⪯ K1`. -/
theorem thm2a_porous_klinkenberg_monotone
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys1 : ParityKineticSystem Xp Xm Hb)
    (μ1 p0 c0 vol : ℝ) (hμ : 0 < μ1) (hp0 : 0 < p0) (hc0 : 0 < c0) (hvol : 0 < vol)
    (δ1 δ2 : ℝ) (hδ1 : 0 < δ1) (hδ12 : δ1 ≤ δ2)
    (Sm : (Fin 3 → ℝ) → Xm) (K1 K2 : Matrix (Fin 3) (Fin 3) ℝ)
    (hsol1 : ∀ G : Fin 3 → ℝ, ∃ (hp1 : Xp) (hm1 : Xm),
      sys1.IsScaledBulkSolution δ1 (Sm G) hp1 hm1 ∧
      dotProduct G (K1.mulVec G) = (μ1 * p0 * c0 / (vol * δ1)) * sys1.ipM hm1 (Sm G))
    (hsol2 : ∀ G : Fin 3 → ℝ, ∃ (hp2 : Xp) (hm2 : Xm),
      sys1.IsScaledBulkSolution δ2 (Sm G) hp2 hm2 ∧
      dotProduct G (K2.mulVec G) = (μ1 * p0 * c0 / (vol * δ2)) * sys1.ipM hm2 (Sm G)) :
    LoewnerLe3 K2 K1 := by sorry
/-- Theorem 2(b) (Two-sided Kramers viscous slip bracket, Eqs. (5.4)–(5.5)): for `0 < α ≤ 1`,
given finite-`δ` bounds `hlo, hhi` on `G_P : ℝ → ℝ` for all `δ > 0` and continuum limit
`G_P δ - δ / 4 → σ_P`, proves `(√π / 2)((2 - α)/α) ≤ σ_P ≤ √2 B_norm ((2 - α)/α)`, specializing
via proved `⟨ξ₀ ξ₂, ξ₀ ξ₂⟩_{H_+} = √(2/π)` to `(2 / √π)((2 - α)/α)`. -/
theorem thm2b_kramers_slip_bracket
    (G_P : ℝ → ℝ) (α σ_P B_norm C : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlo : ∀ δ : ℝ, 0 < δ → δ / 4 + (Real.sqrt Real.pi / 2) * ((2 - α) / α) ≤ G_P δ)
    (hhi : ∀ δ : ℝ, 0 < δ → G_P δ ≤ δ / 4 + Real.sqrt 2 * B_norm * ((2 - α) / α) + C / δ)
    (hlim : Tendsto (fun δ : ℝ => G_P δ - δ / 4) atTop (𝓝 σ_P)) :
    ((Real.sqrt Real.pi / 2) * ((2 - α) / α) ≤ σ_P ∧
     σ_P ≤ Real.sqrt 2 * B_norm * ((2 - α) / α)) ∧
    (B_norm = halfRangeInner (fun ξ => ξ 0 * ξ 2) (fun ξ => ξ 0 * ξ 2) →
      σ_P ≤ (2 / Real.sqrt Real.pi) * ((2 - α) / α)) := by sorry
/-- Theorem 2(c) (Pointwise-optimal radial-weight Cauchy–Schwarz minimization, Eq. (5.6)): for
`0 < A`, `0 ≤ B`, `0 < C`, and any `w : ℝ → ℝ` obeying integrability `hint_inv, hint_w, hint_norm`
and normalization `hnorm`, proves `0 < I`, the lower bound `4 / I ≤ ∫ (A + B u + C u²) w(u)² ...`,
and exact normalization and attainment `= 4 / I` at `w*(u) = (2 / I) / (A + B u + C u²)`. -/
theorem thm2c_duct_radial_weight_opt
    (A B C : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) (w : ℝ → ℝ)
    (hint_inv : IntegrableOn
      (fun u : ℝ => (u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (A + B * u + C * u ^ 2)) (Set.Ioi 0))
    (hint_w : IntegrableOn
      (fun u : ℝ => (A + B * u + C * u ^ 2) * (w u) ^ 2 * u ^ 3 * Real.exp (-(u ^ 2) / 2))
      (Set.Ioi 0))
    (hint_norm : IntegrableOn
      (fun u : ℝ => w u * u ^ 3 * Real.exp (-(u ^ 2) / 2)) (Set.Ioi 0))
    (hnorm : ∫ u in Set.Ioi (0 : ℝ), w u * u ^ 3 * Real.exp (-(u ^ 2) / 2) = 2) :
    let I := ∫ u in Set.Ioi (0 : ℝ),
      (u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (A + B * u + C * u ^ 2)
    let wStar : ℝ → ℝ := fun u => (2 / I) / (A + B * u + C * u ^ 2)
    0 < I ∧
    4 / I ≤ ∫ u in Set.Ioi (0 : ℝ),
      (A + B * u + C * u ^ 2) * (w u) ^ 2 * u ^ 3 * Real.exp (-(u ^ 2) / 2) ∧
    (∫ u in Set.Ioi (0 : ℝ), wStar u * u ^ 3 * Real.exp (-(u ^ 2) / 2)) = 2 ∧
    (∫ u in Set.Ioi (0 : ℝ),
      (A + B * u + C * u ^ 2) * (wStar u) ^ 2 * u ^ 3 * Real.exp (-(u ^ 2) / 2)) = 4 / I := by sorry
/-- Theorem 2(c) (Certified 1909 BGK circular-pipe Knudsen minimum, Eqs. (5.9)–(5.10)):
unconditionally proves `pipeUpperBound (1 / 4) 1 < 1.394884 < 1.504505 < pipeFM 1`, relative
depth `> 7.28%`, and exact free-molecular limit `pipeUpperBound δ α → pipeFM α` (`δ → 0⁺`) for
all `α ∈ (0, 1]`; and given `G_P : ℝ → ℝ` satisfying `hlsc, husc, hlo, hhi, hlim`, proves
`ContinuousOn G_P (Ioi 0)` and attainment of a global interior minimum `δ_min ∈ (0, ∞)` with
`G_P δ_min < 1.394884` and depth `> 7.28%`. -/
theorem thm2c_knudsen_minimum_1909
    (G_P : ℝ → ℝ)
    (hlsc : LowerSemicontinuousOn G_P (Set.Ioi (0 : ℝ)))
    (husc : UpperSemicontinuousOn G_P (Set.Ioi (0 : ℝ)))
    (hlo : ∀ δ : ℝ, 0 < δ → δ / 4 + Real.sqrt Real.pi / 2 ≤ G_P δ)
    (hhi : ∀ δ : ℝ, 0 < δ → G_P δ ≤ pipeUpperBound δ 1)
    (hlim : Tendsto G_P (𝓝[>] (0 : ℝ)) (𝓝 (pipeFM 1))) :
    (∀ α : ℝ, 0 < α → α ≤ 1 →
      Tendsto (fun δ : ℝ => pipeUpperBound δ α) (𝓝[>] (0 : ℝ)) (𝓝 (pipeFM α))) ∧
    pipeUpperBound (1 / 4) 1 < (1.394884 : ℝ) ∧
    (0.0728 : ℝ) < (pipeFM 1 - pipeUpperBound (1 / 4) 1) / pipeFM 1 ∧
    ContinuousOn G_P (Set.Ioi (0 : ℝ)) ∧
    G_P (1 / 4) < (1.394884 : ℝ) ∧
    (1.394884 : ℝ) < (1.504505 : ℝ) ∧
    (1.504505 : ℝ) < pipeFM 1 ∧
    ∃ δ_min ∈ Set.Ioi (0 : ℝ),
      (∀ δ ∈ Set.Ioi (0 : ℝ), G_P δ_min ≤ G_P δ) ∧
      G_P δ_min < (1.394884 : ℝ) ∧
      (0.0728 : ℝ) < (pipeFM 1 - G_P δ_min) / pipeFM 1 := by sorry
/-- Theorem 3(a) (Stokes–Maxwell-slip drag upper bound, Eq. (6.1)): for `sys`, positive
`p0, c0, U`, a wall-odd drag solution `(hp, hm)` with `hFD`, admissible Stokes–Robin trial `φ_SR`
(`hSR_val`), no-slip trial `φ_St` (`hSt_val`), and variational minimality `hSR_min`, proves
`FD ≤ F_SR ≤ F_St`. -/
theorem thm3a_drag_stokes_robin_upper_bound
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (p0 c0 U FD F_SR F_St : ℝ) (hp0 : 0 < p0) (hc0 : 0 < c0) (hU : 0 < U)
    (uw_xi : Hb) (hp : Xp) (hm : Xm) (hsol : sys.IsSolution 0 0 uw_xi 0 hp hm)
    (hFD : -2 * ⟪uw_xi, sys.trP hp⟫ = FD * U / (p0 * c0))
    (φ_SR φ_St : Xm) (hadm_SR : sys.AdmissibleOdd uw_xi φ_SR)
    (hSR_val : sys.Eminus uw_xi φ_SR = F_SR * U / (p0 * c0))
    (hSt_val : sys.Eminus uw_xi φ_St = F_St * U / (p0 * c0))
    (hSR_min : sys.Eminus uw_xi φ_SR ≤ sys.Eminus uw_xi φ_St) :
    FD ≤ F_SR ∧ F_SR ≤ F_St := by sorry
/-- Theorem 3(a) (Basset 1888 sphere slip identity, Eq. (6.2)): for positive `μ, R, c0, p0` and
`0 < α ≤ 1`, proves the exact identity linking Basset's `ℓ_M(α) / R` formula to `Kn_S = ℓ_S / R`. -/
theorem thm3a_drag_basset_sphere_identity
    (μ R U α c0 p0 : ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1) (hc0 : 0 < c0) (hp0 : 0 < p0) :
    let KnS := ellS μ c0 p0 / R
    6 * Real.pi * μ * R * U * ((1 + 2 * ellM α μ c0 p0 / R) / (1 + 3 * ellM α μ c0 p0 / R)) =
      6 * Real.pi * μ * R * U *
        ((1 + Real.sqrt Real.pi * ((2 - α) / α) * KnS) /
         (1 + (3 * Real.sqrt Real.pi / 2) * ((2 - α) / α) * KnS)) := by sorry
/-- Theorem 3(a) (Bounded-enclosure power upper bound, Eq. (6.3)): for `sys`, positive `p0, c0`,
a wall-odd solution `(hp, hm)` with total power `P_kin` (`hPkin`), admissible Stokes–Robin trial
`φ_SR` (`hPSR`), no-slip trial `φ_St` (`hPSt`), and minimality `hSR_min`, proves
`P_kin ≤ P_SR ≤ P_St`. -/
theorem thm3a_drag_enclosure_power_upper_bound
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb) (p0 c0 P_kin P_SR P_St : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0)
    (uw_xi : Hb) (hp : Xp) (hm : Xm) (hsol : sys.IsSolution 0 0 uw_xi 0 hp hm)
    (hPkin : -2 * ⟪uw_xi, sys.trP hp⟫ = P_kin / (p0 * c0))
    (φ_SR φ_St : Xm) (hadm_SR : sys.AdmissibleOdd uw_xi φ_SR)
    (hPSR : sys.Eminus uw_xi φ_SR = P_SR / (p0 * c0))
    (hPSt : sys.Eminus uw_xi φ_St = P_St / (p0 * c0))
    (hSR_min : sys.Eminus uw_xi φ_SR ≤ sys.Eminus uw_xi φ_St) :
    P_kin ≤ P_SR ∧ P_SR ≤ P_St := by sorry
/-- Theorem 3(b) (Epstein weight operator `W_κ(K̃)` theory in Eq. (6.4)): for any
`S : ScatteringData Hb`, proves `W_1(K̃) = 1 + K̃`, and for every `κ ≥ 1`, `W_κ(K̃)(P0 x) = 2κ P0 x`,
`⟪v, W_κ(K̃) v⟫ ≤ κ ⟪v, (1 + K̃) v⟫`, and that `⟪v, W_κ(K̃) v⟫` is the exact attained minimum of
`(κ / 2) ‖c‖² + (1 / 2) ⟪c + 2 v, M (c + 2 v)⟫` over all `c` obeying `P0 (c + 2 v) = 0`. -/
theorem thm3b_epstein_weight_operator
    {Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (S : ScatteringData Hb) :
    S.epsteinWeightOp 1 = 1 + S.K ∧
    (∀ (κ : ℝ), 1 ≤ κ → ∀ x : Hb, S.epsteinWeightOp κ (S.P0 x) = (2 * κ) • S.P0 x) ∧
    (∀ (κ : ℝ), 1 ≤ κ → ∀ v : Hb, ⟪v, S.epsteinWeightOp κ v⟫ ≤ κ * ⟪v, (1 + S.K) v⟫) ∧
    (∀ (κ : ℝ), 1 ≤ κ → ∀ v : Hb,
      (∀ c : Hb, S.P0 (c + (2 : ℝ) • v) = 0 →
        ⟪v, S.epsteinWeightOp κ v⟫ ≤
          (κ / 2) * ‖c‖ ^ 2 + (1 / 2) * ⟪c + (2 : ℝ) • v, S.cayleyOp (c + (2 : ℝ) • v)⟫) ∧
      (∃ c : Hb, S.P0 (c + (2 : ℝ) • v) = 0 ∧
        ⟪v, S.epsteinWeightOp κ v⟫ =
          (κ / 2) * ‖c‖ ^ 2 + (1 / 2) * ⟪c + (2 : ℝ) • v, S.cayleyOp (c + (2 : ℝ) • v)⟫)) := by sorry
/-- Theorem 3(b) (Epstein 1924 sphere drag constant from proved half-range moments): for `0 < c0`
and any `p0, R, U, α`, evaluates the normal and tangential half-range moment combination
identically to `(4/3) π R² (1 + (π/8) α) ρ₀ c̄ U`. -/
theorem thm3b_drag_epstein_sphere_constant
    (p0 c0 R U α : ℝ) (hc0 : 0 < c0) :
    let normalTerm := (2 - α) * halfRangeInner (fun ξ => ξ 0) (fun ξ => ξ 0) +
      α * Real.sqrt (2 * Real.pi) * (halfRangeInner (fun _ => 1) (fun ξ => ξ 0)) ^ 2
    let tangTerm := α * halfRangeInner (fun ξ => ξ 1) (fun ξ => ξ 1)
    let rho0 := p0 / c0 ^ 2
    let cbar := Real.sqrt (8 / Real.pi) * c0
    (p0 / c0) * U * ((4 * Real.pi * R ^ 2 / 3) * normalTerm +
      (8 * Real.pi * R ^ 2 / 3) * tangTerm) =
      (4 / 3 : ℝ) * Real.pi * R ^ 2 * (1 + (Real.pi / 8) * α) * rho0 * cbar * U := by sorry
/-- Theorem 3(b) (Minkowski + Hodge `O(Kn_S^(-1/2))` remainder algebra, Eq. (6.4)): given
`0 < p0, c0, U`, `0 ≤ F_Ep, C_H, Q_ray, Q_Hodge`, `1 ≤ κL`, `1 ≤ KnS`, and the Minkowski, ray,
and exterior Hodge bounds `hMink, hray_le, hHodge_le`, deduces the `O(Kn_S^(-1/2))` ceiling. -/
theorem thm3b_drag_epstein_asymptotic_upper_bound
    (p0 c0 U FD Q_ray Q_Hodge F_Ep κL C_H KnS : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hU : 0 < U)
    (hFEp : 0 ≤ F_Ep) (hκL : 1 ≤ κL) (hCH : 0 ≤ C_H) (hKnS : 1 ≤ KnS)
    (hQray_nn : 0 ≤ Q_ray) (hQH_nn : 0 ≤ Q_Hodge)
    (hMink : FD * U / (p0 * c0) ≤ (Real.sqrt Q_ray + Real.sqrt Q_Hodge) ^ 2)
    (hray_le : Q_ray ≤ κL * (F_Ep * U / (p0 * c0)))
    (hHodge_le : Q_Hodge ≤ C_H * KnS⁻¹ * (F_Ep * U / (p0 * c0))) :
    FD * U ≤ (p0 * c0) * Q_ray +
      (2 * Real.sqrt (κL * C_H) + C_H) * (Real.sqrt KnS)⁻¹ * (F_Ep * U) := by sorry
/-- Theorem 3(c) (Abstract stress-balanced compliance bound, Eq. (6.5)): for `sys`, positive
`p0, c0, U, FD`, wall-odd solution `(hp, hm)` with `hFD_eq`, and unit-force stress trial `ψ0`
with `hadm`, `hunit_force`, and `0 < E₊[ψ0; 0, 0]`, proves `U / FD ≤ (c0 / p0) * E₊[ψ0; 0, 0]`. -/
theorem thm3c_drag_stress_lower_bound
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (p0 c0 U FD : ℝ) (hp0 : 0 < p0) (hc0 : 0 < c0) (hU : 0 < U) (hFD : 0 < FD)
    (uw_xi : Hb) (hp : Xp) (hm : Xm) (hsol : sys.IsSolution 0 0 uw_xi 0 hp hm)
    (hFD_eq : -2 * ⟪uw_xi, sys.trP hp⟫ = FD * U / (p0 * c0))
    (ψ0 : Xp) (hadm : ∀ lam : ℝ, sys.AdmissibleEven 0 (lam • ψ0))
    (hunit_force : -2 * ⟪uw_xi, sys.trP ψ0⟫ = U / c0) (hEpos : 0 < sys.Eplus 0 0 ψ0) :
    U / FD ≤ (c0 / p0) * sys.Eplus 0 0 ψ0 := by sorry
/-- Theorem 3(c) (Closed-form Millikan–Cunningham sphere drag lower bound, Eqs. (6.6)–(6.7)):
for positive `p0, c0, U, R, μ, μ1, ΛL, lamL, ν1, ν0, mγ, FD`, `0 < α ≤ 1`, dual coercivity bound
`hdual`, and evaluated sphere compliance bound `hcomp`, proves Eq. (6.7) (and BGK Eq. (6.6) when
`μ1 = μ`, `ΛL = lamL`, `ν1 = ν0`, `mγ = 1`). -/
theorem thm3c_drag_sphere_millikan_lower_bound
    (p0 c0 U R μ μ1 α ΛL lamL ν1 ν0 mγ FD : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hU : 0 < U) (hR : 0 < R)
    (hμ : 0 < μ) (hμ1 : 0 < μ1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hΛ : 0 < ΛL) (hlam : 0 < lamL) (hν1 : 0 < ν1) (hν0 : 0 < ν0) (hmγ : 0 < mγ) (hFD : 0 < FD)
    (hdual : mγ / (ΛL * ν1) ≤ μ * c0 / p0)
    (hcomp : U / FD ≤
      1 / (6 * Real.pi * μ1 * R) +
      (c0 / p0) * (Real.sqrt 2 / (3 * Real.pi * Real.sqrt Real.pi * R ^ 2)) * ((2 - α) / α) +
      (c0 / p0) * (1 / (lamL * ν0)) * (5 / (3 * Real.pi * R ^ 3))) :
    let KnS := ellS μ c0 p0 / R
    6 * Real.pi * μ1 * R * U /
      (1 + (2 / Real.sqrt Real.pi) * ((2 - α) / α) * (μ1 / μ) * KnS +
        5 * (μ1 / μ) * (ΛL * ν1 / (lamL * ν0 * mγ)) * KnS ^ 2) ≤ FD := by sorry
/-- Theorem 4(a) (Smoluchowski–Maxwell Robin–Fourier upper bound, Eq. (7.2)): for `sys`, positive
`p0, c0, T0`, `ΔT ≠ 0`, wall-even solution `(hp, hm)` with `hQH`, admissible Fourier–Robin trial
`ψ_FR` (`hFR_val`), Dirichlet trial `ψ_Dir` (`hDir_val`), and minimality `hFR_min`, proves
`QH ≤ Q_FR ≤ κ * Ccap`. -/
theorem thm4a_heat_fourier_robin_upper_bound
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (p0 c0 T0 ΔT κ QH Q_FR Ccap : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hT0 : 0 < T0) (hΔT : ΔT ≠ 0)
    (τw_eT : Hb) (hp : Xp) (hm : Xm) (hsol : sys.IsSolution 0 0 0 τw_eT hp hm)
    (hQH : -2 * ⟪τw_eT, sys.trM hm⟫ = ΔT ^ 2 / (p0 * c0 * T0) * QH)
    (ψ_FR ψ_Dir : Xp) (hadm_FR : sys.AdmissibleEven 0 ψ_FR)
    (hFR_val : sys.Eplus 0 τw_eT ψ_FR = ΔT ^ 2 / (p0 * c0 * T0) * Q_FR)
    (hDir_val : sys.Eplus 0 τw_eT ψ_Dir = ΔT ^ 2 / (p0 * c0 * T0) * (κ * Ccap))
    (hFR_min : sys.Eplus 0 τw_eT ψ_FR ≤ sys.Eplus 0 τw_eT ψ_Dir) :
    QH ≤ Q_FR ∧ Q_FR ≤ κ * Ccap := by sorry
/-- Theorem 4(a) (Parallel-plate exact continuum and free-molecular limits, Eq. (7.3)): for
positive `p0, c0, T0, κref, A, d`, `0 < α ≤ 1`, `0 ≤ cFM`, and any `QH : ℝ → ℝ` obeying the
assumed upper and lower plate bounds `hub, hfm_lo, hcont_lo`, proves both endpoint limits (7.3). -/
theorem thm4a_heat_parallel_plate_endpoints
    (p0 c0 T0 κref A d α cFM : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hT0 : 0 < T0) (hκ : 0 < κref)
    (hA : 0 < A) (hd : 0 < d) (hα0 : 0 < α) (hα1 : α ≤ 1) (hcFM : 0 ≤ cFM)
    (QH : ℝ → ℝ)
    (hub : ∀ δ : ℝ, 0 < δ →
      QH δ ≤ A * (d * δ / κref + (T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α))⁻¹)
    (hfm_lo : ∀ δ : ℝ, 0 < δ →
      A * ((T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α) +
        (T0 / (p0 * c0)) * (Real.pi / 8) * d * δ * cFM)⁻¹ ≤ QH δ)
    (hcont_lo : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ →
      (1 - ε) / (1 + B / δ) ≤ QH δ / (A * (κref / δ) / d)) :
    Tendsto (fun δ : ℝ => QH δ / (A * (κref / δ) / d)) atTop (𝓝 1) ∧
    Tendsto QH (𝓝[>] (0 : ℝ))
      (𝓝 (A * (p0 * c0 / T0) * Real.sqrt (2 / Real.pi) * (α / (2 - α)))) := by sorry
/-- Theorem 4(a) (Conditional Smoluchowski temperature-jump floor, Eq. (7.4)): for positive
`p0, c0, T0, μ, κ, A`, `0 < α ≤ 1`, positive `QH d` obeying the Robin–Fourier upper bound `hub`
and continuum asymptotic expansion `hlim`, proves `(5 √π / (8 Pr))((2 - α)/α) ≤ ζT / ℓ_S` via
proved `⟨e_T, e_T⟩_{H_+} = √(2/π)`. -/
theorem thm4a_heat_smoluchowski_floor
    (p0 c0 T0 μ κ α ζT : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hT0 : 0 < T0) (hμ : 0 < μ) (hκ : 0 < κ)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (QH : ℝ → ℝ) (A : ℝ) (hA : 0 < A) (hQH_pos : ∀ d : ℝ, 0 < d → 0 < QH d)
    (hub : ∀ d : ℝ, 0 < d →
      QH d ≤ A * (d / κ + (T0 / (p0 * c0)) *
        (halfRangeInner eT eT)⁻¹ * ((2 - α) / α))⁻¹)
    (hlim : Tendsto (fun d : ℝ => A / QH d - d / κ) atTop (𝓝 (2 * ζT / κ))) :
    (5 * Real.sqrt Real.pi / (8 * prandtl c0 T0 μ κ)) * ((2 - α) / α) ≤
      ζT / ellS μ c0 p0 := by sorry
/-- Theorem 4(b) (Abstract divergence-free heat-flux lower bound, Eq. (7.5)): for `sys`, positive
`p0, c0, T0, QH`, `ΔT ≠ 0`, wall-even solution `(hp, hm)` with `hQH_eq`, and unit-flux odd trial
`φ0` with `hadm`, `hunit_flux`, and `0 < E₋[φ0; 0]`, proves `1 / QH ≤ (T0 / (p0 * c0)) * E₋[φ0; 0]`. -/
theorem thm4b_heat_divfree_lower_bound
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (p0 c0 T0 ΔT QH : ℝ) (hp0 : 0 < p0) (hc0 : 0 < c0) (hT0 : 0 < T0) (hΔT : ΔT ≠ 0) (hQH : 0 < QH)
    (τw_eT : Hb) (hp : Xp) (hm : Xm) (hsol : sys.IsSolution 0 0 0 τw_eT hp hm)
    (hQH_eq : -2 * ⟪τw_eT, sys.trM hm⟫ = ΔT ^ 2 / (p0 * c0 * T0) * QH)
    (φ0 : Xm) (hadm : ∀ lam : ℝ, sys.AdmissibleOdd 0 (lam • φ0))
    (hunit_flux : -2 * ⟪τw_eT, sys.trM φ0⟫ = ΔT / T0) (hEpos : 0 < sys.Eminus 0 φ0) :
    1 / QH ≤ (T0 / (p0 * c0)) * sys.Eminus 0 φ0 := by sorry
/-- Theorem 4(b) (Two-mode BGK parallel-plate Gram exactness Eq. (D.1) and certified formula gap
at `α = 1, δ = 1`): proves unconditionally that `plateBulkGram`, `plateBdryGram`, and `plateWorkVec`
equal the exact 3D Gaussian and half-range velocity integrals, and that
`(plateUpperBGK 1 1 - plateTwoModeLower 1 1) / plateUpperBGK 1 1 < 0.1005` (`10.05%`) and
`plateUpperBGK 1 1 / plateTwoModeLower 1 1 - 1 < 0.1117` (`11.17%`). -/
theorem thm4b_heat_parallel_plate_twomode_gap :
    (plateBulkGram.a = velInner (fun ξ => ξ 0 * E5 ξ) (fun ξ => ξ 0 * E5 ξ) ∧
     plateBulkGram.b = velInner (fun ξ => ξ 0 * E5 ξ)
       (fun ξ => (if 0 < ξ 0 then (1 : ℝ) else -1) * eT ξ) ∧
     plateBulkGram.d = velInner
       (fun ξ => (if 0 < ξ 0 then (1 : ℝ) else -1) * eT ξ)
       (fun ξ => (if 0 < ξ 0 then (1 : ℝ) else -1) * eT ξ) ∧
     plateBdryGram.a = halfRangeInner (fun ξ => ξ 0 * E5 ξ) (fun ξ => ξ 0 * E5 ξ) ∧
     plateBdryGram.b = halfRangeInner eT (fun ξ => ξ 0 * E5 ξ) ∧
     plateBdryGram.d = halfRangeInner eT eT ∧
     plateWorkVec.1 = halfRangeInner eT (fun ξ => ξ 0 * E5 ξ) ∧
     plateWorkVec.2 = halfRangeInner eT eT) ∧
    (0 < plateTwoModeLower 1 1 ∧
     0 < plateUpperBGK 1 1 ∧
     (plateUpperBGK 1 1 - plateTwoModeLower 1 1) / plateUpperBGK 1 1 < (0.1005 : ℝ) ∧
     plateUpperBGK 1 1 / plateTwoModeLower 1 1 - 1 < (0.1117 : ℝ)) := by sorry
/-- Theorem 4(b) (3D concentric-spheres resistance enclosure Eq. (7.6) and ES-BGK curvature factor):
for positive `p0, c0, T0, κ, R1, QH`, `R1 < R2`, `0 < α1, α2 ≤ 1`, `0 < Pr ≤ 1`, and assumed
Robin–Fourier and divergence-free bounds `hFR, hdiv`, proves Eq. (7.6) with curvature constant
`36 / (125 π)` and derives `stressProjSq = ⟨Q_sph, P_sph⟩² / ⟨Q_sph, Q_sph⟩ = 12` and ES-BGK
factor `((⟨P_sph, P_sph⟩ - stressProjSq) + Pr * stressProjSq) / ⟨P_sph, P_sph⟩ = (7 + 2 Pr)/9 ≤ 1`
directly from proved 3D Gaussian moments. -/
theorem thm4b_heat_concentric_spheres_enclosure
    (p0 c0 T0 κ R1 R2 α1 α2 Pr QH : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hT0 : 0 < T0) (hκ : 0 < κ)
    (hR1 : 0 < R1) (hR12 : R1 < R2) (hα1 : 0 < α1) (hα1' : α1 ≤ 1)
    (hα2 : 0 < α2) (hα2' : α2 ≤ 1) (hPr0 : 0 < Pr) (hPr1 : Pr ≤ 1) (hQH : 0 < QH)
    (hFR : QH ≤ (1 / (4 * Real.pi * κ) * (1 / R1 - 1 / R2) +
      (T0 / (4 * Real.pi * p0 * c0)) * Real.sqrt (Real.pi / 2) *
        ((2 - α1) / (2 * α1 * R1 ^ 2) + (2 - α2) / (2 * α2 * R2 ^ 2)))⁻¹)
    (hdiv : 1 / QH ≤
      1 / (4 * Real.pi * κ) * (1 / R1 - 1 / R2) +
      (T0 / (4 * Real.pi * p0 * c0)) * (26 * Real.sqrt 2 / (25 * Real.sqrt Real.pi)) *
        ((2 - α1) / (α1 * R1 ^ 2) + (2 - α2) / (α2 * R2 ^ 2)) +
      (4 * T0 / (25 * p0 * c0)) * (2 * κ * T0 / (5 * p0 * c0)) *
        (velInner Psph Psph / (4 * Real.pi) ^ 2) *
        (∫ r in R1..R2, 4 * Real.pi / r ^ 4)) :
    let stressProjSq := (velInner Qsph Psph) ^ 2 / velInner Qsph Qsph
    1 / (4 * Real.pi * κ) * (1 / R1 - 1 / R2) +
      (T0 / (4 * Real.pi * p0 * c0)) * Real.sqrt (Real.pi / 2) *
        ((2 - α1) / (2 * α1 * R1 ^ 2) + (2 - α2) / (2 * α2 * R2 ^ 2)) ≤ 1 / QH ∧
    1 / QH ≤
      1 / (4 * Real.pi * κ) * (1 / R1 - 1 / R2) +
      (T0 / (4 * Real.pi * p0 * c0)) * (26 * Real.sqrt 2 / (25 * Real.sqrt Real.pi)) *
        ((2 - α1) / (α1 * R1 ^ 2) + (2 - α2) / (α2 * R2 ^ 2)) +
      (36 * κ * T0 ^ 2 / (125 * Real.pi * p0 ^ 2 * c0 ^ 2)) *
        (1 / R1 ^ 3 - 1 / R2 ^ 3) ∧
    stressProjSq = 12 ∧
    ((velInner Psph Psph - stressProjSq) + Pr * stressProjSq) / velInner Psph Psph =
      (7 + 2 * Pr) / 9 ∧
    (7 + 2 * Pr) / 9 ≤ 1 := by sorry
/-- Theorem 5(a) (Onsager reciprocity and 2×2 Loewner-order matrix sandwich, Eq. (8.1)): for any
`sys`, basis solutions `(hpP, hmP)` and `(hpT, hmT)` for `SP, ST`, admissible odd trials `φP, φT`
with positive-definite Gram matrix `Gm`, and admissible even trials `ψP, ψT` with Gram matrix `Gp`,
proves `⟨SP, hmT⟩ = ⟨hmP, ST⟩`, `Llow ⪯ L ⪯ Gp`, and `Llow.PosDef → L.PosDef`. -/
theorem thm5a_onsager_loewner_sandwich
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (SP ST : Xm) (hpP hpT : Xp) (hmP hmT : Xm)
    (hsolP : sys.IsSolution 0 SP 0 0 hpP hmP) (hsolT : sys.IsSolution 0 ST 0 0 hpT hmT)
    (φP φT : Xm) (hadmφP : sys.AdmissibleOdd 0 φP) (hadmφT : sys.AdmissibleOdd 0 φT)
    (ψP ψT : Xp) (hadmψP : sys.AdmissibleEven SP ψP) (hadmψT : sys.AdmissibleEven ST ψT)
    (hGm_pd : (Sym2x2.mk (sys.EminusBilin φP φP) (sys.EminusBilin φP φT)
      (sys.EminusBilin φT φT)).PosDef) :
    let L : Sym2x2 := ⟨sys.ipM hmP SP, sys.ipM hmP ST, sys.ipM hmT ST⟩
    let Gm : Sym2x2 := ⟨sys.EminusBilin φP φP, sys.EminusBilin φP φT, sys.EminusBilin φT φT⟩
    let Gp : Sym2x2 :=
      ⟨sys.EplusBilin SP SP ψP ψP, sys.EplusBilin SP ST ψP ψT, sys.EplusBilin ST ST ψT ψT⟩
    let Llow : Sym2x2 :=
      Sym2x2.congruenceInv (sys.ipM SP φP) (sys.ipM SP φT) (sys.ipM ST φP) (sys.ipM ST φT) Gm
    sys.ipM SP hmT = sys.ipM hmP ST ∧ Llow.le L ∧ L.le Gp ∧ (Llow.PosDef → L.PosDef) := by sorry
/-- Theorem 5(a) (2×2 Weyl determinant monotonicity and all four Schur-complement / Loewner-elliptope
ceilings, Eq. (8.2)): whenever `0 ≺ L_low ⪯ L ⪯ L_high`, proves `L_low.det ≤ L.det`, strict
positivity of `L`, and all four explicit bounds of Eq. (8.2). -/
theorem thm5a_onsager_schur_elliptope_ceilings
    (L_low L L_high : Sym2x2)
    (hlow : L_low.PosDef) (hle1 : L_low.le L) (hle2 : L.le L_high) :
    (L_low.det ≤ L.det ∧ 0 < L.a ∧ 0 < L.d ∧ 0 < L.det) ∧
    (L.b / L.a) ^ 2 ≤ L_high.d / L_low.a - L_low.det / L_high.a ^ 2 ∧
    L.b ^ 2 / (L.a * L.d) ≤ 1 - L_low.det / (L_high.a * L_high.d) ∧
    (L.b - L_low.b) ^ 2 ≤ (L_high.a - L_low.a) * (L_high.d - L_low.d) ∧
    (L_high.b - L.b) ^ 2 ≤ (L_high.a - L_low.a) * (L_high.d - L_low.d) := by sorry
/-- Theorem 5(b)(i)–(ii) (Takata–Cayley reciprocity Eq. (8.3), strict dissipation orthogonality,
and universal Crookes force and terminal-speed ceilings Eqs. (8.4)–(8.5)): for any `sys`, positive
`p0, c0, FD`, drag solution `(hpD, hmD)` with `hdrag_norm`, and radiometric solution `(hpR, hmR)`,
proves Eq. (8.3), orthogonality, and both ceilings (8.4)–(8.5). -/
theorem thm5b_crookes_reciprocity_and_ceilings
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (p0 c0 FD : ℝ) (hp0 : 0 < p0) (hc0 : 0 < c0) (hFD : 0 < FD)
    (e_xi τw_eT : Hb) (hpD hpR : Xp) (hmD hmR : Xm)
    (hsolD : sys.IsSolution 0 0 e_xi 0 hpD hmD) (hsolR : sys.IsSolution 0 0 0 τw_eT hpR hmR)
    (hdrag_norm : sys.entropyProd e_xi hpD hmD = (c0 / p0) * FD) :
    let Frad_e := p0 * (2 * ⟪e_xi, sys.trP hpR⟫)
    let Dwall := 2 * ⟪τw_eT, sys.scat.cayleyInv τw_eT⟫
    2 * ⟪e_xi, sys.trP hpR⟫ = -2 * ⟪sys.trP hpD, sys.scat.cayleyInv τw_eT⟫ ∧
    sys.ipP hpD (sys.Lp hpR) + sys.ipM hmD (sys.Lm hmR) +
      2 * ⟪sys.trM hmD - e_xi, sys.scat.cayleyOp (sys.trM hmR)⟫ = 0 ∧
    Frad_e ^ 2 ≤ (p0 * c0) * FD * Dwall ∧
    (Frad_e / FD) ^ 2 ≤ ((p0 * c0) / FD) * Dwall := by sorry
/-- Theorem 5(b)(ii) (Anisotropic `3 × 3` drag-tensor velocity ceiling and Maxwell `D_wall` factor
in Eq. (8.6)): for a symmetric tensor `D` with `D U = Frad`, `D v = e`, and directional ceiling
`hdir`, proves `(e · U)² ≤ (p0 c0)(e · v) Dwall`; and for uniform `0 < α ≤ 1`, evaluates
`2 ((α / (2 - α)) ⟨e_T, e_T⟩_{H_+}) = 2 √(2/π) (α / (2 - α))`. -/
theorem thm5b_crookes_anisotropic_and_maxwell
    (p0 c0 Dwall α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (D : Matrix (Fin 3) (Fin 3) ℝ) (U Frad e v : Fin 3 → ℝ)
    (hDsym : D.IsSymm) (hDU : D.mulVec U = Frad) (hDv : D.mulVec v = e)
    (hdir : (dotProduct v Frad) ^ 2 ≤ (p0 * c0) * (dotProduct v (D.mulVec v)) * Dwall) :
    (dotProduct e U) ^ 2 ≤ (p0 * c0) * (dotProduct e v) * Dwall ∧
    2 * ((α / (2 - α)) * halfRangeInner eT eT) = 2 * Real.sqrt (2 / Real.pi) * (α / (2 - α)) := by sorry
/-- Theorem 5(b)(iii) (Temperature-shift sharpening `inf_{T̄}` iff criterion, involution
sufficiency derived from `IsSolution` and Theorem 1(b), and asymmetric-`α` prism formula):
(1) shift invariance of the Takata pairing holds for all `τw_eT, τbar` iff `⟪trP hpD, M⁻¹ eT_K⟫ = 0`;
(2) given drag solution `(hpD, hmD)` for `e_xi` and reflected solution `(hpD_sym, hmD_sym)` for
`-e_xi` with `trP hpD_sym = P (trP hpD)` for a self-adjoint `P` fixing `eT_K` and commuting with
`M⁻¹`, proves `⟪trP hpD, M⁻¹ eT_K⟫ = 0` via homogeneous entropy-production vanishing; and
(3) for `0 < p0, A`, `0 < α1, α2 ≤ 1`, `α1 ≠ α2`, `τ0 ≠ 0`, evaluates the collisionless
asymmetric-prism force formula to `(1/4) p0 A (α2 - α1) τ0 ≠ 0` (via proved `⟨ξ₀, e_T⟩_{H_+} = 1/4`)
while `τbar = τ0` zeroes surface temperature variance. -/
theorem thm5b_crookes_shift_invariance_and_counterexample
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp] [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb) (e_xi eT_K : Hb) (hpD : Xp) (hmD : Xm)
    (hsolD : sys.IsSolution 0 0 e_xi 0 hpD hmD) :
    ((∀ τw_eT : Hb, ∀ τbar : ℝ,
      -2 * ⟪sys.trP hpD, sys.scat.cayleyInv (τw_eT - τbar • eT_K)⟫ =
        -2 * ⟪sys.trP hpD, sys.scat.cayleyInv τw_eT⟫) ↔
      ⟪sys.trP hpD, sys.scat.cayleyInv eT_K⟫ = 0) ∧
    (∀ (P : Hb →L[ℝ] Hb) (hpD_sym : Xp) (hmD_sym : Xm),
      sys.IsSolution 0 0 (-e_xi) 0 hpD_sym hmD_sym →
      sys.trP hpD_sym = P (sys.trP hpD) →
      IsSelfAdjoint P → P eT_K = eT_K →
      P.comp sys.scat.cayleyInv = sys.scat.cayleyInv.comp P →
      ⟪sys.trP hpD, sys.scat.cayleyInv eT_K⟫ = 0) ∧
    (∀ (p0 A α1 α2 τ0 : ℝ), 0 < p0 → 0 < A →
      0 < α1 → α1 ≤ 1 → 0 < α2 → α2 ≤ 1 → α1 ≠ α2 → τ0 ≠ 0 →
      let Frad_e : ℝ :=
        2 * p0 * (A * (-(1 / 2 * α1 * τ0) * halfRangeInner (fun ξ => ξ 0) eT) +
                  A * ((1 / 2 * α2 * τ0) * halfRangeInner (fun ξ => ξ 0) eT))
      Frad_e = (1 / 4 : ℝ) * p0 * A * (α2 - α1) * τ0 ∧
      Frad_e ≠ 0 ∧ (∃ τbar : ℝ, (τ0 - τbar) ^ 2 = 0)) := by sorry

end RarefiedGasSlip

end
