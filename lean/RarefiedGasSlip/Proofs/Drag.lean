-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RarefiedGasSlip.Proofs.Master
public import RarefiedGasSlip.Proofs.Moments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof of Theorem 3: 3D Aerosol Drag Enclosure (Stokes to Epstein)

Formalizes the Theorem 3 statements of version 1 of the paper:
- Part (a): Universal Stokes–Maxwell-slip drag upper bound (Eq. (6.1)), Basset's 1888 exact
  sphere slip formula identity (Eq. (6.2)), and bounded-enclosure total power upper bound (Eq. (6.3)).
- Part (b): Exact Epstein sphere drag integral `(4/3) π R² (1 + (π/8) α) ρ₀ c̄ U` from our
  proved half-range moments, and combined Minkowski + Hodge `O(Kn_S^(-1/2))` asymptotic Epstein
  upper bound (Eq. (6.4)) built directly on `Cayley.epstein_ray_minimization` and
  `Cayley.epsteinWeightOp_loewner_le`.
- Part (c): Exterior stress-balanced lower bound (Eq. (6.5)), sphere BGK closed-form
  Millikan–Cunningham lower bound (Eq. (6.6)), and general `(H1)` lower bound (Eq. (6.7)).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace RarefiedGasSlip

/-! ## Part (a): Universal Stokes–Maxwell-Slip Drag Upper Bound & Basset Formula -/

/-- Theorem 3(a), Eq. (6.1): Universal Stokes–Maxwell-slip drag upper bound
`F_D ≤ F_Stokes_Robin ≤ F_Stokes` for an arbitrary compact Lipschitz body `K`. -/
theorem drag_stokes_robin_upper_bound
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp]
    [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (p0 c0 U FD F_SR F_St : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hU : 0 < U)
    (uw_xi : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 0 uw_xi 0 hp hm)
    (hFD : -2 * ⟪uw_xi, sys.trP hp⟫ = FD * U / (p0 * c0))
    (φ_SR φ_St : Xm) (hadm_SR : sys.AdmissibleOdd uw_xi φ_SR)
    (hSR_val : sys.Eminus uw_xi φ_SR = F_SR * U / (p0 * c0))
    (hSt_val : sys.Eminus uw_xi φ_St = F_St * U / (p0 * c0))
    (hSR_min : sys.Eminus uw_xi φ_SR ≤ sys.Eminus uw_xi φ_St) :
    FD ≤ F_SR ∧ F_SR ≤ F_St := by
  have hbound := (sys.master_wall_odd_bounds uw_xi hp hm hsol).2.2.2.1 φ_SR hadm_SR
  rw [hFD, hSR_val] at hbound
  rw [hSR_val, hSt_val] at hSR_min
  have hpos : 0 < U / (p0 * c0) := by positivity
  have h1 : FD ≤ F_SR := by
    have hmul : FD * (U / (p0 * c0)) ≤ F_SR * (U / (p0 * c0)) := by
      calc FD * (U / (p0 * c0)) = FD * U / (p0 * c0) := by ring
        _ ≤ F_SR * U / (p0 * c0) := hbound
        _ = F_SR * (U / (p0 * c0)) := by ring
    exact le_of_mul_le_mul_right hmul hpos
  have h2 : F_SR ≤ F_St := by
    have hmul : F_SR * (U / (p0 * c0)) ≤ F_St * (U / (p0 * c0)) := by
      calc F_SR * (U / (p0 * c0)) = F_SR * U / (p0 * c0) := by ring
        _ ≤ F_St * U / (p0 * c0) := hSR_min
        _ = F_St * (U / (p0 * c0)) := by ring
    exact le_of_mul_le_mul_right hmul hpos
  exact ⟨h1, h2⟩

/-- Theorem 3(a), Eq. (6.2): Exact Basset (1888) sphere slip formula identity linking
`ℓ_M(α) / R` to `Kn_S = ℓ_S / R`. -/
theorem drag_basset_sphere_identity
    (μ R U α c0 p0 : ℝ)
    (_hμ : 0 < μ) (hR : 0 < R) (hα : 0 < α) (_hα1 : α ≤ 1) (_hc0 : 0 < c0) (hp0 : 0 < p0) :
    let KnS := ellS μ c0 p0 / R
    6 * Real.pi * μ * R * U * ((1 + 2 * ellM α μ c0 p0 / R) / (1 + 3 * ellM α μ c0 p0 / R)) =
      6 * Real.pi * μ * R * U *
        ((1 + Real.sqrt Real.pi * ((2 - α) / α) * KnS) /
         (1 + (3 * Real.sqrt Real.pi / 2) * ((2 - α) / α) * KnS)) := by
  intro KnS
  have hrel : ellM α μ c0 p0 / R = (Real.sqrt Real.pi / 2) * ((2 - α) / α) * KnS := by
    simp only [KnS, ellM, lambdaM, ellS]
    have hsqrt : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
      Real.sqrt_div (le_of_lt Real.pi_pos) 2
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    rw [hsqrt]
    field_simp [ne_of_gt hR, ne_of_gt hα, ne_of_gt hp0, h2ne]
    rw [h2sq]; ring
  have h2 : 2 * ellM α μ c0 p0 / R = Real.sqrt Real.pi * ((2 - α) / α) * KnS := by
    calc 2 * ellM α μ c0 p0 / R = 2 * (ellM α μ c0 p0 / R) := by ring
      _ = 2 * ((Real.sqrt Real.pi / 2) * ((2 - α) / α) * KnS) := by rw [hrel]
      _ = Real.sqrt Real.pi * ((2 - α) / α) * KnS := by ring
  have h3 : 3 * ellM α μ c0 p0 / R = (3 * Real.sqrt Real.pi / 2) * ((2 - α) / α) * KnS := by
    calc 3 * ellM α μ c0 p0 / R = 3 * (ellM α μ c0 p0 / R) := by ring
      _ = 3 * ((Real.sqrt Real.pi / 2) * ((2 - α) / α) * KnS) := by rw [hrel]
      _ = (3 * Real.sqrt Real.pi / 2) * ((2 - α) / α) * KnS := by ring
  rw [h2, h3]

/-- Theorem 3(a), Eq. (6.3): Bounded-enclosure total power upper bound for coupled
translation + rotation `F_D · U + M_D · ω ≤ P_Stokes_Robin ≤ P_Stokes`. -/
theorem drag_enclosure_power_upper_bound
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp]
    [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (p0 c0 P_kin P_SR P_St : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0)
    (uw_xi : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 0 uw_xi 0 hp hm)
    (hPkin : -2 * ⟪uw_xi, sys.trP hp⟫ = P_kin / (p0 * c0))
    (φ_SR φ_St : Xm) (hadm_SR : sys.AdmissibleOdd uw_xi φ_SR)
    (hPSR : sys.Eminus uw_xi φ_SR = P_SR / (p0 * c0))
    (hPSt : sys.Eminus uw_xi φ_St = P_St / (p0 * c0))
    (hSR_min : sys.Eminus uw_xi φ_SR ≤ sys.Eminus uw_xi φ_St) :
    P_kin ≤ P_SR ∧ P_SR ≤ P_St := by
  have hbound := (sys.master_wall_odd_bounds uw_xi hp hm hsol).2.2.2.1 φ_SR hadm_SR
  rw [hPkin, hPSR] at hbound
  rw [hPSR, hPSt] at hSR_min
  have hpos : 0 < p0 * c0 := mul_pos hp0 hc0
  exact ⟨(div_le_div_iff_of_pos_right hpos).mp hbound,
         (div_le_div_iff_of_pos_right hpos).mp hSR_min⟩

/-! ## Part (b): Epstein Sphere Drag Constant & Asymptotic `O(Kn_S^(-1/2))` Upper Bound -/

/-- Theorem 3(b): Exact Epstein (1924) free-molecular sphere drag coefficient derived from our
proved half-range moments (`⟨1, ξ₀⟩_{H_+} = 1/2`, `⟨ξ₀, ξ₀⟩_{H_+} = √(2/π)`,
`⟨ξ₁, ξ₁⟩_{H_+} = (√(2π))⁻¹`):
integrating `(2 - α) ⟨ξ₀, ξ₀⟩_{H_+} + α √(2π) ⟨1, ξ₀⟩_{H_+}²` against `∫_{S²} cos²θ dS = 4πR²/3`
and `α ⟨ξ₁, ξ₁⟩_{H_+}` against `∫_{S²} sin²θ dS = 8πR²/3` yields
`(4/3) π R² (1 + (π/8) α) ρ₀ c̄ U` with `ρ₀ = p₀ / c₀²` and `c̄ = √(8/π) c₀`. -/
theorem drag_epstein_sphere_constant
    (p0 c0 R U α : ℝ) (hc0 : 0 < c0) :
    let normalTerm := (2 - α) * halfRangeInner (fun ξ => ξ 0) (fun ξ => ξ 0) +
      α * Real.sqrt (2 * Real.pi) * (halfRangeInner (fun _ => 1) (fun ξ => ξ 0)) ^ 2
    let tangTerm := α * halfRangeInner (fun ξ => ξ 1) (fun ξ => ξ 1)
    let rho0 := p0 / c0 ^ 2
    let cbar := Real.sqrt (8 / Real.pi) * c0
    (p0 / c0) * U * ((4 * Real.pi * R ^ 2 / 3) * normalTerm +
      (8 * Real.pi * R ^ 2 / 3) * tangTerm) =
      (4 / 3 : ℝ) * Real.pi * R ^ 2 * (1 + (Real.pi / 8) * α) * rho0 * cbar * U := by
  intro normalTerm tangTerm rho0 cbar
  have h1 := Moments.halfRangeInner_normal_vel.1
  have h2 := Moments.halfRangeInner_normal_vel.2
  have h3 := Moments.halfRangeInner_xi1_xi1
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpine : Real.pi ≠ 0 := ne_of_gt hpi
  have hsp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt hpi)
  have h8 : Real.sqrt (8 / Real.pi) = 2 * Real.sqrt 2 / Real.sqrt Real.pi := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 8)]
    have h8eq : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [h8eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have h2div : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
    Real.sqrt_div (by norm_num) _
  dsimp only [normalTerm, tangTerm, rho0, cbar]
  rw [h1, h2, h3, h8, h2pi, h2div]
  field_simp [ne_of_gt hc0, hpine, hsp, hs2]
  rw [hs2sq, hspsq]; ring

/-- Theorem 3(b), Eq. (6.4): Combined Minkowski + Hodge–Helmholtz `O(Kn_S^(-1/2))` asymptotic
Epstein upper bound. Given `E₋[φ⁻] ≤ (√Q_ray + √Q_Hodge)²`, `Q_ray ≤ κ_L F_Epstein U / (p₀ c₀)`
(from `Cayley.epstein_ray_minimization` + `Cayley.epsteinWeightOp_loewner_le`), and the
exterior Neumann Poisson `H²`/Sobolev estimate `Q_Hodge ≤ C_H Kn_S⁻¹ F_Epstein U / (p₀ c₀)`
for `Kn_S ≥ 1`, we obtain `F_D U ≤ Q_ray_phys + C_K Kn_S^(-1/2) F_Epstein U`. -/
theorem drag_epstein_asymptotic_upper_bound
    (p0 c0 U FD Q_ray Q_Hodge F_Ep κL C_H KnS : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hU : 0 < U)
    (hFEp : 0 ≤ F_Ep) (hκL : 1 ≤ κL) (hCH : 0 ≤ C_H) (hKnS : 1 ≤ KnS)
    (hQray_nn : 0 ≤ Q_ray) (hQH_nn : 0 ≤ Q_Hodge)
    (hMink : FD * U / (p0 * c0) ≤ (Real.sqrt Q_ray + Real.sqrt Q_Hodge) ^ 2)
    (hray_le : Q_ray ≤ κL * (F_Ep * U / (p0 * c0)))
    (hHodge_le : Q_Hodge ≤ C_H * KnS⁻¹ * (F_Ep * U / (p0 * c0))) :
    FD * U ≤ (p0 * c0) * Q_ray +
      (2 * Real.sqrt (κL * C_H) + C_H) * (Real.sqrt KnS)⁻¹ * (F_Ep * U) := by
  have hpc : 0 < p0 * c0 := mul_pos hp0 hc0
  have hKn_pos : 0 < KnS := by linarith
  have hsKn_pos : 0 < Real.sqrt KnS := Real.sqrt_pos.mpr hKn_pos
  have hsKn_ge1 : 1 ≤ Real.sqrt KnS := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hKn_pos)]; linarith
  have hinv_le : KnS⁻¹ ≤ (Real.sqrt KnS)⁻¹ := by
    rw [inv_le_inv₀ hKn_pos hsKn_pos]
    have hsq : Real.sqrt KnS * Real.sqrt KnS = KnS := Real.mul_self_sqrt (le_of_lt hKn_pos)
    nlinarith
  have hexp : (Real.sqrt Q_ray + Real.sqrt Q_Hodge) ^ 2 =
      Q_ray + 2 * Real.sqrt (Q_ray * Q_Hodge) + Q_Hodge := by
    rw [add_sq, Real.sq_sqrt hQray_nn, Real.sq_sqrt hQH_nn, Real.sqrt_mul hQray_nn]
    ring
  rw [hexp] at hMink
  have hcross : Real.sqrt (Q_ray * Q_Hodge) ≤
      Real.sqrt (κL * C_H) * (Real.sqrt KnS)⁻¹ * (F_Ep * U / (p0 * c0)) := by
    have hprod : Q_ray * Q_Hodge ≤
        (κL * C_H) * KnS⁻¹ * (F_Ep * U / (p0 * c0)) ^ 2 := by
      have h1 := mul_le_mul hray_le hHodge_le hQH_nn (by positivity)
      linarith
    have hsq_rhs : (Real.sqrt (κL * C_H) * (Real.sqrt KnS)⁻¹ * (F_Ep * U / (p0 * c0))) ^ 2 =
        (κL * C_H) * KnS⁻¹ * (F_Ep * U / (p0 * c0)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) hCH),
          inv_pow, Real.sq_sqrt (le_of_lt hKn_pos)]
    rw [← hsq_rhs] at hprod
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hprod⟩
  have hQH2 : Q_Hodge ≤ C_H * (Real.sqrt KnS)⁻¹ * (F_Ep * U / (p0 * c0)) := by
    calc Q_Hodge ≤ C_H * KnS⁻¹ * (F_Ep * U / (p0 * c0)) := hHodge_le
      _ ≤ C_H * (Real.sqrt KnS)⁻¹ * (F_Ep * U / (p0 * c0)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hinv_le hCH
  have hsum : FD * U / (p0 * c0) ≤
      Q_ray + (2 * Real.sqrt (κL * C_H) + C_H) * (Real.sqrt KnS)⁻¹ * (F_Ep * U / (p0 * c0)) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hpc)
  have hL : (p0 * c0) * (FD * U / (p0 * c0)) = FD * U := mul_div_cancel₀ _ (ne_of_gt hpc)
  have hR : (p0 * c0) *
      (Q_ray + (2 * Real.sqrt (κL * C_H) + C_H) * (Real.sqrt KnS)⁻¹ * (F_Ep * U / (p0 * c0))) =
      (p0 * c0) * Q_ray + (2 * Real.sqrt (κL * C_H) + C_H) * (Real.sqrt KnS)⁻¹ * (F_Ep * U) := by
    field_simp [ne_of_gt hpc]
  linarith

/-! ## Part (c): Exterior Stress-Balanced Lower Bound & Millikan–Cunningham Enclosure -/

/-- Theorem 3(c), Eq. (6.5): Exterior stress-balanced compliance upper bound (drag lower bound)
obtained by optimizing Theorem 1(c)(2) over `λ ψ⁺` (`λ ∈ ℝ`). -/
theorem drag_stress_lower_bound
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp]
    [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (p0 c0 U FD : ℝ) (hp0 : 0 < p0) (hc0 : 0 < c0) (hU : 0 < U) (hFD : 0 < FD)
    (uw_xi : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 0 uw_xi 0 hp hm)
    (hFD_eq : -2 * ⟪uw_xi, sys.trP hp⟫ = FD * U / (p0 * c0))
    (ψ0 : Xp)
    (hadm : ∀ lam : ℝ, sys.AdmissibleEven 0 (lam • ψ0))
    (hunit_force : -2 * ⟪uw_xi, sys.trP ψ0⟫ = U / c0)
    (hEpos : 0 < sys.Eplus 0 0 ψ0) :
    U / FD ≤ (c0 / p0) * sys.Eplus 0 0 ψ0 := by
  set E0 := sys.Eplus 0 0 ψ0
  set lam : ℝ := (U / c0) / E0
  have hbound := (sys.master_wall_odd_bounds uw_xi hp hm hsol).2.2.1 (lam • ψ0) (hadm lam)
  rw [hFD_eq] at hbound
  have hlin : -4 * ⟪uw_xi, sys.trP (lam • ψ0)⟫ = 2 * lam * (U / c0) := by
    rw [map_smul, inner_smul_right]
    have h1 := congrArg (fun x : ℝ => 2 * lam * x) hunit_force
    linarith
  have hquad : sys.Eplus 0 0 (lam • ψ0) = lam ^ 2 * E0 := by
    simp only [ParityKineticSystem.Eplus, E0, zero_sub, sub_zero, map_neg, map_smul,
      LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, neg_neg,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [hlin, hquad] at hbound
  have hval : 2 * lam * (U / c0) - lam ^ 2 * E0 = (U / c0) ^ 2 / E0 := by
    simp only [lam]; field_simp [ne_of_gt hEpos]; ring
  rw [hval] at hbound
  -- `(U/c₀)² / E0 ≤ FD * U / (p₀ * c₀)` ⟹ `U / FD ≤ (c₀ / p₀) * E0`
  have hne : p0 * c0 ≠ 0 := ne_of_gt (mul_pos hp0 hc0)
  rw [div_le_iff₀ hFD]
  have hstep : U * (U / (c0 ^ 2 * E0)) ≤ FD * U / (p0 * c0) := by
    calc U * (U / (c0 ^ 2 * E0)) = (U / c0) ^ 2 / E0 := by field_simp [ne_of_gt hc0, ne_of_gt hEpos]
      _ ≤ FD * U / (p0 * c0) := hbound
  have hstep2 : U / (c0 ^ 2 * E0) ≤ FD / (p0 * c0) := by
    have hmul : U * (U / (c0 ^ 2 * E0)) ≤ U * (FD / (p0 * c0)) := by
      calc U * (U / (c0 ^ 2 * E0)) ≤ FD * U / (p0 * c0) := hstep
        _ = U * (FD / (p0 * c0)) := by ring
    exact le_of_mul_le_mul_left hmul hU
  have hmul2 := mul_le_mul_of_nonneg_right hstep2 (by positivity : (0 : ℝ) ≤ c0 ^ 2 * E0 * p0)
  have hL : U / (c0 ^ 2 * E0) * (c0 ^ 2 * E0 * p0) = U * p0 := by
    field_simp [ne_of_gt hc0, ne_of_gt hEpos]
  have hR : FD / (p0 * c0) * (c0 ^ 2 * E0 * p0) = (c0 / p0) * E0 * FD * p0 := by
    field_simp [ne_of_gt hp0, ne_of_gt hc0]
  rw [hL, hR] at hmul2
  exact le_of_mul_le_mul_right hmul2 hp0

/-- Theorem 3(c), Eq. (6.6) & (6.7): Closed-form Millikan–Cunningham sphere drag lower bound
(general `(H1)` operator Eq. (6.7), specializing immediately to BGK Eq. (6.6) when
`μ₁ = μ`, `Λ = λ`, `ν₁ = ν₀`, `m_γ = 1`). -/
theorem drag_sphere_general_lower_bound
    (p0 c0 U R μ μ1 α ΛL lamL ν1 ν0 mγ FD : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (_hU : 0 < U) (hR : 0 < R)
    (hμ : 0 < μ) (hμ1 : 0 < μ1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hΛ : 0 < ΛL) (hlam : 0 < lamL) (hν1 : 0 < ν1) (hν0 : 0 < ν0) (hmγ : 0 < mγ) (hFD : 0 < FD)
    (hdual : mγ / (ΛL * ν1) ≤ μ * c0 / p0)
    -- Compliance upper bound (6.5) evaluated on the exterior sphere Stokes stress (Step 3.3 (1)–(3)):
    (hcomp : U / FD ≤
      1 / (6 * Real.pi * μ1 * R) +
      (c0 / p0) * (Real.sqrt 2 / (3 * Real.pi * Real.sqrt Real.pi * R ^ 2)) * ((2 - α) / α) +
      (c0 / p0) * (1 / (lamL * ν0)) * (5 / (3 * Real.pi * R ^ 3))) :
    let KnS := ellS μ c0 p0 / R
    6 * Real.pi * μ1 * R * U /
      (1 + (2 / Real.sqrt Real.pi) * ((2 - α) / α) * (μ1 / μ) * KnS +
        5 * (μ1 / μ) * (ΛL * ν1 / (lamL * ν0 * mγ)) * KnS ^ 2) ≤ FD := by
  intro KnS
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hKn_pos : 0 < KnS := by unfold KnS ellS; positivity
  have hinv_bd : 1 / (lamL * ν0) ≤ (ΛL * ν1 / (lamL * ν0 * mγ)) * (μ * c0 / p0) := by
    have hmul := mul_le_mul_of_nonneg_left hdual (by positivity : 0 ≤ ΛL * ν1 / (lamL * ν0 * mγ))
    have hL : (ΛL * ν1 / (lamL * ν0 * mγ)) * (mγ / (ΛL * ν1)) = 1 / (lamL * ν0) := by
      field_simp [ne_of_gt hΛ, ne_of_gt hlam, ne_of_gt hν1, ne_of_gt hν0, ne_of_gt hmγ]
    rwa [hL] at hmul
  have hdenom_pos : 0 < 1 + (2 / Real.sqrt Real.pi) * ((2 - α) / α) * (μ1 / μ) * KnS +
      5 * (μ1 / μ) * (ΛL * ν1 / (lamL * ν0 * mγ)) * KnS ^ 2 := by
    have h2α : 0 < (2 - α) / α := div_pos (by linarith) hα0
    positivity
  -- Show `(6π μ₁ R) * (U / FD) ≤ denom`:
  have hcomb : U / FD ≤
      (1 + (2 / Real.sqrt Real.pi) * ((2 - α) / α) * (μ1 / μ) * KnS +
        5 * (μ1 / μ) * (ΛL * ν1 / (lamL * ν0 * mγ)) * KnS ^ 2) / (6 * Real.pi * μ1 * R) := by
    have hterm3 : (c0 / p0) * (1 / (lamL * ν0)) * (5 / (3 * Real.pi * R ^ 3)) ≤
        (5 * (μ1 / μ) * (ΛL * ν1 / (lamL * ν0 * mγ)) * KnS ^ 2) / (6 * Real.pi * μ1 * R) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_bd (by positivity : 0 ≤ c0 / p0))
        (by positivity : 0 ≤ 5 / (3 * Real.pi * R ^ 3))
      have heq : (c0 / p0) * ((ΛL * ν1 / (lamL * ν0 * mγ)) * (μ * c0 / p0)) *
          (5 / (3 * Real.pi * R ^ 3)) =
          (5 * (μ1 / μ) * (ΛL * ν1 / (lamL * ν0 * mγ)) * KnS ^ 2) / (6 * Real.pi * μ1 * R) := by
        simp only [KnS, ellS]
        have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [ne_of_gt hp0, ne_of_gt hc0, ne_of_gt hR, ne_of_gt hμ, ne_of_gt hμ1,
          ne_of_gt hpi, ne_of_gt hlam, ne_of_gt hν0, ne_of_gt hmγ]
        rw [hs2sq]; ring
      rwa [heq] at h1
    have hterm2 : (c0 / p0) * (Real.sqrt 2 / (3 * Real.pi * Real.sqrt Real.pi * R ^ 2)) *
        ((2 - α) / α) =
        ((2 / Real.sqrt Real.pi) * ((2 - α) / α) * (μ1 / μ) * KnS) / (6 * Real.pi * μ1 * R) := by
      simp only [KnS, ellS]
      field_simp [ne_of_gt hp0, ne_of_gt hc0, ne_of_gt hR, ne_of_gt hμ, ne_of_gt hμ1,
        ne_of_gt hpi, ne_of_gt hsp, ne_of_gt hα0]
      ring
    have hsplit :
        (1 + (2 / Real.sqrt Real.pi) * ((2 - α) / α) * (μ1 / μ) * KnS +
          5 * (μ1 / μ) * (ΛL * ν1 / (lamL * ν0 * mγ)) * KnS ^ 2) / (6 * Real.pi * μ1 * R) =
        1 / (6 * Real.pi * μ1 * R) +
        ((2 / Real.sqrt Real.pi) * ((2 - α) / α) * (μ1 / μ) * KnS) / (6 * Real.pi * μ1 * R) +
        (5 * (μ1 / μ) * (ΛL * ν1 / (lamL * ν0 * mγ)) * KnS ^ 2) / (6 * Real.pi * μ1 * R) := by ring
    rw [hsplit, ← hterm2]
    linarith
  rw [div_le_iff₀ hdenom_pos]
  rw [div_le_div_iff₀ hFD (by positivity : (0 : ℝ) < 6 * Real.pi * μ1 * R)] at hcomb
  linarith

end RarefiedGasSlip

end
