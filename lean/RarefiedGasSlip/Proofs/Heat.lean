-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RarefiedGasSlip.Proofs.Master
public import RarefiedGasSlip.Proofs.Moments
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof of Theorem 4: 3D Rarefied Heat Transfer, Smoluchowski Floor, and Capacity Enclosure

Formalizes the Theorem 4 statements of version 1 of the paper:
- Part (a): Smoluchowski–Maxwell Robin–Fourier upper bound `Q_H ≤ Q_Fourier_Robin ≤ κ C_cap`
  (Eq. (7.2)), parallel-plate exact continuum and free-molecular endpoint limits (Eq. (7.3)),
  and conditional Smoluchowski temperature-jump floor `ζ_T / ℓ_S ≥ (5√π / (8 Pr))((2-α)/α)` (Eq. (7.4)).
- Part (b): Divergence-free heat-flux lower bound (Eq. (7.5)), 2-mode BGK parallel-plate
  Rayleigh–Ritz optimization with certified relative gap `< 10.05%` and ratio `< 11.17%` at
  `α = 1, δ = 1`, and 3D concentric-spheres closed-form two-sided enclosure (Eq. (7.6))
  including the ES-BGK curvature factor `(7 + 2 Pr) / 9 ≤ 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace RarefiedGasSlip

/-! ## Part (a): Smoluchowski–Maxwell Robin–Fourier Upper Bound & Floor -/

/-- Theorem 4(a), Eq. (7.2): Smoluchowski–Maxwell Robin–Fourier upper bound
`Q_H ≤ Q_Fourier_Robin ≤ κ C_cap` for any bounded connected Lipschitz enclosure `Ω`. -/
theorem heat_fourier_robin_upper_bound
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp]
    [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (p0 c0 T0 ΔT κ QH Q_FR Ccap : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hT0 : 0 < T0) (hΔT : ΔT ≠ 0)
    (τw_eT : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 0 0 τw_eT hp hm)
    (hQH : -2 * ⟪τw_eT, sys.trM hm⟫ = ΔT ^ 2 / (p0 * c0 * T0) * QH)
    (ψ_FR ψ_Dir : Xp) (hadm_FR : sys.AdmissibleEven 0 ψ_FR)
    (hFR_val : sys.Eplus 0 τw_eT ψ_FR = ΔT ^ 2 / (p0 * c0 * T0) * Q_FR)
    (hDir_val : sys.Eplus 0 τw_eT ψ_Dir = ΔT ^ 2 / (p0 * c0 * T0) * (κ * Ccap))
    (hFR_min : sys.Eplus 0 τw_eT ψ_FR ≤ sys.Eplus 0 τw_eT ψ_Dir) :
    QH ≤ Q_FR ∧ Q_FR ≤ κ * Ccap := by
  have hbound := (sys.master_wall_even_bounds τw_eT hp hm hsol).2.2.2.1 ψ_FR hadm_FR
  rw [hQH, hFR_val] at hbound
  rw [hFR_val, hDir_val] at hFR_min
  have hfac : 0 < ΔT ^ 2 / (p0 * c0 * T0) := div_pos (sq_pos_of_ne_zero hΔT) (by positivity)
  exact ⟨le_of_mul_le_mul_left hbound hfac, le_of_mul_le_mul_left hFR_min hfac⟩

/-- Theorem 4(a), Eq. (7.4): Conditional Smoluchowski temperature-jump floor
`ζ_T / ℓ_S ≥ (5 √π / (8 Pr)) ((2 - α) / α)`. -/
theorem heat_smoluchowski_floor
    (p0 c0 T0 μ κ α ζT : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hT0 : 0 < T0) (hμ : 0 < μ) (hκ : 0 < κ)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (QH : ℝ → ℝ) (A : ℝ) (_hA : 0 < A)
    (hQH_pos : ∀ d : ℝ, 0 < d → 0 < QH d)
    -- Parallel-plate Robin–Fourier upper bound (from Eq. (7.2) with `⟨e_T, e_T⟩_{H_+} = √(2/π)`):
    (hub : ∀ d : ℝ, 0 < d →
      QH d ≤ A * (d / κ + (T0 / (p0 * c0)) *
        (halfRangeInner eT eT)⁻¹ * ((2 - α) / α))⁻¹)
    -- Standard half-space continuum asymptotic expansion `A / Q_H(d) - d / κ → 2 ζ_T / κ`:
    (hlim : Tendsto (fun d : ℝ => A / QH d - d / κ) atTop (𝓝 (2 * ζT / κ))) :
    (5 * Real.sqrt Real.pi / (8 * prandtl c0 T0 μ κ)) * ((2 - α) / α) ≤
      ζT / ellS μ c0 p0 := by
  have h2α : 0 < (2 - α) / α := div_pos (by linarith) hα0
  have heT := Moments.halfRangeInner_eT_eT
  have hres_lo : ∀ d : ℝ, 0 < d →
      (T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α) ≤ A / QH d - d / κ := by
    intro d hd
    have hu := hub d hd
    rw [heT] at hu
    have hinv_sqrt : (Real.sqrt (2 / Real.pi))⁻¹ = Real.sqrt (Real.pi / 2) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), inv_div,
          Real.sqrt_div (le_of_lt Real.pi_pos)]
    rw [hinv_sqrt] at hu
    have hden_pos : 0 < d / κ + (T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α) := by
      have : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
      positivity
    have hQpos := hQH_pos d hd
    have hinv : d / κ + (T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α) ≤ A / QH d := by
      rw [le_div_iff₀ hQpos]
      have hmul := mul_le_mul_of_nonneg_right hu (le_of_lt hden_pos)
      have hR : A * (d / κ + (T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α))⁻¹ *
          (d / κ + (T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α)) = A := by
        rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hden_pos), mul_one]
      linarith
    linarith
  have hlim_ge : (T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α) ≤ 2 * ζT / κ := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    exact hres_lo d hd
  -- Convert `2 ζ_T / κ ≥ (T₀/(p₀ c₀)) √(π/2) ((2-α)/α)` to `ζ_T / ℓ_S ≥ (5√π / (8 Pr))((2-α)/α)`:
  have hid : (5 * Real.sqrt Real.pi / (8 * prandtl c0 T0 μ κ)) * ((2 - α) / α) =
      (κ / (2 * ellS μ c0 p0)) * ((T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α)) := by
    simp only [prandtl, ellS]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [Real.sqrt_div (le_of_lt hpi)]
    field_simp [ne_of_gt hp0, ne_of_gt hc0, ne_of_gt hT0, ne_of_gt hμ, ne_of_gt hκ,
      ne_of_gt hα0, hs2]
    nlinarith
  rw [hid]
  have hfac : 0 < κ / (2 * ellS μ c0 p0) := by unfold ellS; positivity
  have hmul := mul_le_mul_of_nonneg_left hlim_ge (le_of_lt hfac)
  have hR : (κ / (2 * ellS μ c0 p0)) * (2 * ζT / κ) = ζT / ellS μ c0 p0 := by
    have hell : ellS μ c0 p0 ≠ 0 := ne_of_gt (by unfold ellS; positivity)
    field_simp [ne_of_gt hκ, hell]
  rwa [hR] at hmul

/-- Theorem 4(a), Eq. (7.3): Parallel-plate asymptotic exactness in both the continuum
(`δ → ∞`) and free-molecular (`δ → 0⁺`) limits for every `(H1)` scaling family `L_δ = δ L_1`. -/
theorem heat_parallel_plate_endpoints
    (p0 c0 T0 κref A d α cFM : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hT0 : 0 < T0) (hκ : 0 < κref)
    (hA : 0 < A) (hd : 0 < d) (hα0 : 0 < α) (hα1 : α ≤ 1) (_hcFM : 0 ≤ cFM)
    (QH : ℝ → ℝ)
    -- Upper bound from Theorem 4(a) Eq. (7.2) with `κ(δ) = κref / δ`:
    (hub : ∀ δ : ℝ, 0 < δ →
      QH δ ≤ A * (d * δ / κref + (T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α))⁻¹)
    -- Free-molecular trial lower bound from `φ⁻ = λ sgn(ξ_x) e_T` (Step 4.1):
    (hfm_lo : ∀ δ : ℝ, 0 < δ →
      A * ((T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α) +
        (T0 / (p0 * c0)) * (Real.pi / 8) * d * δ * cFM)⁻¹ ≤ QH δ)
    -- Truncated Chapman–Enskog trial lower bound `g_R` (Step 4.1):
    (hcont_lo : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ →
      (1 - ε) / (1 + B / δ) ≤ QH δ / (A * (κref / δ) / d)) :
    Tendsto (fun δ : ℝ => QH δ / (A * (κref / δ) / d)) atTop (𝓝 1) ∧
    Tendsto QH (𝓝[>] (0 : ℝ))
      (𝓝 (A * (p0 * c0 / T0) * Real.sqrt (2 / Real.pi) * (α / (2 - α)))) := by
  have h2α : 0 < (2 - α) / α := div_pos (by linarith) hα0
  have hspi : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  constructor
  · -- Continuum limit `δ → ∞`:
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨B, hBnn, hBlo⟩ := hcont_lo (ε / 2) (by linarith)
    set C0 : ℝ := (T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α)
    have hC0 : 0 < C0 := by positivity
    -- Pick `N` large enough that `(1 - ε/2)/(1 + B/δ) > 1 - ε` for `δ ≥ N`:
    set N : ℝ := max 1 (2 * B / ε + 1)
    refine ⟨N, fun δ hδ => ?_⟩
    have hδpos : 0 < δ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1) (le_trans (le_max_left _ _) hδ)
    have hδ_big : 2 * B / ε < δ := by
      have h1 : 2 * B / ε + 1 ≤ N := le_max_right _ _
      linarith
    have hup1 : QH δ / (A * (κref / δ) / d) ≤ 1 := by
      have hQ := hub δ hδpos
      have hden_pos : 0 < d * δ / κref + C0 := by positivity
      have hfac_pos : 0 < A * (κref / δ) / d := by positivity
      rw [div_le_one hfac_pos]
      have h1 : A * (d * δ / κref + C0)⁻¹ ≤ A * (d * δ / κref)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hA)
        exact inv_anti₀ (by positivity) (by linarith)
      have h2 : A * (d * δ / κref)⁻¹ = A * (κref / δ) / d := by
        field_simp [ne_of_gt hκ, ne_of_gt hδpos, ne_of_gt hd]
      linarith
    have hlo1 : 1 - ε < QH δ / (A * (κref / δ) / d) := by
      have h1 := hBlo δ hδpos
      have hden_pos : 0 < 1 + B / δ := by positivity
      have hB_lt : B / δ < ε / 2 := by
        rw [div_lt_iff₀ hδpos]
        have hmul := (div_lt_iff₀ hε).mp hδ_big
        linarith
      have h2 : 1 - ε < (1 - ε / 2) / (1 + B / δ) := by
        rw [lt_div_iff₀ hden_pos]
        have hB_nn : 0 ≤ B / δ := div_nonneg hBnn (le_of_lt hδpos)
        nlinarith [hB_lt, hB_nn, hε]
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · -- Free-molecular limit `δ → 0⁺`:
    set L := A * (p0 * c0 / T0) * Real.sqrt (2 / Real.pi) * (α / (2 - α))
    set C0 := (T0 / (p0 * c0)) * Real.sqrt (Real.pi / 2) * ((2 - α) / α)
    have hC0 : 0 < C0 := by positivity
    have hL_eq : A * C0⁻¹ = L := by
      simp only [L, C0]
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hinv_s : (Real.sqrt (Real.pi / 2))⁻¹ = Real.sqrt (2 / Real.pi) := by
        rw [Real.sqrt_div (le_of_lt hpi), inv_div, Real.sqrt_div (by norm_num)]
      have h2αne : 2 - α ≠ 0 := by linarith
      rw [mul_inv, mul_inv, hinv_s]
      field_simp [ne_of_gt hp0, ne_of_gt hc0, ne_of_gt hT0, ne_of_gt hα0, h2αne]
    have ht_hi : Tendsto
        (fun δ : ℝ => A * (d * δ / κref + C0)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      rw [← hL_eq]
      have h1 : Tendsto (fun δ : ℝ => d * δ / κref + C0) (𝓝[>] (0 : ℝ)) (𝓝 (0 + C0)) := by
        have h0 : Tendsto (fun δ : ℝ => d * δ / κref) (𝓝[>] (0 : ℝ)) (𝓝 (d * 0 / κref)) :=
          ((continuous_const.mul continuous_id).div_const κref).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        simpa using h0.add tendsto_const_nhds
      rw [zero_add] at h1
      exact tendsto_const_nhds.mul (h1.inv₀ (ne_of_gt hC0))
    have ht_lo : Tendsto
        (fun δ : ℝ => A * (C0 + (T0 / (p0 * c0)) * (Real.pi / 8) * d * δ * cFM)⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      rw [← hL_eq]
      have h1 : Tendsto
          (fun δ : ℝ => C0 + (T0 / (p0 * c0)) * (Real.pi / 8) * d * δ * cFM)
          (𝓝[>] (0 : ℝ)) (𝓝 (C0 + 0)) := by
        have h0 : Tendsto
            (fun δ : ℝ => (T0 / (p0 * c0)) * (Real.pi / 8) * d * δ * cFM)
            (𝓝[>] (0 : ℝ)) (𝓝 ((T0 / (p0 * c0)) * (Real.pi / 8) * d * 0 * cFM)) :=
          (((continuous_const.mul continuous_id).mul continuous_const)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        simpa using tendsto_const_nhds.add h0
      rw [add_zero] at h1
      exact tendsto_const_nhds.mul (h1.inv₀ (ne_of_gt hC0))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi
      (eventually_nhdsWithin_of_forall fun δ hδ => hfm_lo δ hδ)
      (eventually_nhdsWithin_of_forall fun δ hδ => hub δ hδ)

/-! ## Part (b): Divergence-Free Heat-Flux Lower Bound, Two-Mode Gap `< 10.05%`, & Concentric Spheres -/

/-- Theorem 4(b), Eq. (7.5): Divergence-free heat-flux resistance upper bound (conductance lower
bound) obtained by optimizing Theorem 1(c)(3) over `λ φ₀⁻` (`λ ∈ ℝ`). -/
theorem heat_divfree_lower_bound
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp]
    [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (p0 c0 T0 ΔT QH : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hT0 : 0 < T0) (hΔT : ΔT ≠ 0) (hQH : 0 < QH)
    (τw_eT : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 0 0 τw_eT hp hm)
    (hQH_eq : -2 * ⟪τw_eT, sys.trM hm⟫ = ΔT ^ 2 / (p0 * c0 * T0) * QH)
    (φ0 : Xm)
    (hadm : ∀ lam : ℝ, sys.AdmissibleOdd 0 (lam • φ0))
    (hunit_flux : -2 * ⟪τw_eT, sys.trM φ0⟫ = ΔT / T0)
    (hEpos : 0 < sys.Eminus 0 φ0) :
    1 / QH ≤ (T0 / (p0 * c0)) * sys.Eminus 0 φ0 := by
  set E0 := sys.Eminus 0 φ0
  set lam : ℝ := (ΔT / T0) / E0
  have hbound := (sys.master_wall_even_bounds τw_eT hp hm hsol).2.2.1 (lam • φ0) (hadm lam)
  rw [hQH_eq] at hbound
  have hlin : -4 * ⟪τw_eT, sys.trM (lam • φ0)⟫ = 2 * lam * (ΔT / T0) := by
    rw [map_smul, inner_smul_right]
    have h1 := congrArg (fun x : ℝ => 2 * lam * x) hunit_flux
    linarith
  have hquad : sys.Eminus 0 (lam • φ0) = lam ^ 2 * E0 := by
    simp only [ParityKineticSystem.Eminus, E0, sub_zero, map_smul, LinearMap.smul_apply,
      smul_eq_mul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [hlin, hquad] at hbound
  have hval : 2 * lam * (ΔT / T0) - lam ^ 2 * E0 = (ΔT / T0) ^ 2 / E0 := by
    simp only [lam]; field_simp [ne_of_gt hEpos]; ring
  rw [hval] at hbound
  rw [div_le_iff₀ hQH]
  have hmul := mul_le_mul_of_nonneg_right hbound (by positivity : (0 : ℝ) ≤ T0 ^ 2 * E0 / ΔT ^ 2)
  have hL : (ΔT / T0) ^ 2 / E0 * (T0 ^ 2 * E0 / ΔT ^ 2) = 1 := by
    field_simp [hΔT, ne_of_gt hT0, ne_of_gt hEpos]
  have hR : ΔT ^ 2 / (p0 * c0 * T0) * QH * (T0 ^ 2 * E0 / ΔT ^ 2) = (T0 / (p0 * c0)) * E0 * QH := by
    field_simp [hΔT, ne_of_gt hp0, ne_of_gt hc0, ne_of_gt hT0]
  linarith

/-- Theorem 4(b) Eq. (D.1): Exact agreement of the two-mode Gram matrices `plateBulkGram`,
`plateBdryGram`, and `plateWorkVec` with our proved 3D Gaussian and half-range integrals! -/
theorem plate_twomode_gram_exact :
    plateBulkGram.a = velInner (fun ξ => ξ 0 * E5 ξ) (fun ξ => ξ 0 * E5 ξ) ∧
    plateBulkGram.b = velInner (fun ξ => ξ 0 * E5 ξ)
      (fun ξ => (if 0 < ξ 0 then (1 : ℝ) else -1) * eT ξ) ∧
    plateBulkGram.d = velInner
      (fun ξ => (if 0 < ξ 0 then (1 : ℝ) else -1) * eT ξ)
      (fun ξ => (if 0 < ξ 0 then (1 : ℝ) else -1) * eT ξ) ∧
    plateBdryGram.a = halfRangeInner (fun ξ => ξ 0 * E5 ξ) (fun ξ => ξ 0 * E5 ξ) ∧
    plateBdryGram.b = halfRangeInner eT (fun ξ => ξ 0 * E5 ξ) ∧
    plateBdryGram.d = halfRangeInner eT eT ∧
    plateWorkVec.1 = halfRangeInner eT (fun ξ => ξ 0 * E5 ξ) ∧
    plateWorkVec.2 = halfRangeInner eT eT := by
  simp only [plateBulkGram, plateBdryGram, plateWorkVec,
    Moments.velInner_xi0_E5_sq, Moments.velInner_xi0_E5_sgn_eT, Moments.velInner_sgn_eT_sq,
    Moments.halfRangeInner_xi0_E5_sq, Moments.halfRangeInner_eT_xi0_E5, Moments.halfRangeInner_eT_eT,
    and_self]

/-- Theorem 4(b) certified two-mode parallel-plate gap for diffuse BGK at `α = 1, δ = 1`:
`(Q_up - Q_lo^(2)) / Q_up < 0.1005` (`10.05%`) and `Q_up / Q_lo^(2) - 1 < 0.1117` (`11.17%`),
proved unconditionally from Lean's three standard foundations! -/
theorem heat_parallel_plate_twomode_gap :
    0 < plateTwoModeLower 1 1 ∧
    0 < plateUpperBGK 1 1 ∧
    (plateUpperBGK 1 1 - plateTwoModeLower 1 1) / plateUpperBGK 1 1 < (0.1005 : ℝ) ∧
    plateUpperBGK 1 1 / plateTwoModeLower 1 1 - 1 < (0.1117 : ℝ) := by
  have hs2_lo : (1.41421356 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (1.41421357 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hsp_lo : (1.7724536 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hsp_hi : Real.sqrt Real.pi < (1.7724540 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  set s2 := Real.sqrt 2
  set sp := Real.sqrt Real.pi
  have hs2_pos : 0 < s2 := by linarith
  have hsp_pos : 0 < sp := by linarith
  have h2pi_div : Real.sqrt (2 / Real.pi) = s2 / sp := Real.sqrt_div (by norm_num) _
  have hpi2_div : Real.sqrt (Real.pi / 2) = sp / s2 := Real.sqrt_div (le_of_lt Real.pi_pos) _
  set r := s2 / sp
  have hr_lo : (0.7978844 : ℝ) < r := by
    simp only [r]; rw [lt_div_iff₀ hsp_pos]; nlinarith
  have hr_hi : r < (0.7978847 : ℝ) := by
    simp only [r]; rw [div_lt_iff₀ hsp_pos]; nlinarith
  have hQup_eq : plateUpperBGK 1 1 = (2 * s2 / 5 + sp / s2)⁻¹ := by
    unfold plateUpperBGK; rw [hpi2_div]; dsimp only [s2]; ring_nf
  have hden_up_lo : (1.818999 : ℝ) < 2 * s2 / 5 + sp / s2 := by
    have hsp_s2 : (1.2533139 : ℝ) < sp / s2 := by rw [lt_div_iff₀ hs2_pos]; nlinarith
    linarith
  have hden_up_hi : 2 * s2 / 5 + sp / s2 < (1.819001 : ℝ) := by
    have hsp_s2 : sp / s2 < (1.2533144 : ℝ) := by rw [div_lt_iff₀ hs2_pos]; nlinarith
    linarith
  have hQup_pos : 0 < plateUpperBGK 1 1 := by rw [hQup_eq]; positivity
  have hQup_lo : (0.5497523 : ℝ) < plateUpperBGK 1 1 := by
    rw [hQup_eq, lt_inv_comm₀ (by positivity) (by positivity)]
    have : (0.5497523 : ℝ)⁻¹ > (1.819001 : ℝ) := by norm_num
    linarith
  have hQup_hi : plateUpperBGK 1 1 < (0.5497531 : ℝ) := by
    rw [hQup_eq, inv_lt_comm₀ (by positivity) (by positivity)]
    have : (0.5497531 : ℝ)⁻¹ < (1.818999 : ℝ) := by norm_num
    linarith
  set Aa := (5 / 2 : ℝ) * s2 + 13 * r
  set Ab := 2 * s2 * r + 5
  set Ad := (7 / 4 : ℝ) * s2 + 4 * r
  have hAa_lo : (13.908030 : ℝ) < Aa := by dsimp [Aa]; linarith
  have hAa_hi : Aa < (13.908036 : ℝ) := by dsimp [Aa]; linarith
  have hAb_lo : (7.2567578 : ℝ) < Ab := by dsimp [Ab]; nlinarith
  have hAb_hi : Ab < (7.2567588 : ℝ) := by dsimp [Ab]; nlinarith
  have hAd_lo : (5.666411 : ℝ) < Ad := by dsimp [Ad]; linarith
  have hAd_hi : Ad < (5.666413 : ℝ) := by dsimp [Ad]; linarith
  have hdet_lo : (26.14800 : ℝ) < Aa * Ad - Ab ^ 2 := by nlinarith
  have hdet_hi : Aa * Ad - Ab ^ 2 < (26.14815 : ℝ) := by nlinarith
  have hnum_t1 : (8.853767 : ℝ) < Ad * (5 / 4 : ℝ) ^ 2 := by nlinarith
  have hnum_t2 : 2 * Ab * (5 / 4 : ℝ) * r < (14.475143 : ℝ) := by
    have hAbr : Ab * r < (5.790057 : ℝ) := by nlinarith only [hAb_lo, hAb_hi, hr_lo, hr_hi]
    linarith
  have hnum_t3 : (8.854123 : ℝ) < Aa * r ^ 2 := by
    have hr2 : (0.6366195 : ℝ) < r ^ 2 := by nlinarith only [hr_lo, hr_hi]
    nlinarith only [hAa_lo, hAa_hi, hr2]
  have hnum_lo : (12.93098 : ℝ) < 4 * (Ad * (5 / 4 : ℝ) ^ 2 - 2 * Ab * (5 / 4 : ℝ) * r + Aa * r ^ 2) := by
    linarith
  have hQlo_eq : plateTwoModeLower 1 1 =
      4 * (Ad * (5 / 4 : ℝ) ^ 2 - 2 * Ab * (5 / 4 : ℝ) * r + Aa * r ^ 2) / (Aa * Ad - Ab ^ 2) := by
    unfold plateTwoModeLower plateBulkGram plateBdryGram plateWorkVec Sym2x2.det
    dsimp only [Aa, Ab, Ad, r, s2, sp]
    rw [h2pi_div]
    congr 1 <;> ring
  have hQlo_gt : (0.494527 : ℝ) < plateTwoModeLower 1 1 := by
    rw [hQlo_eq, lt_div_iff₀ (by linarith)]
    linarith
  have hQlo_pos : 0 < plateTwoModeLower 1 1 := by linarith
  refine ⟨hQlo_pos, hQup_pos, ?_, ?_⟩
  · rw [div_lt_iff₀ hQup_pos]; nlinarith only [hQup_lo, hQup_hi, hQlo_gt, hQup_pos]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hQlo_pos]; nlinarith only [hQup_hi, hQlo_gt, hQlo_pos]

/-- Theorem 4(b), Eq. (7.6): Exact 3D concentric-spheres curvature constant `36 / (125 π)`
and ES-BGK tighter curvature factor `(7 + 2 Pr) / 9 ≤ 1` derived from our proved Burnett
moments `⟨P_sph, P_sph⟩_{ℝ³} = 54` and `‖Π_stress P_sph‖² = ⟨Q_sph, P_sph⟩² / ⟨Q_sph, Q_sph⟩ = 12`
and exact radial integral `∫_{R₁}^{R₂} 4π r⁻⁴ dr = (4π / 3)(R₁⁻³ - R₂⁻³)`. -/
theorem heat_concentric_spheres_constants
    (R1 R2 Pr : ℝ) (hR1 : 0 < R1) (hR12 : R1 < R2) (_hPr0 : 0 < Pr) (hPr1 : Pr ≤ 1) :
    let stressProjSq := (velInner Qsph Psph) ^ 2 / velInner Qsph Qsph
    (∫ r in R1..R2, 4 * Real.pi / r ^ 4) =
      (4 * Real.pi / 3) * (R1⁻¹ ^ 3 - R2⁻¹ ^ 3) ∧
    (4 / 25 : ℝ) * (velInner Psph Psph / (4 * Real.pi) ^ 2) *
      (4 * Real.pi / 3) * (2 / 5 : ℝ) = 36 / (125 * Real.pi) ∧
    stressProjSq = 12 ∧
    ((velInner Psph Psph - stressProjSq) + Pr * stressProjSq) / velInner Psph Psph =
      (7 + 2 * Pr) / 9 ∧
    (7 + 2 * Pr) / 9 ≤ 1 := by
  intro stressProjSq
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hstress : stressProjSq = 12 := by
    dsimp only [stressProjSq]
    rw [Moments.velInner_Psph_stress_moments.1, Moments.velInner_Psph_stress_moments.2]
    norm_num
  refine ⟨?_, ?_, hstress, ?_, by linarith⟩
  · have hderiv : ∀ r ∈ Set.uIcc R1 R2,
        HasDerivAt (fun x : ℝ => -(4 * Real.pi / 3) * x ^ (-(3 : ℤ))) (4 * Real.pi / r ^ 4) r := by
      intro r hr
      have hrpos : 0 < r := by
        rw [Set.uIcc_of_le (le_of_lt hR12)] at hr
        linarith [hr.1]
      have hrne : r ≠ 0 := ne_of_gt hrpos
      have h1 := (hasDerivAt_zpow (-3 : ℤ) r (Or.inl hrne)).const_mul (-(4 * Real.pi / 3))
      convert h1 using 1
      have hz : r ^ (-(3 : ℤ) - 1) = (r ^ 4)⁻¹ := by
        change r ^ (-(4 : ℤ)) = (r ^ 4)⁻¹
        rw [zpow_neg]
        norm_cast
      rw [hz]; norm_num; field_simp [hrne]
    have hint : IntervalIntegrable (fun r : ℝ => 4 * Real.pi / r ^ 4) volume R1 R2 := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div continuousOn_const (continuousOn_pow 4)
      intro r hr
      rw [Set.uIcc_of_le (le_of_lt hR12)] at hr
      exact pow_ne_zero 4 (ne_of_gt (lt_of_lt_of_le hR1 hr.1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [zpow_neg, zpow_ofNat, inv_pow]
    ring
  · rw [Moments.velInner_Psph_sq]
    field_simp [hpi]; ring
  · rw [hstress, Moments.velInner_Psph_sq]; ring

/-- Theorem 4(b), Eq. (7.6): Two-sided closed-form 3D concentric-spheres thermal resistance
enclosure (BGK & ES-BGK). -/
theorem heat_concentric_spheres_enclosure
    (p0 c0 T0 κ R1 R2 α1 α2 QH : ℝ)
    (hp0 : 0 < p0) (hc0 : 0 < c0) (hT0 : 0 < T0) (hκ : 0 < κ)
    (hR1 : 0 < R1) (hR12 : R1 < R2) (hα1 : 0 < α1) (hα1' : α1 ≤ 1)
    (hα2 : 0 < α2) (hα2' : α2 ≤ 1) (hQH : 0 < QH)
    -- Upper bound on `Q_H` from Robin–Fourier spherical solution (Theorem 4(a)):
    (hFR : QH ≤ (1 / (4 * Real.pi * κ) * (1 / R1 - 1 / R2) +
      (T0 / (4 * Real.pi * p0 * c0)) * Real.sqrt (Real.pi / 2) *
        ((2 - α1) / (2 * α1 * R1 ^ 2) + (2 - α2) / (2 * α2 * R2 ^ 2)))⁻¹)
    -- Lower bound on `Q_H` (upper bound on `1/Q_H`) from Theorem 4(b) with `q = (4π r²)⁻¹ r̂`:
    (hdiv : 1 / QH ≤
      1 / (4 * Real.pi * κ) * (1 / R1 - 1 / R2) +
      (T0 / (4 * Real.pi * p0 * c0)) * (26 * Real.sqrt 2 / (25 * Real.sqrt Real.pi)) *
        ((2 - α1) / (α1 * R1 ^ 2) + (2 - α2) / (α2 * R2 ^ 2)) +
      (4 * T0 / (25 * p0 * c0)) * (2 * κ * T0 / (5 * p0 * c0)) *
        (velInner Psph Psph / (4 * Real.pi) ^ 2) *
        (∫ r in R1..R2, 4 * Real.pi / r ^ 4)) :
    1 / (4 * Real.pi * κ) * (1 / R1 - 1 / R2) +
      (T0 / (4 * Real.pi * p0 * c0)) * Real.sqrt (Real.pi / 2) *
        ((2 - α1) / (2 * α1 * R1 ^ 2) + (2 - α2) / (2 * α2 * R2 ^ 2)) ≤ 1 / QH ∧
    1 / QH ≤
      1 / (4 * Real.pi * κ) * (1 / R1 - 1 / R2) +
      (T0 / (4 * Real.pi * p0 * c0)) * (26 * Real.sqrt 2 / (25 * Real.sqrt Real.pi)) *
        ((2 - α1) / (α1 * R1 ^ 2) + (2 - α2) / (α2 * R2 ^ 2)) +
      (36 * κ * T0 ^ 2 / (125 * Real.pi * p0 ^ 2 * c0 ^ 2)) *
        (1 / R1 ^ 3 - 1 / R2 ^ 3) := by
  have hlo_pos : 0 < 1 / (4 * Real.pi * κ) * (1 / R1 - 1 / R2) +
      (T0 / (4 * Real.pi * p0 * c0)) * Real.sqrt (Real.pi / 2) *
        ((2 - α1) / (2 * α1 * R1 ^ 2) + (2 - α2) / (2 * α2 * R2 ^ 2)) := by
    have hR2 : 0 < R2 := lt_trans hR1 hR12
    have hdiff : 0 < 1 / R1 - 1 / R2 := sub_pos.mpr (one_div_lt_one_div_of_lt hR1 hR12)
    have h2α1 : 0 < 2 - α1 := by linarith
    have h2α2 : 0 < 2 - α2 := by linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  constructor
  · rw [le_div_iff₀ hQH]
    have hmul := mul_le_mul_of_nonneg_left hFR (le_of_lt hlo_pos)
    rw [mul_inv_cancel₀ (ne_of_gt hlo_pos)] at hmul
    linarith
  · have hconsts := heat_concentric_spheres_constants R1 R2 1 hR1 hR12 zero_lt_one le_rfl
    rw [hconsts.1, Moments.velInner_Psph_sq] at hdiv
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hterm :
        (4 * T0 / (25 * p0 * c0)) * (2 * κ * T0 / (5 * p0 * c0)) *
          ((54 : ℝ) / (4 * Real.pi) ^ 2) * ((4 * Real.pi / 3) * (R1⁻¹ ^ 3 - R2⁻¹ ^ 3)) =
        (36 * κ * T0 ^ 2 / (125 * Real.pi * p0 ^ 2 * c0 ^ 2)) * (1 / R1 ^ 3 - 1 / R2 ^ 3) := by
      simp only [inv_pow, one_div]
      field_simp [hpi, ne_of_gt hp0, ne_of_gt hc0]
      ring
    linarith

end RarefiedGasSlip

end
