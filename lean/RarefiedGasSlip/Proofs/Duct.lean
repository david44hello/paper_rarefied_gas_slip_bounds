-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RarefiedGasSlip.Proofs.Master
public import RarefiedGasSlip.Proofs.Moments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Proof of Theorem 2: 3D Duct Poiseuille, Kramers Slip Bracket, Optimal-w Bound, and Porous Klinkenberg

Formalizes the Theorem 2 statements of version 1 of the paper:
- Part (a): Maxwell-slip Stokes lower bound for arbitrary ducts (Eq. (5.2), both inequalities),
  periodic porous Klinkenberg Loewner inequality (Eq. (5.3)), zero-winding vanishing, and global
  Klinkenberg scaling monotonicity `K_app(δ₁) ⪰ K_app(δ₂)` for `0 < δ₁ ≤ δ₂`.
- Part (b): Universal two-sided Kramers viscous slip bracket (Eq. (5.4)) and closed-form
  BGK/ES-BGK/Shakhov/Maxwell specialization (Eq. (5.5)) using `⟨ξ₀ ξ₂, ξ₀ ξ₂⟩_{H_+} = √(2/π)`.
- Part (c): Pointwise-optimal Cauchy–Schwarz radial-weight upper bound (Eq. (5.6)) over actual
  Lebesgue integrals on `(0, ∞)`, including exact attainment at `w*(u) = (2/I) / (A + B u + C u²)`.
  (The circular-pipe free-molecular limit `pipeUpperBound δ α → pipeFM α` and certified 1909
  Knudsen minimum are proved in `RarefiedGasSlip/Proofs/KnudsenMinimum.lean`.)
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology BigOperators Matrix

namespace RarefiedGasSlip

/-! ## Part (a): Maxwell-Slip Stokes Lower Bound (Ducts and Periodic Porous Media) -/

/-- Theorem 2(a), Eq. (5.2): Universal Maxwell-slip Stokes lower bound for an arbitrary 3D duct
cross-section `Σ`. Given the Poiseuille solution `h` and a family of hydrodynamic trials
`φ(u) = (u/c₀) ξ_z` with Stokes–Robin maximizer `u_SR`, no-slip Stokes maximizer `u_St`, and
uniform plug shifts `u_St + c`, both inequalities of Eq. (5.2) hold:
`Q_P ≥ Q_Stokes_Robin ≥ Q_Stokes + (G c₀ / p₀) √(π/2) |Σ|² / ∫_{∂Σ} (α/(2-α)) ds`. -/
theorem duct_maxwell_slip_lower_bound
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp]
    [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (G p0 c0 area perimWeight : ℝ)
    (hG : 0 < G) (hp0 : 0 < p0) (hc0 : 0 < c0)
    (hperim : 0 < perimWeight)
    (Sm : Xm) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 Sm 0 0 hp hm)
    (QP Q_SR Q_St : ℝ)
    (hQP : sys.ipM hm Sm = (G / (p0 * c0)) * QP)
    -- Admissible hydrodynamic trial attaining `Q_SR` (Galdi/Evans Robin–Stokes maximizer):
    (φ_SR : Xm) (hadm_SR : sys.AdmissibleOdd 0 φ_SR)
    (hval_SR : 2 * sys.ipM Sm φ_SR - sys.Eminus 0 φ_SR = (G / (p0 * c0)) * Q_SR)
    -- Robin–Stokes maximality over uniform plug shifts `u_St + c` (`c ∈ ℝ`):
    (hSR_max : ∀ c : ℝ,
      (G / (p0 * c0)) * Q_St +
        (2 * G / (p0 * c0)) * (c * area) -
        (2 * halfRangeInner (fun ξ => ξ 1) (fun ξ => ξ 1) / c0 ^ 2) *
          (c ^ 2 * perimWeight) ≤ (G / (p0 * c0)) * Q_SR) :
    Q_SR ≤ QP ∧
    Q_St + (G * c0 / p0) * Real.sqrt (Real.pi / 2) * (area ^ 2 / perimWeight) ≤ Q_SR := by
  have hfac_pos : 0 < G / (p0 * c0) := by positivity
  -- First inequality: direct application of Theorem 1(c)(1) to `φ_SR`!
  have h1_scaled : (G / (p0 * c0)) * Q_SR ≤ (G / (p0 * c0)) * QP := by
    have hbound := (sys.master_bulk_odd_bounds Sm hp hm hsol).2.2.1 φ_SR hadm_SR
    rwa [hQP, hval_SR] at hbound
  have h1 : Q_SR ≤ QP := le_of_mul_le_mul_left h1_scaled hfac_pos
  -- Second inequality: optimize over plug constant `c* = (G c₀ / p₀) √(π/2) area / perimWeight`!
  have hmom : 2 * halfRangeInner (fun ξ => ξ 1) (fun ξ => ξ 1) = Real.sqrt (2 / Real.pi) := by
    rw [Moments.halfRangeInner_xi1_xi1]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hpine : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
    field_simp [h2ne, hpine]
    linarith
  set cstar : ℝ := (G * c0 / p0) * Real.sqrt (Real.pi / 2) * (area / perimWeight)
  have hopt := hSR_max cstar
  rw [hmom] at hopt
  have hsqrt_prod : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h : (2 / Real.pi) * (Real.pi / 2) = 1 := by
      have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpine]
    rw [h, Real.sqrt_one]
  have hsqrt_sq : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) ^ 2 = Real.sqrt (Real.pi / 2) := by
    calc Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) ^ 2
        = (Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2)) * Real.sqrt (Real.pi / 2) := by ring
      _ = Real.sqrt (Real.pi / 2) := by rw [hsqrt_prod, one_mul]
  have halg :
      (G / (p0 * c0)) * Q_St + (2 * G / (p0 * c0)) * (cstar * area) -
        (Real.sqrt (2 / Real.pi) / c0 ^ 2) * (cstar ^ 2 * perimWeight) =
      (G / (p0 * c0)) *
        (Q_St + (G * c0 / p0) * Real.sqrt (Real.pi / 2) * (area ^ 2 / perimWeight)) := by
    simp only [cstar]
    have hpne : p0 ≠ 0 := ne_of_gt hp0
    have hcne : c0 ≠ 0 := ne_of_gt hc0
    have hperne : perimWeight ≠ 0 := ne_of_gt hperim
    have hterm : (Real.sqrt (2 / Real.pi) / c0 ^ 2) *
        (((G * c0 / p0) * Real.sqrt (Real.pi / 2) * (area / perimWeight)) ^ 2 * perimWeight) =
        (G ^ 2 / p0 ^ 2) * Real.sqrt (Real.pi / 2) * (area ^ 2 / perimWeight) := by
      calc (Real.sqrt (2 / Real.pi) / c0 ^ 2) *
            (((G * c0 / p0) * Real.sqrt (Real.pi / 2) * (area / perimWeight)) ^ 2 * perimWeight)
          = (G ^ 2 / p0 ^ 2) * (area ^ 2 / perimWeight) *
              (Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) ^ 2) * (c0 ^ 2 / c0 ^ 2) := by
                field_simp [hpne, hcne, hperne]
        _ = (G ^ 2 / p0 ^ 2) * Real.sqrt (Real.pi / 2) * (area ^ 2 / perimWeight) := by
              rw [hsqrt_sq, div_self (pow_ne_zero 2 hcne)]; ring
    rw [hterm]
    field_simp [hpne, hcne, hperne]
    ring
  rw [halg] at hopt
  exact ⟨h1, le_of_mul_le_mul_left hopt hfac_pos⟩

/-- Theorem 2(a), Eq. (5.3): Loewner-order Klinkenberg lower bound
`K_SR ⪯ K_app` for a 3D periodic porous medium (with `K_Darcy ⪯ K_SR` derived from
Stokes–Robin variational maximality over no-slip Darcy trials). -/
theorem porous_klinkenberg_loewner
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp]
    [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (μ p0 c0 vol : ℝ) (hμ : 0 < μ) (hp0 : 0 < p0) (hc0 : 0 < c0) (hvol : 0 < vol)
    (K_app K_SR K_Darcy : Matrix (Fin 3) (Fin 3) ℝ)
    (hdir : ∀ G : Fin 3 → ℝ,
      ∃ (Sm : Xm) (hp : Xp) (hm : Xm) (φ_SR φ_Darcy : Xm),
        sys.IsSolution 0 Sm 0 0 hp hm ∧
        sys.AdmissibleOdd 0 φ_SR ∧
        sys.AdmissibleOdd 0 φ_Darcy ∧
        2 * sys.ipM Sm φ_Darcy - sys.Eminus 0 φ_Darcy ≤
          2 * sys.ipM Sm φ_SR - sys.Eminus 0 φ_SR ∧
        0 ≤ 2 * sys.ipM Sm φ_Darcy - sys.Eminus 0 φ_Darcy ∧
        dotProduct G (K_app.mulVec G) = (μ * p0 * c0 / vol) * sys.ipM hm Sm ∧
        dotProduct G (K_SR.mulVec G) =
          (μ * p0 * c0 / vol) * (2 * sys.ipM Sm φ_SR - sys.Eminus 0 φ_SR) ∧
        dotProduct G (K_Darcy.mulVec G) =
          (μ * p0 * c0 / vol) * (2 * sys.ipM Sm φ_Darcy - sys.Eminus 0 φ_Darcy)) :
    LoewnerLe3 K_SR K_app ∧ LoewnerLe3 K_Darcy K_SR ∧ LoewnerLe3 0 K_Darcy := by
  have hfac : 0 ≤ μ * p0 * c0 / vol := by positivity
  refine ⟨fun G => ?_, fun G => ?_, fun G => ?_⟩
  · rcases hdir G with ⟨Sm, hp, hm, φ_SR, _, hsol, hadm, _, _, _, hKapp, hKSR, _⟩
    have hbound := (sys.master_bulk_odd_bounds Sm hp hm hsol).2.2.1 φ_SR hadm
    rw [hKapp, hKSR]
    exact mul_le_mul_of_nonneg_left hbound hfac
  · rcases hdir G with ⟨Sm, _, _, φ_SR, φ_Darcy, _, _, _, hle, _, _, hKSR, hKDarcy⟩
    rw [hKSR, hKDarcy]
    exact mul_le_mul_of_nonneg_left hle hfac
  · rcases hdir G with ⟨Sm, _, _, _, φ_Darcy, _, _, _, _, hnn, _, _, hKDarcy⟩
    rw [hKDarcy]
    simpa using mul_nonneg hfac hnn

/-- Theorem 2(a) zero-winding-vector vanishing for periodic porous media:
if the driving vector `G` is orthogonal to every pore-component winding vector so that
`S⁻ = Tpm ψ₀` for a zero-collision hydrostatic potential `ψ₀ ∈ ker L⁺ ∩ A_even(S⁻)`
with `trP ψ₀ = 0` (or `trP ψ₀ ∈ ran P0`), then `Q_bulk = 0` and
`Gᵀ K_app G = Gᵀ K_SR G = Gᵀ K_Darcy G = 0`. -/
theorem porous_zero_winding_vanishes
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp]
    [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys : ParityKineticSystem Xp Xm Hb)
    (μ p0 c0 vol : ℝ) (_hμ : 0 < μ) (_hp0 : 0 < p0) (_hc0 : 0 < c0) (_hvol : 0 < vol)
    (K_app K_SR K_Darcy : Matrix (Fin 3) (Fin 3) ℝ)
    (hloew : LoewnerLe3 K_SR K_app ∧ LoewnerLe3 K_Darcy K_SR ∧ LoewnerLe3 0 K_Darcy)
    (G : Fin 3 → ℝ) (Sm : Xm) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 Sm 0 0 hp hm)
    (hKapp : dotProduct G (K_app.mulVec G) = (μ * p0 * c0 / vol) * sys.ipM hm Sm)
    (ψ0 : Xp) (hadm0 : sys.AdmissibleEven Sm ψ0)
    (hLp0 : sys.Lp ψ0 = 0) (hTpm0 : sys.Tpm ψ0 = Sm)
    (hP0_tr : sys.scat.P0 (sys.trP ψ0) = sys.trP ψ0) :
    dotProduct G (K_app.mulVec G) = 0 ∧
    dotProduct G (K_SR.mulVec G) = 0 ∧
    dotProduct G (K_Darcy.mulVec G) = 0 := by
  have hE0 : sys.Eplus Sm 0 ψ0 = 0 := by
    unfold ParityKineticSystem.Eplus
    rw [hLp0, hTpm0, sub_self, sub_zero, map_zero, map_zero, LinearMap.zero_apply,
        (sys.scat.cayleyInv_ker_iff (sys.trP ψ0)).mpr hP0_tr, inner_zero_right]
    ring
  have hQ_le : sys.ipM hm Sm ≤ 0 := by
    have h := (sys.master_bulk_odd_bounds Sm hp hm hsol).2.2.2.1 ψ0 hadm0
    rwa [hE0] at h
  have hQ_nn : 0 ≤ sys.ipM hm Sm := (sys.master_bulk_odd_bounds Sm hp hm hsol).2.1
  have hQ0 : sys.ipM hm Sm = 0 := le_antisymm hQ_le hQ_nn
  have hKapp0 : dotProduct G (K_app.mulVec G) = 0 := by rw [hKapp, hQ0, mul_zero]
  have h1 : 0 ≤ dotProduct G (K_Darcy.mulVec G) := by simpa using hloew.2.2 G
  have h2 : dotProduct G (K_Darcy.mulVec G) ≤ dotProduct G (K_SR.mulVec G) := hloew.2.1 G
  have h3 : dotProduct G (K_SR.mulVec G) ≤ dotProduct G (K_app.mulVec G) := hloew.1 G
  exact ⟨hKapp0, by linarith, by linarith⟩

/-- Internal helper constructing the scaled collision-frequency system `L_δ = δ L_1`
(`δ > 0`) from a unit-collision system `sys1`. -/
private def scaleSystem
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp]
    [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys1 : ParityKineticSystem Xp Xm Hb) (δ : ℝ) (hδ : 0 < δ) :
    ParityKineticSystem Xp Xm Hb where
  ipP := sys1.ipP
  ipM := sys1.ipM
  ipP_symm := sys1.ipP_symm
  ipM_symm := sys1.ipM_symm
  Lp := δ • sys1.Lp
  Lm := δ • sys1.Lm
  Lp_symm := fun f g => by simp [sys1.Lp_symm]
  Lm_symm := fun f g => by simp [sys1.Lm_symm]
  Lp_nonneg := fun f => by simp [mul_nonneg hδ.le (sys1.Lp_nonneg f)]
  Lm_nonneg := fun f => by simp [mul_nonneg hδ.le (sys1.Lm_nonneg f)]
  inPerpP := sys1.inPerpP
  inPerpM := sys1.inPerpM
  Lp_range_inPerp := fun f => sys1.inPerpP_smul δ (sys1.Lp_range_inPerp f)
  Lm_range_inPerp := fun g => sys1.inPerpM_smul δ (sys1.Lm_range_inPerp g)
  inPerpP_add := sys1.inPerpP_add
  inPerpP_smul := sys1.inPerpP_smul
  inPerpM_add := sys1.inPerpM_add
  inPerpM_smul := sys1.inPerpM_smul
  Lp_pinv := δ⁻¹ • sys1.Lp_pinv
  Lm_pinv := δ⁻¹ • sys1.Lm_pinv
  Lp_pinv_spec := fun g hg v => by
    change sys1.ipP v (δ • sys1.Lp (δ⁻¹ • sys1.Lp_pinv g)) = sys1.ipP v g
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hδ), one_mul, sys1.Lp_pinv_spec g hg v]
  Lm_pinv_spec := fun g hg v => by
    change sys1.ipM v (δ • sys1.Lm (δ⁻¹ • sys1.Lm_pinv g)) = sys1.ipM v g
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hδ), one_mul, sys1.Lm_pinv_spec g hg v]
  Tmp := sys1.Tmp
  Tpm := sys1.Tpm
  scat := sys1.scat
  trP := sys1.trP
  trM := sys1.trM
  specP := sys1.specP
  specM := sys1.specM
  specP_zero := sys1.specP_zero
  specM_zero := sys1.specM_zero
  specP_add := sys1.specP_add
  specM_add := sys1.specM_add
  specP_smul := sys1.specP_smul
  specM_smul := sys1.specM_smul
  green_parity := sys1.green_parity

/-- Theorem 2(a) global Klinkenberg monotonicity under collision-frequency scaling `L_δ = δ L_1`:
directly from scaled solutions `IsScaledBulkSolution δ₁ (Sm G)` and `IsScaledBulkSolution δ₂ (Sm G)`
for all `0 < δ₁ ≤ δ₂`, testing `φ₁⁻ = (δ₁/δ₂) • h₂⁻` in Theorem 1(c)(1) for `L_{δ₁}` proves
`K_app(δ₂) ⪯ K_app(δ₁)` in the `3 × 3` Loewner order. -/
theorem porous_klinkenberg_monotone
    {Xp Xm Hb : Type*}
    [AddCommGroup Xp] [Module ℝ Xp]
    [AddCommGroup Xm] [Module ℝ Xm]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    (sys1 : ParityKineticSystem Xp Xm Hb)
    (μ1 p0 c0 vol : ℝ) (hμ : 0 < μ1) (hp0 : 0 < p0) (hc0 : 0 < c0) (hvol : 0 < vol)
    (δ1 δ2 : ℝ) (hδ1 : 0 < δ1) (hδ12 : δ1 ≤ δ2)
    (Sm : (Fin 3 → ℝ) → Xm)
    (K1 K2 : Matrix (Fin 3) (Fin 3) ℝ)
    (hsol1 : ∀ G : Fin 3 → ℝ, ∃ (hp1 : Xp) (hm1 : Xm),
      sys1.IsScaledBulkSolution δ1 (Sm G) hp1 hm1 ∧
      dotProduct G (K1.mulVec G) = (μ1 * p0 * c0 / (vol * δ1)) * sys1.ipM hm1 (Sm G))
    (hsol2 : ∀ G : Fin 3 → ℝ, ∃ (hp2 : Xp) (hm2 : Xm),
      sys1.IsScaledBulkSolution δ2 (Sm G) hp2 hm2 ∧
      dotProduct G (K2.mulVec G) = (μ1 * p0 * c0 / (vol * δ2)) * sys1.ipM hm2 (Sm G)) :
    LoewnerLe3 K2 K1 := by
  have hδ2 : 0 < δ2 := lt_of_lt_of_le hδ1 hδ12
  set sys_d1 := scaleSystem sys1 δ1 hδ1
  set sys_d2 := scaleSystem sys1 δ2 hδ2
  intro G
  rcases hsol1 G with ⟨hp1, hm1, hs1, hK1⟩
  rcases hsol2 G with ⟨hp2, hm2, hs2, hK2⟩
  have hsol_d1 : sys_d1.IsSolution 0 (Sm G) 0 0 hp1 hm1 := by
    refine ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, ?_⟩
    simpa [sys_d1, scaleSystem] using hs1.2.2.2.2
  have hsol_d2 : sys_d2.IsSolution 0 (Sm G) 0 0 hp2 hm2 := by
    refine ⟨hs2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2.1, ?_⟩
    simpa [sys_d2, scaleSystem] using hs2.2.2.2.2
  have hatt2 := (sys_d2.master_bulk_odd_bounds (Sm G) hp2 hm2 hsol_d2).2.2.2.2.1
  have hadm2_d2 : sys_d2.AdmissibleOdd 0 hm2 := hatt2.1
  have heq2 : 2 * sys_d2.ipM (Sm G) hm2 - sys_d2.Eminus 0 hm2 = sys_d2.ipM hm2 (Sm G) := hatt2.2
  -- Rescaled odd trial `φ₁ = (δ₁ / δ₂) • hm2` is admissible for `sys_d1`:
  set r : ℝ := δ1 / δ2
  set φ1 : Xm := r • hm2
  have hadm1 : sys_d1.AdmissibleOdd 0 φ1 := by
    refine ⟨sys1.specM_smul r hadm2_d2.1, ?_, ?_⟩
    · change sys1.inPerpP (sys1.Tmp (r • hm2))
      rw [map_smul]; exact sys1.inPerpP_smul r hadm2_d2.2.1
    · change sys1.scat.P0 (sys1.trM (r • hm2) - 0) = 0
      have hP0 : sys1.scat.P0 (sys1.trM hm2) = 0 := by simpa [sys_d2, scaleSystem] using hadm2_d2.2.2
      simp [map_smul, hP0]
  have hbound1 := (sys_d1.master_bulk_odd_bounds (Sm G) hp1 hm1 hsol_d1).2.2.1 φ1 hadm1
  -- Compare `Q2 / δ2` with `(2 ⟨Sm, φ1⟩ - E₋_{δ1}[φ1]) / δ1 ≤ Q1 / δ1`:
  have hLm_nn : 0 ≤ sys1.ipM hm2 (sys1.Lm hm2) := sys1.Lm_nonneg hm2
  have hM_nn : 0 ≤ ⟪sys1.trM hm2, sys1.scat.cayleyOp (sys1.trM hm2)⟫ :=
    sys1.scat.cayleyOp_nonneg _
  have hE1_expand : sys_d1.Eminus 0 φ1 =
      (δ1 * r ^ 2) * sys1.ipM hm2 (sys1.Lm hm2) +
      (δ1⁻¹ * r ^ 2) * sys1.ipP (sys1.Tmp hm2) (sys1.Lp_pinv (sys1.Tmp hm2)) +
      (2 * r ^ 2) * ⟪sys1.trM hm2, sys1.scat.cayleyOp (sys1.trM hm2)⟫ := by
    simp only [ParityKineticSystem.Eminus, sys_d1, scaleSystem, φ1, sub_zero, map_smul,
      LinearMap.smul_apply, smul_eq_mul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hE2_expand : sys_d2.Eminus 0 hm2 =
      δ2 * sys1.ipM hm2 (sys1.Lm hm2) +
      δ2⁻¹ * sys1.ipP (sys1.Tmp hm2) (sys1.Lp_pinv (sys1.Tmp hm2)) +
      2 * ⟪sys1.trM hm2, sys1.scat.cayleyOp (sys1.trM hm2)⟫ := by
    simp only [ParityKineticSystem.Eminus, sys_d2, scaleSystem, sub_zero, LinearMap.smul_apply,
      map_smul, smul_eq_mul]
  have hwork1 : sys_d1.ipM (Sm G) φ1 = r * sys1.ipM (Sm G) hm2 := by
    simp [sys_d1, scaleSystem, φ1]
  have hQ2_div : sys1.ipM hm2 (Sm G) / δ2 ≤
      (2 * sys_d1.ipM (Sm G) φ1 - sys_d1.Eminus 0 φ1) / δ1 := by
    rw [hwork1, hE1_expand]
    have heq2' : sys1.ipM hm2 (Sm G) = 2 * sys1.ipM (Sm G) hm2 - sys_d2.Eminus 0 hm2 := heq2.symm
    rw [heq2', hE2_expand]
    have hd1ne : δ1 ≠ 0 := ne_of_gt hδ1
    have hd2ne : δ2 ≠ 0 := ne_of_gt hδ2
    have hdiff :
        (2 * (r * sys1.ipM (Sm G) hm2) -
          ((δ1 * r ^ 2) * sys1.ipM hm2 (sys1.Lm hm2) +
            (δ1⁻¹ * r ^ 2) * sys1.ipP (sys1.Tmp hm2) (sys1.Lp_pinv (sys1.Tmp hm2)) +
            (2 * r ^ 2) * ⟪sys1.trM hm2, sys1.scat.cayleyOp (sys1.trM hm2)⟫)) / δ1 -
        (2 * sys1.ipM (Sm G) hm2 -
          (δ2 * sys1.ipM hm2 (sys1.Lm hm2) +
            δ2⁻¹ * sys1.ipP (sys1.Tmp hm2) (sys1.Lp_pinv (sys1.Tmp hm2)) +
            2 * ⟪sys1.trM hm2, sys1.scat.cayleyOp (sys1.trM hm2)⟫)) / δ2 =
        ((δ2 ^ 2 - δ1 ^ 2) / δ2 ^ 2) * sys1.ipM hm2 (sys1.Lm hm2) +
        (2 * (δ2 - δ1) / δ2 ^ 2) * ⟪sys1.trM hm2, sys1.scat.cayleyOp (sys1.trM hm2)⟫ := by
      simp only [r]; field_simp [hd1ne, hd2ne]; ring
    have hnn1 : 0 ≤ ((δ2 ^ 2 - δ1 ^ 2) / δ2 ^ 2) * sys1.ipM hm2 (sys1.Lm hm2) :=
      mul_nonneg (div_nonneg (by nlinarith) (sq_nonneg _)) hLm_nn
    have hnn2 : 0 ≤ (2 * (δ2 - δ1) / δ2 ^ 2) * ⟪sys1.trM hm2, sys1.scat.cayleyOp (sys1.trM hm2)⟫ :=
      mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) hM_nn
    linarith
  have hQ_ineq : sys1.ipM hm2 (Sm G) / δ2 ≤ sys1.ipM hm1 (Sm G) / δ1 :=
    hQ2_div.trans (div_le_div_of_nonneg_right hbound1 hδ1.le)
  rw [hK1, hK2]
  have hfac : 0 ≤ μ1 * p0 * c0 / vol := by positivity
  have hK1_eq : μ1 * p0 * c0 / (vol * δ1) * sys1.ipM hm1 (Sm G) =
      (μ1 * p0 * c0 / vol) * (sys1.ipM hm1 (Sm G) / δ1) := by ring
  have hK2_eq : μ1 * p0 * c0 / (vol * δ2) * sys1.ipM hm2 (Sm G) =
      (μ1 * p0 * c0 / vol) * (sys1.ipM hm2 (Sm G) / δ2) := by ring
  rw [hK1_eq, hK2_eq]
  exact mul_le_mul_of_nonneg_left hQ_ineq hfac

/-! ## Part (b): Universal Two-Sided Kramers Viscous Slip Bracket -/

/-- Theorem 2(b), Eq. (5.4): Universal two-sided Kramers viscous slip bracket.
From the circular-pipe lower bound `G_P(δ, α) ≥ δ/4 + (√π/2)((2-α)/α)`, the Chapman–Enskog
stress upper bound `G_P(δ, α) ≤ δ/4 + √2 B_norm ((2-α)/α) + C / δ`, and the continuum
asymptotic expansion `G_P(δ, α) - δ/4 → σ_P` as `δ → ∞`, it follows that
`(√π/2)((2-α)/α) ≤ σ_P ≤ √2 B_norm ((2-α)/α)`. -/
theorem kramers_slip_bracket
    (G_P : ℝ → ℝ) (α σ_P B_norm C : ℝ)
    (_hα0 : 0 < α) (_hα1 : α ≤ 1)
    (hlo : ∀ δ : ℝ, 0 < δ → δ / 4 + (Real.sqrt Real.pi / 2) * ((2 - α) / α) ≤ G_P δ)
    (hhi : ∀ δ : ℝ, 0 < δ → G_P δ ≤ δ / 4 + Real.sqrt 2 * B_norm * ((2 - α) / α) + C / δ)
    (hlim : Tendsto (fun δ : ℝ => G_P δ - δ / 4) atTop (𝓝 σ_P)) :
    (Real.sqrt Real.pi / 2) * ((2 - α) / α) ≤ σ_P ∧
    σ_P ≤ Real.sqrt 2 * B_norm * ((2 - α) / α) := by
  constructor
  · have hev : ∀ᶠ (δ : ℝ) in atTop,
        (Real.sqrt Real.pi / 2) * ((2 - α) / α) ≤ G_P δ - δ / 4 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      linarith [hlo δ hδ]
    exact ge_of_tendsto hlim hev
  · have hlim_hi : Tendsto (fun δ : ℝ => Real.sqrt 2 * B_norm * ((2 - α) / α) + C / δ)
        atTop (𝓝 (Real.sqrt 2 * B_norm * ((2 - α) / α))) := by
      have h0 : Tendsto (fun δ : ℝ => C / δ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using tendsto_const_nhds.add h0
    have hev : ∀ᶠ (δ : ℝ) in atTop,
        G_P δ - δ / 4 ≤ Real.sqrt 2 * B_norm * ((2 - α) / α) + C / δ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      linarith [hhi δ hδ]
    exact le_of_tendsto_of_tendsto hlim hlim_hi hev

/-- Theorem 2(b), Eq. (5.5): Closed-form Kramers bracket for BGK, ES-BGK, Shakhov, and
cutoff Maxwell molecules (`B_{nz} = ξ_n ξ_z`, where `⟨ξ₀ ξ₂, ξ₀ ξ₂⟩_{H_+} = √(2/π)`):
`(√π/2)((2-α)/α) ≤ σ_P ≤ (2/√π)((2-α)/α)`. -/
theorem kramers_slip_closed
    (G_P : ℝ → ℝ) (α σ_P C : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlo : ∀ δ : ℝ, 0 < δ → δ / 4 + (Real.sqrt Real.pi / 2) * ((2 - α) / α) ≤ G_P δ)
    (hhi : ∀ δ : ℝ, 0 < δ →
      G_P δ ≤ δ / 4 + Real.sqrt 2 *
        halfRangeInner (fun ξ => ξ 0 * ξ 2) (fun ξ => ξ 0 * ξ 2) * ((2 - α) / α) + C / δ)
    (hlim : Tendsto (fun δ : ℝ => G_P δ - δ / 4) atTop (𝓝 σ_P)) :
    (Real.sqrt Real.pi / 2) * ((2 - α) / α) ≤ σ_P ∧
    σ_P ≤ (2 / Real.sqrt Real.pi) * ((2 - α) / α) := by
  have hbr := kramers_slip_bracket G_P α σ_P
    (halfRangeInner (fun ξ => ξ 0 * ξ 2) (fun ξ => ξ 0 * ξ 2)) C hα0 hα1 hlo hhi hlim
  rw [Moments.halfRangeInner_xi0_xi2_sq] at hbr
  have hcoef : Real.sqrt 2 * Real.sqrt (2 / Real.pi) = 2 / Real.sqrt Real.pi := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), ← mul_div_assoc,
        Real.mul_self_sqrt (by norm_num)]
  rw [hcoef] at hbr
  exact hbr

/-! ## Part (c): Optimal Radial-Weight Cauchy–Schwarz Upper Bound -/

/-- Theorem 2(c), Eq. (5.6): Pointwise-optimal Cauchy–Schwarz radial-weight inequality over
Lebesgue integrals on `(0, ∞)`. For `A, B, C > 0`, let `d(u) = A + B u + C u²` and
`I := ∫_0^∞ (u³ e^(-u²/2)) / d(u) du`. For every admissible weight `w` satisfying
`𝔼[u² w(u)] = 2` (and integrability), `4 / I ≤ 𝔼[d(u) u² w(u)²]`, with equality at
`w*(u) = (2 / I) / d(u)`. -/
theorem duct_radial_weight_opt
    (A B C : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C)
    (w : ℝ → ℝ)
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
      (A + B * u + C * u ^ 2) * (wStar u) ^ 2 * u ^ 3 * Real.exp (-(u ^ 2) / 2)) = 4 / I := by
  intro I wStar
  have hd_pos : ∀ u : ℝ, 0 < u → 0 < A + B * u + C * u ^ 2 := fun u hu => by nlinarith
  have hI_pos : 0 < I := by
    set c0 : ℝ := Real.exp (-2) / (A + 2 * B + 4 * C)
    have hc0_pos : 0 < c0 := div_pos (Real.exp_pos _) (by nlinarith)
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le zero_lt_one hu.1
    have hmono1 : ∫ u in Set.Icc (1 : ℝ) 2,
        (u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (A + B * u + C * u ^ 2) ≤ I :=
      MeasureTheory.setIntegral_mono_set hint_inv
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
          have hu0 : (0 : ℝ) < u := hu
          have := hd_pos u hu0; positivity)
        (Filter.Eventually.of_forall fun _ hu => hsub hu)
    have hmono2 : ∫ _ in Set.Icc (1 : ℝ) 2, c0 ≤
        ∫ u in Set.Icc (1 : ℝ) 2,
          (u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (A + B * u + C * u ^ 2) := by
      apply MeasureTheory.setIntegral_mono_on continuousOn_const.integrableOn_Icc
        (hint_inv.mono_set hsub) measurableSet_Icc
      intro u hu
      have hu1 : 1 ≤ u := hu.1
      have hu2 : u ≤ 2 := hu.2
      have hu0 : (0 : ℝ) < u := by linarith
      have hnum : Real.exp (-2) ≤ u ^ 3 * Real.exp (-(u ^ 2) / 2) := by
        have he : Real.exp (-2) ≤ Real.exp (-(u ^ 2) / 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
        nlinarith [Real.exp_pos (-2)]
      have hu2sq : u ^ 2 ≤ 4 := by nlinarith
      have hden : A + B * u + C * u ^ 2 ≤ A + 2 * B + 4 * C := by nlinarith
      exact div_le_div₀ (by positivity) hnum (hd_pos u hu0) hden
    have hc_int : ∫ _ in Set.Icc (1 : ℝ) 2, c0 = c0 := by
      rw [MeasureTheory.setIntegral_const]
      simp; ring
    linarith
  refine ⟨hI_pos, ?_, ?_, ?_⟩
  · set t : ℝ := 2 / I
    set f1 : ℝ → ℝ := fun u => (A + B * u + C * u ^ 2) * (w u) ^ 2 * u ^ 3 * Real.exp (-(u ^ 2) / 2)
    set f2 : ℝ → ℝ := fun u => w u * u ^ 3 * Real.exp (-(u ^ 2) / 2)
    set f3 : ℝ → ℝ := fun u => (u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (A + B * u + C * u ^ 2)
    have hnn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), ((f1 u - 2 * t * f2 u) + t ^ 2 * f3 u) := by
      apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      intro u hu
      have hd := hd_pos u hu
      have hdne : A + B * u + C * u ^ 2 ≠ 0 := ne_of_gt hd
      have hu3 : 0 ≤ u ^ 3 * Real.exp (-(u ^ 2) / 2) := by
        have : (0 : ℝ) < u := hu; positivity
      have hpt : (f1 u - 2 * t * f2 u) + t ^ 2 * f3 u =
          (((A + B * u + C * u ^ 2) * w u - t) ^ 2 / (A + B * u + C * u ^ 2)) *
            (u ^ 3 * Real.exp (-(u ^ 2) / 2)) := by
        apply mul_right_cancel₀ hdne
        dsimp only [f1, f2, f3]
        have h1 : (u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (A + B * u + C * u ^ 2) *
            (A + B * u + C * u ^ 2) = u ^ 3 * Real.exp (-(u ^ 2) / 2) :=
          div_mul_cancel₀ _ hdne
        have h2 : ((A + B * u + C * u ^ 2) * w u - t) ^ 2 / (A + B * u + C * u ^ 2) *
            (A + B * u + C * u ^ 2) = ((A + B * u + C * u ^ 2) * w u - t) ^ 2 :=
          div_mul_cancel₀ _ hdne
        linear_combination t ^ 2 * h1 - (u ^ 3 * Real.exp (-(u ^ 2) / 2)) * h2
      rw [hpt]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hd)) hu3
    have hsplit : ∫ u in Set.Ioi (0 : ℝ), ((f1 u - 2 * t * f2 u) + t ^ 2 * f3 u) =
        (∫ u in Set.Ioi (0 : ℝ), f1 u) - 2 * t * 2 + t ^ 2 * I := by
      have h1 := MeasureTheory.integral_add (μ := volume.restrict (Set.Ioi 0))
        (f := fun u => f1 u - 2 * t * f2 u) (g := fun u => t ^ 2 * f3 u)
        (hint_w.sub (hint_norm.const_mul (2 * t))) (hint_inv.const_mul (t ^ 2))
      have h2 := MeasureTheory.integral_sub (μ := volume.restrict (Set.Ioi 0))
        (f := f1) (g := fun u => 2 * t * f2 u)
        hint_w (hint_norm.const_mul (2 * t))
      rw [h1, h2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      simp only [f2, f3, hnorm, I]
    rw [hsplit] at hnn
    have halg : 2 * t * 2 - t ^ 2 * I = 4 / I := by
      simp only [t]; field_simp [ne_of_gt hI_pos]; ring
    linarith
  · have hcongr : (∫ u in Set.Ioi (0 : ℝ), wStar u * u ^ 3 * Real.exp (-(u ^ 2) / 2)) =
        ∫ u in Set.Ioi (0 : ℝ),
          (2 / I) * ((u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (A + B * u + C * u ^ 2)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      dsimp only [wStar]; ring
    rw [hcongr, MeasureTheory.integral_const_mul]
    exact div_mul_cancel₀ 2 (ne_of_gt hI_pos)
  · have hcongr : (∫ u in Set.Ioi (0 : ℝ),
        (A + B * u + C * u ^ 2) * (wStar u) ^ 2 * u ^ 3 * Real.exp (-(u ^ 2) / 2)) =
        ∫ u in Set.Ioi (0 : ℝ),
          (4 / I ^ 2) * ((u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (A + B * u + C * u ^ 2)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hdne : A + B * u + C * u ^ 2 ≠ 0 := ne_of_gt (hd_pos u hu)
      dsimp only [wStar]
      field_simp [hdne, ne_of_gt hI_pos]
      ring
    rw [hcongr, MeasureTheory.integral_const_mul]
    change (4 / I ^ 2) * I = 4 / I
    field_simp [ne_of_gt hI_pos]

end RarefiedGasSlip

end
