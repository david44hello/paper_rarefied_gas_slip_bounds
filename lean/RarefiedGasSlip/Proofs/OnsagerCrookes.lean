-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RarefiedGasSlip.Proofs.Master
public import RarefiedGasSlip.Proofs.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 5: 2×2 Onsager–Schur Loewner Bounds & 3D Crookes Radiometric Ceiling

Formalizes the Theorem 5 statements of version 1 of the paper:
- Part (a): Symmetry (`L_PT = L_TP`), strict positivity, Loewner matrix sandwich
  `B G₋⁻¹ Bᵀ ⪯ L ⪯ G₊` (Eq. (8.1)), 2×2 Weyl determinant monotonicity, and all four
  Schur-complement / Loewner-elliptope ceilings (Eq. (8.2)).
- Part (b)(i): Takata–Cayley reciprocity identity (Eq. (8.3)) and strict dissipation
  orthogonality between drag and radiometric solutions.
- Part (b)(ii): Universal Crookes radiometric force ceiling (Eq. (8.4)), terminal-speed ceiling
  (Eq. (8.5)), 3×3 anisotropic drag-tensor velocity ceiling, and Maxwell specialization (Eq. (8.6)).
- Part (b)(iii): Exact iff criterion for temperature-shift sharpening `inf_{T̄}`, sufficiency of
  an orthogonal involution `P` reversing `ê`, and the explicit collisionless asymmetric-`α`
  rectangular prism counterexample.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace BigOperators Matrix

namespace RarefiedGasSlip

/-! ## Part (a): 2×2 Onsager Matrix Loewner Sandwich, Weyl Monotonicity, and Schur/Elliptope Ceilings -/

namespace Sym2x2

/-- Internal positive semidefiniteness helper `∀ x₁ x₂, 0 ≤ xᵀ M x`. -/
def PosSemidef (M : Sym2x2) : Prop :=
  ∀ x1 x2 : ℝ, 0 ≤ M.quad x1 x2

/-- Positive semidefiniteness characterization for `2 × 2` symmetric matrices:
`M.PosSemidef ↔ 0 ≤ M.a ∧ 0 ≤ M.d ∧ 0 ≤ M.det`. -/
theorem posSemidef_iff (M : Sym2x2) :
    M.PosSemidef ↔ 0 ≤ M.a ∧ 0 ≤ M.d ∧ 0 ≤ M.det := by
  constructor
  · intro h
    have ha : 0 ≤ M.a := by simpa [quad] using h 1 0
    have hd : 0 ≤ M.d := by simpa [quad] using h 0 1
    refine ⟨ha, hd, ?_⟩
    by_cases ha0 : M.a = 0
    · have hb0 : M.b = 0 := by
        by_contra hb
        have h1 := h (-M.d - 1) (if 0 < M.b then 1 else -1)
        by_cases hbp : 0 < M.b
        · have h' := h (-(M.d + 1) / (2 * M.b)) 1
          simp only [quad, ha0, zero_mul, zero_add, one_pow, mul_one] at h'
          have hmul : 2 * M.b * (-(M.d + 1) / (2 * M.b)) = -(M.d + 1) := by
            field_simp [ne_of_gt hbp]
          linarith
        · have hbn : M.b < 0 := lt_of_le_of_ne (not_lt.mp hbp) hb
          have h' := h (-(M.d + 1) / (2 * M.b)) 1
          simp only [quad, ha0, zero_mul, zero_add, one_pow, mul_one] at h'
          have hmul : 2 * M.b * (-(M.d + 1) / (2 * M.b)) = -(M.d + 1) := by
            field_simp [ne_of_lt hbn]
          linarith
      simp [det, ha0, hb0]
    · have hap : 0 < M.a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := h (-M.b) M.a
      simp only [quad] at h1
      have hfac : M.a * (-M.b) ^ 2 + 2 * M.b * (-M.b) * M.a + M.d * M.a ^ 2 =
          M.a * (M.a * M.d - M.b ^ 2) := by ring
      rw [hfac] at h1
      unfold det
      nlinarith
  · rintro ⟨ha, hd, hdet⟩ x1 x2
    unfold quad det at *
    by_cases ha0 : M.a = 0
    · have hb0 : M.b = 0 := by nlinarith
      simp only [ha0, hb0, zero_mul, mul_zero, zero_add]
      exact mul_nonneg hd (sq_nonneg x2)
    · have hap : 0 < M.a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hcs : M.a * (M.a * x1 ^ 2 + 2 * M.b * x1 * x2 + M.d * x2 ^ 2) =
          (M.a * x1 + M.b * x2) ^ 2 + (M.a * M.d - M.b ^ 2) * x2 ^ 2 := by ring
      have hnn : 0 ≤ (M.a * x1 + M.b * x2) ^ 2 + (M.a * M.d - M.b ^ 2) * x2 ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
      nlinarith

lemma le_iff_diff_posSemidef (A B : Sym2x2) :
    A.le B ↔ (Sym2x2.mk (B.a - A.a) (B.b - A.b) (B.d - A.d)).PosSemidef := by
  constructor <;> intro h x1 x2
  · have := h x1 x2; unfold quad at *; linarith
  · have := h x1 x2; unfold quad at *; linarith

/-- Elementary 2×2 Weyl determinant monotonicity (Horn & Johnson Thm 7.7.4):
if `0 ≺ A ⪯ B`, then `A.det ≤ B.det` and `0 < B.a`, `0 < B.d`, `0 < B.det`. -/
theorem weyl_det_mono {A B : Sym2x2} (hA : A.PosDef) (hle : A.le B) :
    A.det ≤ B.det ∧ 0 < B.a ∧ 0 < B.d ∧ 0 < B.det := by
  have hdiff := (posSemidef_iff _).mp ((le_iff_diff_posSemidef A B).mp hle)
  rcases hdiff with ⟨hda, hdd, hddet⟩
  dsimp [det] at hddet
  have hAa : 0 < A.a := hA.1
  have hAdet : 0 < A.det := hA.2
  have hAd : 0 < A.d := by unfold det at hAdet; nlinarith [sq_nonneg A.b]
  have hBa : 0 < B.a := by linarith
  have hBd : 0 < B.d := by linarith
  -- Algebraic identity:
  -- `A.a * (B.det - A.det) = A.a * ((B.a - A.a)(B.d - A.d) - (B.b - A.b)²)
  --   + (A.a*(B.d - A.d)) * ...`: even cleaner!
  -- Write `Δa = B.a - A.a ≥ 0`, `Δd = B.d - A.d ≥ 0`, `Δb = B.b - A.b`, `Δa*Δd ≥ Δb²`.
  -- `B.det - A.det = (A.a + Δa)(A.d + Δd) - (A.b + Δb)² - (A.a A.d - A.b²)`
  --               `= (Δa Δd - Δb²) + (A.a Δd + A.d Δa - 2 A.b Δb)`!
  -- And `A.a Δd + A.d Δa - 2 A.b Δb ≥ 0` because:
  -- `(A.a Δd + A.d Δa)² - (2 A.b Δb)² = (A.a Δd - A.d Δa)² + 4 A.a A.d Δa Δd - 4 A.b² Δb²`
  -- `≥ 4 (A.a A.d - A.b²) Δa Δd + 4 A.b² (Δa Δd - Δb²) ≥ 0`!!
  set Δa := B.a - A.a
  set Δb := B.b - A.b
  set Δd := B.d - A.d
  have hcross_nn : 0 ≤ A.a * Δd + A.d * Δa - 2 * A.b * Δb := by
    have hsum_nn : 0 ≤ A.a * Δd + A.d * Δa :=
      add_nonneg (mul_nonneg (le_of_lt hAa) hdd) (mul_nonneg (le_of_lt hAd) hda)
    have hsq : (2 * A.b * Δb) ^ 2 ≤ (A.a * Δd + A.d * Δa) ^ 2 := by
      have hid : (A.a * Δd + A.d * Δa) ^ 2 - (2 * A.b * Δb) ^ 2 =
          (A.a * Δd - A.d * Δa) ^ 2 + 4 * A.det * (Δa * Δd) +
            4 * A.b ^ 2 * (Δa * Δd - Δb ^ 2) := by
        unfold det; ring
      have h1 : 0 ≤ (A.a * Δd - A.d * Δa) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 4 * A.det * (Δa * Δd) :=
        mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hAdet)) (mul_nonneg hda hdd)
      have h3 : 0 ≤ 4 * A.b ^ 2 * (Δa * Δd - Δb ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hddet
      linarith
    nlinarith
  have hdet_diff : B.det - A.det = (Δa * Δd - Δb ^ 2) + (A.a * Δd + A.d * Δa - 2 * A.b * Δb) := by
    simp only [det, Δa, Δb, Δd]; ring
  have hdet_le : A.det ≤ B.det := by linarith
  exact ⟨hdet_le, hBa, hBd, lt_of_lt_of_le hAdet hdet_le⟩

/-- Theorem 5(a), Eq. (8.2): Schur-complement TPD stall-ratio ceiling, Onsager coupling
efficiency ceiling, and both Loewner-elliptope off-diagonal bounds. -/
theorem onsager_schur_elliptope_ceilings
    {L_low L L_high : Sym2x2}
    (hlow : L_low.PosDef) (hle1 : L_low.le L) (hle2 : L.le L_high) :
    (L.b / L.a) ^ 2 ≤ L_high.d / L_low.a - L_low.det / L_high.a ^ 2 ∧
    L.b ^ 2 / (L.a * L.d) ≤ 1 - L_low.det / (L_high.a * L_high.d) ∧
    (L.b - L_low.b) ^ 2 ≤ (L_high.a - L_low.a) * (L_high.d - L_low.d) ∧
    (L_high.b - L.b) ^ 2 ≤ (L_high.a - L_low.a) * (L_high.d - L_low.d) := by
  rcases weyl_det_mono hlow hle1 with ⟨hdet_le, hLa, hLd, hLdet⟩
  have hle_trans : L_low.le L_high := fun x1 x2 => (hle1 x1 x2).trans (hle2 x1 x2)
  rcases weyl_det_mono hlow hle_trans with ⟨_, hHa, hHd, _⟩
  have h1 := (posSemidef_iff _).mp ((le_iff_diff_posSemidef L_low L).mp hle1)
  have h2 := (posSemidef_iff _).mp ((le_iff_diff_posSemidef L L_high).mp hle2)
  rcases h1 with ⟨ha1, hd1, hdet1⟩
  rcases h2 with ⟨ha2, hd2, hdet2⟩
  dsimp [det] at hdet1 hdet2
  have hLowa : 0 < L_low.a := hlow.1
  have hLowdet : 0 < L_low.det := hlow.2
  have hLa_le_Ha : L.a ≤ L_high.a := by linarith
  have hLd_le_Hd : L.d ≤ L_high.d := by linarith
  have hLowa_le_La : L_low.a ≤ L.a := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `(L.b / L.a)² = L.d / L.a - L.det / L.a² ≤ L_high.d / L_low.a - L_low.det / L_high.a²`
    have hid : (L.b / L.a) ^ 2 = L.d / L.a - L.det / L.a ^ 2 := by
      unfold det; field_simp [ne_of_gt hLa]; ring
    rw [hid]
    have ht1 : L.d / L.a ≤ L_high.d / L_low.a := by
      rw [div_le_div_iff₀ hLa hLowa]
      nlinarith
    have ht2 : L_low.det / L_high.a ^ 2 ≤ L.det / L.a ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hHa) (sq_pos_of_pos hLa)]
      have hsq : L.a ^ 2 ≤ L_high.a ^ 2 := by nlinarith
      nlinarith
    linarith
  · -- `L.b² / (L.a * L.d) = 1 - L.det / (L.a * L.d) ≤ 1 - L_low.det / (L_high.a * L_high.d)`
    have hid : L.b ^ 2 / (L.a * L.d) = 1 - L.det / (L.a * L.d) := by
      unfold det; field_simp [ne_of_gt hLa, ne_of_gt hLd]; ring
    rw [hid]
    have ht : L_low.det / (L_high.a * L_high.d) ≤ L.det / (L.a * L.d) := by
      rw [div_le_div_iff₀ (mul_pos hHa hHd) (mul_pos hLa hLd)]
      have hprod : L.a * L.d ≤ L_high.a * L_high.d := by nlinarith
      exact mul_le_mul hdet_le hprod (mul_nonneg (le_of_lt hLa) (le_of_lt hLd)) (le_of_lt hLdet)
    linarith
  · -- `(L.b - L_low.b)² ≤ (L.a - L_low.a)(L.d - L_low.d) ≤ (L_high.a - L_low.a)(L_high.d - L_low.d)`
    have hstep1 : (L.b - L_low.b) ^ 2 ≤ (L.a - L_low.a) * (L.d - L_low.d) := by linarith
    have hstep2 : (L.a - L_low.a) * (L.d - L_low.d) ≤
        (L_high.a - L_low.a) * (L_high.d - L_low.d) := by nlinarith
    exact hstep1.trans hstep2
  · -- `(L_high.b - L.b)² ≤ (L_high.a - L.a)(L_high.d - L.d) ≤ (L_high.a - L_low.a)(L_high.d - L_low.d)`
    have hstep1 : (L_high.b - L.b) ^ 2 ≤ (L_high.a - L.a) * (L_high.d - L.d) := by linarith
    have hstep2 : (L_high.a - L.a) * (L_high.d - L.d) ≤
        (L_high.a - L_low.a) * (L_high.d - L_low.d) := by nlinarith
    exact hstep1.trans hstep2

lemma congruenceInv_opt (b11 b12 b21 b22 x1 x2 : ℝ) (G : Sym2x2) (hdet : G.det ≠ 0) :
    let rhs1 := x1 * b11 + x2 * b21
    let rhs2 := x1 * b12 + x2 * b22
    let c1 := (G.d * rhs1 - G.b * rhs2) / G.det
    let c2 := (-G.b * rhs1 + G.a * rhs2) / G.det
    2 * (c1 * rhs1 + c2 * rhs2) - G.quad c1 c2 =
      (Sym2x2.congruenceInv b11 b12 b21 b22 G).quad x1 x2 := by
  rcases G with ⟨a, b, d⟩
  intro rhs1 rhs2 c1 c2
  have hΔ : a * d - b ^ 2 ≠ 0 := hdet
  set invΔ := (a * d - b ^ 2)⁻¹
  have hinv : invΔ * (a * d - b ^ 2) = 1 := inv_mul_cancel₀ hΔ
  have hgoal : 2 * (c1 * rhs1 + c2 * rhs2) - (Sym2x2.mk a b d).quad c1 c2 =
      (d * rhs1 ^ 2 - 2 * b * rhs1 * rhs2 + a * rhs2 ^ 2) * invΔ := by
    dsimp only [c1, c2, Sym2x2.quad, Sym2x2.det]
    simp only [div_eq_mul_inv]
    change 2 * ((d * rhs1 - b * rhs2) * invΔ * rhs1 + (-b * rhs1 + a * rhs2) * invΔ * rhs2) -
        (a * ((d * rhs1 - b * rhs2) * invΔ) ^ 2 +
          2 * b * ((d * rhs1 - b * rhs2) * invΔ) * ((-b * rhs1 + a * rhs2) * invΔ) +
          d * ((-b * rhs1 + a * rhs2) * invΔ) ^ 2) = _
    linear_combination -(d * rhs1 ^ 2 - 2 * b * rhs1 * rhs2 + a * rhs2 ^ 2) * invΔ * hinv
  rw [hgoal]
  dsimp only [rhs1, rhs2, congruenceInv, quad, det]
  simp only [div_eq_mul_inv]
  ring

end Sym2x2

namespace ParityKineticSystem

variable {Xp Xm Hb : Type*}
  [AddCommGroup Xp] [Module ℝ Xp]
  [AddCommGroup Xm] [Module ℝ Xm]
  [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
variable (sys : ParityKineticSystem Xp Xm Hb)

/-- Theorem 5(a): Onsager reciprocity `L_PT = L_TP` from velocity-reversed Green's identity
and self-adjointness of `M⁻¹`. -/
theorem onsager_reciprocity
    (SP ST : Xm) (hpP hpT : Xp) (hmP hmT : Xm)
    (hsolP : sys.IsSolution 0 SP 0 0 hpP hmP)
    (hsolT : sys.IsSolution 0 ST 0 0 hpT hmT) :
    sys.ipM SP hmT = sys.ipM hmP ST := by
  rcases hsolP with ⟨hspPP, hspPM, hP1, hP2, hPBC⟩
  rcases hsolT with ⟨hspTP, hspTM, hT1, hT2, hTBC⟩
  have hgreen1 := sys.green_parity hpP hmT hspPP hspTM
  have hgreen2 := sys.green_parity hpT hmP hspTP hspPM
  have hCP : sys.trM hmP = sys.scat.cayleyInv (sys.trP hpP) := by
    have := (sys.scat.bc_iff_cayleyInv (sys.trP hpP) (sys.trM hmP) 0 0).mp hPBC
    simpa using this
  have hCT : sys.trM hmT = sys.scat.cayleyInv (sys.trP hpT) := by
    have := (sys.scat.bc_iff_cayleyInv (sys.trP hpT) (sys.trM hmT) 0 0).mp hTBC
    simpa using this
  have hbdry : ⟪sys.trP hpP, sys.trM hmT⟫ = ⟪sys.trP hpT, sys.trM hmP⟫ := by
    rw [hCT, hCP, ← sys.scat.cayleyInv_inner, real_inner_comm]
  -- `⟨SP, hmT⟩ = ⟨Tpm hpP + Lm hmP, hmT⟩` and `⟨hmP, ST⟩ = ⟨hmP, Tpm hpT + Lm hmT⟩`
  have h1 : sys.ipM SP hmT = sys.ipM (sys.Tpm hpP) hmT + sys.ipM (sys.Lm hmP) hmT := by
    rw [← hP2, map_add, LinearMap.add_apply]
  have h2 : sys.ipM hmP ST = sys.ipM hmP (sys.Tpm hpT) + sys.ipM hmP (sys.Lm hmT) := by
    rw [← hT2, map_add]
  have h3 : sys.ipP hpP (sys.Tmp hmT) = -sys.ipP hpP (sys.Lp hpT) := by
    have : sys.Tmp hmT = -sys.Lp hpT := eq_neg_of_add_eq_zero_left hT1
    rw [this, map_neg]
  have h4 : sys.ipP hpT (sys.Tmp hmP) = -sys.ipP hpT (sys.Lp hpP) := by
    have : sys.Tmp hmP = -sys.Lp hpP := eq_neg_of_add_eq_zero_left hP1
    rw [this, map_neg]
  have hsymL : sys.ipP hpP (sys.Lp hpT) = sys.ipP hpT (sys.Lp hpP) := by
    rw [sys.Lp_symm, sys.ipP_symm]
  have hsymM : sys.ipM (sys.Lm hmP) hmT = sys.ipM hmP (sys.Lm hmT) := (sys.Lm_symm hmP hmT).symm
  have hsymT : sys.ipM hmP (sys.Tpm hpT) = sys.ipM (sys.Tpm hpT) hmP := sys.ipM_symm _ _
  linarith

/-- Theorem 5(a), Eq. (8.1): Two-sided Loewner matrix sandwich `B G₋⁻¹ Bᵀ ⪯ L ⪯ G₊`
(with `L.PosDef` whenever `L_low.PosDef`, and no extra subspace linearity hypotheses). -/
theorem onsager_loewner_sandwich
    (SP ST : Xm) (hpP hpT : Xp) (hmP hmT : Xm)
    (hsolP : sys.IsSolution 0 SP 0 0 hpP hmP)
    (hsolT : sys.IsSolution 0 ST 0 0 hpT hmT)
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
    Llow.le L ∧ L.le Gp ∧ (Llow.PosDef → L.PosDef) := by
  intro L Gm Gp Llow
  have hrecip := sys.onsager_reciprocity SP ST hpP hpT hmP hmT hsolP hsolT
  have hperp_φ_lin : ∀ c1 c2 : ℝ, sys.inPerpP (sys.Tmp (c1 • φP + c2 • φT)) := by
    intro c1 c2
    rw [map_add, map_smul, map_smul]
    exact sys.inPerpP_add (sys.inPerpP_smul c1 hadmφP.2.1) (sys.inPerpP_smul c2 hadmφT.2.1)
  have hperp_ψ_lin : ∀ x1 x2 : ℝ,
      sys.inPerpM ((x1 • SP + x2 • ST) - sys.Tpm (x1 • ψP + x2 • ψT)) := by
    intro x1 x2
    have hsplit : (x1 • SP + x2 • ST) - sys.Tpm (x1 • ψP + x2 • ψT) =
        x1 • (SP - sys.Tpm ψP) + x2 • (ST - sys.Tpm ψT) := by
      simp only [map_add, map_smul]; module
    rw [hsplit]
    exact sys.inPerpM_add (sys.inPerpM_smul x1 hadmψP.2) (sys.inPerpM_smul x2 hadmψT.2)
  have hlin_sol : ∀ x1 x2 : ℝ,
      sys.IsSolution 0 (x1 • SP + x2 • ST) 0 0 (x1 • hpP + x2 • hpT) (x1 • hmP + x2 • hmT) := by
    intro x1 x2
    rcases hsolP with ⟨hspPP, hspPM, hP1, hP2, hPBC⟩
    rcases hsolT with ⟨hspTP, hspTM, hT1, hT2, hTBC⟩
    refine ⟨sys.specP_add (sys.specP_smul x1 hspPP) (sys.specP_smul x2 hspTP),
            sys.specM_add (sys.specM_smul x1 hspPM) (sys.specM_smul x2 hspTM), ?_, ?_, ?_⟩
    · simp only [map_add, map_smul]
      calc x1 • sys.Tmp hmP + x2 • sys.Tmp hmT + (x1 • sys.Lp hpP + x2 • sys.Lp hpT)
          = x1 • (sys.Tmp hmP + sys.Lp hpP) + x2 • (sys.Tmp hmT + sys.Lp hpT) := by module
        _ = 0 := by rw [hP1, hT1]; simp
    · simp only [map_add, map_smul]
      calc x1 • sys.Tpm hpP + x2 • sys.Tpm hpT + (x1 • sys.Lm hmP + x2 • sys.Lm hmT)
          = x1 • (sys.Tpm hpP + sys.Lm hmP) + x2 • (sys.Tpm hpT + sys.Lm hmT) := by module
        _ = x1 • SP + x2 • ST := by rw [hP2, hT2]
    · simp only [map_add, map_smul, map_zero, sub_zero, add_zero] at hPBC hTBC ⊢
      have h1 := congrArg (x1 • ·) hPBC
      have h2 := congrArg (x2 • ·) hTBC
      have hsum := congrArg₂ (· + ·) h1 h2
      simp only [smul_sub, smul_add] at hsum ⊢
      calc x1 • sys.trP hpP + x2 • sys.trP hpT - (x1 • sys.trM hmP + x2 • sys.trM hmT)
          = (x1 • sys.trP hpP - x1 • sys.trM hmP) + (x2 • sys.trP hpT - x2 • sys.trM hmT) := by abel
        _ = (x1 • sys.scat.K (sys.trP hpP) + x1 • sys.scat.K (sys.trM hmP)) +
            (x2 • sys.scat.K (sys.trP hpT) + x2 • sys.scat.K (sys.trM hmT)) := hsum
        _ = x1 • sys.scat.K (sys.trP hpP) + x2 • sys.scat.K (sys.trP hpT) +
            (x1 • sys.scat.K (sys.trM hmP) + x2 • sys.scat.K (sys.trM hmT)) := by abel
  have hQ_quad : ∀ x1 x2 : ℝ,
      sys.ipM (x1 • hmP + x2 • hmT) (x1 • SP + x2 • ST) = L.quad x1 x2 := by
    intro x1 x2
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      L, Sym2x2.quad]
    have hPT : sys.ipM hmT SP = sys.ipM hmP ST := by rw [sys.ipM_symm, hrecip]
    rw [hPT]; ring
  have hlow_le : Llow.le L := by
    intro x1 x2
    have hdet_pos : 0 < Gm.det := hGm_pd.2
    have hdet_ne : Gm.det ≠ 0 := ne_of_gt hdet_pos
    set rhs1 := x1 * sys.ipM SP φP + x2 * sys.ipM ST φP
    set rhs2 := x1 * sys.ipM SP φT + x2 * sys.ipM ST φT
    set c1 := (Gm.d * rhs1 - Gm.b * rhs2) / Gm.det
    set c2 := (-Gm.b * rhs1 + Gm.a * rhs2) / Gm.det
    set φc := c1 • φP + c2 • φT
    have hadm_φc : sys.AdmissibleOdd 0 φc := by
      refine ⟨sys.specM_add (sys.specM_smul c1 hadmφP.1) (sys.specM_smul c2 hadmφT.1),
              hperp_φ_lin c1 c2, ?_⟩
      have hP0P : sys.scat.P0 (sys.trM φP) = 0 := by simpa using hadmφP.2.2
      have hP0T : sys.scat.P0 (sys.trM φT) = 0 := by simpa using hadmφT.2.2
      simp [φc, map_add, map_smul, hP0P, hP0T]
    have hbound := (sys.master_bulk_odd_bounds (x1 • SP + x2 • ST)
      (x1 • hpP + x2 • hpT) (x1 • hmP + x2 • hmT) (hlin_sol x1 x2)).2.2.1 φc hadm_φc
    rw [hQ_quad x1 x2] at hbound
    have hEmin_symm : sys.EminusBilin φT φP = sys.EminusBilin φP φT := by
      unfold EminusBilin
      have h1 : sys.ipM φT (sys.Lm φP) = sys.ipM φP (sys.Lm φT) := by
        rw [sys.Lm_symm, sys.ipM_symm]
      have h2 : sys.ipP (sys.Tmp φT) (sys.Lp_pinv (sys.Tmp φP)) =
          sys.ipP (sys.Tmp φP) (sys.Lp_pinv (sys.Tmp φT)) := by
        have hP := sys.Lp_pinv_spec (sys.Tmp φP) hadmφP.2.1 (sys.Lp_pinv (sys.Tmp φT))
        have hT := sys.Lp_pinv_spec (sys.Tmp φT) hadmφT.2.1 (sys.Lp_pinv (sys.Tmp φP))
        calc sys.ipP (sys.Tmp φT) (sys.Lp_pinv (sys.Tmp φP))
            = sys.ipP (sys.Lp_pinv (sys.Tmp φP)) (sys.Tmp φT) := sys.ipP_symm _ _
          _ = sys.ipP (sys.Lp_pinv (sys.Tmp φP)) (sys.Lp (sys.Lp_pinv (sys.Tmp φT))) := hT.symm
          _ = sys.ipP (sys.Lp_pinv (sys.Tmp φT)) (sys.Lp (sys.Lp_pinv (sys.Tmp φP))) := by
                rw [sys.Lp_symm, sys.ipP_symm]
          _ = sys.ipP (sys.Lp_pinv (sys.Tmp φT)) (sys.Tmp φP) := hP
          _ = sys.ipP (sys.Tmp φP) (sys.Lp_pinv (sys.Tmp φT)) := sys.ipP_symm _ _
      have h3 : ⟪sys.trM φT, sys.scat.cayleyOp (sys.trM φP)⟫ =
          ⟪sys.trM φP, sys.scat.cayleyOp (sys.trM φT)⟫ := by
        rw [real_inner_comm, ← sys.scat.cayleyOp_inner]
      linarith
    have hEmin_quad : sys.Eminus 0 φc = Gm.quad c1 c2 := by
      unfold Eminus
      simp only [sub_zero, φc, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      have hsym := hEmin_symm
      unfold EminusBilin at hsym
      dsimp only [Gm, Sym2x2.quad, EminusBilin]
      have hcross := congrArg (fun z : ℝ => c1 * c2 * z) hsym
      linarith
    have hwork : sys.ipM (x1 • SP + x2 • ST) φc = c1 * rhs1 + c2 * rhs2 := by
      simp only [φc, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        rhs1, rhs2]
    have hopt_val : 2 * (c1 * rhs1 + c2 * rhs2) - Gm.quad c1 c2 = Llow.quad x1 x2 :=
      Sym2x2.congruenceInv_opt (sys.ipM SP φP) (sys.ipM SP φT) (sys.ipM ST φP) (sys.ipM ST φT)
        x1 x2 Gm hdet_ne
    rw [hwork, hEmin_quad, hopt_val] at hbound
    exact hbound
  refine ⟨hlow_le, ?_, fun hpd => ?_⟩
  · intro x1 x2
    set ψx := x1 • ψP + x2 • ψT
    have hadm_ψx : sys.AdmissibleEven (x1 • SP + x2 • ST) ψx :=
      ⟨sys.specP_add (sys.specP_smul x1 hadmψP.1) (sys.specP_smul x2 hadmψT.1),
       hperp_ψ_lin x1 x2⟩
    have hbound := (sys.master_bulk_odd_bounds (x1 • SP + x2 • ST)
      (x1 • hpP + x2 • hpT) (x1 • hmP + x2 • hmT) (hlin_sol x1 x2)).2.2.2.1 ψx hadm_ψx
    rw [hQ_quad x1 x2] at hbound
    have hEplus_symm : sys.EplusBilin ST SP ψT ψP = sys.EplusBilin SP ST ψP ψT := by
      unfold EplusBilin
      have h1 : sys.ipP ψT (sys.Lp ψP) = sys.ipP ψP (sys.Lp ψT) := by
        rw [sys.Lp_symm, sys.ipP_symm]
      have h2 : sys.ipM (ST - sys.Tpm ψT) (sys.Lm_pinv (SP - sys.Tpm ψP)) =
          sys.ipM (SP - sys.Tpm ψP) (sys.Lm_pinv (ST - sys.Tpm ψT)) := by
        have hP := sys.Lm_pinv_spec (SP - sys.Tpm ψP) hadmψP.2 (sys.Lm_pinv (ST - sys.Tpm ψT))
        have hT := sys.Lm_pinv_spec (ST - sys.Tpm ψT) hadmψT.2 (sys.Lm_pinv (SP - sys.Tpm ψP))
        calc sys.ipM (ST - sys.Tpm ψT) (sys.Lm_pinv (SP - sys.Tpm ψP))
            = sys.ipM (sys.Lm_pinv (SP - sys.Tpm ψP)) (ST - sys.Tpm ψT) := sys.ipM_symm _ _
          _ = sys.ipM (sys.Lm_pinv (SP - sys.Tpm ψP)) (sys.Lm (sys.Lm_pinv (ST - sys.Tpm ψT))) :=
                hT.symm
          _ = sys.ipM (sys.Lm_pinv (ST - sys.Tpm ψT)) (sys.Lm (sys.Lm_pinv (SP - sys.Tpm ψP))) := by
                rw [sys.Lm_symm, sys.ipM_symm]
          _ = sys.ipM (sys.Lm_pinv (ST - sys.Tpm ψT)) (SP - sys.Tpm ψP) := hP
          _ = sys.ipM (SP - sys.Tpm ψP) (sys.Lm_pinv (ST - sys.Tpm ψT)) := sys.ipM_symm _ _
      have h3 : ⟪sys.trP ψT, sys.scat.cayleyInv (sys.trP ψP)⟫ =
          ⟪sys.trP ψP, sys.scat.cayleyInv (sys.trP ψT)⟫ := by
        rw [real_inner_comm, ← sys.scat.cayleyInv_inner]
      linarith
    have hEplus_quad : sys.Eplus (x1 • SP + x2 • ST) 0 ψx = Gp.quad x1 x2 := by
      unfold Eplus
      have hsub : (x1 • SP + x2 • ST) - sys.Tpm ψx =
          x1 • (SP - sys.Tpm ψP) + x2 • (ST - sys.Tpm ψT) := by
        simp only [ψx, map_add, map_smul]; module
      rw [hsub]
      simp only [sub_zero, ψx, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      have hsym := hEplus_symm
      unfold EplusBilin at hsym
      dsimp only [Gp, Sym2x2.quad, EplusBilin]
      have hcross := congrArg (fun z : ℝ => x1 * x2 * z) hsym
      linarith
    rw [hEplus_quad] at hbound
    exact hbound
  · rcases Sym2x2.weyl_det_mono hpd hlow_le with ⟨_, hLa, _, hLdet⟩
    exact ⟨hLa, hLdet⟩

/-! ## Part (b): Universal 3D Crookes Radiometric Force Ceiling -/

/-- Theorem 5(b)(i): Takata–Cayley exact boundary reciprocity identity (Eq. (8.3)) and
strict dissipation orthogonality between drag solution `h^(D)` and radiometric solution `h^(R)`. -/
theorem crookes_takata_reciprocity_and_orthogonality
    (e_xi τw_eT : Hb) (hpD hpR : Xp) (hmD hmR : Xm)
    (hsolD : sys.IsSolution 0 0 e_xi 0 hpD hmD)
    (hsolR : sys.IsSolution 0 0 0 τw_eT hpR hmR) :
    2 * ⟪e_xi, sys.trP hpR⟫ = -2 * ⟪sys.trP hpD, sys.scat.cayleyInv τw_eT⟫ ∧
    sys.ipP hpD (sys.Lp hpR) + sys.ipM hmD (sys.Lm hmR) +
      2 * ⟪sys.trM hmD - e_xi, sys.scat.cayleyOp (sys.trM hmR)⟫ = 0 := by
  rcases hsolD with ⟨hspDP, hspDM, hD1, hD2, hDBC⟩
  rcases hsolR with ⟨hspRP, hspRM, hR1, hR2, hRBC⟩
  have hgreen1 := sys.green_parity hpD hmR hspDP hspRM
  have hgreen2 := sys.green_parity hpR hmD hspRP hspDM
  have hCDinv : sys.trM hmD - e_xi = sys.scat.cayleyInv (sys.trP hpD) := by
    have := (sys.scat.bc_iff_cayleyInv (sys.trP hpD) (sys.trM hmD) e_xi 0).mp hDBC
    simpa using this
  have hCRinv : sys.trM hmR = sys.scat.cayleyInv (sys.trP hpR - τw_eT) := by
    have := (sys.scat.bc_iff_cayleyInv (sys.trP hpR) (sys.trM hmR) 0 τw_eT).mp hRBC
    simpa using this
  have hTmpR : sys.ipP hpD (sys.Tmp hmR) = -sys.ipP hpD (sys.Lp hpR) := by
    have : sys.Tmp hmR = -sys.Lp hpR := eq_neg_of_add_eq_zero_left hR1
    rw [this, map_neg]
  have hTpmD : sys.ipM (sys.Tpm hpD) hmR = -sys.ipM (sys.Lm hmD) hmR := by
    have : sys.Tpm hpD = -sys.Lm hmD := eq_neg_of_add_eq_zero_left hD2
    rw [this, map_neg, LinearMap.neg_apply]
  have hTmpD : sys.ipP hpR (sys.Tmp hmD) = -sys.ipP hpR (sys.Lp hpD) := by
    have : sys.Tmp hmD = -sys.Lp hpD := eq_neg_of_add_eq_zero_left hD1
    rw [this, map_neg]
  have hTpmR : sys.ipM (sys.Tpm hpR) hmD = -sys.ipM (sys.Lm hmR) hmD := by
    have : sys.Tpm hpR = -sys.Lm hmR := eq_neg_of_add_eq_zero_left hR2
    rw [this, map_neg, LinearMap.neg_apply]
  have hsymP : sys.ipP hpR (sys.Lp hpD) = sys.ipP hpD (sys.Lp hpR) := by
    rw [sys.Lp_symm, sys.ipP_symm]
  have hsymM : sys.ipM (sys.Lm hmR) hmD = sys.ipM hmD (sys.Lm hmR) := by
    rw [sys.ipM_symm]
  have hsymM2 : sys.ipM (sys.Lm hmD) hmR = sys.ipM hmD (sys.Lm hmR) := (sys.Lm_symm hmD hmR).symm
  -- Subtract the two Green identities -> velocity-reversed Green: `2⟨hpD, hmR⟩ - 2⟨hpR, hmD⟩ = 0`
  have hrev : 2 * ⟪sys.trP hpD, sys.trM hmR⟫ - 2 * ⟪sys.trP hpR, sys.trM hmD⟫ = 0 := by
    linarith
  have hhmD : sys.trM hmD = sys.scat.cayleyInv (sys.trP hpD) + e_xi := eq_add_of_sub_eq hCDinv
  have hrecip : 2 * ⟪e_xi, sys.trP hpR⟫ = -2 * ⟪sys.trP hpD, sys.scat.cayleyInv τw_eT⟫ := by
    have hsym_inv : ⟪sys.trP hpR, sys.scat.cayleyInv (sys.trP hpD)⟫ =
        ⟪sys.trP hpD, sys.scat.cayleyInv (sys.trP hpR)⟫ := by
      rw [← sys.scat.cayleyInv_inner, real_inner_comm]
    rw [hCRinv, hhmD, map_sub, inner_sub_right, inner_add_right,
        real_inner_comm e_xi (sys.trP hpR), hsym_inv] at hrev
    linarith
  refine ⟨hrecip, ?_⟩
  have hunrev : 2 * sys.ipP hpD (sys.Lp hpR) + 2 * sys.ipM hmD (sys.Lm hmR) +
      2 * ⟪sys.trP hpD, sys.trM hmR⟫ + 2 * ⟪sys.trP hpR, sys.trM hmD⟫ = 0 := by
    linarith
  have hMhmR : ⟪sys.trM hmD - e_xi, sys.scat.cayleyOp (sys.trM hmR)⟫ =
      ⟪sys.trP hpD, sys.trM hmR⟫ := by
    rw [hCRinv, sys.scat.cayleyOp_comp_cayleyInv, hCDinv]
    have hP0z : ⟪sys.scat.cayleyInv (sys.trP hpD), sys.scat.P0 (sys.trP hpR - τw_eT)⟫ = 0 := by
      rw [← sys.scat.P0_inner, sys.scat.P0_apply_cayleyInv, inner_zero_left]
    have h1 : ⟪sys.scat.cayleyInv (sys.trP hpD), sys.scat.Pperp (sys.trP hpR - τw_eT)⟫ =
        ⟪sys.scat.cayleyInv (sys.trP hpD), sys.trP hpR - τw_eT⟫ := by
      change ⟪sys.scat.cayleyInv (sys.trP hpD),
        (sys.trP hpR - τw_eT) - sys.scat.P0 (sys.trP hpR - τw_eT)⟫ = _
      rw [inner_sub_right, hP0z, sub_zero]
    rw [h1, sys.scat.cayleyInv_inner]
  linarith

/-- Theorem 5(b)(ii): Universal Crookes radiometric force ceiling (Eq. (8.4)) and
terminal-speed ceiling (Eq. (8.5)). -/
theorem crookes_force_and_speed_ceilings
    (p0 c0 FD : ℝ) (hp0 : 0 < p0) (hc0 : 0 < c0) (hFD : 0 < FD)
    (e_xi τw_eT : Hb) (hpD hpR : Xp) (hmD hmR : Xm)
    (hsolD : sys.IsSolution 0 0 e_xi 0 hpD hmD)
    (hsolR : sys.IsSolution 0 0 0 τw_eT hpR hmR)
    (hdrag_norm : sys.entropyProd e_xi hpD hmD = (c0 / p0) * FD) :
    let Frad_e := p0 * (2 * ⟪e_xi, sys.trP hpR⟫)
    let Dwall := 2 * ⟪τw_eT, sys.scat.cayleyInv τw_eT⟫
    Frad_e ^ 2 ≤ (p0 * c0) * FD * Dwall ∧
    (Frad_e / FD) ^ 2 ≤ ((p0 * c0) / FD) * Dwall := by
  intro Frad_e Dwall
  have hrec := (sys.crookes_takata_reciprocity_and_orthogonality e_xi τw_eT hpD hpR hmD hmR
    hsolD hsolR).1
  -- Weighted Cauchy–Schwarz for positive-semidefinite self-adjoint `M⁻¹`:
  have hcs : ⟪sys.trP hpD, sys.scat.cayleyInv τw_eT⟫ ^ 2 ≤
      ⟪sys.trP hpD, sys.scat.cayleyInv (sys.trP hpD)⟫ * ⟪τw_eT, sys.scat.cayleyInv τw_eT⟫ := by
    -- Discriminant of `t ↦ ⟪hpD + t τw, M⁻¹(hpD + t τw)⟫ ≥ 0`!
    set A := ⟪sys.trP hpD, sys.scat.cayleyInv (sys.trP hpD)⟫
    set B := ⟪sys.trP hpD, sys.scat.cayleyInv τw_eT⟫
    set C := ⟪τw_eT, sys.scat.cayleyInv τw_eT⟫
    have hq : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2 := by
      intro t
      have hnn := sys.scat.cayleyInv_nonneg (sys.trP hpD + t • τw_eT)
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real] at hnn
      have hsym : ⟪τw_eT, sys.scat.cayleyInv (sys.trP hpD)⟫ = B := by
        rw [← sys.scat.cayleyInv_inner, real_inner_comm]
      rw [hsym] at hnn
      dsimp only [A, B, C]
      linarith
    have hM := (Sym2x2.posSemidef_iff ⟨A, B, C⟩).mp (fun x1 x2 => by
      by_cases hx1 : x1 = 0
      · simp only [Sym2x2.quad, hx1, sq, zero_mul, mul_zero, zero_add]
        exact mul_nonneg (sys.scat.cayleyInv_nonneg τw_eT) (mul_self_nonneg x2)
      · have h1 := hq (x2 / x1)
        have hid : A * x1 ^ 2 + 2 * B * x1 * x2 + C * x2 ^ 2 =
            x1 ^ 2 * (A + 2 * B * (x2 / x1) + C * (x2 / x1) ^ 2) := by
          field_simp [hx1]
        rw [Sym2x2.quad, hid]
        exact mul_nonneg (sq_nonneg x1) h1)
    dsimp [Sym2x2.det] at hM
    linarith
  have hCDinv : sys.trM hmD - e_xi = sys.scat.cayleyInv (sys.trP hpD) := by
    have := (sys.scat.bc_iff_cayleyInv (sys.trP hpD) (sys.trM hmD) e_xi 0).mp hsolD.2.2.2.2
    simpa using this
  have hbdry_eq : ⟪sys.trP hpD, sys.scat.cayleyInv (sys.trP hpD)⟫ =
      ⟪sys.trM hmD - e_xi, sys.scat.cayleyOp (sys.trM hmD - e_xi)⟫ := by
    rw [hCDinv, sys.scat.cayleyOp_comp_cayleyInv]
    have h2 : ⟪sys.scat.cayleyInv (sys.trP hpD), sys.scat.P0 (sys.trP hpD)⟫ = 0 := by
      rw [sys.scat.cayleyInv_inner, sys.scat.cayleyInv_apply_P0, inner_zero_right]
    have h3 : sys.scat.Pperp (sys.trP hpD) = sys.trP hpD - sys.scat.P0 (sys.trP hpD) := rfl
    rw [h3, inner_sub_right, h2, sub_zero, real_inner_comm]
  have hbdry_le : 2 * ⟪sys.trP hpD, sys.scat.cayleyInv (sys.trP hpD)⟫ ≤ (c0 / p0) * FD := by
    rw [hbdry_eq, ← hdrag_norm]
    unfold entropyProd
    linarith [sys.Lp_nonneg hpD, sys.Lm_nonneg hmD]
  have hDwall_nn : 0 ≤ Dwall := mul_nonneg (by norm_num) (sys.scat.cayleyInv_nonneg τw_eT)
  have hforce : Frad_e ^ 2 ≤ (p0 * c0) * FD * Dwall := by
    have hFrad : Frad_e ^ 2 = p0 ^ 2 * (4 * ⟪sys.trP hpD, sys.scat.cayleyInv τw_eT⟫ ^ 2) := by
      dsimp only [Frad_e]; rw [hrec]; ring
    rw [hFrad]
    have hstep1 : 4 * ⟪sys.trP hpD, sys.scat.cayleyInv τw_eT⟫ ^ 2 ≤
        (2 * ⟪sys.trP hpD, sys.scat.cayleyInv (sys.trP hpD)⟫) * Dwall := by
      dsimp only [Dwall]; linarith
    have hstep2 : (2 * ⟪sys.trP hpD, sys.scat.cayleyInv (sys.trP hpD)⟫) * Dwall ≤
        ((c0 / p0) * FD) * Dwall := mul_le_mul_of_nonneg_right hbdry_le hDwall_nn
    have hstep3 : p0 ^ 2 * (((c0 / p0) * FD) * Dwall) = (p0 * c0) * FD * Dwall := by
      field_simp [ne_of_gt hp0]
    calc p0 ^ 2 * (4 * ⟪sys.trP hpD, sys.scat.cayleyInv τw_eT⟫ ^ 2)
        ≤ p0 ^ 2 * (((c0 / p0) * FD) * Dwall) :=
          mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (sq_nonneg p0)
      _ = (p0 * c0) * FD * Dwall := hstep3
  refine ⟨hforce, ?_⟩
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hFD)]
  calc Frad_e ^ 2 ≤ (p0 * c0) * FD * Dwall := hforce
    _ = ((p0 * c0) / FD) * Dwall * FD ^ 2 := by field_simp [ne_of_gt hFD]

/-- Theorem 5(b)(iii): Exact iff criterion for temperature-shift sharpening `τ_w ↦ τ_w - τ̄`
on `∂K` alone: shift-invariance of the Takata pairing (8.3) holds for all `τ̄ ∈ ℝ` iff
`⟪trP hpD, M⁻¹ eT_K⟫ = 0`. -/
theorem crookes_shift_invariance_iff (hpD : Xp) (eT_K : Hb) :
    (∀ τw_eT : Hb, ∀ τbar : ℝ,
      -2 * ⟪sys.trP hpD, sys.scat.cayleyInv (τw_eT - τbar • eT_K)⟫ =
        -2 * ⟪sys.trP hpD, sys.scat.cayleyInv τw_eT⟫) ↔
    ⟪sys.trP hpD, sys.scat.cayleyInv eT_K⟫ = 0 := by
  constructor
  · intro h
    have h1 := h 0 1
    simp only [zero_sub, one_smul, map_neg, map_zero, inner_neg_right, inner_zero_right] at h1
    linarith
  · intro h0 τw_eT τbar
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right, h0, mul_zero, sub_zero]

/-- Theorem 5(b)(iii): Sufficient geometric involution criterion derived directly from
`IsSolution` + Theorem 1(b) entropy-production vanishing: if `(hpD, hmD)` solves wall-odd drag
with `e_xi` and `(hpD_sym, hmD_sym)` solves the reflected problem `-e_xi` with boundary trace
`trP hpD_sym = P (trP hpD)` for a self-adjoint `P` fixing `eT_K` and commuting with `M⁻¹`,
then `(hpD + hpD_sym, hmD + hmD_sym)` solves the homogeneous problem (`0` entropy production),
forcing `trP hpD + P (trP hpD) ∈ ran P0` and hence `⟪trP hpD, M⁻¹ eT_K⟫ = 0`. -/
theorem crookes_involution_shift_zero
    (P : Hb →L[ℝ] Hb) (e_xi eT_K : Hb) (hpD hpD_sym : Xp) (hmD hmD_sym : Xm)
    (hsolD : sys.IsSolution 0 0 e_xi 0 hpD hmD)
    (hsol_sym : sys.IsSolution 0 0 (-e_xi) 0 hpD_sym hmD_sym)
    (htr_sym : sys.trP hpD_sym = P (sys.trP hpD))
    (hP_sa : IsSelfAdjoint P)
    (hP_eT : P eT_K = eT_K)
    (hP_comm : P.comp sys.scat.cayleyInv = sys.scat.cayleyInv.comp P) :
    ⟪sys.trP hpD, sys.scat.cayleyInv eT_K⟫ = 0 := by
  -- Sum `(hpD + hpD_sym, hmD + hmD_sym)` solves the homogeneous problem `IsSolution 0 0 0 0`:
  have hsol_sum : sys.IsSolution 0 0 0 0 (hpD + hpD_sym) (hmD + hmD_sym) := by
    rcases hsolD with ⟨h1, h2, h3, h4, h5⟩
    rcases hsol_sym with ⟨k1, k2, k3, k4, k5⟩
    refine ⟨sys.specP_add h1 k1, sys.specM_add h2 k2, ?_, ?_, ?_⟩
    · simp only [map_add]
      calc sys.Tmp hmD + sys.Tmp hmD_sym + (sys.Lp hpD + sys.Lp hpD_sym)
          = (sys.Tmp hmD + sys.Lp hpD) + (sys.Tmp hmD_sym + sys.Lp hpD_sym) := by abel
        _ = 0 := by rw [h3, k3, add_zero]
    · simp only [map_add]
      calc sys.Tpm hpD + sys.Tpm hpD_sym + (sys.Lm hmD + sys.Lm hmD_sym)
          = (sys.Tpm hpD + sys.Lm hmD) + (sys.Tpm hpD_sym + sys.Lm hmD_sym) := by abel
        _ = 0 := by rw [h4, k4, add_zero]
    · simp only [map_zero, sub_zero, add_zero, map_neg] at h5 k5 ⊢
      simp only [map_add]
      calc sys.trP hpD + sys.trP hpD_sym - (sys.trM hmD + sys.trM hmD_sym)
          = (sys.trP hpD - sys.trM hmD) + (sys.trP hpD_sym - sys.trM hmD_sym) := by abel
        _ = (sys.scat.K (sys.trP hpD + sys.trM hmD) - (1 + sys.scat.K) e_xi) +
            (sys.scat.K (sys.trP hpD_sym + sys.trM hmD_sym) + (1 + sys.scat.K) e_xi) := by
            rw [h5, k5]; abel
        _ = sys.scat.K (sys.trP hpD) + sys.scat.K (sys.trP hpD_sym) +
            (sys.scat.K (sys.trM hmD) + sys.scat.K (sys.trM hmD_sym)) := by
            simp only [map_add]; abel
  -- By Theorem 1(b), total entropy production of the homogeneous sum is 0:
  have hD0 : sys.entropyProd 0 (hpD + hpD_sym) (hmD + hmD_sym) = 0 := by
    have hid := sys.entropy_production_identity 0 0 0 0 (hpD + hpD_sym) (hmD + hmD_sym) hsol_sum
    simpa using hid
  have hM0 : ⟪sys.trM (hmD + hmD_sym), sys.scat.cayleyOp (sys.trM (hmD + hmD_sym))⟫ = 0 := by
    unfold ParityKineticSystem.entropyProd at hD0
    simp only [sub_zero] at hD0
    linarith [sys.Lp_nonneg (hpD + hpD_sym), sys.Lm_nonneg (hmD + hmD_sym),
              sys.scat.cayleyOp_nonneg (sys.trM (hmD + hmD_sym))]
  -- Convert via BC `trM (hmD + hmD_sym) = M⁻¹ (trP (hpD + hpD_sym))` to `trP hpD + P(trP hpD) ∈ ran P0`:
  have hCinv : sys.trM (hmD + hmD_sym) = sys.scat.cayleyInv (sys.trP (hpD + hpD_sym)) := by
    have := (sys.scat.bc_iff_cayleyInv (sys.trP (hpD + hpD_sym)) (sys.trM (hmD + hmD_sym)) 0 0).mp
      hsol_sum.2.2.2.2
    simpa using this
  have hMinv0 : ⟪sys.trP (hpD + hpD_sym), sys.scat.cayleyInv (sys.trP (hpD + hpD_sym))⟫ = 0 := by
    rw [hCinv, sys.scat.cayleyOp_comp_cayleyInv] at hM0
    have hP0z : ⟪sys.scat.cayleyInv (sys.trP (hpD + hpD_sym)),
        sys.scat.P0 (sys.trP (hpD + hpD_sym))⟫ = 0 := by
      rw [sys.scat.cayleyInv_inner, sys.scat.cayleyInv_apply_P0, inner_zero_right]
    have hPp : sys.scat.Pperp (sys.trP (hpD + hpD_sym)) =
        sys.trP (hpD + hpD_sym) - sys.scat.P0 (sys.trP (hpD + hpD_sym)) := rfl
    rw [hPp, inner_sub_right, hP0z, sub_zero, real_inner_comm] at hM0
    exact hM0
  have hP0_anti : sys.scat.P0 (sys.trP hpD + P (sys.trP hpD)) = sys.trP hpD + P (sys.trP hpD) := by
    have h := (sys.scat.cayleyInv_quad_eq_zero_iff _).mp hMinv0
    simpa [map_add, htr_sym] using h
  have h1 : ⟪sys.trP hpD + P (sys.trP hpD), sys.scat.cayleyInv eT_K⟫ = 0 := by
    rw [← sys.scat.cayleyInv_inner, (sys.scat.cayleyInv_ker_iff _).mpr hP0_anti, inner_zero_left]
  have h2 : ⟪P (sys.trP hpD), sys.scat.cayleyInv eT_K⟫ =
      ⟪sys.trP hpD, sys.scat.cayleyInv eT_K⟫ := by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP_sa
    have hcomm := congrArg (fun f => f eT_K) hP_comm
    calc ⟪P (sys.trP hpD), sys.scat.cayleyInv eT_K⟫
        = ⟪sys.trP hpD, P (sys.scat.cayleyInv eT_K)⟫ := hsym _ _
      _ = ⟪sys.trP hpD, sys.scat.cayleyInv (P eT_K)⟫ := by rw [← ContinuousLinearMap.comp_apply, hcomm]; rfl
      _ = ⟪sys.trP hpD, sys.scat.cayleyInv eT_K⟫ := by rw [hP_eT]
  rw [inner_add_left, h2] at h1
  linarith

end ParityKineticSystem

/-- Theorem 5(b)(ii): Anisotropic `3 × 3` drag-tensor radiometric velocity ceiling:
if `D` is symmetric positive definite, `D U = F_rad`, and `|v · F_rad|² ≤ (p₀ c₀)(vᵀ D v) D_wall`
for every `v ∈ ℝ³`, then `|ê · U|² ≤ (p₀ c₀)(êᵀ D⁻¹ ê) D_wall` (stated directly via `v = D⁻¹ ê`,
`D v = ê`, avoiding matrix-inverse side conditions). -/
theorem crookes_anisotropic_tensor_ceiling
    (p0 c0 Dwall : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (U Frad e v : Fin 3 → ℝ)
    (hDsym : D.IsSymm)
    (hDU : D.mulVec U = Frad)
    (hDv : D.mulVec v = e)
    (hdir : (dotProduct v Frad) ^ 2 ≤ (p0 * c0) * (dotProduct v (D.mulVec v)) * Dwall) :
    (dotProduct e U) ^ 2 ≤ (p0 * c0) * (dotProduct e v) * Dwall := by
  have heU : dotProduct e U = dotProduct v Frad := by
    rw [← hDv, ← hDU]
    calc dotProduct (D.mulVec v) U = dotProduct v (Dᵀ.mulVec U) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply]
          rw [Finset.sum_comm]
          congr 1; ext i; congr 1; ext j; ring
      _ = dotProduct v (D.mulVec U) := by rw [hDsym.eq]
  rw [heU, ← hDv]
  have hev : dotProduct (D.mulVec v) v = dotProduct v (D.mulVec v) := dotProduct_comm _ _
  rwa [hev]

/-- Theorem 5(b)(iii): Explicit collisionless (`L = 0`) asymmetric-accommodation rectangular
prism counterexample falsifying `inf_{T̄}` on `∂K` alone.
Front face (area `A`, accommodation `α₁`, gas-outward normal `-ê`) and back face (area `A`,
accommodation `α₂ ≠ α₁`, gas-outward normal `+ê`), held at uniform `τ_w ≡ τ₀ ≠ 0`, produce
exact gas-on-body force `F_rad · ê = (1/4) p₀ A (α₂ - α₁) τ₀ ≠ 0` (via our proved half-range
moment `⟨ξ₀, e_T⟩_{H_+} = 1/4`), whereas the best constant shift `T̄ = T₀(1 + τ₀)` gives zero
surface temperature variance `0`. -/
theorem crookes_asymmetric_prism_counterexample
    (p0 A α1 α2 τ0 : ℝ)
    (hp0 : 0 < p0) (hA : 0 < A)
    (_hα1_0 : 0 < α1) (_hα1_1 : α1 ≤ 1) (_hα2_0 : 0 < α2) (_hα2_1 : α2 ≤ 1)
    (hα : α1 ≠ α2) (hτ0 : τ0 ≠ 0) :
    let Frad_e : ℝ :=
      2 * p0 * (A * (-(1 / 2 * α1 * τ0) * halfRangeInner (fun ξ => ξ 0) eT) +
                A * ((1 / 2 * α2 * τ0) * halfRangeInner (fun ξ => ξ 0) eT))
    Frad_e = (1 / 4 : ℝ) * p0 * A * (α2 - α1) * τ0 ∧
    Frad_e ≠ 0 ∧
    (∃ τbar : ℝ, (τ0 - τbar) ^ 2 = 0) := by
  intro Frad_e
  have hmom := Moments.halfRangeInner_xi0_eT
  have hval : Frad_e = (1 / 4 : ℝ) * p0 * A * (α2 - α1) * τ0 := by
    dsimp only [Frad_e]
    rw [hmom]; ring
  refine ⟨hval, ?_, ⟨τ0, by ring⟩⟩
  rw [hval]
  have hdiff : α2 - α1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hp0))
    (ne_of_gt hA)) hdiff) hτ0

/-- Theorem 5(b)(ii), Eq. (8.6): Maxwell-wall specialization of `D_wall` using our proved
half-range moment `⟨e_T, e_T⟩_{H_+} = √(2/π)`. -/
theorem crookes_maxwell_dwall_factor (α : ℝ) (_hα0 : 0 < α) (_hα1 : α ≤ 1) :
    2 * ((α / (2 - α)) * halfRangeInner eT eT) =
      2 * Real.sqrt (2 / Real.pi) * (α / (2 - α)) := by
  rw [Moments.halfRangeInner_eT_eT]; ring

end RarefiedGasSlip

end
