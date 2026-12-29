-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RarefiedGasSlip.Proofs.Cayley
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 1 (Master Complementary Extremum Principles)

Proves Theorem 1(b) (exact entropy-production identity, Eq. (4.3)) and Theorem 1(c)
(all three complementary primal–dual extremum principles: bulk odd driving Eq. (4.6),
wall odd driving / drag Eq. (4.7), and wall even driving / heat transfer Eq. (4.8)),
including exact attainment and characterization of equality.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace RarefiedGasSlip

namespace ParityKineticSystem

variable {Xp Xm Hb : Type*}
  [AddCommGroup Xp] [Module ℝ Xp]
  [AddCommGroup Xm] [Module ℝ Xm]
  [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
variable (sys : ParityKineticSystem Xp Xm Hb)

/-- Exact entropy-production identity (Theorem 1(b), Eq. (4.3)). -/
theorem entropy_production_identity
    (Sp : Xp) (Sm : Xm) (uw_xi τw_eT : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution Sp Sm uw_xi τw_eT hp hm) :
    sys.entropyProd uw_xi hp hm =
      sys.ipP hp Sp + sys.ipM hm Sm - 2 * ⟪uw_xi, sys.trP hp⟫ -
        2 * ⟪τw_eT, sys.trM hm⟫ + 2 * ⟪τw_eT, uw_xi⟫ := by
  rcases hsol with ⟨hspP, hspM, hEq1, hEq2, hBC⟩
  have hgreen := sys.green_parity hp hm hspP hspM
  have h1 : sys.ipP hp (sys.Tmp hm) + sys.ipP hp (sys.Lp hp) = sys.ipP hp Sp := by
    rw [← map_add, hEq1]
  have h2 : sys.ipM (sys.Tpm hp) hm + sys.ipM hm (sys.Lm hm) = sys.ipM hm Sm := by
    rw [sys.ipM_symm (sys.Tpm hp) hm, ← map_add, hEq2]
  have hbulk : sys.ipP hp (sys.Lp hp) + sys.ipM hm (sys.Lm hm) + 2 * ⟪sys.trP hp, sys.trM hm⟫ =
      sys.ipP hp Sp + sys.ipM hm Sm := by
    linarith
  have hC := (sys.scat.bc_iff_cayley (sys.trP hp) (sys.trM hm) uw_xi τw_eT).mp hBC
  rcases hC with ⟨hP0, hM⟩
  have hbdry : ⟪sys.trP hp - τw_eT, sys.trM hm - uw_xi⟫ =
      ⟪sys.trM hm - uw_xi, sys.scat.cayleyOp (sys.trM hm - uw_xi)⟫ := by
    have hsplit : sys.trP hp - τw_eT =
        sys.scat.P0 (sys.trP hp - τw_eT) + sys.scat.Pperp (sys.trP hp - τw_eT) := by
      simp [ScatteringData.Pperp]
    conv_lhs => rw [hsplit]
    rw [inner_add_left, sys.scat.P0_inner, hP0, inner_zero_right, zero_add, hM, real_inner_comm]
  have hexp : ⟪sys.trP hp, sys.trM hm⟫ =
      ⟪sys.trP hp - τw_eT, sys.trM hm - uw_xi⟫ + ⟪τw_eT, sys.trM hm⟫ +
        ⟪uw_xi, sys.trP hp⟫ - ⟪τw_eT, uw_xi⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (sys.trP hp) uw_xi]
    ring
  unfold entropyProd
  linarith

/-- Odd-parity nonnegative residual identity (Step 1.3 of Appendix A):
for any solution `(hp, hm)` with `Sp = 0` and any admissible odd trial `φm ∈ A_odd(u_w)`,
`D[h] + E₋[φ⁻; u_w] - 2 ⟨S⁻, φ⁻⟩ + 4 ⟨τ_w e_T, φ⁻ - u_w·ξ⟩ + 4 ⟨h⁺, u_w·ξ⟩ = R₋ ≥ 0`. -/
theorem odd_residual_identity
    (Sm : Xm) (uw_xi τw_eT : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 Sm uw_xi τw_eT hp hm)
    (φm : Xm) (hadm : sys.AdmissibleOdd uw_xi φm) :
    let φp : Xp := -(sys.Lp_pinv (sys.Tmp φm))
    sys.entropyProd uw_xi hp hm + sys.Eminus uw_xi φm -
        2 * (sys.ipM Sm φm - 2 * ⟪τw_eT, sys.trM φm - uw_xi⟫ - 2 * ⟪sys.trP hp, uw_xi⟫) =
      sys.ipP (hp - φp) (sys.Lp (hp - φp)) + sys.ipM (hm - φm) (sys.Lm (hm - φm)) +
        2 * ⟪(sys.trM hm - uw_xi) - (sys.trM φm - uw_xi),
              sys.scat.cayleyOp ((sys.trM hm - uw_xi) - (sys.trM φm - uw_xi))⟫ := by
  intro φp
  rcases hsol with ⟨hspP, hspM, hEq1, hEq2, hBC⟩
  rcases hadm with ⟨hspφ, hperp, hP0φ⟩
  have hC := (sys.scat.bc_iff_cayley (sys.trP hp) (sys.trM hm) uw_xi τw_eT).mp hBC
  rcases hC with ⟨hP0h, hMh⟩
  -- Key form-space identities for `φp = -L⁺(T φm)`:
  have hLp_hp : sys.ipP hp (sys.Lp φp) = -sys.ipP hp (sys.Tmp φm) := by
    simp only [φp, map_neg]
    rw [sys.Lp_pinv_spec (sys.Tmp φm) hperp hp]
  have hLp_φp : sys.ipP φp (sys.Lp φp) = sys.ipP (sys.Tmp φm) (sys.Lp_pinv (sys.Tmp φm)) := by
    simp only [φp, map_neg, LinearMap.neg_apply, neg_neg]
    rw [sys.Lp_pinv_spec (sys.Tmp φm) hperp (sys.Lp_pinv (sys.Tmp φm)), sys.ipP_symm]
  have hgreen := sys.green_parity hp φm hspP hspφ
  have hTpm : sys.ipM (sys.Tpm hp) φm = sys.ipM Sm φm - sys.ipM (sys.Lm hm) φm := by
    have : sys.Tpm hp = Sm - sys.Lm hm := eq_sub_of_add_eq hEq2
    rw [this, map_sub, LinearMap.sub_apply]
  have hbdry_cross : ⟪sys.trP hp, sys.trM φm - uw_xi⟫ =
      ⟪sys.scat.cayleyOp (sys.trM hm - uw_xi), sys.trM φm - uw_xi⟫ +
        ⟪τw_eT, sys.trM φm - uw_xi⟫ := by
    have hsplit : sys.trP hp - τw_eT =
        sys.scat.P0 (sys.trP hp - τw_eT) + sys.scat.Pperp (sys.trP hp - τw_eT) := by
      simp [ScatteringData.Pperp]
    have h1 : ⟪sys.trP hp - τw_eT, sys.trM φm - uw_xi⟫ =
        ⟪sys.scat.cayleyOp (sys.trM hm - uw_xi), sys.trM φm - uw_xi⟫ := by
      conv_lhs => rw [hsplit]
      rw [inner_add_left, sys.scat.P0_inner, hP0φ, inner_zero_right, zero_add, hMh]
    rw [inner_sub_left] at h1
    linarith
  have hcross :
      sys.ipP hp (sys.Lp φp) + sys.ipM hm (sys.Lm φm) +
        2 * ⟪sys.trM hm - uw_xi, sys.scat.cayleyOp (sys.trM φm - uw_xi)⟫ =
      sys.ipM Sm φm - 2 * ⟪τw_eT, sys.trM φm - uw_xi⟫ - 2 * ⟪sys.trP hp, uw_xi⟫ := by
    have htr : ⟪sys.trP hp, sys.trM φm⟫ =
        ⟪sys.trP hp, sys.trM φm - uw_xi⟫ + ⟪sys.trP hp, uw_xi⟫ := by
      rw [inner_sub_right]; ring
    have hsym_Lm : sys.ipM hm (sys.Lm φm) = sys.ipM (sys.Lm hm) φm := sys.Lm_symm hm φm
    have hsym_M : ⟪sys.trM hm - uw_xi, sys.scat.cayleyOp (sys.trM φm - uw_xi)⟫ =
        ⟪sys.scat.cayleyOp (sys.trM hm - uw_xi), sys.trM φm - uw_xi⟫ := by
      rw [sys.scat.cayleyOp_inner]
    linarith
  -- Expand RHS quadratic forms:
  have hexpP : sys.ipP (hp - φp) (sys.Lp (hp - φp)) =
      sys.ipP hp (sys.Lp hp) - 2 * sys.ipP hp (sys.Lp φp) + sys.ipP φp (sys.Lp φp) := by
    simp only [map_sub, LinearMap.sub_apply]
    have hs : sys.ipP φp (sys.Lp hp) = sys.ipP hp (sys.Lp φp) := by
      rw [sys.Lp_symm, sys.ipP_symm]
    linarith
  have hexpM : sys.ipM (hm - φm) (sys.Lm (hm - φm)) =
      sys.ipM hm (sys.Lm hm) - 2 * sys.ipM hm (sys.Lm φm) + sys.ipM φm (sys.Lm φm) := by
    simp only [map_sub, LinearMap.sub_apply]
    have hs : sys.ipM φm (sys.Lm hm) = sys.ipM hm (sys.Lm φm) := by
      rw [sys.Lm_symm, sys.ipM_symm]
    linarith
  have hexpB : ⟪(sys.trM hm - uw_xi) - (sys.trM φm - uw_xi),
      sys.scat.cayleyOp ((sys.trM hm - uw_xi) - (sys.trM φm - uw_xi))⟫ =
      ⟪sys.trM hm - uw_xi, sys.scat.cayleyOp (sys.trM hm - uw_xi)⟫ -
      2 * ⟪sys.trM hm - uw_xi, sys.scat.cayleyOp (sys.trM φm - uw_xi)⟫ +
      ⟪sys.trM φm - uw_xi, sys.scat.cayleyOp (sys.trM φm - uw_xi)⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    have hs : ⟪sys.trM φm - uw_xi, sys.scat.cayleyOp (sys.trM hm - uw_xi)⟫ =
        ⟪sys.trM hm - uw_xi, sys.scat.cayleyOp (sys.trM φm - uw_xi)⟫ := by
      rw [real_inner_comm, ← sys.scat.cayleyOp_inner]
    linarith
  unfold entropyProd Eminus
  linarith

/-- Even-parity nonnegative residual identity (Step 1.4 of Appendix A):
for any solution `(hp, hm)` with `Sp = 0` and any admissible even trial `ψp ∈ A_even(S⁻)`,
`D[h] + E₊[ψ⁺; S⁻, τ_w] - 2 (⟨h⁻, S⁻⟩ - 2 ⟨h⁻, τ_w e_T⟩ - 2 ⟨u_w·ξ, ψ⁺ - τ_w e_T⟩) = R₊ ≥ 0`. -/
theorem even_residual_identity
    (Sm : Xm) (uw_xi τw_eT : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 Sm uw_xi τw_eT hp hm)
    (ψp : Xp) (hadm : sys.AdmissibleEven Sm ψp) :
    let ψm : Xm := sys.Lm_pinv (Sm - sys.Tpm ψp)
    sys.entropyProd uw_xi hp hm + sys.Eplus Sm τw_eT ψp -
        2 * (sys.ipM hm Sm - 2 * ⟪sys.trM hm, τw_eT⟫ - 2 * ⟪uw_xi, sys.trP ψp - τw_eT⟫) =
      sys.ipP (hp - ψp) (sys.Lp (hp - ψp)) + sys.ipM (hm - ψm) (sys.Lm (hm - ψm)) +
        2 * ⟪(sys.trP hp - τw_eT) - (sys.trP ψp - τw_eT),
              sys.scat.cayleyInv ((sys.trP hp - τw_eT) - (sys.trP ψp - τw_eT))⟫ := by
  intro ψm
  rcases hsol with ⟨hspP, hspM, hEq1, hEq2, hBC⟩
  rcases hadm with ⟨hspψ, hperp⟩
  have hCinv : sys.trM hm - uw_xi = sys.scat.cayleyInv (sys.trP hp - τw_eT) :=
    (sys.scat.bc_iff_cayleyInv (sys.trP hp) (sys.trM hm) uw_xi τw_eT).mp hBC
  have hC := (sys.scat.bc_iff_cayley (sys.trP hp) (sys.trM hm) uw_xi τw_eT).mp hBC
  rcases hC with ⟨hP0h, hMh⟩
  -- Note `⟪h̃⁻, M h̃⁻⟫ = ⟪h̃⁺, M⁻¹ h̃⁺⟫`:
  have hbdry_eq : ⟪sys.trM hm - uw_xi, sys.scat.cayleyOp (sys.trM hm - uw_xi)⟫ =
      ⟪sys.trP hp - τw_eT, sys.scat.cayleyInv (sys.trP hp - τw_eT)⟫ := by
    rw [hCinv, sys.scat.cayleyOp_comp_cayleyInv, real_inner_comm]
    have h2 : ⟪sys.scat.P0 (sys.trP hp - τw_eT), sys.scat.cayleyInv (sys.trP hp - τw_eT)⟫ = 0 := by
      rw [← sys.scat.cayleyInv_inner, sys.scat.cayleyInv_apply_P0, inner_zero_left]
    have h3 : sys.scat.Pperp (sys.trP hp - τw_eT) =
        (sys.trP hp - τw_eT) - sys.scat.P0 (sys.trP hp - τw_eT) := rfl
    rw [h3, inner_sub_left, h2, sub_zero]
  have hLm_hm : sys.ipM hm (sys.Lm ψm) = sys.ipM hm Sm - sys.ipM hm (sys.Tpm ψp) := by
    have := sys.Lm_pinv_spec (Sm - sys.Tpm ψp) hperp hm
    simpa [ψm, map_sub] using this
  have hLm_ψm : sys.ipM ψm (sys.Lm ψm) =
      sys.ipM (Sm - sys.Tpm ψp) (sys.Lm_pinv (Sm - sys.Tpm ψp)) := by
    have := sys.Lm_pinv_spec (Sm - sys.Tpm ψp) hperp ψm
    rw [this, sys.ipM_symm]
  have hgreen := sys.green_parity ψp hm hspψ hspM
  have hTmp : sys.ipP ψp (sys.Tmp hm) = -sys.ipP ψp (sys.Lp hp) := by
    have : sys.Tmp hm = -sys.Lp hp := eq_neg_of_add_eq_zero_left hEq1
    rw [this, map_neg]
  have hcross :
      sys.ipP hp (sys.Lp ψp) + sys.ipM hm (sys.Lm ψm) +
        2 * ⟪sys.trP hp - τw_eT, sys.scat.cayleyInv (sys.trP ψp - τw_eT)⟫ =
      sys.ipM hm Sm - 2 * ⟪sys.trM hm, τw_eT⟫ - 2 * ⟪uw_xi, sys.trP ψp - τw_eT⟫ := by
    have htr : ⟪sys.trP ψp, sys.trM hm⟫ =
        ⟪sys.trP ψp - τw_eT, sys.trM hm - uw_xi⟫ + ⟪sys.trM hm, τw_eT⟫ +
          ⟪uw_xi, sys.trP ψp - τw_eT⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right,
          real_inner_comm τw_eT (sys.trM hm), real_inner_comm uw_xi (sys.trP ψp),
          real_inner_comm uw_xi τw_eT]
      ring
    have hbdry_pair : ⟪sys.trP ψp - τw_eT, sys.trM hm - uw_xi⟫ =
        ⟪sys.trP hp - τw_eT, sys.scat.cayleyInv (sys.trP ψp - τw_eT)⟫ := by
      rw [hCinv, ← sys.scat.cayleyInv_inner, real_inner_comm]
    have hsym_Lp : sys.ipP ψp (sys.Lp hp) = sys.ipP hp (sys.Lp ψp) := by
      rw [sys.Lp_symm, sys.ipP_symm]
    have hsym_Tpm : sys.ipM (sys.Tpm ψp) hm = sys.ipM hm (sys.Tpm ψp) := sys.ipM_symm _ _
    linarith
  have hexpP : sys.ipP (hp - ψp) (sys.Lp (hp - ψp)) =
      sys.ipP hp (sys.Lp hp) - 2 * sys.ipP hp (sys.Lp ψp) + sys.ipP ψp (sys.Lp ψp) := by
    simp only [map_sub, LinearMap.sub_apply]
    have hs : sys.ipP ψp (sys.Lp hp) = sys.ipP hp (sys.Lp ψp) := by
      rw [sys.Lp_symm, sys.ipP_symm]
    linarith
  have hexpM : sys.ipM (hm - ψm) (sys.Lm (hm - ψm)) =
      sys.ipM hm (sys.Lm hm) - 2 * sys.ipM hm (sys.Lm ψm) + sys.ipM ψm (sys.Lm ψm) := by
    simp only [map_sub, LinearMap.sub_apply]
    have hs : sys.ipM ψm (sys.Lm hm) = sys.ipM hm (sys.Lm ψm) := by
      rw [sys.Lm_symm, sys.ipM_symm]
    linarith
  have hexpB : ⟪(sys.trP hp - τw_eT) - (sys.trP ψp - τw_eT),
      sys.scat.cayleyInv ((sys.trP hp - τw_eT) - (sys.trP ψp - τw_eT))⟫ =
      ⟪sys.trP hp - τw_eT, sys.scat.cayleyInv (sys.trP hp - τw_eT)⟫ -
      2 * ⟪sys.trP hp - τw_eT, sys.scat.cayleyInv (sys.trP ψp - τw_eT)⟫ +
      ⟪sys.trP ψp - τw_eT, sys.scat.cayleyInv (sys.trP ψp - τw_eT)⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    have hs : ⟪sys.trP ψp - τw_eT, sys.scat.cayleyInv (sys.trP hp - τw_eT)⟫ =
        ⟪sys.trP hp - τw_eT, sys.scat.cayleyInv (sys.trP ψp - τw_eT)⟫ := by
      rw [real_inner_comm, ← sys.scat.cayleyInv_inner]
    linarith
  unfold entropyProd Eplus
  linarith

/-- Theorem 1(c)(1): Pure bulk odd driving (`S⁺ = 0`, `u_w = 0`, `τ_w = 0`), Eq. (4.6).
Includes exact lower and upper variational bounds and unconditional attainment at `(hp, hm)`. -/
theorem master_bulk_odd_bounds
    (Sm : Xm) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 Sm 0 0 hp hm) :
    let Q := sys.ipM hm Sm
    Q = sys.entropyProd 0 hp hm ∧ 0 ≤ Q ∧
    (∀ φm : Xm, sys.AdmissibleOdd 0 φm → 2 * sys.ipM Sm φm - sys.Eminus 0 φm ≤ Q) ∧
    (∀ ψp : Xp, sys.AdmissibleEven Sm ψp → Q ≤ sys.Eplus Sm 0 ψp) ∧
    (sys.AdmissibleOdd 0 hm ∧ 2 * sys.ipM Sm hm - sys.Eminus 0 hm = Q) ∧
    (sys.AdmissibleEven Sm hp ∧ sys.Eplus Sm 0 hp = Q) := by
  intro Q
  have hQ : Q = sys.entropyProd 0 hp hm := by
    have hid := sys.entropy_production_identity 0 Sm 0 0 hp hm hsol
    simp only [map_zero, inner_zero_left, mul_zero, zero_add, sub_zero, add_zero] at hid
    exact hid.symm
  have hQnn : 0 ≤ Q := by
    rw [hQ]; unfold entropyProd
    have h1 := sys.Lp_nonneg hp
    have h2 := sys.Lm_nonneg hm
    have h3 := sys.scat.cayleyOp_nonneg (sys.trM hm - 0)
    linarith
  refine ⟨hQ, hQnn, ?_, ?_, ?_, ?_⟩
  · intro φm hadm
    have hres := sys.odd_residual_identity Sm 0 0 hp hm hsol φm hadm
    dsimp only at hres
    have h1 := sys.Lp_nonneg (hp - -(sys.Lp_pinv (sys.Tmp φm)))
    have h2 := sys.Lm_nonneg (hm - φm)
    have h3 := sys.scat.cayleyOp_nonneg ((sys.trM hm - 0) - (sys.trM φm - 0))
    have hrhs_nn : 0 ≤ sys.ipP (hp - -(sys.Lp_pinv (sys.Tmp φm)))
        (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp φm)))) +
        sys.ipM (hm - φm) (sys.Lm (hm - φm)) +
        2 * ⟪(sys.trM hm - 0) - (sys.trM φm - 0),
              sys.scat.cayleyOp ((sys.trM hm - 0) - (sys.trM φm - 0))⟫ := by linarith
    rw [← hres] at hrhs_nn
    simp only [inner_zero_left, inner_zero_right, mul_zero, sub_zero] at hrhs_nn
    linarith
  · intro ψp hadm
    have hres := sys.even_residual_identity Sm 0 0 hp hm hsol ψp hadm
    dsimp only at hres
    have h1 := sys.Lp_nonneg (hp - ψp)
    have h2 := sys.Lm_nonneg (hm - sys.Lm_pinv (Sm - sys.Tpm ψp))
    have h3 := sys.scat.cayleyInv_nonneg ((sys.trP hp - 0) - (sys.trP ψp - 0))
    have hrhs_nn : 0 ≤ sys.ipP (hp - ψp) (sys.Lp (hp - ψp)) +
        sys.ipM (hm - sys.Lm_pinv (Sm - sys.Tpm ψp))
          (sys.Lm (hm - sys.Lm_pinv (Sm - sys.Tpm ψp))) +
        2 * ⟪(sys.trP hp - 0) - (sys.trP ψp - 0),
              sys.scat.cayleyInv ((sys.trP hp - 0) - (sys.trP ψp - 0))⟫ := by linarith
    rw [← hres] at hrhs_nn
    simp only [inner_zero_left, inner_zero_right, mul_zero, sub_zero] at hrhs_nn
    linarith
  · have hEq1 : sys.Tmp hm = -sys.Lp hp := eq_neg_of_add_eq_zero_left hsol.2.2.1
    have hperp : sys.inPerpP (sys.Tmp hm) := by
      rw [hEq1, ← neg_one_smul ℝ]; exact sys.inPerpP_smul (-1) (sys.Lp_range_inPerp hp)
    have hC := (sys.scat.bc_iff_cayley (sys.trP hp) (sys.trM hm) 0 0).mp hsol.2.2.2.2
    have hadm : sys.AdmissibleOdd 0 hm := ⟨hsol.2.1, hperp, hC.1⟩
    refine ⟨hadm, ?_⟩
    have hres := sys.odd_residual_identity Sm 0 0 hp hm hsol hm hadm
    dsimp only at hres
    have hsubP : sys.ipP (hp - -(sys.Lp_pinv (sys.Tmp hm)))
        (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp hm)))) = 0 := by
      have h1 : ∀ v : Xp, sys.ipP v (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp hm)))) = 0 := by
        intro v
        rw [sub_neg_eq_add, map_add, map_add, sys.Lp_pinv_spec (sys.Tmp hm) hperp v, hEq1, map_neg]
        ring
      exact h1 _
    have hrhs0 : sys.ipP (hp - -(sys.Lp_pinv (sys.Tmp hm)))
        (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp hm)))) +
        sys.ipM (hm - hm) (sys.Lm (hm - hm)) +
        2 * ⟪(sys.trM hm - 0) - (sys.trM hm - 0),
              sys.scat.cayleyOp ((sys.trM hm - 0) - (sys.trM hm - 0))⟫ = 0 := by
      rw [hsubP, sub_self, sub_self, map_zero, map_zero, LinearMap.zero_apply, inner_zero_left]; ring
    rw [hrhs0] at hres
    simp only [inner_zero_left, inner_zero_right, mul_zero, sub_zero] at hres
    linarith
  · have hEq2 : Sm - sys.Tpm hp = sys.Lm hm := (eq_sub_of_add_eq' hsol.2.2.2.1).symm
    have hperp : sys.inPerpM (Sm - sys.Tpm hp) := by
      rw [hEq2]; exact sys.Lm_range_inPerp hm
    have hadm : sys.AdmissibleEven Sm hp := ⟨hsol.1, hperp⟩
    refine ⟨hadm, ?_⟩
    have hres := sys.even_residual_identity Sm 0 0 hp hm hsol hp hadm
    dsimp only at hres
    have hsubM : sys.ipM (hm - sys.Lm_pinv (Sm - sys.Tpm hp))
        (sys.Lm (hm - sys.Lm_pinv (Sm - sys.Tpm hp))) = 0 := by
      have h1 : ∀ v : Xm, sys.ipM v (sys.Lm (hm - sys.Lm_pinv (Sm - sys.Tpm hp))) = 0 := by
        intro v
        rw [map_sub, map_sub, sys.Lm_pinv_spec (Sm - sys.Tpm hp) hperp v, hEq2, sub_self]
      exact h1 _
    have hrhs0 : sys.ipP (hp - hp) (sys.Lp (hp - hp)) +
        sys.ipM (hm - sys.Lm_pinv (Sm - sys.Tpm hp))
          (sys.Lm (hm - sys.Lm_pinv (Sm - sys.Tpm hp))) +
        2 * ⟪(sys.trP hp - 0) - (sys.trP hp - 0),
              sys.scat.cayleyInv ((sys.trP hp - 0) - (sys.trP hp - 0))⟫ = 0 := by
      rw [hsubM, sub_self, sub_self, map_zero, map_zero, LinearMap.zero_apply, inner_zero_left]; ring
    rw [hrhs0] at hres
    simp only [inner_zero_left, inner_zero_right, mul_zero, sub_zero] at hres
    linarith

/-- Theorem 1(c)(2): Pure wall odd driving (`S = 0`, `τ_w = 0`, `u_w ≠ 0`), Eq. (4.7). -/
theorem master_wall_odd_bounds
    (uw_xi : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 0 uw_xi 0 hp hm) :
    let Q := -2 * ⟪uw_xi, sys.trP hp⟫
    Q = sys.entropyProd uw_xi hp hm ∧ 0 ≤ Q ∧
    (∀ ψp : Xp, sys.AdmissibleEven 0 ψp → -4 * ⟪uw_xi, sys.trP ψp⟫ - sys.Eplus 0 0 ψp ≤ Q) ∧
    (∀ φm : Xm, sys.AdmissibleOdd uw_xi φm → Q ≤ sys.Eminus uw_xi φm) ∧
    (sys.AdmissibleOdd uw_xi hm ∧ sys.Eminus uw_xi hm = Q) ∧
    (sys.AdmissibleEven 0 hp ∧ -4 * ⟪uw_xi, sys.trP hp⟫ - sys.Eplus 0 0 hp = Q) := by
  intro Q
  have hQ : Q = sys.entropyProd uw_xi hp hm := by
    have hid := sys.entropy_production_identity 0 0 uw_xi 0 hp hm hsol
    simp only [map_zero, inner_zero_left, mul_zero, sub_zero, add_zero] at hid
    linarith
  have hQnn : 0 ≤ Q := by
    rw [hQ]; unfold entropyProd
    linarith [sys.Lp_nonneg hp, sys.Lm_nonneg hm, sys.scat.cayleyOp_nonneg (sys.trM hm - uw_xi)]
  refine ⟨hQ, hQnn, ?_, ?_, ?_, ?_⟩
  · intro ψp hadm
    have hres := sys.even_residual_identity 0 uw_xi 0 hp hm hsol ψp hadm
    dsimp only at hres
    have h1 := sys.Lp_nonneg (hp - ψp)
    have h2 := sys.Lm_nonneg (hm - sys.Lm_pinv (0 - sys.Tpm ψp))
    have h3 := sys.scat.cayleyInv_nonneg ((sys.trP hp - 0) - (sys.trP ψp - 0))
    have hrhs_nn : 0 ≤ sys.ipP (hp - ψp) (sys.Lp (hp - ψp)) +
        sys.ipM (hm - sys.Lm_pinv (0 - sys.Tpm ψp))
          (sys.Lm (hm - sys.Lm_pinv (0 - sys.Tpm ψp))) +
        2 * ⟪(sys.trP hp - 0) - (sys.trP ψp - 0),
              sys.scat.cayleyInv ((sys.trP hp - 0) - (sys.trP ψp - 0))⟫ := by linarith
    rw [← hres] at hrhs_nn
    simp only [map_zero, inner_zero_right, mul_zero, sub_zero] at hrhs_nn
    linarith
  · intro φm hadm
    have hres := sys.odd_residual_identity 0 uw_xi 0 hp hm hsol φm hadm
    dsimp only at hres
    have h1 := sys.Lp_nonneg (hp - -(sys.Lp_pinv (sys.Tmp φm)))
    have h2 := sys.Lm_nonneg (hm - φm)
    have h3 := sys.scat.cayleyOp_nonneg ((sys.trM hm - uw_xi) - (sys.trM φm - uw_xi))
    have hrhs_nn : 0 ≤ sys.ipP (hp - -(sys.Lp_pinv (sys.Tmp φm)))
        (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp φm)))) +
        sys.ipM (hm - φm) (sys.Lm (hm - φm)) +
        2 * ⟪(sys.trM hm - uw_xi) - (sys.trM φm - uw_xi),
              sys.scat.cayleyOp ((sys.trM hm - uw_xi) - (sys.trM φm - uw_xi))⟫ := by linarith
    rw [← hres] at hrhs_nn
    simp only [map_zero, LinearMap.zero_apply, inner_zero_left, mul_zero, sub_zero,
      real_inner_comm uw_xi (sys.trP hp)] at hrhs_nn
    linarith
  · have hEq1 : sys.Tmp hm = -sys.Lp hp := eq_neg_of_add_eq_zero_left hsol.2.2.1
    have hperp : sys.inPerpP (sys.Tmp hm) := by
      rw [hEq1, ← neg_one_smul ℝ]; exact sys.inPerpP_smul (-1) (sys.Lp_range_inPerp hp)
    have hC := (sys.scat.bc_iff_cayley (sys.trP hp) (sys.trM hm) uw_xi 0).mp hsol.2.2.2.2
    have hadm : sys.AdmissibleOdd uw_xi hm := ⟨hsol.2.1, hperp, hC.1⟩
    refine ⟨hadm, ?_⟩
    have hres := sys.odd_residual_identity 0 uw_xi 0 hp hm hsol hm hadm
    dsimp only at hres
    have hsubP : sys.ipP (hp - -(sys.Lp_pinv (sys.Tmp hm)))
        (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp hm)))) = 0 := by
      have h1 : ∀ v : Xp, sys.ipP v (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp hm)))) = 0 := by
        intro v
        rw [sub_neg_eq_add, map_add, map_add, sys.Lp_pinv_spec (sys.Tmp hm) hperp v, hEq1, map_neg]
        ring
      exact h1 _
    have hrhs0 : sys.ipP (hp - -(sys.Lp_pinv (sys.Tmp hm)))
        (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp hm)))) +
        sys.ipM (hm - hm) (sys.Lm (hm - hm)) +
        2 * ⟪(sys.trM hm - uw_xi) - (sys.trM hm - uw_xi),
              sys.scat.cayleyOp ((sys.trM hm - uw_xi) - (sys.trM hm - uw_xi))⟫ = 0 := by
      rw [hsubP, sub_self, sub_self, map_zero, map_zero, LinearMap.zero_apply, inner_zero_left]; ring
    rw [hrhs0] at hres
    simp only [map_zero, LinearMap.zero_apply, inner_zero_left, mul_zero, sub_zero,
      real_inner_comm uw_xi (sys.trP hp)] at hres
    linarith
  · have hEq2 : (0 : Xm) - sys.Tpm hp = sys.Lm hm := by
      rw [zero_sub]; exact (eq_neg_of_add_eq_zero_right hsol.2.2.2.1).symm
    have hperp : sys.inPerpM (0 - sys.Tpm hp) := by
      rw [hEq2]; exact sys.Lm_range_inPerp hm
    have hadm : sys.AdmissibleEven 0 hp := ⟨hsol.1, hperp⟩
    refine ⟨hadm, ?_⟩
    have hres := sys.even_residual_identity 0 uw_xi 0 hp hm hsol hp hadm
    dsimp only at hres
    have hsubM : sys.ipM (hm - sys.Lm_pinv (0 - sys.Tpm hp))
        (sys.Lm (hm - sys.Lm_pinv (0 - sys.Tpm hp))) = 0 := by
      have h1 : ∀ v : Xm, sys.ipM v (sys.Lm (hm - sys.Lm_pinv (0 - sys.Tpm hp))) = 0 := by
        intro v
        rw [map_sub, map_sub, sys.Lm_pinv_spec (0 - sys.Tpm hp) hperp v, hEq2, sub_self]
      exact h1 _
    have hrhs0 : sys.ipP (hp - hp) (sys.Lp (hp - hp)) +
        sys.ipM (hm - sys.Lm_pinv (0 - sys.Tpm hp))
          (sys.Lm (hm - sys.Lm_pinv (0 - sys.Tpm hp))) +
        2 * ⟪(sys.trP hp - 0) - (sys.trP hp - 0),
              sys.scat.cayleyInv ((sys.trP hp - 0) - (sys.trP hp - 0))⟫ = 0 := by
      rw [hsubM, sub_self, sub_self, map_zero, map_zero, LinearMap.zero_apply, inner_zero_left]; ring
    rw [hrhs0] at hres
    simp only [map_zero, inner_zero_right, mul_zero, sub_zero] at hres
    linarith

/-- Theorem 1(c)(3): Pure wall even driving (`S = 0`, `u_w = 0`, `τ_w ≠ 0`), Eq. (4.8). -/
theorem master_wall_even_bounds
    (τw_eT : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 0 0 τw_eT hp hm) :
    let Q := -2 * ⟪τw_eT, sys.trM hm⟫
    Q = sys.entropyProd 0 hp hm ∧ 0 ≤ Q ∧
    (∀ φm : Xm, sys.AdmissibleOdd 0 φm → -4 * ⟪τw_eT, sys.trM φm⟫ - sys.Eminus 0 φm ≤ Q) ∧
    (∀ ψp : Xp, sys.AdmissibleEven 0 ψp → Q ≤ sys.Eplus 0 τw_eT ψp) ∧
    (sys.AdmissibleOdd 0 hm ∧ -4 * ⟪τw_eT, sys.trM hm⟫ - sys.Eminus 0 hm = Q) ∧
    (sys.AdmissibleEven 0 hp ∧ sys.Eplus 0 τw_eT hp = Q) := by
  intro Q
  have hQ : Q = sys.entropyProd 0 hp hm := by
    have hid := sys.entropy_production_identity 0 0 0 τw_eT hp hm hsol
    simp only [map_zero, inner_zero_left, inner_zero_right, mul_zero, sub_zero, add_zero] at hid
    linarith
  have hQnn : 0 ≤ Q := by
    rw [hQ]; unfold entropyProd
    linarith [sys.Lp_nonneg hp, sys.Lm_nonneg hm, sys.scat.cayleyOp_nonneg (sys.trM hm - 0)]
  refine ⟨hQ, hQnn, ?_, ?_, ?_, ?_⟩
  · intro φm hadm
    have hres := sys.odd_residual_identity 0 0 τw_eT hp hm hsol φm hadm
    dsimp only at hres
    have h1 := sys.Lp_nonneg (hp - -(sys.Lp_pinv (sys.Tmp φm)))
    have h2 := sys.Lm_nonneg (hm - φm)
    have h3 := sys.scat.cayleyOp_nonneg ((sys.trM hm - 0) - (sys.trM φm - 0))
    have hrhs_nn : 0 ≤ sys.ipP (hp - -(sys.Lp_pinv (sys.Tmp φm)))
        (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp φm)))) +
        sys.ipM (hm - φm) (sys.Lm (hm - φm)) +
        2 * ⟪(sys.trM hm - 0) - (sys.trM φm - 0),
              sys.scat.cayleyOp ((sys.trM hm - 0) - (sys.trM φm - 0))⟫ := by linarith
    rw [← hres] at hrhs_nn
    simp only [map_zero, LinearMap.zero_apply, inner_zero_right, mul_zero, sub_zero] at hrhs_nn
    linarith
  · intro ψp hadm
    have hres := sys.even_residual_identity 0 0 τw_eT hp hm hsol ψp hadm
    dsimp only at hres
    have h1 := sys.Lp_nonneg (hp - ψp)
    have h2 := sys.Lm_nonneg (hm - sys.Lm_pinv (0 - sys.Tpm ψp))
    have h3 := sys.scat.cayleyInv_nonneg ((sys.trP hp - τw_eT) - (sys.trP ψp - τw_eT))
    have hrhs_nn : 0 ≤ sys.ipP (hp - ψp) (sys.Lp (hp - ψp)) +
        sys.ipM (hm - sys.Lm_pinv (0 - sys.Tpm ψp))
          (sys.Lm (hm - sys.Lm_pinv (0 - sys.Tpm ψp))) +
        2 * ⟪(sys.trP hp - τw_eT) - (sys.trP ψp - τw_eT),
              sys.scat.cayleyInv ((sys.trP hp - τw_eT) - (sys.trP ψp - τw_eT))⟫ := by linarith
    rw [← hres] at hrhs_nn
    simp only [map_zero, inner_zero_left, mul_zero, sub_zero] at hrhs_nn
    rw [real_inner_comm τw_eT (sys.trM hm)] at hrhs_nn
    linarith
  · have hEq1 : sys.Tmp hm = -sys.Lp hp := eq_neg_of_add_eq_zero_left hsol.2.2.1
    have hperp : sys.inPerpP (sys.Tmp hm) := by
      rw [hEq1, ← neg_one_smul ℝ]; exact sys.inPerpP_smul (-1) (sys.Lp_range_inPerp hp)
    have hC := (sys.scat.bc_iff_cayley (sys.trP hp) (sys.trM hm) 0 τw_eT).mp hsol.2.2.2.2
    have hadm : sys.AdmissibleOdd 0 hm := ⟨hsol.2.1, hperp, hC.1⟩
    refine ⟨hadm, ?_⟩
    have hres := sys.odd_residual_identity 0 0 τw_eT hp hm hsol hm hadm
    dsimp only at hres
    have hsubP : sys.ipP (hp - -(sys.Lp_pinv (sys.Tmp hm)))
        (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp hm)))) = 0 := by
      have h1 : ∀ v : Xp, sys.ipP v (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp hm)))) = 0 := by
        intro v
        rw [sub_neg_eq_add, map_add, map_add, sys.Lp_pinv_spec (sys.Tmp hm) hperp v, hEq1, map_neg]
        ring
      exact h1 _
    have hrhs0 : sys.ipP (hp - -(sys.Lp_pinv (sys.Tmp hm)))
        (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp hm)))) +
        sys.ipM (hm - hm) (sys.Lm (hm - hm)) +
        2 * ⟪(sys.trM hm - 0) - (sys.trM hm - 0),
              sys.scat.cayleyOp ((sys.trM hm - 0) - (sys.trM hm - 0))⟫ = 0 := by
      rw [hsubP, sub_self, sub_self, map_zero, map_zero, LinearMap.zero_apply, inner_zero_left]; ring
    rw [hrhs0] at hres
    simp only [map_zero, LinearMap.zero_apply, inner_zero_right, mul_zero, sub_zero] at hres
    linarith
  · have hEq2 : (0 : Xm) - sys.Tpm hp = sys.Lm hm := by
      rw [zero_sub]; exact (eq_neg_of_add_eq_zero_right hsol.2.2.2.1).symm
    have hperp : sys.inPerpM (0 - sys.Tpm hp) := by
      rw [hEq2]; exact sys.Lm_range_inPerp hm
    have hadm : sys.AdmissibleEven 0 hp := ⟨hsol.1, hperp⟩
    refine ⟨hadm, ?_⟩
    have hres := sys.even_residual_identity 0 0 τw_eT hp hm hsol hp hadm
    dsimp only at hres
    have hsubM : sys.ipM (hm - sys.Lm_pinv (0 - sys.Tpm hp))
        (sys.Lm (hm - sys.Lm_pinv (0 - sys.Tpm hp))) = 0 := by
      have h1 : ∀ v : Xm, sys.ipM v (sys.Lm (hm - sys.Lm_pinv (0 - sys.Tpm hp))) = 0 := by
        intro v
        rw [map_sub, map_sub, sys.Lm_pinv_spec (0 - sys.Tpm hp) hperp v, hEq2, sub_self]
      exact h1 _
    have hrhs0 : sys.ipP (hp - hp) (sys.Lp (hp - hp)) +
        sys.ipM (hm - sys.Lm_pinv (0 - sys.Tpm hp))
          (sys.Lm (hm - sys.Lm_pinv (0 - sys.Tpm hp))) +
        2 * ⟪(sys.trP hp - τw_eT) - (sys.trP hp - τw_eT),
              sys.scat.cayleyInv ((sys.trP hp - τw_eT) - (sys.trP hp - τw_eT))⟫ = 0 := by
      rw [hsubM, sub_self, sub_self, map_zero, map_zero, LinearMap.zero_apply, inner_zero_left]; ring
    rw [hrhs0] at hres
    simp only [map_zero, inner_zero_left, mul_zero, sub_zero] at hres
    rw [real_inner_comm τw_eT (sys.trM hm)] at hres
    linarith

/-- Uniqueness / equality characterization of Theorem 1(c) (Step 1.4):
if the odd-parity residual vanishes (`R₋ = 0`), then `trM hm = trM φm`, and the bulk collision
dissipation of `hm - φm` and `hp - φp` vanish. Similarly if `R₊ = 0`, then `trP hp - trP ψp`
lies in `ran P0` (wall density gauge) and both bulk collision dissipations vanish. -/
theorem equality_characterization_odd
    (Sm : Xm) (uw_xi τw_eT : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 Sm uw_xi τw_eT hp hm)
    (φm : Xm) (hadm : sys.AdmissibleOdd uw_xi φm)
    (heq : sys.entropyProd uw_xi hp hm + sys.Eminus uw_xi φm -
      2 * (sys.ipM Sm φm - 2 * ⟪τw_eT, sys.trM φm - uw_xi⟫ - 2 * ⟪sys.trP hp, uw_xi⟫) = 0) :
    sys.trM hm = sys.trM φm ∧
    sys.ipM (hm - φm) (sys.Lm (hm - φm)) = 0 ∧
    sys.ipP (hp + sys.Lp_pinv (sys.Tmp φm)) (sys.Lp (hp + sys.Lp_pinv (sys.Tmp φm))) = 0 := by
  have hres := sys.odd_residual_identity Sm uw_xi τw_eT hp hm hsol φm hadm
  dsimp only at hres
  rw [heq] at hres
  have h1 := sys.Lp_nonneg (hp - -(sys.Lp_pinv (sys.Tmp φm)))
  have h2 := sys.Lm_nonneg (hm - φm)
  have h3 := sys.scat.cayleyOp_nonneg ((sys.trM hm - uw_xi) - (sys.trM φm - uw_xi))
  have h3zero : ⟪(sys.trM hm - uw_xi) - (sys.trM φm - uw_xi),
      sys.scat.cayleyOp ((sys.trM hm - uw_xi) - (sys.trM φm - uw_xi))⟫ = 0 := by linarith
  have hC := (sys.scat.bc_iff_cayley (sys.trP hp) (sys.trM hm) uw_xi τw_eT).mp hsol.2.2.2.2
  have hP0diff : sys.scat.P0 ((sys.trM hm - uw_xi) - (sys.trM φm - uw_xi)) = 0 := by
    rw [map_sub, hC.1, hadm.2.2, sub_self]
  have htr_diff : (sys.trM hm - uw_xi) - (sys.trM φm - uw_xi) = 0 :=
    (sys.scat.cayleyOp_eq_zero_iff_P0 _ hP0diff).mp h3zero
  refine ⟨?_, by linarith, ?_⟩
  · have : sys.trM hm - sys.trM φm = 0 := by
      have h' : (sys.trM hm - uw_xi) - (sys.trM φm - uw_xi) = sys.trM hm - sys.trM φm := by abel
      rwa [h'] at htr_diff
    exact sub_eq_zero.mp this
  · simpa [sub_neg_eq_add] using (show sys.ipP (hp - -(sys.Lp_pinv (sys.Tmp φm)))
      (sys.Lp (hp - -(sys.Lp_pinv (sys.Tmp φm)))) = 0 by linarith)

theorem equality_characterization_even
    (Sm : Xm) (uw_xi τw_eT : Hb) (hp : Xp) (hm : Xm)
    (hsol : sys.IsSolution 0 Sm uw_xi τw_eT hp hm)
    (ψp : Xp) (hadm : sys.AdmissibleEven Sm ψp)
    (heq : sys.entropyProd uw_xi hp hm + sys.Eplus Sm τw_eT ψp -
      2 * (sys.ipM hm Sm - 2 * ⟪sys.trM hm, τw_eT⟫ - 2 * ⟪uw_xi, sys.trP ψp - τw_eT⟫) = 0) :
    sys.scat.P0 (sys.trP hp - sys.trP ψp) = sys.trP hp - sys.trP ψp ∧
    sys.ipP (hp - ψp) (sys.Lp (hp - ψp)) = 0 ∧
    sys.ipM (hm - sys.Lm_pinv (Sm - sys.Tpm ψp))
      (sys.Lm (hm - sys.Lm_pinv (Sm - sys.Tpm ψp))) = 0 := by
  have hres := sys.even_residual_identity Sm uw_xi τw_eT hp hm hsol ψp hadm
  dsimp only at hres
  rw [heq] at hres
  have h1 := sys.Lp_nonneg (hp - ψp)
  have h2 := sys.Lm_nonneg (hm - sys.Lm_pinv (Sm - sys.Tpm ψp))
  have h3 := sys.scat.cayleyInv_nonneg ((sys.trP hp - τw_eT) - (sys.trP ψp - τw_eT))
  have h3zero : ⟪(sys.trP hp - τw_eT) - (sys.trP ψp - τw_eT),
      sys.scat.cayleyInv ((sys.trP hp - τw_eT) - (sys.trP ψp - τw_eT))⟫ = 0 := by linarith
  have hsub : (sys.trP hp - τw_eT) - (sys.trP ψp - τw_eT) = sys.trP hp - sys.trP ψp := by abel
  rw [hsub] at h3zero
  exact ⟨(sys.scat.cayleyInv_quad_eq_zero_iff _).mp h3zero, by linarith, by linarith⟩

end ParityKineticSystem

end RarefiedGasSlip

end
