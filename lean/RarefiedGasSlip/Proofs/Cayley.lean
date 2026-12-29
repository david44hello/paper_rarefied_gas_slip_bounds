-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RarefiedGasSlip.Defs
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# Cayley boundary operator (Theorem 1(a)) and Epstein weight operator (Theorem 3(b))

Proves:
- Bounded invertibility of `1 + K`, `(1 - K) + P0`, and `((κ+1)/2) I - ((κ-1)/2) K` (`κ ≥ 1`);
- Self-adjointness, positivity, and sharp spectral bounds
  `δK / (2 - δK) ‖x‖² ≤ ⟪x, M x⟫ ≤ (2 - δK) / δK ‖x‖²` on `Π₀⊥`, and `ker M⁻¹ = ran P0`;
- Equivalence of the linearized wall boundary condition (3.11) with the decoupled Cayley pair (4.2);
- Maxwell 3-eigenspace collapse `M = ((2 - α)/α) Π_{e,0} + (α/(2 - α)) Π_o`;
- Theorem 3(b) operator identity `2 κ M (κ I + M)⁻¹ = W_κ(K̃)` on `Π₀⊥`, exact pointwise
  minimization over ray profiles `c`, Loewner inequality `W_κ(K̃) ⪯ κ (I + K̃)`, and `W_1 = I + K̃`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace RarefiedGasSlip

namespace ScatteringData

variable {Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
variable (S : ScatteringData Hb)

private lemma isSelfAdjoint_id_clm : IsSelfAdjoint (1 : Hb →L[ℝ] Hb) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y; rfl

lemma P0_inner (x y : Hb) : ⟪S.P0 x, y⟫ = ⟪x, S.P0 y⟫ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.P0_sa) x y

lemma K_inner (x y : Hb) : ⟪S.K x, y⟫ = ⟪x, S.K y⟫ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.K_sa) x y

lemma P0_apply_P0 (x : Hb) : S.P0 (S.P0 x) = S.P0 x :=
  congrArg (fun f => f x) S.P0_idem

lemma K_apply_P0 (x : Hb) : S.K (S.P0 x) = S.P0 x :=
  congrArg (fun f => f x) S.K_P0

lemma P0_apply_Pperp (x : Hb) : S.P0 (S.Pperp x) = 0 := by
  simp [Pperp, S.P0_apply_P0]

lemma Pperp_idem : S.Pperp.comp S.Pperp = S.Pperp := by
  ext x
  simp [Pperp, S.P0_apply_P0]

lemma Pperp_sa : IsSelfAdjoint S.Pperp :=
  IsSelfAdjoint.sub isSelfAdjoint_id_clm S.P0_sa

lemma Pperp_inner (x y : Hb) : ⟪S.Pperp x, y⟫ = ⟪x, S.Pperp y⟫ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.Pperp_sa) x y

lemma P0_comp_K : S.P0.comp S.K = S.P0 := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.comp_apply, S.P0_inner, S.K_inner, S.K_apply_P0, S.P0_inner]

lemma P0_apply_K (x : Hb) : S.P0 (S.K x) = S.P0 x :=
  congrArg (fun f => f x) S.P0_comp_K

lemma inner_P0_Pperp (x y : Hb) : ⟪S.P0 x, S.Pperp y⟫ = 0 := by
  rw [S.P0_inner, S.P0_apply_Pperp, inner_zero_right]

lemma norm_sq_decomp (x : Hb) : ‖x‖ ^ 2 = ‖S.P0 x‖ ^ 2 + ‖S.Pperp x‖ ^ 2 := by
  have hadd : x = S.P0 x + S.Pperp x := by simp [Pperp]
  conv_lhs => rw [hadd]
  rw [norm_add_sq_real, S.inner_P0_Pperp]
  ring

lemma norm_Pperp_le (x : Hb) : ‖S.Pperp x‖ ≤ ‖x‖ := by
  have h := S.norm_sq_decomp x
  nlinarith [norm_nonneg x, norm_nonneg (S.P0 x), norm_nonneg (S.Pperp x)]

lemma norm_K_Pperp_le : ‖S.K.comp S.Pperp‖ ≤ 1 - S.δK := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [S.hδK_le]) (fun x => ?_)
  have h1 : ‖S.K (S.Pperp x)‖ ≤ (1 - S.δK) * ‖S.Pperp x‖ :=
    S.K_contract (S.Pperp x) (S.P0_apply_Pperp x)
  have h2 : ‖S.Pperp x‖ ≤ ‖x‖ := S.norm_Pperp_le x
  have h3 : 0 ≤ 1 - S.δK := by linarith [S.hδK_le]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 h3)

lemma norm_K_Pperp_lt_one : ‖S.K.comp S.Pperp‖ < 1 := by
  linarith [S.norm_K_Pperp_le, S.hδK_pos]

lemma norm_K_le_one : ‖S.K‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  have hkx : S.K x = S.P0 x + S.K (S.Pperp x) := by
    have hx : x = S.P0 x + S.Pperp x := by simp [Pperp]
    conv_lhs => rw [hx]
    rw [map_add, S.K_apply_P0]
  have horth : ⟪S.P0 x, S.K (S.Pperp x)⟫ = 0 := by
    rw [← S.K_inner, S.K_apply_P0, S.inner_P0_Pperp]
  have hsq : ‖S.K x‖ ^ 2 = ‖S.P0 x‖ ^ 2 + ‖S.K (S.Pperp x)‖ ^ 2 := by
    rw [hkx, norm_add_sq_real, horth]; ring
  have hc : ‖S.K (S.Pperp x)‖ ≤ ‖S.Pperp x‖ := by
    have h1 := S.K_contract (S.Pperp x) (S.P0_apply_Pperp x)
    nlinarith [norm_nonneg (S.Pperp x), S.hδK_pos]
  have hle : ‖S.K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hsq, S.norm_sq_decomp x]
    nlinarith [norm_nonneg (S.K (S.Pperp x)), norm_nonneg (S.Pperp x)]
  nlinarith [norm_nonneg (S.K x), norm_nonneg x]

lemma one_sub_K_add_P0_eq : (1 - S.K) + S.P0 = 1 - S.K.comp S.Pperp := by
  ext x
  simp [Pperp, S.K_apply_P0]
  abel

lemma isUnit_one_sub_K_add_P0 : IsUnit ((1 - S.K) + S.P0) := by
  rw [S.one_sub_K_add_P0_eq]
  exact isUnit_one_sub_of_norm_lt_one S.norm_K_Pperp_lt_one

lemma one_add_K_factor :
    1 + S.K = ((2 : ℝ) • S.P0 + S.Pperp) * (1 + S.K.comp S.Pperp) := by
  ext x
  change x + S.K x = (2 : ℝ) • S.P0 (x + S.K (S.Pperp x)) + S.Pperp (x + S.K (S.Pperp x))
  have h1 : S.P0 (S.K (S.Pperp x)) = 0 := by rw [S.P0_apply_K, S.P0_apply_Pperp]
  have h2 : S.Pperp (S.K (S.Pperp x)) = S.K (S.Pperp x) := by
    change S.K (S.Pperp x) - S.P0 (S.K (S.Pperp x)) = S.K (S.Pperp x)
    rw [h1, sub_zero]
  have h3 : S.K x = S.P0 x + S.K (S.Pperp x) := by
    have hx : x = S.P0 x + S.Pperp x := by simp [Pperp]
    conv_lhs => rw [hx]
    rw [map_add, S.K_apply_P0]
  rw [map_add, map_add, h1, add_zero, h2, h3]
  change x + (S.P0 x + S.K (S.Pperp x)) = (2 : ℝ) • S.P0 x + ((x - S.P0 x) + S.K (S.Pperp x))
  module

lemma isUnit_two_P0_add_Pperp : IsUnit ((2 : ℝ) • S.P0 + S.Pperp) := by
  refine ⟨⟨(2 : ℝ) • S.P0 + S.Pperp, (1 / 2 : ℝ) • S.P0 + S.Pperp, ?_, ?_⟩, rfl⟩
  · ext x
    change (2 : ℝ) • S.P0 ((1 / 2 : ℝ) • S.P0 x + S.Pperp x) +
      S.Pperp ((1 / 2 : ℝ) • S.P0 x + S.Pperp x) = x
    simp [map_add, map_smul, S.P0_apply_P0, Pperp]
  · ext x
    change (1 / 2 : ℝ) • S.P0 ((2 : ℝ) • S.P0 x + S.Pperp x) +
      S.Pperp ((2 : ℝ) • S.P0 x + S.Pperp x) = x
    simp [map_add, map_smul, S.P0_apply_P0, Pperp]

lemma isUnit_one_add_K : IsUnit (1 + S.K) := by
  rw [S.one_add_K_factor]
  refine S.isUnit_two_P0_add_Pperp.mul ?_
  have h : (1 : Hb →L[ℝ] Hb) + S.K.comp S.Pperp = 1 - (-S.K.comp S.Pperp) := by abel
  rw [h]
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_neg]
  exact S.norm_K_Pperp_lt_one

/-- `(1 + K) ∘ (1 + K)⁻¹ = 1`. -/
lemma mul_inv_one_add_K : (1 + S.K) * Ring.inverse (1 + S.K) = 1 :=
  Ring.mul_inverse_cancel _ S.isUnit_one_add_K

/-- `(1 + K)⁻¹ ∘ (1 + K) = 1`. -/
lemma inv_mul_one_add_K : Ring.inverse (1 + S.K) * (1 + S.K) = 1 :=
  Ring.inverse_mul_cancel _ S.isUnit_one_add_K

lemma mul_inv_one_sub_K_add_P0 :
    ((1 - S.K) + S.P0) * Ring.inverse ((1 - S.K) + S.P0) = 1 :=
  Ring.mul_inverse_cancel _ S.isUnit_one_sub_K_add_P0

lemma inv_mul_one_sub_K_add_P0 :
    Ring.inverse ((1 - S.K) + S.P0) * ((1 - S.K) + S.P0) = 1 :=
  Ring.inverse_mul_cancel _ S.isUnit_one_sub_K_add_P0

lemma inv_one_add_K_sa : IsSelfAdjoint (Ring.inverse (1 + S.K)) := by
  have hsa : IsSelfAdjoint (1 + S.K) := isSelfAdjoint_id_clm.add S.K_sa
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  set u := Ring.inverse (1 + S.K) x
  set v := Ring.inverse (1 + S.K) y
  have hx : (1 + S.K) u = x := congrArg (fun f => f x) S.mul_inv_one_add_K
  have hy : (1 + S.K) v = y := congrArg (fun f => f y) S.mul_inv_one_add_K
  calc ⟪u, y⟫ = ⟪u, (1 + S.K) v⟫ := by rw [hy]
    _ = ⟪(1 + S.K) u, v⟫ := ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) u v).symm
    _ = ⟪x, v⟫ := by rw [hx]

lemma inv_one_sub_K_add_P0_sa : IsSelfAdjoint (Ring.inverse ((1 - S.K) + S.P0)) := by
  have hsa : IsSelfAdjoint ((1 - S.K) + S.P0) :=
    (isSelfAdjoint_id_clm.sub S.K_sa).add S.P0_sa
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  set u := Ring.inverse ((1 - S.K) + S.P0) x
  set v := Ring.inverse ((1 - S.K) + S.P0) y
  have hx : ((1 - S.K) + S.P0) u = x := congrArg (fun f => f x) S.mul_inv_one_sub_K_add_P0
  have hy : ((1 - S.K) + S.P0) v = y := congrArg (fun f => f y) S.mul_inv_one_sub_K_add_P0
  calc ⟪u, y⟫ = ⟪u, ((1 - S.K) + S.P0) v⟫ := by rw [hy]
    _ = ⟪((1 - S.K) + S.P0) u, v⟫ :=
        ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) u v).symm
    _ = ⟪x, v⟫ := by rw [hx]

lemma comm_one_sub_K_inv_one_add_K :
    (1 - S.K) * Ring.inverse (1 + S.K) = Ring.inverse (1 + S.K) * (1 - S.K) := by
  have hc : (1 + S.K) * (1 - S.K) = (1 - S.K) * (1 + S.K) := by noncomm_ring
  calc (1 - S.K) * Ring.inverse (1 + S.K)
      = Ring.inverse (1 + S.K) * (1 + S.K) * (1 - S.K) * Ring.inverse (1 + S.K) := by
          rw [S.inv_mul_one_add_K, one_mul]
    _ = Ring.inverse (1 + S.K) * ((1 + S.K) * (1 - S.K)) * Ring.inverse (1 + S.K) := by
          simp [mul_assoc]
    _ = Ring.inverse (1 + S.K) * ((1 - S.K) * (1 + S.K)) * Ring.inverse (1 + S.K) := by
          rw [hc]
    _ = Ring.inverse (1 + S.K) * (1 - S.K) * ((1 + S.K) * Ring.inverse (1 + S.K)) := by
          simp [mul_assoc]
    _ = Ring.inverse (1 + S.K) * (1 - S.K) := by rw [S.mul_inv_one_add_K, mul_one]

lemma comm_one_add_K_inv_one_sub_K_add_P0 :
    (1 + S.K) * Ring.inverse ((1 - S.K) + S.P0) =
      Ring.inverse ((1 - S.K) + S.P0) * (1 + S.K) := by
  have hc : ((1 - S.K) + S.P0) * (1 + S.K) = (1 + S.K) * ((1 - S.K) + S.P0) := by
    ext x
    change ((1 - S.K) + S.P0) (x + S.K x) = (1 + S.K) ((x - S.K x) + S.P0 x)
    simp [map_add, map_sub, S.P0_apply_K, S.K_apply_P0]
    abel
  calc (1 + S.K) * Ring.inverse ((1 - S.K) + S.P0)
      = Ring.inverse ((1 - S.K) + S.P0) * ((1 - S.K) + S.P0) * (1 + S.K) *
          Ring.inverse ((1 - S.K) + S.P0) := by
            rw [S.inv_mul_one_sub_K_add_P0, one_mul]
    _ = Ring.inverse ((1 - S.K) + S.P0) * (((1 - S.K) + S.P0) * (1 + S.K)) *
          Ring.inverse ((1 - S.K) + S.P0) := by simp [mul_assoc]
    _ = Ring.inverse ((1 - S.K) + S.P0) * ((1 + S.K) * ((1 - S.K) + S.P0)) *
          Ring.inverse ((1 - S.K) + S.P0) := by rw [hc]
    _ = Ring.inverse ((1 - S.K) + S.P0) * (1 + S.K) *
          (((1 - S.K) + S.P0) * Ring.inverse ((1 - S.K) + S.P0)) := by simp [mul_assoc]
    _ = Ring.inverse ((1 - S.K) + S.P0) * (1 + S.K) := by
          rw [S.mul_inv_one_sub_K_add_P0, mul_one]

lemma P0_comm_inv_one_sub_K_add_P0 :
    S.P0 * Ring.inverse ((1 - S.K) + S.P0) = Ring.inverse ((1 - S.K) + S.P0) * S.P0 := by
  have hc : ((1 - S.K) + S.P0) * S.P0 = S.P0 * ((1 - S.K) + S.P0) := by
    ext x
    change (S.P0 x - S.K (S.P0 x)) + S.P0 (S.P0 x) = S.P0 ((x - S.K x) + S.P0 x)
    simp [map_add, map_sub, S.P0_apply_K, S.K_apply_P0, S.P0_apply_P0]
  calc S.P0 * Ring.inverse ((1 - S.K) + S.P0)
      = Ring.inverse ((1 - S.K) + S.P0) * (((1 - S.K) + S.P0) * S.P0) *
          Ring.inverse ((1 - S.K) + S.P0) := by
            rw [← mul_assoc, S.inv_mul_one_sub_K_add_P0, one_mul]
    _ = Ring.inverse ((1 - S.K) + S.P0) * (S.P0 * ((1 - S.K) + S.P0)) *
          Ring.inverse ((1 - S.K) + S.P0) := by rw [hc]
    _ = (Ring.inverse ((1 - S.K) + S.P0) * S.P0) *
          (((1 - S.K) + S.P0) * Ring.inverse ((1 - S.K) + S.P0)) := by simp [mul_assoc]
    _ = Ring.inverse ((1 - S.K) + S.P0) * S.P0 := by
          rw [S.mul_inv_one_sub_K_add_P0, mul_one]

lemma cayleyInv_sa : IsSelfAdjoint S.cayleyInv := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have h1 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_id_clm.sub S.K_sa)
  have h2 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.inv_one_add_K_sa
  change ⟪(1 - S.K) (Ring.inverse (1 + S.K) x), y⟫ = ⟪x, (1 - S.K) (Ring.inverse (1 + S.K) y)⟫
  calc ⟪(1 - S.K) (Ring.inverse (1 + S.K) x), y⟫
      = ⟪Ring.inverse (1 + S.K) x, (1 - S.K) y⟫ := h1 _ _
    _ = ⟪x, Ring.inverse (1 + S.K) ((1 - S.K) y)⟫ := h2 _ _
    _ = ⟪x, (1 - S.K) (Ring.inverse (1 + S.K) y)⟫ := by
        congr 1; exact (congrArg (fun f => f y) S.comm_one_sub_K_inv_one_add_K).symm

lemma cayleyInv_inner (x y : Hb) : ⟪S.cayleyInv x, y⟫ = ⟪x, S.cayleyInv y⟫ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.cayleyInv_sa) x y

lemma cayleyOp_sa : IsSelfAdjoint S.cayleyOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have h1 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_id_clm.add S.K_sa)
  have h2 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.inv_one_sub_K_add_P0_sa
  have h3 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.Pperp_sa
  change ⟪(1 + S.K) (Ring.inverse ((1 - S.K) + S.P0) (S.Pperp x)), y⟫ =
    ⟪x, (1 + S.K) (Ring.inverse ((1 - S.K) + S.P0) (S.Pperp y))⟫
  have hcomm1 := congrArg (fun f => f y) S.comm_one_add_K_inv_one_sub_K_add_P0
  have hcomm2 : S.Pperp * (1 + S.K) = (1 + S.K) * S.Pperp := by
    ext z
    change S.Pperp (z + S.K z) = S.Pperp z + S.K (S.Pperp z)
    simp [Pperp, map_add, map_sub, S.P0_apply_K, S.K_apply_P0]
  have hcomm3 : S.Pperp * Ring.inverse ((1 - S.K) + S.P0) =
      Ring.inverse ((1 - S.K) + S.P0) * S.Pperp := by
    simp [Pperp, sub_mul, mul_sub, S.P0_comm_inv_one_sub_K_add_P0]
  calc ⟪(1 + S.K) (Ring.inverse ((1 - S.K) + S.P0) (S.Pperp x)), y⟫
      = ⟪Ring.inverse ((1 - S.K) + S.P0) (S.Pperp x), (1 + S.K) y⟫ := h1 _ _
    _ = ⟪S.Pperp x, Ring.inverse ((1 - S.K) + S.P0) ((1 + S.K) y)⟫ := h2 _ _
    _ = ⟪x, S.Pperp (Ring.inverse ((1 - S.K) + S.P0) ((1 + S.K) y))⟫ := h3 _ _
    _ = ⟪x, (1 + S.K) (Ring.inverse ((1 - S.K) + S.P0) (S.Pperp y))⟫ := by
        congr 1
        calc S.Pperp (Ring.inverse ((1 - S.K) + S.P0) ((1 + S.K) y))
            = S.Pperp ((1 + S.K) (Ring.inverse ((1 - S.K) + S.P0) y)) :=
                congrArg S.Pperp hcomm1.symm
          _ = (1 + S.K) (S.Pperp (Ring.inverse ((1 - S.K) + S.P0) y)) :=
                congrArg (fun f => f (Ring.inverse ((1 - S.K) + S.P0) y)) hcomm2
          _ = (1 + S.K) (Ring.inverse ((1 - S.K) + S.P0) (S.Pperp y)) :=
                congrArg (fun z => ((1 : Hb →L[ℝ] Hb) + S.K) z) (congrArg (fun f => f y) hcomm3)

lemma cayleyOp_inner (x y : Hb) : ⟪S.cayleyOp x, y⟫ = ⟪x, S.cayleyOp y⟫ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.cayleyOp_sa) x y

lemma cayleyInv_apply_P0 (x : Hb) : S.cayleyInv (S.P0 x) = 0 := by
  have h : (1 + S.K) ((1 / 2 : ℝ) • S.P0 x) = S.P0 x := by
    change (1 / 2 : ℝ) • S.P0 x + S.K ((1 / 2 : ℝ) • S.P0 x) = S.P0 x
    rw [map_smul, S.K_apply_P0]; module
  have hi : Ring.inverse (1 + S.K) (S.P0 x) = (1 / 2 : ℝ) • S.P0 x := by
    have h0 : Ring.inverse (1 + S.K) ((1 + S.K) ((1 / 2 : ℝ) • S.P0 x)) = (1 / 2 : ℝ) • S.P0 x :=
      congrArg (fun f => f ((1 / 2 : ℝ) • S.P0 x)) S.inv_mul_one_add_K
    rwa [h] at h0
  change (1 - S.K) (Ring.inverse (1 + S.K) (S.P0 x)) = 0
  rw [hi]
  change (1 / 2 : ℝ) • S.P0 x - S.K ((1 / 2 : ℝ) • S.P0 x) = 0
  rw [map_smul, S.K_apply_P0, sub_self]

lemma P0_apply_cayleyInv (x : Hb) : S.P0 (S.cayleyInv x) = 0 := by
  apply ext_inner_right ℝ
  intro y
  rw [S.P0_inner, S.cayleyInv_inner, S.cayleyInv_apply_P0, inner_zero_right, inner_zero_left]

lemma cayleyOp_apply_P0 (x : Hb) : S.cayleyOp (S.P0 x) = 0 := by
  change (1 + S.K) (Ring.inverse ((1 - S.K) + S.P0) (S.Pperp (S.P0 x))) = 0
  have h : S.Pperp (S.P0 x) = 0 := by simp [Pperp, S.P0_apply_P0]
  rw [h, map_zero, map_zero]

lemma P0_apply_cayleyOp (x : Hb) : S.P0 (S.cayleyOp x) = 0 := by
  apply ext_inner_right ℝ
  intro y
  rw [S.P0_inner, S.cayleyOp_inner, S.cayleyOp_apply_P0, inner_zero_right, inner_zero_left]

lemma cayleyOp_comp_cayleyInv (x : Hb) : S.cayleyOp (S.cayleyInv x) = S.Pperp x := by
  have hP0 : S.P0 (S.cayleyInv x) = 0 := S.P0_apply_cayleyInv x
  have hPp : S.Pperp (S.cayleyInv x) = S.cayleyInv x := by simp [Pperp, hP0]
  change (1 + S.K) (Ring.inverse ((1 - S.K) + S.P0) (S.Pperp (S.cayleyInv x))) = S.Pperp x
  rw [hPp]
  set u := Ring.inverse (1 + S.K) x
  have hu : (1 + S.K) u = x := congrArg (fun f => f x) S.mul_inv_one_add_K
  have h1 : S.cayleyInv x = (1 - S.K) u := rfl
  have h2 : ((1 - S.K) + S.P0) (S.Pperp u) = (1 - S.K) u := by
    have hK : S.K (S.Pperp u) = S.K u - S.P0 u := by simp [Pperp, map_sub, S.K_apply_P0]
    change (S.Pperp u - S.K (S.Pperp u)) + S.P0 (S.Pperp u) = u - S.K u
    rw [S.P0_apply_Pperp, hK, add_zero]
    change (u - S.P0 u) - (S.K u - S.P0 u) = u - S.K u
    abel
  have h3 : Ring.inverse ((1 - S.K) + S.P0) ((1 - S.K) u) = S.Pperp u := by
    rw [← h2]
    exact congrArg (fun f => f (S.Pperp u)) S.inv_mul_one_sub_K_add_P0
  rw [h1, h3]
  have hcomm : (1 + S.K) (S.Pperp u) = S.Pperp ((1 + S.K) u) := by
    change S.Pperp u + S.K (S.Pperp u) = (u + S.K u) - S.P0 (u + S.K u)
    have hK : S.K (S.Pperp u) = S.K u - S.P0 u := by simp [Pperp, map_sub, S.K_apply_P0]
    rw [hK, map_add, S.P0_apply_K]
    change (u - S.P0 u) + (S.K u - S.P0 u) = (u + S.K u) - (S.P0 u + S.P0 u)
    abel
  rw [hcomm, hu]

lemma cayleyInv_comp_cayleyOp (x : Hb) : S.cayleyInv (S.cayleyOp x) = S.Pperp x := by
  set y := Ring.inverse ((1 - S.K) + S.P0) (S.Pperp x)
  have hy : ((1 - S.K) + S.P0) y = S.Pperp x :=
    congrArg (fun f => f (S.Pperp x)) S.mul_inv_one_sub_K_add_P0
  have hP0y : S.P0 y = 0 := by
    have := congrArg S.P0 hy
    rw [S.P0_apply_Pperp] at this
    have hL : S.P0 (((1 - S.K) + S.P0) y) = S.P0 y := by
      change S.P0 ((y - S.K y) + S.P0 y) = S.P0 y
      simp [map_add, map_sub, S.P0_apply_K, S.P0_apply_P0]
    rwa [hL] at this
  have h1 : (1 - S.K) y = S.Pperp x := by
    change (y - S.K y) + S.P0 y = S.Pperp x at hy
    rw [hP0y, add_zero] at hy
    exact hy
  change (1 - S.K) (Ring.inverse (1 + S.K) ((1 + S.K) y)) = S.Pperp x
  have h2 : Ring.inverse (1 + S.K) ((1 + S.K) y) = y :=
    congrArg (fun f => f y) S.inv_mul_one_add_K
  rw [h2, h1]

/-- Spectral bounds for `M` on `Π₀⊥` (Theorem 1(a)):
`(δK / (2 - δK)) ‖x‖² ≤ ⟪x, M x⟫ ≤ ((2 - δK) / δK) ‖x‖²` for every `x` with `P0 x = 0`. -/
theorem cayleyOp_spectral_bounds (x : Hb) (hx : S.P0 x = 0) :
    (S.δK / (2 - S.δK)) * ‖x‖ ^ 2 ≤ ⟪x, S.cayleyOp x⟫ ∧
    ⟪x, S.cayleyOp x⟫ ≤ ((2 - S.δK) / S.δK) * ‖x‖ ^ 2 := by
  have hPp : S.Pperp x = x := by simp [Pperp, hx]
  set y := Ring.inverse ((1 - S.K) + S.P0) x
  have hy : ((1 - S.K) + S.P0) y = x := congrArg (fun f => f x) S.mul_inv_one_sub_K_add_P0
  have hP0y : S.P0 y = 0 := by
    have := congrArg S.P0 hy
    rw [hx] at this
    have hL : S.P0 (((1 - S.K) + S.P0) y) = S.P0 y := by
      change S.P0 ((y - S.K y) + S.P0 y) = S.P0 y
      simp [map_add, map_sub, S.P0_apply_K, S.P0_apply_P0]
    rwa [hL] at this
  have hxy : y - S.K y = x := by
    change (y - S.K y) + S.P0 y = x at hy
    rw [hP0y, add_zero] at hy
    exact hy
  have hMx : S.cayleyOp x = y + S.K y := by
    change (1 + S.K) (Ring.inverse ((1 - S.K) + S.P0) (S.Pperp x)) = y + S.K y
    rw [hPp]; rfl
  have hinner : ⟪x, S.cayleyOp x⟫ = ‖y‖ ^ 2 - ‖S.K y‖ ^ 2 := by
    rw [hMx, ← hxy, inner_sub_left, inner_add_right, inner_add_right,
        S.K_inner y y, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hKy : ‖S.K y‖ ≤ (1 - S.δK) * ‖y‖ := S.K_contract y hP0y
  have hnorm_le : ‖x‖ ≤ (2 - S.δK) * ‖y‖ := by
    rw [← hxy]
    have htri : ‖y - S.K y‖ ≤ ‖y‖ + ‖S.K y‖ := norm_sub_le y (S.K y)
    linarith
  have hnorm_ge : S.δK * ‖y‖ ≤ ‖x‖ := by
    have htri : ‖y‖ ≤ ‖y - S.K y‖ + ‖S.K y‖ := by
      have := norm_add_le (y - S.K y) (S.K y); simpa using this
    rw [hxy] at htri
    linarith
  have hδ1 : 0 < S.δK := S.hδK_pos
  have hδ2 : 0 < 2 - S.δK := by linarith [S.hδK_le]
  have hnum_ge : S.δK * (2 - S.δK) * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 - ‖S.K y‖ ^ 2 := by
    have hsq : ‖S.K y‖ ^ 2 ≤ ((1 - S.δK) * ‖y‖) ^ 2 := by
      nlinarith [norm_nonneg (S.K y), norm_nonneg y, S.hδK_le]
    nlinarith
  have hnum_le : ‖y‖ ^ 2 - ‖S.K y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg (S.K y)]
  constructor
  · rw [hinner, div_mul_eq_mul_div, div_le_iff₀ hδ2]
    have hxsq : ‖x‖ ^ 2 ≤ (2 - S.δK) ^ 2 * ‖y‖ ^ 2 := by
      have : ‖x‖ ^ 2 ≤ ((2 - S.δK) * ‖y‖) ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
      linarith
    have h1 : S.δK * ‖x‖ ^ 2 ≤ S.δK * ((2 - S.δK) ^ 2 * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hxsq (le_of_lt hδ1)
    have h2 : S.δK * (2 - S.δK) * ‖y‖ ^ 2 * (2 - S.δK) ≤ (‖y‖ ^ 2 - ‖S.K y‖ ^ 2) * (2 - S.δK) :=
      mul_le_mul_of_nonneg_right hnum_ge (le_of_lt hδ2)
    linarith
  · rw [hinner, div_mul_eq_mul_div, le_div_iff₀ hδ1]
    have hdiff_le : ‖y‖ - ‖S.K y‖ ≤ ‖x‖ := by
      have htri : ‖y‖ ≤ ‖y - S.K y‖ + ‖S.K y‖ := by
        have := norm_add_le (y - S.K y) (S.K y); simpa using this
      rw [hxy] at htri; linarith
    have hsum_le : ‖y‖ + ‖S.K y‖ ≤ (2 - S.δK) * ‖y‖ := by linarith
    have hprod1 : (‖y‖ - ‖S.K y‖) * (‖y‖ + ‖S.K y‖) ≤ ‖x‖ * ((2 - S.δK) * ‖y‖) := by
      have hnn1 : 0 ≤ ‖y‖ - ‖S.K y‖ := by
        have : ‖S.K y‖ ≤ ‖y‖ := by nlinarith [norm_nonneg y]
        linarith
      have hnn2 : 0 ≤ ‖y‖ + ‖S.K y‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      exact mul_le_mul hdiff_le hsum_le hnn2 (norm_nonneg x)
    have hprod2 : (‖y‖ ^ 2 - ‖S.K y‖ ^ 2) * S.δK ≤ (2 - S.δK) * ‖x‖ * (S.δK * ‖y‖) := by
      have : ‖y‖ ^ 2 - ‖S.K y‖ ^ 2 = (‖y‖ - ‖S.K y‖) * (‖y‖ + ‖S.K y‖) := by ring
      rw [this]
      nlinarith
    have hprod3 : (2 - S.δK) * ‖x‖ * (S.δK * ‖y‖) ≤ (2 - S.δK) * ‖x‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_left hnorm_ge (mul_nonneg (le_of_lt hδ2) (norm_nonneg x))
    nlinarith

lemma cayleyOp_nonneg (x : Hb) : 0 ≤ ⟪x, S.cayleyOp x⟫ := by
  have hP0 : S.P0 (S.Pperp x) = 0 := S.P0_apply_Pperp x
  have h1 : ⟪x, S.cayleyOp x⟫ = ⟪S.Pperp x, S.cayleyOp (S.Pperp x)⟫ := by
    have hx : x = S.P0 x + S.Pperp x := by simp [Pperp]
    conv_lhs => rw [hx]
    rw [map_add, S.cayleyOp_apply_P0, zero_add, inner_add_left,
        ← S.cayleyOp_inner, S.cayleyOp_apply_P0, inner_zero_left, zero_add]
  rw [h1]
  have hlo := (S.cayleyOp_spectral_bounds (S.Pperp x) hP0).1
  have hpos : 0 ≤ S.δK / (2 - S.δK) := div_nonneg (le_of_lt S.hδK_pos) (by linarith [S.hδK_le])
  exact le_trans (mul_nonneg hpos (sq_nonneg _)) hlo

lemma cayleyOp_eq_zero_iff_P0 (x : Hb) (hx : S.P0 x = 0) :
    ⟪x, S.cayleyOp x⟫ = 0 ↔ x = 0 := by
  constructor
  · intro h0
    have hlo := (S.cayleyOp_spectral_bounds x hx).1
    rw [h0] at hlo
    have hpos : 0 < S.δK / (2 - S.δK) := div_pos S.hδK_pos (by linarith [S.hδK_le])
    have hn : ‖x‖ ^ 2 ≤ 0 := by nlinarith
    have hn0 : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    exact norm_eq_zero.mp hn0
  · intro hx0; simp [hx0]

lemma cayleyInv_nonneg (x : Hb) : 0 ≤ ⟪x, S.cayleyInv x⟫ := by
  have h : ⟪x, S.cayleyInv x⟫ = ⟪S.cayleyInv x, S.cayleyOp (S.cayleyInv x)⟫ := by
    rw [S.cayleyOp_comp_cayleyInv, real_inner_comm]
    have h2 : ⟪S.cayleyInv x, S.P0 x⟫ = 0 := by
      rw [S.cayleyInv_inner, S.cayleyInv_apply_P0, inner_zero_right]
    have h3 : S.Pperp x = x - S.P0 x := rfl
    rw [h3, inner_sub_right, h2, sub_zero]
  rw [h]
  exact S.cayleyOp_nonneg _

/-- Kernel characterization of `M⁻¹` (Theorem 1(a)):
`M⁻¹ x = 0 ↔ P0 x = x` (i.e., `ker M⁻¹ = ran P0`), and `⟪x, M⁻¹ x⟫ = 0 ↔ P0 x = x`. -/
theorem cayleyInv_ker_iff (x : Hb) :
    S.cayleyInv x = 0 ↔ S.P0 x = x := by
  constructor
  · intro h
    have h1 := S.cayleyOp_comp_cayleyInv x
    rw [h, map_zero] at h1
    have h2 : x - S.P0 x = 0 := h1.symm
    exact (sub_eq_zero.mp h2).symm
  · intro h
    rw [← h]
    exact S.cayleyInv_apply_P0 x

theorem cayleyInv_quad_eq_zero_iff (x : Hb) :
    ⟪x, S.cayleyInv x⟫ = 0 ↔ S.P0 x = x := by
  constructor
  · intro h0
    have h : ⟪S.cayleyInv x, S.cayleyOp (S.cayleyInv x)⟫ = 0 := by
      rw [S.cayleyOp_comp_cayleyInv]
      have h2 : ⟪S.cayleyInv x, S.P0 x⟫ = 0 := by
        rw [S.cayleyInv_inner, S.cayleyInv_apply_P0, inner_zero_right]
      have h3 : S.Pperp x = x - S.P0 x := rfl
      rw [h3, inner_sub_right, h2, sub_zero, real_inner_comm, h0]
    have hinv0 : S.cayleyInv x = 0 :=
      (S.cayleyOp_eq_zero_iff_P0 (S.cayleyInv x) (S.P0_apply_cayleyInv x)).mp h
    exact (S.cayleyInv_ker_iff x).mp hinv0
  · intro h
    rw [(S.cayleyInv_ker_iff x).mpr h, inner_zero_right]

/-- Equivalence of the linearized wall boundary condition (3.11) with the decoupled Cayley
relations (4.2) of Theorem 1(a). -/
theorem bc_iff_cayley (hp hm uw_xi τw_eT : Hb) :
    (hp - hm = S.K (hp + hm) + (1 - S.K) τw_eT - (1 + S.K) uw_xi) ↔
      (S.P0 (hm - uw_xi) = 0 ∧ S.Pperp (hp - τw_eT) = S.cayleyOp (hm - uw_xi)) := by
  set thp := hp - τw_eT
  set thm := hm - uw_xi
  have hrearr :
      (hp - hm = S.K (hp + hm) + (1 - S.K) τw_eT - (1 + S.K) uw_xi) ↔
      ((1 - S.K) thp = (1 + S.K) thm) := by
    constructor <;> intro h
    · change thp - S.K thp = thm + S.K thm
      simp only [thp, thm, map_sub]
      have h' : hp - hm = S.K hp + S.K hm + (τw_eT - S.K τw_eT) - (uw_xi + S.K uw_xi) := by
        simpa [map_add] using h
      exact eq_of_sub_eq_zero (by
        have hsub := sub_eq_zero.mpr h'
        calc (hp - τw_eT - (S.K hp - S.K τw_eT)) - (hm - uw_xi + (S.K hm - S.K uw_xi))
            = (hp - hm) - (S.K hp + S.K hm + (τw_eT - S.K τw_eT) - (uw_xi + S.K uw_xi)) := by abel
          _ = 0 := hsub)
    · change thp - S.K thp = thm + S.K thm at h
      simp only [thp, thm, map_sub] at h
      have h' : hp - hm = S.K hp + S.K hm + (τw_eT - S.K τw_eT) - (uw_xi + S.K uw_xi) :=
        eq_of_sub_eq_zero (by
          have hsub := sub_eq_zero.mpr h
          calc (hp - hm) - (S.K hp + S.K hm + (τw_eT - S.K τw_eT) - (uw_xi + S.K uw_xi))
              = (hp - τw_eT - (S.K hp - S.K τw_eT)) - (hm - uw_xi + (S.K hm - S.K uw_xi)) := by abel
            _ = 0 := hsub)
      simpa [map_add] using h'
  rw [hrearr]
  constructor
  · intro h
    have hP0 : S.P0 thm = 0 := by
      have h1 := congrArg S.P0 h
      have hL : S.P0 ((1 - S.K) thp) = 0 := by
        change S.P0 (thp - S.K thp) = 0; simp [map_sub, S.P0_apply_K]
      have hR : S.P0 ((1 + S.K) thm) = (2 : ℝ) • S.P0 thm := by
        change S.P0 (thm + S.K thm) = (2 : ℝ) • S.P0 thm
        rw [map_add, S.P0_apply_K, two_smul]
      rw [hL, hR] at h1
      have : (2 : ℝ) • S.P0 thm = 0 := h1.symm
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    refine ⟨hP0, ?_⟩
    have hinv : thm = S.cayleyInv thp := by
      change thm = ((1 - S.K) * Ring.inverse (1 + S.K)) thp
      rw [congrArg (fun f => f thp) S.comm_one_sub_K_inv_one_add_K]
      change thm = Ring.inverse (1 + S.K) ((1 - S.K) thp)
      rw [h]
      exact (congrArg (fun f => f thm) S.inv_mul_one_add_K).symm
    rw [hinv, S.cayleyOp_comp_cayleyInv]
  · rintro ⟨hP0, hM⟩
    have hinv : thm = S.cayleyInv thp := by
      have h1 := congrArg S.cayleyInv hM
      rw [S.cayleyInv_comp_cayleyOp] at h1
      have h2 : S.Pperp thm = thm := by simp [Pperp, hP0]
      have h3 : S.cayleyInv (S.Pperp thp) = S.cayleyInv thp := by
        simp [Pperp, map_sub, S.cayleyInv_apply_P0]
      rw [h2, h3] at h1
      exact h1.symm
    have h4 : (1 + S.K) thm = (1 + S.K) (S.cayleyInv thp) :=
      congrArg (fun z => ((1 : Hb →L[ℝ] Hb) + S.K) z) hinv
    rw [h4]
    have hcomm_thp : ((1 - S.K) * Ring.inverse (1 + S.K)) thp =
        (Ring.inverse (1 + S.K) * (1 - S.K)) thp :=
      congrArg (fun f => f thp) S.comm_one_sub_K_inv_one_add_K
    change (1 - S.K) thp = (1 + S.K) (((1 - S.K) * Ring.inverse (1 + S.K)) thp)
    rw [hcomm_thp]
    change (1 - S.K) thp = ((1 + S.K) * Ring.inverse (1 + S.K)) ((1 - S.K) thp)
    rw [S.mul_inv_one_add_K]; rfl

theorem bc_iff_cayleyInv (hp hm uw_xi τw_eT : Hb) :
    (hp - hm = S.K (hp + hm) + (1 - S.K) τw_eT - (1 + S.K) uw_xi) ↔
      (hm - uw_xi = S.cayleyInv (hp - τw_eT)) := by
  rw [S.bc_iff_cayley]
  constructor
  · rintro ⟨hP0, hM⟩
    have h1 := congrArg S.cayleyInv hM
    rw [S.cayleyInv_comp_cayleyOp] at h1
    have h2 : S.Pperp (hm - uw_xi) = hm - uw_xi := by simp [Pperp, hP0]
    have h3 : S.cayleyInv (S.Pperp (hp - τw_eT)) = S.cayleyInv (hp - τw_eT) := by
      simp [Pperp, map_sub, S.cayleyInv_apply_P0]
    rw [h2, h3] at h1
    exact h1.symm
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h]; exact S.P0_apply_cayleyInv _
    · rw [h, S.cayleyOp_comp_cayleyInv]

/-- Maxwell 3-eigenspace collapse (Theorem 1(a)):
when `K = (1 - α) T_n + α P0` with `0 < α ≤ 1`, `M = ((2 - α)/α)` on `Π_{e,0}`
and `M = (α/(2 - α))` on `Π_o`, with the reciprocal eigenvalues for `M⁻¹`. -/
theorem maxwell_cayley_eigenvalues (Tn : Hb →L[ℝ] Hb) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hK : S.K = maxwellOperator S.P0 Tn α) :
    (∀ x : Hb, S.P0 x = 0 → Tn x = x →
      S.cayleyOp x = ((2 - α) / α) • x ∧ S.cayleyInv x = (α / (2 - α)) • x) ∧
    (∀ x : Hb, S.P0 x = 0 → Tn x = -x →
      S.cayleyOp x = (α / (2 - α)) • x ∧ S.cayleyInv x = ((2 - α) / α) • x) := by
  have h2α : (2 - α) ≠ 0 := by linarith
  have hαne : α ≠ 0 := ne_of_gt hα0
  constructor
  · intro x hx0 hTx
    have hKx : S.K x = (1 - α) • x := by
      rw [hK]; simp [maxwellOperator, hTx, hx0]
    have h1 : (1 + S.K) x = (2 - α) • x := by
      change x + S.K x = (2 - α) • x; rw [hKx]; module
    have h2 : ((1 - S.K) + S.P0) x = α • x := by
      change (x - S.K x) + S.P0 x = α • x; rw [hKx, hx0]; module
    have hinv1 : Ring.inverse (1 + S.K) x = (2 - α)⁻¹ • x := by
      have := congrArg (fun z => Ring.inverse ((1 : Hb →L[ℝ] Hb) + S.K) z) h1
      rw [map_smul] at this
      have hL : Ring.inverse (1 + S.K) ((1 + S.K) x) = x :=
        congrArg (fun f => f x) S.inv_mul_one_add_K
      rw [hL] at this
      calc Ring.inverse (1 + S.K) x
          = (2 - α)⁻¹ • ((2 - α) • Ring.inverse (1 + S.K) x) := by
              rw [smul_smul, inv_mul_cancel₀ h2α, one_smul]
        _ = (2 - α)⁻¹ • x := by rw [← this]
    have hinv2 : Ring.inverse ((1 - S.K) + S.P0) x = α⁻¹ • x := by
      have := congrArg (fun z => Ring.inverse (((1 : Hb →L[ℝ] Hb) - S.K) + S.P0) z) h2
      rw [map_smul] at this
      have hL : Ring.inverse ((1 - S.K) + S.P0) (((1 - S.K) + S.P0) x) = x :=
        congrArg (fun f => f x) S.inv_mul_one_sub_K_add_P0
      rw [hL] at this
      calc Ring.inverse ((1 - S.K) + S.P0) x
          = α⁻¹ • (α • Ring.inverse ((1 - S.K) + S.P0) x) := by
              rw [smul_smul, inv_mul_cancel₀ hαne, one_smul]
        _ = α⁻¹ • x := by rw [← this]
    constructor
    · change (1 + S.K) (Ring.inverse ((1 - S.K) + S.P0) (S.Pperp x)) = ((2 - α) / α) • x
      have hPp : S.Pperp x = x := by simp [Pperp, hx0]
      rw [hPp, hinv2, map_smul, h1, smul_smul, div_eq_inv_mul]
    · change (1 - S.K) (Ring.inverse (1 + S.K) x) = (α / (2 - α)) • x
      rw [hinv1, map_smul]
      have hsub : (1 - S.K) x = α • x := by
        change x - S.K x = α • x; rw [hKx]; module
      rw [hsub, smul_smul, div_eq_inv_mul]
  · intro x hx0 hTx
    have hKx : S.K x = (-(1 - α)) • x := by
      rw [hK]; simp [maxwellOperator, hTx, hx0]; module
    have h1 : (1 + S.K) x = α • x := by
      change x + S.K x = α • x; rw [hKx]; module
    have h2 : ((1 - S.K) + S.P0) x = (2 - α) • x := by
      change (x - S.K x) + S.P0 x = (2 - α) • x; rw [hKx, hx0]; module
    have hinv1 : Ring.inverse (1 + S.K) x = α⁻¹ • x := by
      have := congrArg (fun z => Ring.inverse ((1 : Hb →L[ℝ] Hb) + S.K) z) h1
      rw [map_smul] at this
      have hL : Ring.inverse (1 + S.K) ((1 + S.K) x) = x :=
        congrArg (fun f => f x) S.inv_mul_one_add_K
      rw [hL] at this
      calc Ring.inverse (1 + S.K) x
          = α⁻¹ • (α • Ring.inverse (1 + S.K) x) := by
              rw [smul_smul, inv_mul_cancel₀ hαne, one_smul]
        _ = α⁻¹ • x := by rw [← this]
    have hinv2 : Ring.inverse ((1 - S.K) + S.P0) x = (2 - α)⁻¹ • x := by
      have := congrArg (fun z => Ring.inverse (((1 : Hb →L[ℝ] Hb) - S.K) + S.P0) z) h2
      rw [map_smul] at this
      have hL : Ring.inverse ((1 - S.K) + S.P0) (((1 - S.K) + S.P0) x) = x :=
        congrArg (fun f => f x) S.inv_mul_one_sub_K_add_P0
      rw [hL] at this
      calc Ring.inverse ((1 - S.K) + S.P0) x
          = (2 - α)⁻¹ • ((2 - α) • Ring.inverse ((1 - S.K) + S.P0) x) := by
              rw [smul_smul, inv_mul_cancel₀ h2α, one_smul]
        _ = (2 - α)⁻¹ • x := by rw [← this]
    constructor
    · change (1 + S.K) (Ring.inverse ((1 - S.K) + S.P0) (S.Pperp x)) = (α / (2 - α)) • x
      have hPp : S.Pperp x = x := by simp [Pperp, hx0]
      rw [hPp, hinv2, map_smul, h1, smul_smul, div_eq_inv_mul]
    · change (1 - S.K) (Ring.inverse (1 + S.K) x) = ((2 - α) / α) • x
      rw [hinv1, map_smul]
      have hsub : (1 - S.K) x = (2 - α) • x := by
        change x - S.K x = (2 - α) • x; rw [hKx]; module
      rw [hsub, smul_smul, div_eq_inv_mul]

/-! ### Theorem 3(b) Epstein Weight Operator `W_κ(K̃)` -/

lemma isUnit_epsteinDenom (κ : ℝ) (hκ : 1 ≤ κ) :
    IsUnit (((κ + 1) / 2) • (1 : Hb →L[ℝ] Hb) - ((κ - 1) / 2) • S.K) := by
  have hpos : 0 < (κ + 1) / 2 := by linarith
  have hne : ((κ + 1) / 2 : ℝ) ≠ 0 := ne_of_gt hpos
  have hfac : ((κ + 1) / 2) • (1 : Hb →L[ℝ] Hb) - ((κ - 1) / 2) • S.K =
      (((κ + 1) / 2) • (1 : Hb →L[ℝ] Hb)) * ((1 : Hb →L[ℝ] Hb) - ((κ - 1) / (κ + 1)) • S.K) := by
    ext x
    change ((κ + 1) / 2) • x - ((κ - 1) / 2) • S.K x =
      ((κ + 1) / 2) • (x - ((κ - 1) / (κ + 1)) • S.K x)
    rw [smul_sub, smul_smul]
    congr 1
    have hcoeff : (κ + 1) / 2 * ((κ - 1) / (κ + 1)) = (κ - 1) / 2 := by
      have hkp : κ + 1 ≠ 0 := by linarith
      field_simp [hkp]
    rw [hcoeff]
  rw [hfac]
  have hu1 : IsUnit (((κ + 1) / 2) • (1 : Hb →L[ℝ] Hb)) := by
    refine ⟨⟨((κ + 1) / 2) • 1, (((κ + 1) / 2)⁻¹) • 1, ?_, ?_⟩, rfl⟩
    · ext x; change ((κ + 1) / 2) • (((κ + 1) / 2)⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    · ext x; change ((κ + 1) / 2)⁻¹ • (((κ + 1) / 2) • x) = x
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  refine hu1.mul ?_
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
  have hlt : (κ - 1) / (κ + 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hK := S.norm_K_le_one
  calc ((κ - 1) / (κ + 1)) * ‖S.K‖ ≤ ((κ - 1) / (κ + 1)) * 1 :=
        mul_le_mul_of_nonneg_left hK (div_nonneg (by linarith) (by linarith))
    _ < 1 := by linarith

/-- BGK exactness (Theorem 3(b)): `W_1(K̃) = I + K̃`. -/
theorem epsteinWeightOp_one : S.epsteinWeightOp 1 = 1 + S.K := by
  ext x
  simp [epsteinWeightOp]

/-- On `Π₀`, `W_κ(K̃) (P0 x) = (2 κ) • P0 x`. -/
theorem epsteinWeightOp_apply_P0 (κ : ℝ) (hκ : 1 ≤ κ) (x : Hb) :
    S.epsteinWeightOp κ (S.P0 x) = (2 * κ) • S.P0 x := by
  set D := ((κ + 1) / 2) • (1 : Hb →L[ℝ] Hb) - ((κ - 1) / 2) • S.K
  have hDP0 : D (S.P0 x) = S.P0 x := by
    change ((κ + 1) / 2) • S.P0 x - ((κ - 1) / 2) • S.K (S.P0 x) = S.P0 x
    rw [S.K_apply_P0]; module
  have hinv : Ring.inverse D (S.P0 x) = S.P0 x := by
    conv_lhs => rw [← hDP0]
    exact congrArg (fun f => f (S.P0 x)) (Ring.inverse_mul_cancel D (S.isUnit_epsteinDenom κ hκ))
  change κ • (1 + S.K) (Ring.inverse D (S.P0 x)) = (2 * κ) • S.P0 x
  rw [hinv]
  change κ • (S.P0 x + S.K (S.P0 x)) = (2 * κ) • S.P0 x
  rw [S.K_apply_P0]; module

/-- Operator Loewner bound of Theorem 3(b), Eq. (6.4):
`⟪v, W_κ(K̃) v⟫ ≤ κ ⟪v, (I + K̃) v⟫` for all `v ∈ Hb` and `κ ≥ 1`. -/
theorem epsteinWeightOp_loewner_le (κ : ℝ) (hκ : 1 ≤ κ) (v : Hb) :
    ⟪v, S.epsteinWeightOp κ v⟫ ≤ κ * ⟪v, (1 + S.K) v⟫ := by
  set D := ((κ + 1) / 2) • (1 : Hb →L[ℝ] Hb) - ((κ - 1) / 2) • S.K
  set u := Ring.inverse D v
  have hv : D u = v := congrArg (fun f => f v) (Ring.mul_inverse_cancel D (S.isUnit_epsteinDenom κ hκ))
  have hWu : S.epsteinWeightOp κ v = κ • (u + S.K u) := rfl
  have hdiff : κ * ⟪v, (1 + S.K) v⟫ - ⟪v, S.epsteinWeightOp κ v⟫ =
      κ * ((κ - 1) / 2) * ⟪u - S.K u, (1 + S.K) (D u)⟫ := by
    rw [hWu, inner_smul_right]
    have h3 : ⟪v, (1 + S.K) v⟫ - ⟪v, u + S.K u⟫ = ⟪v, (1 + S.K) (v - u)⟫ := by
      rw [map_sub, inner_sub_right]; rfl
    have h4 : ⟪v, (1 + S.K) (v - u)⟫ = ⟪v - u, (1 + S.K) v⟫ := by
      have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_id_clm.add S.K_sa)
      calc ⟪v, (1 + S.K) (v - u)⟫ = ⟪(1 + S.K) (v - u), v⟫ := real_inner_comm _ _
        _ = ⟪v - u, (1 + S.K) v⟫ := hsa (v - u) v
    have h2' : v - u = ((κ - 1) / 2) • (u - S.K u) := by
      rw [← hv]; change (((κ + 1) / 2) • u - ((κ - 1) / 2) • S.K u) - u = _
      module
    have hstep : κ * ⟪v, (1 + S.K) v⟫ - κ * ⟪v, u + S.K u⟫ =
        κ * (⟪v, (1 + S.K) v⟫ - ⟪v, u + S.K u⟫) := by ring
    rw [hstep, h3, h4, h2', inner_smul_left, RCLike.conj_to_real, hv]
    ring
  have hnn : 0 ≤ ⟪u - S.K u, (1 + S.K) (D u)⟫ := by
    have hD : D u = u + ((κ - 1) / 2) • (u - S.K u) := by
      change ((κ + 1) / 2) • u - ((κ - 1) / 2) • S.K u = _
      module
    rw [hD, map_add, map_smul, inner_add_right, inner_smul_right]
    have hterm1 : 0 ≤ ⟪u - S.K u, (1 + S.K) u⟫ := by
      change 0 ≤ ⟪u - S.K u, u + S.K u⟫
      rw [inner_sub_left, inner_add_right, inner_add_right, S.K_inner u u,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have hKu : ‖S.K u‖ ≤ ‖u‖ := by
        calc ‖S.K u‖ ≤ ‖S.K‖ * ‖u‖ := ContinuousLinearMap.le_opNorm S.K u
          _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right S.norm_K_le_one (norm_nonneg u)
          _ = ‖u‖ := one_mul _
      nlinarith [norm_nonneg (S.K u), norm_nonneg u]
    have hterm2 : 0 ≤ ⟪u - S.K u, (1 + S.K) (u - S.K u)⟫ := by
      set w := u - S.K u
      change 0 ≤ ⟪w, w + S.K w⟫
      rw [inner_add_right, real_inner_self_eq_norm_sq]
      have hKw : |⟪w, S.K w⟫| ≤ ‖w‖ ^ 2 := by
        calc |⟪w, S.K w⟫| ≤ ‖w‖ * ‖S.K w‖ := abs_real_inner_le_norm w (S.K w)
          _ ≤ ‖w‖ * (‖S.K‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm S.K w) (norm_nonneg w)
          _ ≤ ‖w‖ * (1 * ‖w‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right S.norm_K_le_one (norm_nonneg w)) (norm_nonneg w)
          _ = ‖w‖ ^ 2 := by ring
      linarith [neg_abs_le ⟪w, S.K w⟫]
    exact add_nonneg hterm1 (mul_nonneg (by linarith) hterm2)
  have hprod : 0 ≤ κ * ((κ - 1) / 2) * ⟪u - S.K u, (1 + S.K) (D u)⟫ :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hnn
  linarith

/-- Pointwise quadratic minimization over ray profiles `c` (Step 3.2(iv) of Theorem 3(b)):
for every `v ∈ Hb`, `κ ≥ 1`, and every `c ∈ Hb` obeying the mass constraint `P0 (c + 2 v) = 0`,
`⟪v, W_κ(K̃) v⟫ ≤ (κ / 2) ‖c‖² + (1 / 2) ⟪c + 2 v, M (c + 2 v)⟫`,
with exact attainment at `c* = -(1 + K) [((κ+1)/2) I - ((κ-1)/2) K]⁻¹ v`. -/
theorem epstein_ray_minimization_with_attainment (κ : ℝ) (hκ : 1 ≤ κ) (v : Hb) :
    (∀ c : Hb, S.P0 (c + (2 : ℝ) • v) = 0 →
      ⟪v, S.epsteinWeightOp κ v⟫ ≤
        (κ / 2) * ‖c‖ ^ 2 + (1 / 2) * ⟪c + (2 : ℝ) • v, S.cayleyOp (c + (2 : ℝ) • v)⟫) ∧
    (∃ c : Hb, S.P0 (c + (2 : ℝ) • v) = 0 ∧
      ⟪v, S.epsteinWeightOp κ v⟫ =
        (κ / 2) * ‖c‖ ^ 2 + (1 / 2) * ⟪c + (2 : ℝ) • v, S.cayleyOp (c + (2 : ℝ) • v)⟫) := by
  set D := ((κ + 1) / 2) • (1 : Hb →L[ℝ] Hb) - ((κ - 1) / 2) • S.K
  set u := Ring.inverse D v
  have hv : D u = v := congrArg (fun f => f v) (Ring.mul_inverse_cancel D (S.isUnit_epsteinDenom κ hκ))
  set cstar : Hb := -(1 + S.K) u
  have hP0u : S.P0 u = S.P0 v := by
    have := congrArg S.P0 hv
    have hL : S.P0 (D u) = S.P0 u := by
      change S.P0 (((κ + 1) / 2) • u - ((κ - 1) / 2) • S.K u) = S.P0 u
      rw [map_sub, map_smul, map_smul, S.P0_apply_K]; module
    rwa [hL] at this
  have hmass_star : S.P0 (cstar + (2 : ℝ) • v) = 0 := by
    simp only [cstar, map_add, map_neg, map_smul]
    change -(S.P0 (u + S.K u)) + (2 : ℝ) • S.P0 v = 0
    rw [map_add, S.P0_apply_K, hP0u]; module
  have hdiff_star : cstar + (2 : ℝ) • v = κ • (u - S.K u) := by
    simp only [cstar]
    rw [← hv]
    change -(u + S.K u) + (2 : ℝ) • (((κ + 1) / 2) • u - ((κ - 1) / 2) • S.K u) = κ • (u - S.K u)
    module
  have hM_star : S.cayleyOp (cstar + (2 : ℝ) • v) = κ • ((1 + S.K) (S.Pperp u)) := by
    rw [hdiff_star, map_smul]
    have h1 : u - S.K u = ((1 - S.K) + S.P0) (S.Pperp u) := by
      change u - S.K u = (S.Pperp u - S.K (S.Pperp u)) + S.P0 (S.Pperp u)
      rw [S.P0_apply_Pperp, add_zero]
      simp [Pperp, map_sub, S.K_apply_P0]
    have hPp : S.Pperp (u - S.K u) = u - S.K u := by
      simp [Pperp, map_sub, S.P0_apply_K]
    change κ • ((1 + S.K) (Ring.inverse ((1 - S.K) + S.P0) (S.Pperp (u - S.K u)))) = _
    rw [hPp, h1]
    have h2 : Ring.inverse ((1 - S.K) + S.P0) (((1 - S.K) + S.P0) (S.Pperp u)) = S.Pperp u :=
      congrArg (fun f => f (S.Pperp u)) S.inv_mul_one_sub_K_add_P0
    rw [h2]
  have hval_star : (κ / 2) * ‖cstar‖ ^ 2 +
      (1 / 2) * ⟪cstar + (2 : ℝ) • v, S.cayleyOp (cstar + (2 : ℝ) • v)⟫ =
      ⟪v, S.epsteinWeightOp κ v⟫ := by
    rw [hM_star, hdiff_star]
    have h1 : ‖cstar‖ ^ 2 = ⟪(1 + S.K) u, (1 + S.K) u⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [cstar, inner_neg_left, inner_neg_right, neg_neg]
    have h2 : ⟪κ • (u - S.K u), κ • (1 + S.K) (S.Pperp u)⟫ =
        κ ^ 2 * ⟪u - S.K u, (1 + S.K) u⟫ := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hu : (1 + S.K) u = (2 : ℝ) • S.P0 u + (1 + S.K) (S.Pperp u) := by
        have h' : u = S.P0 u + S.Pperp u := by simp [Pperp]
        change u + S.K u = (2 : ℝ) • S.P0 u + (S.Pperp u + S.K (S.Pperp u))
        conv_lhs => rw [h']
        rw [map_add, S.K_apply_P0]; module
      have horth : ⟪u - S.K u, S.P0 u⟫ = 0 := by
        rw [← S.P0_inner, map_sub, S.P0_apply_K, sub_self, inner_zero_left]
      rw [hu, inner_add_right, inner_smul_right, horth, mul_zero, zero_add]; ring
    have h3 : ⟪v, S.epsteinWeightOp κ v⟫ = κ * ⟪D u, (1 + S.K) u⟫ := by
      have h3' : ⟪v, S.epsteinWeightOp κ v⟫ = κ * ⟪v, (1 + S.K) u⟫ := by
        change ⟪v, κ • (1 + S.K) u⟫ = _; rw [inner_smul_right]
      rw [h3', hv]
    have hDcomb : (κ / 2) • (1 + S.K) u + (κ ^ 2 / 2) • (u - S.K u) = κ • D u := by
      change (κ / 2) • (u + S.K u) + (κ ^ 2 / 2) • (u - S.K u) =
        κ • (((κ + 1) / 2) • u - ((κ - 1) / 2) • S.K u)
      module
    rw [h1, h2, h3]
    calc (κ / 2) * ⟪(1 + S.K) u, (1 + S.K) u⟫ + (1 / 2) * (κ ^ 2 * ⟪u - S.K u, (1 + S.K) u⟫)
        = ⟪(κ / 2) • (1 + S.K) u + (κ ^ 2 / 2) • (u - S.K u), (1 + S.K) u⟫ := by
            rw [inner_add_left, inner_smul_left, inner_smul_left,
                RCLike.conj_to_real, RCLike.conj_to_real]; ring
      _ = ⟪κ • D u, (1 + S.K) u⟫ := by rw [hDcomb]
      _ = κ * ⟪D u, (1 + S.K) u⟫ := by rw [inner_smul_left, RCLike.conj_to_real]
  refine ⟨fun c hmass => ?_, ⟨cstar, hmass_star, hval_star.symm⟩⟩
  set δc := c - cstar
  have hP0δ : S.P0 δc = 0 := by
    have h1 : δc = (c + (2 : ℝ) • v) - (cstar + (2 : ℝ) • v) := by
      dsimp only [δc]; abel
    rw [h1, map_sub, hmass, hmass_star, sub_zero]
  have hfirst_order : κ * ⟪cstar, δc⟫ + ⟪S.cayleyOp (cstar + (2 : ℝ) • v), δc⟫ = 0 := by
    rw [hM_star]
    have hcstar_split : cstar = -((2 : ℝ) • S.P0 u) - (1 + S.K) (S.Pperp u) := by
      simp only [cstar]
      have hu : u = S.P0 u + S.Pperp u := by simp [Pperp]
      conv_lhs => rw [hu]
      change -(S.P0 u + S.Pperp u + S.K (S.P0 u + S.Pperp u)) =
        -((2 : ℝ) • S.P0 u) - (S.Pperp u + S.K (S.Pperp u))
      rw [map_add, S.K_apply_P0]; module
    rw [hcstar_split, inner_sub_left, inner_neg_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, S.P0_inner, hP0δ, inner_zero_right]
    ring
  have hc_eq : c = cstar + δc := by simp [δc]
  have hexp :
      (κ / 2) * ‖c‖ ^ 2 + (1 / 2) * ⟪c + (2 : ℝ) • v, S.cayleyOp (c + (2 : ℝ) • v)⟫ =
        ((κ / 2) * ‖cstar‖ ^ 2 +
          (1 / 2) * ⟪cstar + (2 : ℝ) • v, S.cayleyOp (cstar + (2 : ℝ) • v)⟫) +
        (κ * ⟪cstar, δc⟫ + ⟪S.cayleyOp (cstar + (2 : ℝ) • v), δc⟫) +
        ((κ / 2) * ‖δc‖ ^ 2 + (1 / 2) * ⟪δc, S.cayleyOp δc⟫) := by
    have hcv : c + (2 : ℝ) • v = (cstar + (2 : ℝ) • v) + δc := by rw [hc_eq]; abel
    have hsym : ⟪cstar + (2 : ℝ) • v, S.cayleyOp δc⟫ = ⟪S.cayleyOp (cstar + (2 : ℝ) • v), δc⟫ :=
      (S.cayleyOp_inner (cstar + (2 : ℝ) • v) δc).symm
    have hsym2 : ⟪δc, S.cayleyOp (cstar + (2 : ℝ) • v)⟫ = ⟪S.cayleyOp (cstar + (2 : ℝ) • v), δc⟫ :=
      real_inner_comm _ _
    rw [hcv, hc_eq, norm_add_sq_real, map_add, inner_add_left, inner_add_right, inner_add_right,
        hsym, hsym2]
    ring
  rw [hexp, hval_star, hfirst_order, add_zero]
  have hnn : 0 ≤ (κ / 2) * ‖δc‖ ^ 2 + (1 / 2) * ⟪δc, S.cayleyOp δc⟫ :=
    add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg (by norm_num) (S.cayleyOp_nonneg δc))
  linarith

theorem epstein_ray_minimization (κ : ℝ) (hκ : 1 ≤ κ) (v c : Hb)
    (hmass : S.P0 (c + (2 : ℝ) • v) = 0) :
    ⟪v, S.epsteinWeightOp κ v⟫ ≤
      (κ / 2) * ‖c‖ ^ 2 + (1 / 2) * ⟪c + (2 : ℝ) • v, S.cayleyOp (c + (2 : ℝ) • v)⟫ :=
  (S.epstein_ray_minimization_with_attainment κ hκ v).1 c hmass

end ScatteringData

end RarefiedGasSlip

end
