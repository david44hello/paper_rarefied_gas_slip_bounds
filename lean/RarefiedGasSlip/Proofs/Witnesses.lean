-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RarefiedGasSlip.Proofs.Master
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete non-vacuous compiled witnesses for RarefiedGasSlip foundations

Exhibits explicit, non-degenerate instances of `ScatteringData`, `maxwellOperator`,
`ParityKineticSystem` (a 2-wall 1D discrete-slab kinetic system with strictly positive
bulk-driven, drag-driven, and heat-driven solutions), and `Sym2x2.PosDef`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace RarefiedGasSlip

namespace Witnesses

/-- Concrete 3-mode boundary Hilbert space `ℝ³` representing `(Π₀, Π_{e,0}, Π_o)`. -/
abbrev H3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Projection onto the `0`-th coordinate (`Π₀`). -/
def proj0 : H3 →L[ℝ] H3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![x 0, 0, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

/-- Tangential velocity inversion `T_n = diag(1, 1, -1)` on `(Π₀, Π_{e,0}, Π_o)`. -/
def tangInv : H3 →L[ℝ] H3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![x 0, x 1, -x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

/-- Concrete non-vacuous Maxwell scattering data on `H3` with `α = 1/2` (`δK = 1/2`). -/
def maxwellWitness : ScatteringData H3 where
  P0 := proj0
  K := maxwellOperator proj0 tangInv (1 / 2)
  δK := 1 / 2
  hδK_pos := by norm_num
  hδK_le := by norm_num
  P0_idem := by ext x i; fin_cases i <;> simp [proj0]
  P0_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp [proj0, PiLp.inner_apply, Fin.sum_univ_three]
  K_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp [maxwellOperator, proj0, tangInv, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  K_P0 := by
    ext x i; fin_cases i <;> simp [maxwellOperator, proj0, tangInv]; ring
  K_contract := by
    intro x hx
    have hx0 : x 0 = 0 := by
      have := congrArg (fun v : H3 => v 0) hx
      simpa [proj0] using this
    have hsq : ‖maxwellOperator proj0 tangInv (1 / 2) x‖ ^ 2 = (1 / 2 : ℝ) ^ 2 * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [maxwellOperator, proj0, tangInv, Fin.sum_univ_three, hx0]
      ring
    nlinarith [norm_nonneg (maxwellOperator proj0 tangInv (1 / 2) x), norm_nonneg x]

/-- Concrete 2-wall boundary space `ℝ⁴`: coordinates `0, 2` are `Π₀` on left/right walls,
coordinates `1, 3` are `Π₀⊥` (diffuse, `α = 1`, so `K = P0`, `M = I` on `Π₀⊥`). -/
abbrev H4 : Type := EuclideanSpace ℝ (Fin 4)

def proj0_4 : H4 →L[ℝ] H4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![x 0, 0, x 2, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

/-- Diffuse scattering data (`α = 1`, `K = P0`, `δK = 1`) on two walls (`H4`). -/
def diffuseTwoWallScat : ScatteringData H4 where
  P0 := proj0_4
  K := proj0_4
  δK := 1
  hδK_pos := by norm_num
  hδK_le := by norm_num
  P0_idem := by ext x i; fin_cases i <;> simp [proj0_4]
  P0_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp [proj0_4, PiLp.inner_apply, Fin.sum_univ_four]
  K_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp [proj0_4, PiLp.inner_apply, Fin.sum_univ_four]
  K_P0 := by ext x i; fin_cases i <;> simp [proj0_4]
  K_contract := by
    intro x hx
    simp [hx]

/-- Concrete non-vacuous 2-wall discrete-slab `ParityKineticSystem` on `Xp = ℝ × ℝ`,
`Xm = ℝ × ℝ`, `Hb = H4`, satisfying exact Green's identity `a(d-c) + b(d-c) + (b-a)c + (b-a)d = 2(bd - ac)`. -/
def slabWitness : ParityKineticSystem (ℝ × ℝ) (ℝ × ℝ) H4 where
  ipP :=
    { toFun := fun f =>
        { toFun := fun g => f.1 * g.1 + f.2 * g.2
          map_add' := fun g1 g2 => by simp; ring
          map_smul' := fun r g => by simp; ring }
      map_add' := fun f1 f2 => by apply LinearMap.ext; intro g; simp; ring
      map_smul' := fun r f => by apply LinearMap.ext; intro g; simp; ring }
  ipM :=
    { toFun := fun f =>
        { toFun := fun g => f.1 * g.1 + f.2 * g.2
          map_add' := fun g1 g2 => by simp; ring
          map_smul' := fun r g => by simp; ring }
      map_add' := fun f1 f2 => by apply LinearMap.ext; intro g; simp; ring
      map_smul' := fun r f => by apply LinearMap.ext; intro g; simp; ring }
  ipP_symm := fun f g => by dsimp; ring
  ipM_symm := fun f g => by dsimp; ring
  Lp := LinearMap.id
  Lm := LinearMap.id
  Lp_symm := fun _ _ => rfl
  Lm_symm := fun _ _ => rfl
  Lp_nonneg := fun f => by dsimp; nlinarith
  Lm_nonneg := fun f => by dsimp; nlinarith
  inPerpP := fun _ => True
  inPerpM := fun _ => True
  Lp_range_inPerp := fun _ => trivial
  Lm_range_inPerp := fun _ => trivial
  inPerpP_add := fun {_ _} _ _ => trivial
  inPerpP_smul := fun _ {_} _ => trivial
  inPerpM_add := fun {_ _} _ _ => trivial
  inPerpM_smul := fun _ {_} _ => trivial
  Lp_pinv := LinearMap.id
  Lm_pinv := LinearMap.id
  Lp_pinv_spec := fun _ _ _ => rfl
  Lm_pinv_spec := fun _ _ _ => rfl
  Tmp :=
    { toFun := fun g => (g.1, -g.2)
      map_add' := fun g1 g2 => by ext <;> simp; ring
      map_smul' := fun r g => by ext <;> simp }
  Tpm :=
    { toFun := fun f => (-3 * f.1, 3 * f.2)
      map_add' := fun f1 f2 => by ext <;> (simp; ring)
      map_smul' := fun r f => by ext <;> (simp; ring) }
  scat := diffuseTwoWallScat
  trP :=
    { toFun := fun f => WithLp.toLp 2 ![0, f.1, 0, f.2]
      map_add' := fun f1 f2 => by ext i; fin_cases i <;> simp
      map_smul' := fun r f => by ext i; fin_cases i <;> simp }
  trM :=
    { toFun := fun g => WithLp.toLp 2 ![0, -g.1, 0, g.2]
      map_add' := fun g1 g2 => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r g => by ext i; fin_cases i <;> simp }
  specP := fun _ => True
  specM := fun _ => True
  specP_zero := trivial
  specM_zero := trivial
  specP_add := fun {_ _} _ _ => trivial
  specM_add := fun {_ _} _ _ => trivial
  specP_smul := fun _ {_} _ => trivial
  specM_smul := fun _ {_} _ => trivial
  green_parity := fun f g _ _ => by
    simp [PiLp.inner_apply, Fin.sum_univ_four]
    ring

/-- Non-vacuity witness 1: Bulk odd driving `S⁻ = (4, 4)` has solution
`h⁺ = (-1, 1)`, `h⁻ = (1, 1)` with strictly positive response `Q_bulk = 8 > 0`. -/
theorem slabWitness_bulk_nonvacuous :
    slabWitness.IsSolution (0, 0) (4, 4) 0 0 (-1, 1) (1, 1) ∧
    0 < slabWitness.ipM (1, 1) (4, 4) := by
  refine ⟨⟨trivial, trivial, ?_, ?_, ?_⟩, ?_⟩
  · ext <;> simp [slabWitness]
  · ext <;> simp [slabWitness] <;> norm_num
  · ext i; fin_cases i <;> simp [slabWitness, diffuseTwoWallScat, proj0_4]
  · dsimp [slabWitness]; norm_num

/-- Concrete 1D non-vacuous `ParityKineticSystem` on `maxwellWitness` (`α = 1/2`, `M = 3` on `Π_{e,0}`),
exhibiting strictly positive wall-odd (drag) and wall-even (heat) solutions. -/
def dragHeatWitness : ParityKineticSystem ℝ ℝ H3 where
  ipP :=
    { toFun := fun f =>
        { toFun := fun g => f * g
          map_add' := fun _ _ => mul_add _ _ _
          map_smul' := fun _ _ => by simp; ring }
      map_add' := fun _ _ => by apply LinearMap.ext; intro _; simp; ring
      map_smul' := fun _ _ => by apply LinearMap.ext; intro _; simp; ring }
  ipM :=
    { toFun := fun f =>
        { toFun := fun g => f * g
          map_add' := fun _ _ => mul_add _ _ _
          map_smul' := fun _ _ => by simp; ring }
      map_add' := fun _ _ => by apply LinearMap.ext; intro _; simp; ring
      map_smul' := fun _ _ => by apply LinearMap.ext; intro _; simp; ring }
  ipP_symm := fun f g => mul_comm f g
  ipM_symm := fun f g => mul_comm f g
  Lp := LinearMap.id
  Lm := LinearMap.id
  Lp_symm := fun _ _ => rfl
  Lm_symm := fun _ _ => rfl
  Lp_nonneg := fun f => mul_self_nonneg f
  Lm_nonneg := fun f => mul_self_nonneg f
  inPerpP := fun _ => True
  inPerpM := fun _ => True
  Lp_range_inPerp := fun _ => trivial
  Lm_range_inPerp := fun _ => trivial
  inPerpP_add := fun {_ _} _ _ => trivial
  inPerpP_smul := fun _ {_} _ => trivial
  inPerpM_add := fun {_ _} _ _ => trivial
  inPerpM_smul := fun _ {_} _ => trivial
  Lp_pinv := LinearMap.id
  Lm_pinv := LinearMap.id
  Lp_pinv_spec := fun _ _ _ => rfl
  Lm_pinv_spec := fun _ _ _ => rfl
  Tmp := LinearMap.id
  Tpm := LinearMap.id
  scat := maxwellWitness
  trP :=
    { toFun := fun x => WithLp.toLp 2 ![0, x, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  trM :=
    { toFun := fun y => WithLp.toLp 2 ![0, y, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  specP := fun _ => True
  specM := fun _ => True
  specP_zero := trivial
  specM_zero := trivial
  specP_add := fun {_ _} _ _ => trivial
  specM_add := fun {_ _} _ _ => trivial
  specP_smul := fun _ {_} _ => trivial
  specM_smul := fun _ {_} _ => trivial
  green_parity := fun f g _ _ => by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring

/-- Non-vacuity witness 2: Strictly positive wall-odd (drag) solution (`Q_drag = 8/3 > 0`)
on `maxwellWitness` (`α = 1/2`, `M = 3` on `Π_{e,0}`). -/
theorem dragHeatWitness_drag_nonvacuous :
    let uw : H3 := WithLp.toLp 2 ![0, (4 / 3 : ℝ), 0]
    dragHeatWitness.IsSolution 0 0 uw 0 (-1) 1 ∧
    0 < -2 * ⟪uw, dragHeatWitness.trP (-1)⟫ := by
  refine ⟨⟨trivial, trivial, by simp [dragHeatWitness], by simp [dragHeatWitness], ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp [dragHeatWitness, maxwellWitness, maxwellOperator, proj0, tangInv]; norm_num
  · simp [dragHeatWitness, PiLp.inner_apply, Fin.sum_univ_three]

/-- Non-vacuity witness 3: Strictly positive wall-even (heat) solution (`Q_heat = 8 > 0`)
on `maxwellWitness` (`α = 1/2`, `M = 3` on `Π_{e,0}`). -/
theorem dragHeatWitness_heat_nonvacuous :
    let τw : H3 := WithLp.toLp 2 ![0, (4 : ℝ), 0]
    dragHeatWitness.IsSolution 0 0 0 τw 1 (-1) ∧
    0 < -2 * ⟪τw, dragHeatWitness.trM (-1)⟫ := by
  refine ⟨⟨trivial, trivial, by simp [dragHeatWitness], by simp [dragHeatWitness], ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp [dragHeatWitness, maxwellWitness, maxwellOperator, proj0, tangInv]; norm_num
  · simp [dragHeatWitness, PiLp.inner_apply, Fin.sum_univ_three]

end Witnesses

end RarefiedGasSlip

end
