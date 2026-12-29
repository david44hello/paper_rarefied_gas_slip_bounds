-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RarefiedGasSlip.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact 1D/3D Gaussian, Half-Range, and Transverse-Speed Moments

Proves the velocity-space moments appearing in Theorems 1–5 of version 1 of the paper directly from
Lebesgue integration over `ℝ³` and `H_+ = {ξ₀ > 0}` in Mathlib.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology BigOperators

namespace RarefiedGasSlip

namespace Moments

/-! ## 1. 1D Gaussian integrability, decay, and exact half-line / full-line moments -/

private lemma pow_le_exp_quarter (n : ℕ) (x : ℝ) :
    |x| ^ n ≤ (1 + (4 : ℝ) ^ n * (n.factorial : ℝ)) * Real.exp (x ^ 2 / 4) := by
  have hx2 : 0 ≤ x ^ 2 / 4 := by positivity
  have hexp_ge1 : 1 ≤ Real.exp (x ^ 2 / 4) := Real.one_le_exp hx2
  have hexp_term : (x ^ 2 / 4) ^ n / (n.factorial : ℝ) ≤ Real.exp (x ^ 2 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg hx2 (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hnn : ∀ i ∈ Finset.range (n + 1), (0 : ℝ) ≤ (x ^ 2 / 4) ^ i / (i.factorial : ℝ) :=
      fun i _ => by positivity
    have hle : (x ^ 2 / 4) ^ n / (n.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), (x ^ 2 / 4) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum hnn hmem
    exact hle.trans hsum
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hx2n : x ^ (2 * n) ≤ (4 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (x ^ 2 / 4) := by
    have h1 := mul_le_mul_of_nonneg_right hexp_term
      (le_of_lt (mul_pos (by positivity : (0 : ℝ) < 4 ^ n) hfac_pos))
    have hL : (x ^ 2 / 4) ^ n / (n.factorial : ℝ) * (4 ^ n * (n.factorial : ℝ)) = x ^ (2 * n) := by
      rw [div_pow, pow_mul]
      field_simp [ne_of_gt hfac_pos]
    linarith
  have habs_le : |x| ^ n ≤ 1 + x ^ (2 * n) := by
    by_cases h1 : |x| ≤ 1
    · have hpow : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) h1
      have hnn : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
      linarith
    · push Not at h1
      have hsq : |x| ≤ |x| ^ 2 := by nlinarith
      have hpow : |x| ^ n ≤ (|x| ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg x) hsq n
      rw [sq_abs, ← pow_mul] at hpow
      linarith
  calc |x| ^ n ≤ 1 + x ^ (2 * n) := habs_le
    _ ≤ 1 * Real.exp (x ^ 2 / 4) + (4 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (x ^ 2 / 4) := by
        linarith
    _ = (1 + (4 : ℝ) ^ n * (n.factorial : ℝ)) * Real.exp (x ^ 2 / 4) := by ring

private lemma integrable_pow_exp_neg_half (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-(x ^ 2) / 2)) := by
  have hbase : Integrable (fun x : ℝ => (1 + (4 : ℝ) ^ n * (n.factorial : ℝ)) *
      Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hbase.mono' ((continuous_pow n).mul (Real.continuous_exp.comp
    (by fun_prop))).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hbound := pow_le_exp_quarter n x
  have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt (Real.exp_pos (-(x ^ 2) / 2)))
  have hexp : Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2) / 2) = Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rwa [mul_assoc, hexp] at hmul

private lemma integrable_pow_maxwellian1D (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * maxwellian1D x) := by
  have h := (integrable_pow_exp_neg_half n).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1; ext x; unfold maxwellian1D; ring

private lemma tendsto_neg_pow_exp_neg_half (n : ℕ) :
    Tendsto (fun x : ℝ => -(x ^ n) * Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
  set C : ℝ := 1 + (4 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ)
  have h0 : Tendsto (fun x : ℝ => C / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h0_neg : Tendsto (fun x : ℝ => -(C / x)) atTop (𝓝 0) := by simpa using h0.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0_neg h0 ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hbound := pow_le_exp_quarter (n + 1) x
    rw [abs_of_pos hx] at hbound
    have h1 : x ^ (n + 1) * Real.exp (-(x ^ 2) / 2) ≤ C := by
      have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt (Real.exp_pos (-(x ^ 2) / 2)))
      have hexp : Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2) / 2) ≤ 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      have hCnn : 0 ≤ C := by positivity
      calc x ^ (n + 1) * Real.exp (-(x ^ 2) / 2)
          ≤ C * (Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2) / 2)) := by linarith
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hexp hCnn
        _ = C := mul_one C
    have h2 : x ^ n * Real.exp (-(x ^ 2) / 2) ≤ C / x := by
      rw [le_div_iff₀ hx]
      calc x ^ n * Real.exp (-(x ^ 2) / 2) * x = x ^ (n + 1) * Real.exp (-(x ^ 2) / 2) := by
            rw [pow_succ]; ring
        _ ≤ C := h1
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hpos : 0 ≤ x ^ n * Real.exp (-(x ^ 2) / 2) := by positivity
    have hCpos : 0 ≤ C / x := by positivity
    linarith

private lemma halfExp_zero :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2) / 2) = Real.sqrt (2 * Real.pi) / 2 := by
  have h := integral_gaussian_Ioi (1 / 2 : ℝ)
  have heq : (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) = (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x; congr 1; ring
  rw [heq, h]
  congr 1; congr 1; ring

private lemma halfExp_one :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(x ^ 2) / 2) = 1 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2) / 2)) (x * Real.exp (-(x ^ 2) / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      convert this using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) (Real.exp (-(x ^ 2) / 2) * -x) x :=
      h1.exp
    have h2n : HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2) / 2)) (-(Real.exp (-(x ^ 2) / 2) * -x)) x :=
      h2.fun_neg
    rwa [show -(Real.exp (-(x ^ 2) / 2) * -x) = x * Real.exp (-(x ^ 2) / 2) by ring] at h2n
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-(x ^ 2) / 2)) (Set.Ioi 0) := by
    simpa [pow_one] using (integrable_pow_exp_neg_half 1).integrableOn
  have htend : Tendsto (fun t : ℝ => -Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
    simpa [pow_zero] using tendsto_neg_pow_exp_neg_half 0
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero,
    sub_neg_eq_add, zero_add] at h
  exact h

private lemma halfExp_recurrence (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (k + 2) * Real.exp (-(x ^ 2) / 2) =
      ((k + 1 : ℕ) : ℝ) * ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-(x ^ 2) / 2) := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(t ^ (k + 1)) * Real.exp (-(t ^ 2) / 2))
        (x ^ (k + 2) * Real.exp (-(x ^ 2) / 2) -
          ((k + 1 : ℕ) : ℝ) * (x ^ k * Real.exp (-(x ^ 2) / 2))) x := by
    intro x _
    have hp : HasDerivAt (fun t : ℝ => -(t ^ (k + 1))) (-(((k + 1 : ℕ) : ℝ) * x ^ k)) x := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using (hasDerivAt_pow (k + 1) x).fun_neg
    have he : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) (-x * Real.exp (-(x ^ 2) / 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
        have := ((hasDerivAt_pow 2 x).neg).div_const 2
        convert this using 1; ring
      have hc := (Real.hasDerivAt_exp (-(x ^ 2) / 2)).comp x h1
      rw [mul_comm] at hc
      exact hc
    have hmul := hp.mul he
    have heq : -(((k + 1 : ℕ) : ℝ) * x ^ k) * Real.exp (-(x ^ 2) / 2) +
        -(x ^ (k + 1)) * (-x * Real.exp (-(x ^ 2) / 2)) =
        x ^ (k + 2) * Real.exp (-(x ^ 2) / 2) -
        ((k + 1 : ℕ) : ℝ) * (x ^ k * Real.exp (-(x ^ 2) / 2)) := by
      rw [pow_succ, pow_succ]; ring
    rwa [heq] at hmul
  have hint1 : IntegrableOn (fun x : ℝ => x ^ (k + 2) * Real.exp (-(x ^ 2) / 2)) (Set.Ioi 0) :=
    (integrable_pow_exp_neg_half (k + 2)).integrableOn
  have hint2 : IntegrableOn (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * (x ^ k * Real.exp (-(x ^ 2) / 2)))
      (Set.Ioi 0) :=
    ((integrable_pow_exp_neg_half k).const_mul _).integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2)
    (tendsto_neg_pow_exp_neg_half (k + 1))
  have h0 : -(0 : ℝ) ^ (k + 1) * Real.exp (-(0 ^ 2) / 2) = 0 := by
    rw [zero_pow (Nat.succ_ne_zero k), neg_zero, zero_mul]
  rw [h0, sub_zero] at h
  have hsub := integral_sub (μ := volume.restrict (Set.Ioi (0 : ℝ))) hint1 hint2
  rw [hsub, integral_const_mul] at h
  linarith

private lemma halfExp_vals :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2) / 2)) = Real.sqrt (2 * Real.pi) / 2 ∧
    (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(x ^ 2) / 2)) = 1 ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(x ^ 2) / 2)) = Real.sqrt (2 * Real.pi) / 2 ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 3 * Real.exp (-(x ^ 2) / 2)) = 2 ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 4 * Real.exp (-(x ^ 2) / 2)) = 3 * Real.sqrt (2 * Real.pi) / 2 ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 5 * Real.exp (-(x ^ 2) / 2)) = 8 ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 6 * Real.exp (-(x ^ 2) / 2)) = 15 * Real.sqrt (2 * Real.pi) / 2 ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 7 * Real.exp (-(x ^ 2) / 2)) = 48 ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 8 * Real.exp (-(x ^ 2) / 2)) = 105 * Real.sqrt (2 * Real.pi) / 2 := by
  have h0 := halfExp_zero
  have h1 := halfExp_one
  have h2 : (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(x ^ 2) / 2)) = Real.sqrt (2 * Real.pi) / 2 := by
    have := halfExp_recurrence 0; simp only [pow_zero, one_mul] at this; rw [h0] at this; linarith
  have h3 : (∫ x in Set.Ioi (0 : ℝ), x ^ 3 * Real.exp (-(x ^ 2) / 2)) = 2 := by
    have := halfExp_recurrence 1; simp only [pow_one] at this; rw [h1] at this; norm_num at this; linarith
  have h4 : (∫ x in Set.Ioi (0 : ℝ), x ^ 4 * Real.exp (-(x ^ 2) / 2)) = 3 * Real.sqrt (2 * Real.pi) / 2 := by
    have := halfExp_recurrence 2; rw [h2] at this; push_cast at this; linarith
  have h5 : (∫ x in Set.Ioi (0 : ℝ), x ^ 5 * Real.exp (-(x ^ 2) / 2)) = 8 := by
    have := halfExp_recurrence 3; rw [h3] at this; push_cast at this; linarith
  have h6 : (∫ x in Set.Ioi (0 : ℝ), x ^ 6 * Real.exp (-(x ^ 2) / 2)) = 15 * Real.sqrt (2 * Real.pi) / 2 := by
    have := halfExp_recurrence 4; rw [h4] at this; push_cast at this; linarith
  have h7 : (∫ x in Set.Ioi (0 : ℝ), x ^ 7 * Real.exp (-(x ^ 2) / 2)) = 48 := by
    have := halfExp_recurrence 5; rw [h5] at this; push_cast at this; linarith
  have h8 : (∫ x in Set.Ioi (0 : ℝ), x ^ 8 * Real.exp (-(x ^ 2) / 2)) = 105 * Real.sqrt (2 * Real.pi) / 2 := by
    have := halfExp_recurrence 6; rw [h6] at this; push_cast at this; linarith
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma halfM_eq (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ n * maxwellian1D x) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(x ^ 2) / 2)) := by
  rw [← integral_const_mul]
  congr 1; ext x; unfold maxwellian1D; ring

private lemma halfM_vals :
    (∫ x in Set.Ioi (0 : ℝ), maxwellian1D x) = 1 / 2 ∧
    (∫ x in Set.Ioi (0 : ℝ), x * maxwellian1D x) = (Real.sqrt (2 * Real.pi))⁻¹ ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * maxwellian1D x) = 1 / 2 ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 3 * maxwellian1D x) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 4 * maxwellian1D x) = 3 / 2 ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 5 * maxwellian1D x) = 8 * (Real.sqrt (2 * Real.pi))⁻¹ ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 6 * maxwellian1D x) = 15 / 2 ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 7 * maxwellian1D x) = 48 * (Real.sqrt (2 * Real.pi))⁻¹ ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 8 * maxwellian1D x) = 105 / 2 := by
  rcases halfExp_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := halfM_eq 0; simp only [pow_zero, one_mul] at this; rw [this, h0]; field_simp [hs]
  · have := halfM_eq 1; simp only [pow_one] at this; rw [this, h1, mul_one]
  · rw [halfM_eq 2, h2]; field_simp [hs]
  · rw [halfM_eq 3, h3]; ring
  · rw [halfM_eq 4, h4]; field_simp [hs]
  · rw [halfM_eq 5, h5]; ring
  · rw [halfM_eq 6, h6]; field_simp [hs]
  · rw [halfM_eq 7, h7]; ring
  · rw [halfM_eq 8, h8]; field_simp [hs]

private lemma integral_Iic_pow_maxwellian1D (n : ℕ) :
    (∫ x in Set.Iic (0 : ℝ), x ^ n * maxwellian1D x) =
      (-1 : ℝ) ^ n * (∫ x in Set.Ioi (0 : ℝ), x ^ n * maxwellian1D x) := by
  have h1 : (∫ x in Set.Iic (0 : ℝ), x ^ n * maxwellian1D x) =
      ∫ x in Set.Iio (0 : ℝ), x ^ n * maxwellian1D x :=
    MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic.symm
  rw [h1]
  have hpre : Set.Iio (0 : ℝ) = Neg.neg ⁻¹' Set.Ioi (0 : ℝ) := by
    ext x; simp
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  have h2 := hmp.setIntegral_preimage_emb hemb
    (fun y : ℝ => (-y) ^ n * maxwellian1D (-y)) (Set.Ioi (0 : ℝ))
  have hfn : (fun x : ℝ => (- -x) ^ n * maxwellian1D (- -x)) =
      (fun x : ℝ => x ^ n * maxwellian1D x) := by ext x; simp
  rw [← hpre, hfn] at h2
  rw [h2, ← integral_const_mul]
  congr 1; ext y
  unfold maxwellian1D
  rw [neg_sq, show (-y) ^ n = (-1 : ℝ) ^ n * y ^ n by rw [← mul_pow, neg_one_mul]]
  ring

private lemma fullM_eq_halfM (n : ℕ) :
    (∫ x : ℝ, x ^ n * maxwellian1D x) =
      (1 + (-1 : ℝ) ^ n) * (∫ x in Set.Ioi (0 : ℝ), x ^ n * maxwellian1D x) := by
  have hint := integrable_pow_maxwellian1D n
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
  rw [Set.compl_Ioi, integral_Iic_pow_maxwellian1D] at hsplit
  linarith

private lemma fullM_sgn_eq_halfM (n : ℕ) :
    (∫ x : ℝ, (if 0 < x then (1 : ℝ) else -1) * x ^ n * maxwellian1D x) =
      (1 - (-1 : ℝ) ^ n) * (∫ x in Set.Ioi (0 : ℝ), x ^ n * maxwellian1D x) := by
  have hint : Integrable (fun x : ℝ => (if 0 < x then (1 : ℝ) else -1) * x ^ n * maxwellian1D x) := by
    refine (integrable_pow_maxwellian1D n).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((measurable_const.ite measurableSet_Ioi measurable_const).mul
        (measurable_id.pow_const n) |>.mul
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          ((measurable_id.pow_const 2).neg.div_const 2)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
      by_cases hx : 0 < x <;> simp [hx]
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
  have hpos : (∫ x in Set.Ioi (0 : ℝ), (if 0 < x then (1 : ℝ) else -1) * x ^ n * maxwellian1D x) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ n * maxwellian1D x := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp [Set.mem_Ioi.mp hx]
  have hneg : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, (if 0 < x then (1 : ℝ) else -1) * x ^ n * maxwellian1D x) =
      -(∫ x in Set.Iic (0 : ℝ), x ^ n * maxwellian1D x) := by
    rw [Set.compl_Ioi, ← integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
    have hnot : ¬ (0 < x) := not_lt.mpr (Set.mem_Iic.mp hx)
    simp [hnot]
  rw [hpos, hneg, integral_Iic_pow_maxwellian1D] at hsplit
  linarith

private lemma fullM_vals :
    (∫ x : ℝ, maxwellian1D x) = 1 ∧
    (∫ x : ℝ, x * maxwellian1D x) = 0 ∧
    (∫ x : ℝ, x ^ 2 * maxwellian1D x) = 1 ∧
    (∫ x : ℝ, x ^ 3 * maxwellian1D x) = 0 ∧
    (∫ x : ℝ, x ^ 4 * maxwellian1D x) = 3 ∧
    (∫ x : ℝ, x ^ 5 * maxwellian1D x) = 0 ∧
    (∫ x : ℝ, x ^ 6 * maxwellian1D x) = 15 ∧
    (∫ x : ℝ, x ^ 8 * maxwellian1D x) = 105 := by
  rcases halfM_vals with ⟨h0, _, h2, _, h4, _, h6, _, h8⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := fullM_eq_halfM 0; simp only [pow_zero, one_mul] at this; rw [h0] at this; norm_num at this; exact this
  · have := fullM_eq_halfM 1; simp only [pow_one] at this; norm_num at this; exact this
  · have := fullM_eq_halfM 2; rw [h2] at this; norm_num at this; exact this
  · have := fullM_eq_halfM 3; norm_num at this; exact this
  · have := fullM_eq_halfM 4; rw [h4] at this; norm_num at this; exact this
  · have := fullM_eq_halfM 5; norm_num at this; exact this
  · have := fullM_eq_halfM 6; rw [h6] at this; norm_num at this; exact this
  · have := fullM_eq_halfM 8; rw [h8] at this; norm_num at this; exact this

/-! ## 2. 3D Fubini reduction and list-sum helpers on `Vel3 = Fin 3 → ℝ` -/

private def equivVel3 : Vel3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)))))

private lemma equivVel3_apply (ξ : Vel3) : equivVel3 ξ = (ξ 0, (ξ 1, ξ 2)) := rfl

private lemma volume_preserving_equivVel3 : MeasurePreserving equivVel3 volume volume := by
  unfold equivVel3
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
  refine (MeasurePreserving.id volume).prod ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans ?_
  exact (MeasurePreserving.id volume).prod (measurePreserving_piUnique (fun _ : Fin 1 => volume))

private lemma integral_vel3_prod (f0 f1 f2 : ℝ → ℝ) :
    (∫ ξ : Vel3, f0 (ξ 0) * f1 (ξ 1) * f2 (ξ 2) * maxwellian3D ξ) =
      (∫ x : ℝ, f0 x * maxwellian1D x) *
      (∫ y : ℝ, f1 y * maxwellian1D y) *
      (∫ z : ℝ, f2 z * maxwellian1D z) := by
  have hcomp := volume_preserving_equivVel3.integral_comp'
    (g := fun p : ℝ × (ℝ × ℝ) =>
      (f0 p.1 * maxwellian1D p.1) * ((f1 p.2.1 * maxwellian1D p.2.1) *
        (f2 p.2.2 * maxwellian1D p.2.2)))
  have heq : (fun ξ : Vel3 => f0 (ξ 0) * f1 (ξ 1) * f2 (ξ 2) * maxwellian3D ξ) =
      (fun ξ : Vel3 => (f0 (equivVel3 ξ).1 * maxwellian1D (equivVel3 ξ).1) *
        ((f1 (equivVel3 ξ).2.1 * maxwellian1D (equivVel3 ξ).2.1) *
          (f2 (equivVel3 ξ).2.2 * maxwellian1D (equivVel3 ξ).2.2))) := by
    ext ξ; simp only [equivVel3_apply, maxwellian3D]; ring
  rw [heq, hcomp]
  have h1 : (∫ p : ℝ × (ℝ × ℝ), (f0 p.1 * maxwellian1D p.1) *
      ((f1 p.2.1 * maxwellian1D p.2.1) * (f2 p.2.2 * maxwellian1D p.2.2))) =
      (∫ x : ℝ, f0 x * maxwellian1D x) *
      (∫ q : ℝ × ℝ, (f1 q.1 * maxwellian1D q.1) * (f2 q.2 * maxwellian1D q.2)) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_mul (f := fun x => f0 x * maxwellian1D x)
      (g := fun q : ℝ × ℝ => (f1 q.1 * maxwellian1D q.1) * (f2 q.2 * maxwellian1D q.2))
  have h2 : (∫ q : ℝ × ℝ, (f1 q.1 * maxwellian1D q.1) * (f2 q.2 * maxwellian1D q.2)) =
      (∫ y : ℝ, f1 y * maxwellian1D y) * (∫ z : ℝ, f2 z * maxwellian1D z) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_mul (f := fun y => f1 y * maxwellian1D y)
      (g := fun z => f2 z * maxwellian1D z)
  rw [h1, h2]; ring

private lemma setIntegral_half_prod (f0 f1 f2 : ℝ → ℝ) :
    (∫ ξ in {ξ : Vel3 | 0 < ξ 0}, f0 (ξ 0) * f1 (ξ 1) * f2 (ξ 2) * maxwellian3D ξ) =
      (∫ x in Set.Ioi (0 : ℝ), f0 x * maxwellian1D x) *
      (∫ y : ℝ, f1 y * maxwellian1D y) *
      (∫ z : ℝ, f2 z * maxwellian1D z) := by
  have hpre : {ξ : Vel3 | 0 < ξ 0} = equivVel3 ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ (Set.univ ×ˢ Set.univ)) := by
    ext ξ; simp [equivVel3_apply]
  have hcomp := volume_preserving_equivVel3.setIntegral_preimage_emb equivVel3.measurableEmbedding
    (fun p : ℝ × (ℝ × ℝ) =>
      (f0 p.1 * maxwellian1D p.1) * ((f1 p.2.1 * maxwellian1D p.2.1) *
        (f2 p.2.2 * maxwellian1D p.2.2)))
    (Set.Ioi (0 : ℝ) ×ˢ (Set.univ ×ˢ Set.univ))
  have heq : (fun ξ : Vel3 => f0 (ξ 0) * f1 (ξ 1) * f2 (ξ 2) * maxwellian3D ξ) =
      (fun ξ : Vel3 => (f0 (equivVel3 ξ).1 * maxwellian1D (equivVel3 ξ).1) *
        ((f1 (equivVel3 ξ).2.1 * maxwellian1D (equivVel3 ξ).2.1) *
          (f2 (equivVel3 ξ).2.2 * maxwellian1D (equivVel3 ξ).2.2))) := by
    ext ξ; simp only [equivVel3_apply, maxwellian3D]; ring
  rw [hpre, heq, hcomp]
  have h1 : (∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ ×ˢ Set.univ),
      (f0 p.1 * maxwellian1D p.1) * ((f1 p.2.1 * maxwellian1D p.2.1) *
        (f2 p.2.2 * maxwellian1D p.2.2))) =
      (∫ x in Set.Ioi (0 : ℝ), f0 x * maxwellian1D x) *
      (∫ q in (Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ),
        (f1 q.1 * maxwellian1D q.1) * (f2 q.2 * maxwellian1D q.2)) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod_mul (f := fun x => f0 x * maxwellian1D x)
      (g := fun q : ℝ × ℝ => (f1 q.1 * maxwellian1D q.1) * (f2 q.2 * maxwellian1D q.2)) _ _
  have h2 : (∫ q in (Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ),
      (f1 q.1 * maxwellian1D q.1) * (f2 q.2 * maxwellian1D q.2)) =
      (∫ y : ℝ, f1 y * maxwellian1D y) * (∫ z : ℝ, f2 z * maxwellian1D z) := by
    rw [Measure.volume_eq_prod]
    rw [MeasureTheory.setIntegral_prod_mul (f := fun y => f1 y * maxwellian1D y)
      (g := fun z => f2 z * maxwellian1D z) Set.univ Set.univ]
    simp only [MeasureTheory.setIntegral_univ]
  rw [h1, h2]; ring

private lemma integrable_vel3_monomial (i j k : ℕ) :
    Integrable (fun ξ : Vel3 => (ξ 0) ^ i * (ξ 1) ^ j * (ξ 2) ^ k * maxwellian3D ξ) := by
  have hprod2 : Integrable (fun q : ℝ × ℝ =>
      (q.1 ^ j * maxwellian1D q.1) * (q.2 ^ k * maxwellian1D q.2)) (volume.prod volume) :=
    (integrable_pow_maxwellian1D j).mul_prod (integrable_pow_maxwellian1D k)
  have hprod : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      (p.1 ^ i * maxwellian1D p.1) * ((p.2.1 ^ j * maxwellian1D p.2.1) *
        (p.2.2 ^ k * maxwellian1D p.2.2))) volume := by
    have h := (integrable_pow_maxwellian1D i).mul_prod (by rwa [← Measure.volume_eq_prod] at hprod2)
    rwa [← Measure.volume_eq_prod] at h
  have hcomp := (volume_preserving_equivVel3.integrable_comp_emb equivVel3.measurableEmbedding).mpr hprod
  refine hcomp.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Function.comp_apply, equivVel3_apply, maxwellian3D]; ring

private lemma integrable_vel3_sgn_monomial (i j k : ℕ) :
    Integrable (fun ξ : Vel3 =>
      (if 0 < ξ 0 then (1 : ℝ) else -1) * (ξ 0) ^ i * (ξ 1) ^ j * (ξ 2) ^ k * maxwellian3D ξ) := by
  refine (integrable_vel3_monomial i j k).norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · have hmeas0 : Measurable (fun ξ : Vel3 => ξ 0) := measurable_pi_apply 0
    have hmeas1 : Measurable (fun ξ : Vel3 => ξ 1) := measurable_pi_apply 1
    have hmeas2 : Measurable (fun ξ : Vel3 => ξ 2) := measurable_pi_apply 2
    have hmsgn : Measurable (fun ξ : Vel3 => if 0 < ξ 0 then (1 : ℝ) else -1) :=
      measurable_const.ite (measurableSet_lt measurable_const hmeas0) measurable_const
    have hm1d : ∀ a : Fin 3, Measurable (fun ξ : Vel3 => maxwellian1D (ξ a)) := fun a =>
      measurable_const.mul (Real.continuous_exp.measurable.comp
        (((measurable_pi_apply a).pow_const 2).neg.div_const 2))
    exact (((hmsgn.mul (hmeas0.pow_const i)).mul (hmeas1.pow_const j)).mul
      (hmeas2.pow_const k)).mul ((hm1d 0 |>.mul (hm1d 1)).mul (hm1d 2)) |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases h : 0 < ξ 0 <;> simp [h, mul_assoc]

private lemma M3 (i j k : ℕ) :
    (∫ ξ : Vel3, (ξ 0) ^ i * (ξ 1) ^ j * (ξ 2) ^ k * maxwellian3D ξ) =
      (∫ x : ℝ, x ^ i * maxwellian1D x) *
      (∫ y : ℝ, y ^ j * maxwellian1D y) *
      (∫ z : ℝ, z ^ k * maxwellian1D z) :=
  integral_vel3_prod (fun x => x ^ i) (fun y => y ^ j) (fun z => z ^ k)

private lemma H3 (i j k : ℕ) :
    (∫ ξ in {ξ : Vel3 | 0 < ξ 0}, (ξ 0) ^ i * (ξ 1) ^ j * (ξ 2) ^ k * maxwellian3D ξ) =
      (∫ x in Set.Ioi (0 : ℝ), x ^ i * maxwellian1D x) *
      (∫ y : ℝ, y ^ j * maxwellian1D y) *
      (∫ z : ℝ, z ^ k * maxwellian1D z) :=
  setIntegral_half_prod (fun x => x ^ i) (fun y => y ^ j) (fun z => z ^ k)

private lemma S3 (i j k : ℕ) :
    (∫ ξ : Vel3, (if 0 < ξ 0 then (1 : ℝ) else -1) * (ξ 0) ^ i * (ξ 1) ^ j * (ξ 2) ^ k *
      maxwellian3D ξ) =
      (1 - (-1 : ℝ) ^ i) * (∫ x in Set.Ioi (0 : ℝ), x ^ i * maxwellian1D x) *
      (∫ y : ℝ, y ^ j * maxwellian1D y) *
      (∫ z : ℝ, z ^ k * maxwellian1D z) := by
  have h := integral_vel3_prod (fun x => (if 0 < x then (1 : ℝ) else -1) * x ^ i)
    (fun y => y ^ j) (fun z => z ^ k)
  change (∫ ξ : Vel3, ((if 0 < ξ 0 then (1 : ℝ) else -1) * ξ 0 ^ i) * ξ 1 ^ j * ξ 2 ^ k * maxwellian3D ξ) = _
  rw [h, fullM_sgn_eq_halfM]

private abbrev Mono := ℝ × ℕ × ℕ × ℕ

private def evalMono (t : Mono) (ξ : Vel3) : ℝ :=
  t.1 * ((ξ 0) ^ t.2.1 * (ξ 1) ^ t.2.2.1 * (ξ 2) ^ t.2.2.2 * maxwellian3D ξ)

private def evalMonoList (L : List Mono) (ξ : Vel3) : ℝ :=
  (L.map fun t => evalMono t ξ).sum

private lemma integrable_evalMonoList (L : List Mono) :
    Integrable (fun ξ : Vel3 => evalMonoList L ξ) := by
  induction L with
  | nil => simp [evalMonoList]
  | cons t ts ih =>
    have h1 : Integrable (fun ξ : Vel3 => evalMono t ξ) :=
      (integrable_vel3_monomial t.2.1 t.2.2.1 t.2.2.2).const_mul t.1
    have h2 : Integrable (fun ξ : Vel3 => evalMono t ξ + evalMonoList ts ξ) := h1.add ih
    exact h2

private lemma integral_evalMonoList (L : List Mono) :
    (∫ ξ : Vel3, evalMonoList L ξ) =
      (L.map fun t => t.1 * ((∫ x : ℝ, x ^ t.2.1 * maxwellian1D x) *
        (∫ y : ℝ, y ^ t.2.2.1 * maxwellian1D y) * (∫ z : ℝ, z ^ t.2.2.2 * maxwellian1D z))).sum := by
  induction L with
  | nil => simp [evalMonoList]
  | cons t ts ih =>
    simp only [evalMonoList, List.map_cons, List.sum_cons] at ih ⊢
    rw [integral_add (f := fun ξ => evalMono t ξ) (g := fun ξ => (List.map (fun t => evalMono t ξ) ts).sum)
      ((integrable_vel3_monomial t.2.1 t.2.2.1 t.2.2.2).const_mul t.1)
      (integrable_evalMonoList ts), ih]
    simp only [evalMono, integral_const_mul, M3]

private lemma setIntegral_half_evalMonoList (L : List Mono) :
    (∫ ξ in {ξ : Vel3 | 0 < ξ 0}, evalMonoList L ξ) =
      (L.map fun t => t.1 * ((∫ x in Set.Ioi (0 : ℝ), x ^ t.2.1 * maxwellian1D x) *
        (∫ y : ℝ, y ^ t.2.2.1 * maxwellian1D y) * (∫ z : ℝ, z ^ t.2.2.2 * maxwellian1D z))).sum := by
  induction L with
  | nil => simp [evalMonoList]
  | cons t ts ih =>
    simp only [evalMonoList, List.map_cons, List.sum_cons] at ih ⊢
    rw [integral_add (μ := volume.restrict {ξ : Vel3 | 0 < ξ 0})
      (f := fun ξ => evalMono t ξ) (g := fun ξ => (List.map (fun t => evalMono t ξ) ts).sum)
      (((integrable_vel3_monomial t.2.1 t.2.2.1 t.2.2.2).const_mul t.1).integrableOn)
      ((integrable_evalMonoList ts).integrableOn), ih]
    simp only [evalMono, integral_const_mul, H3]

private def evalSgnMono (t : Mono) (ξ : Vel3) : ℝ :=
  t.1 * ((if 0 < ξ 0 then (1 : ℝ) else -1) * (ξ 0) ^ t.2.1 * (ξ 1) ^ t.2.2.1 * (ξ 2) ^ t.2.2.2 *
    maxwellian3D ξ)

private def evalSgnMonoList (L : List Mono) (ξ : Vel3) : ℝ :=
  (L.map fun t => evalSgnMono t ξ).sum

private lemma integrable_evalSgnMonoList (L : List Mono) :
    Integrable (fun ξ : Vel3 => evalSgnMonoList L ξ) := by
  induction L with
  | nil => simp [evalSgnMonoList]
  | cons t ts ih =>
    have h1 : Integrable (fun ξ : Vel3 => evalSgnMono t ξ) :=
      (integrable_vel3_sgn_monomial t.2.1 t.2.2.1 t.2.2.2).const_mul t.1
    have h2 : Integrable (fun ξ : Vel3 => evalSgnMono t ξ + evalSgnMonoList ts ξ) := h1.add ih
    exact h2

private lemma integral_evalSgnMonoList (L : List Mono) :
    (∫ ξ : Vel3, evalSgnMonoList L ξ) =
      (L.map fun t => t.1 * ((1 - (-1 : ℝ) ^ t.2.1) *
        (∫ x in Set.Ioi (0 : ℝ), x ^ t.2.1 * maxwellian1D x) *
        (∫ y : ℝ, y ^ t.2.2.1 * maxwellian1D y) * (∫ z : ℝ, z ^ t.2.2.2 * maxwellian1D z))).sum := by
  induction L with
  | nil => simp [evalSgnMonoList]
  | cons t ts ih =>
    simp only [evalSgnMonoList, List.map_cons, List.sum_cons] at ih ⊢
    rw [integral_add (f := fun ξ => evalSgnMono t ξ) (g := fun ξ => (List.map (fun t => evalSgnMono t ξ) ts).sum)
      ((integrable_vel3_sgn_monomial t.2.1 t.2.2.1 t.2.2.2).const_mul t.1)
      (integrable_evalSgnMonoList ts), ih]
    simp only [evalSgnMono, integral_const_mul, S3]

/-! ## 3. All 19 Exact Moments Required by Theorems 1–5 -/

/-- Agreement of `maxwellian3D` with `(2π)^(-3/2) exp(-|ξ|²/2)`. -/
theorem maxwellian3D_eq (ξ : Vel3) :
    maxwellian3D ξ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(velNormSq ξ) / 2) := by
  unfold maxwellian3D maxwellian1D velNormSq
  have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hexp : Real.exp (-(ξ 0 ^ 2) / 2) * Real.exp (-(ξ 1 ^ 2) / 2) * Real.exp (-(ξ 2 ^ 2) / 2) =
      Real.exp (-(ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hpow : ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3 = (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt h2pi), ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt h2pi)]
    congr 1; norm_num
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(ξ 0 ^ 2) / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(ξ 1 ^ 2) / 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(ξ 2 ^ 2) / 2))
      = ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3 *
          (Real.exp (-(ξ 0 ^ 2) / 2) * Real.exp (-(ξ 1 ^ 2) / 2) * Real.exp (-(ξ 2 ^ 2) / 2)) := by ring
    _ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) / 2) := by
          rw [hpow, hexp]

theorem velInner_one : velInner (fun _ => 1) (fun _ => 1) = 1 := by
  unfold velInner
  have h := integral_vel3_prod (fun _ => 1) (fun _ => 1) (fun _ => 1)
  simp only [one_mul, fullM_vals.1] at h ⊢
  exact h

theorem velInner_xi0_sq : velInner (fun ξ => ξ 0) (fun ξ => ξ 0) = 1 := by
  unfold velInner
  have h := integral_vel3_prod (fun x => x ^ 2) (fun _ => 1) (fun _ => 1)
  simp only [mul_one, one_mul, fullM_vals.1, fullM_vals.2.2.1] at h
  convert h using 2; ext ξ; ring

/-- Bulk Gram matrix `K` entry `K₁₁ = ⟨ξ₀ E₅, ξ₀ E₅⟩_{ℝ³} = 5/2` (Eq. (D.1)). -/
theorem velInner_xi0_E5_sq :
    velInner (fun ξ => ξ 0 * E5 ξ) (fun ξ => ξ 0 * E5 ξ) = 5 / 2 := by
  unfold velInner E5 velNormSq
  let L : List Mono :=
    [(1/4, 6, 0, 0), (1/4, 2, 4, 0), (1/4, 2, 0, 4),
     (1/2, 4, 2, 0), (1/2, 4, 0, 2), (1/2, 2, 2, 2),
     (-(5/2), 4, 0, 0), (-(5/2), 2, 2, 0), (-(5/2), 2, 0, 2),
     (25/4, 2, 0, 0)]
  have hfn : (fun ξ : Vel3 => ξ 0 * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 5 / 2) *
      (ξ 0 * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 5 / 2)) * maxwellian3D ξ) =
      evalMonoList L := by
    ext ξ; simp only [evalMonoList, evalMono, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [hfn, integral_evalMonoList]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, one_mul,
    fullM_vals.1, fullM_vals.2.2.1, fullM_vals.2.2.2.2.1, fullM_vals.2.2.2.2.2.2.1]
  norm_num

/-- Bulk Gram matrix `K` entry `K₂₂ = ⟨sgn(ξ₀) e_T, sgn(ξ₀) e_T⟩_{ℝ³} = 7/4` (Eq. (D.1)). -/
theorem velInner_sgn_eT_sq :
    velInner (fun ξ => (if 0 < ξ 0 then (1 : ℝ) else -1) * eT ξ)
      (fun ξ => (if 0 < ξ 0 then (1 : ℝ) else -1) * eT ξ) = 7 / 4 := by
  unfold velInner eT velNormSq
  let L : List Mono :=
    [(1/4, 4, 0, 0), (1/4, 0, 4, 0), (1/4, 0, 0, 4),
     (1/2, 2, 2, 0), (1/2, 2, 0, 2), (1/2, 0, 2, 2),
     (-2, 2, 0, 0), (-2, 0, 2, 0), (-2, 0, 0, 2), (4, 0, 0, 0)]
  have hfn : (fun ξ : Vel3 =>
      (if 0 < ξ 0 then (1 : ℝ) else -1) * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 2) *
        ((if 0 < ξ 0 then (1 : ℝ) else -1) * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 2)) *
        maxwellian3D ξ) = evalMonoList L := by
    ext ξ; simp only [evalMonoList, evalMono, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases h : 0 < ξ 0 <;> simp [h] <;> ring
  rw [hfn, integral_evalMonoList]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, one_mul,
    fullM_vals.1, fullM_vals.2.2.1, fullM_vals.2.2.2.2.1]
  norm_num

/-- Bulk Gram matrix `K` off-diagonal `K₁₂ = ⟨ξ₀ E₅, sgn(ξ₀) e_T⟩_{ℝ³} = 2√(2/π)` (Eq. (D.1)). -/
theorem velInner_xi0_E5_sgn_eT :
    velInner (fun ξ => ξ 0 * E5 ξ)
      (fun ξ => (if 0 < ξ 0 then (1 : ℝ) else -1) * eT ξ) = 2 * Real.sqrt (2 / Real.pi) := by
  unfold velInner E5 eT velNormSq
  let L : List Mono :=
    [(1/4, 5, 0, 0), (1/4, 1, 4, 0), (1/4, 1, 0, 4),
     (1/2, 3, 2, 0), (1/2, 3, 0, 2), (1/2, 1, 2, 2),
     (-(9/4), 3, 0, 0), (-(9/4), 1, 2, 0), (-(9/4), 1, 0, 2), (5, 1, 0, 0)]
  have hfn : (fun ξ : Vel3 =>
      ξ 0 * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 5 / 2) *
        ((if 0 < ξ 0 then (1 : ℝ) else -1) * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 2)) *
        maxwellian3D ξ) = evalSgnMonoList L := by
    ext ξ; simp only [evalSgnMonoList, evalSgnMono, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [hfn, integral_evalSgnMonoList]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, pow_one, one_mul,
    halfM_vals.2.1, halfM_vals.2.2.2.1, halfM_vals.2.2.2.2.2.1,
    fullM_vals.1, fullM_vals.2.2.1, fullM_vals.2.2.2.2.1]
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs2, hsp]; nlinarith

/-- Concentric-sphere Burnett moment `⟨P_sph, P_sph⟩_{ℝ³} = 54` (Theorem 4(b), Step 4.2). -/
theorem velInner_Psph_sq : velInner Psph Psph = 54 := by
  unfold velInner Psph Qsph E5 velNormSq
  let LQ2 : List Mono :=
    [(1, 4, 0, 0), (1, 0, 4, 0), (4, 0, 0, 4), (2, 2, 2, 0), (-4, 2, 0, 2), (-4, 0, 2, 2)]
  let LQ2S : List Mono :=
    [(1, 6, 0, 0), (1, 0, 6, 0), (4, 0, 0, 6), (3, 4, 2, 0), (3, 2, 4, 0),
     (-3, 4, 0, 2), (-3, 0, 4, 2), (-6, 2, 2, 2)]
  let LQ2S2 : List Mono :=
    [(1, 8, 0, 0), (1, 0, 8, 0), (4, 0, 0, 8), (4, 6, 2, 0), (4, 2, 6, 0),
     (-2, 6, 0, 2), (-2, 0, 6, 2), (4, 2, 0, 6), (4, 0, 2, 6), (6, 4, 4, 0),
     (-3, 4, 0, 4), (-3, 0, 4, 4), (-6, 4, 2, 2), (-6, 2, 4, 2), (-6, 2, 2, 4)]
  have hQ2 : (∫ ξ : Vel3, evalMonoList LQ2 ξ) = 12 := by
    rw [integral_evalMonoList]
    simp only [LQ2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, one_mul,
      fullM_vals.1, fullM_vals.2.2.1, fullM_vals.2.2.2.2.1]
    norm_num
  have hQ2S : (∫ ξ : Vel3, evalMonoList LQ2S ξ) = 84 := by
    rw [integral_evalMonoList]
    simp only [LQ2S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, one_mul,
      fullM_vals.1, fullM_vals.2.2.1, fullM_vals.2.2.2.2.1, fullM_vals.2.2.2.2.2.2.1]
    norm_num
  have hQ2S2 : (∫ ξ : Vel3, evalMonoList LQ2S2 ξ) = 756 := by
    rw [integral_evalMonoList]
    simp only [LQ2S2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, one_mul,
      fullM_vals.1, fullM_vals.2.2.1, fullM_vals.2.2.2.2.1,
      fullM_vals.2.2.2.2.2.2.1, fullM_vals.2.2.2.2.2.2.2]
    norm_num
  have hfn : (fun ξ : Vel3 =>
      (ξ 0 ^ 2 + ξ 1 ^ 2 - 2 * ξ 2 ^ 2) * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 5 / 2) *
        ((ξ 0 ^ 2 + ξ 1 ^ 2 - 2 * ξ 2 ^ 2) * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 5 / 2)) *
        maxwellian3D ξ) =
      fun ξ => (1 / 4 : ℝ) * evalMonoList LQ2S2 ξ +
        (-(5 / 2) : ℝ) * evalMonoList LQ2S ξ + (25 / 4 : ℝ) * evalMonoList LQ2 ξ := by
    ext ξ
    have h1 : evalMonoList LQ2 ξ = (ξ 0 ^ 2 + ξ 1 ^ 2 - 2 * ξ 2 ^ 2) ^ 2 * maxwellian3D ξ := by
      simp only [evalMonoList, evalMono, LQ2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    have h2 : evalMonoList LQ2S ξ =
        (ξ 0 ^ 2 + ξ 1 ^ 2 - 2 * ξ 2 ^ 2) ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) * maxwellian3D ξ := by
      simp only [evalMonoList, evalMono, LQ2S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    have h3 : evalMonoList LQ2S2 ξ =
        (ξ 0 ^ 2 + ξ 1 ^ 2 - 2 * ξ 2 ^ 2) ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) ^ 2 * maxwellian3D ξ := by
      simp only [evalMonoList, evalMono, LQ2S2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    rw [h1, h2, h3]; ring
  have hi1 : Integrable (fun ξ : Vel3 => (1 / 4 : ℝ) * evalMonoList LQ2S2 ξ) :=
    (integrable_evalMonoList LQ2S2).const_mul _
  have hi2 : Integrable (fun ξ : Vel3 => (-(5 / 2) : ℝ) * evalMonoList LQ2S ξ) :=
    (integrable_evalMonoList LQ2S).const_mul _
  have hi3 : Integrable (fun ξ : Vel3 => (25 / 4 : ℝ) * evalMonoList LQ2 ξ) :=
    (integrable_evalMonoList LQ2).const_mul _
  have hi12 : Integrable (fun ξ : Vel3 => (1 / 4 : ℝ) * evalMonoList LQ2S2 ξ +
      (-(5 / 2) : ℝ) * evalMonoList LQ2S ξ) := hi1.add hi2
  rw [hfn, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, hQ2S2, hQ2S, hQ2]
  norm_num

/-- ES-BGK stress projection of `P_sph`: `⟨Q, Q⟩_{ℝ³} = 12` and `⟨Q, P_sph⟩_{ℝ³} = 12`
for `Q(ξ) = ξ₀² + ξ₁² - 2 ξ₂²`, yielding `‖Π_stress P_sph‖² = 12` out of `54`
and curvature factor `(7 + 2 Pr)/9`. -/
theorem velInner_Psph_stress_moments :
    velInner Qsph Qsph = 12 ∧ velInner Qsph Psph = 12 := by
  unfold velInner Psph Qsph E5 velNormSq
  let LQ2 : List Mono :=
    [(1, 4, 0, 0), (1, 0, 4, 0), (4, 0, 0, 4), (2, 2, 2, 0), (-4, 2, 0, 2), (-4, 0, 2, 2)]
  let LQ2S : List Mono :=
    [(1, 6, 0, 0), (1, 0, 6, 0), (4, 0, 0, 6), (3, 4, 2, 0), (3, 2, 4, 0),
     (-3, 4, 0, 2), (-3, 0, 4, 2), (-6, 2, 2, 2)]
  have hQ2 : (∫ ξ : Vel3, evalMonoList LQ2 ξ) = 12 := by
    rw [integral_evalMonoList]
    simp only [LQ2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, one_mul,
      fullM_vals.1, fullM_vals.2.2.1, fullM_vals.2.2.2.2.1]
    norm_num
  have hQ2S : (∫ ξ : Vel3, evalMonoList LQ2S ξ) = 84 := by
    rw [integral_evalMonoList]
    simp only [LQ2S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, one_mul,
      fullM_vals.1, fullM_vals.2.2.1, fullM_vals.2.2.2.2.1, fullM_vals.2.2.2.2.2.2.1]
    norm_num
  constructor
  · have hfn : (fun ξ : Vel3 => (ξ 0 ^ 2 + ξ 1 ^ 2 - 2 * ξ 2 ^ 2) *
        (ξ 0 ^ 2 + ξ 1 ^ 2 - 2 * ξ 2 ^ 2) * maxwellian3D ξ) = evalMonoList LQ2 := by
      ext ξ; simp only [evalMonoList, evalMono, LQ2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    rw [hfn, hQ2]
  · have hfn : (fun ξ : Vel3 => (ξ 0 ^ 2 + ξ 1 ^ 2 - 2 * ξ 2 ^ 2) *
        ((ξ 0 ^ 2 + ξ 1 ^ 2 - 2 * ξ 2 ^ 2) * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 5 / 2)) *
        maxwellian3D ξ) =
        fun ξ => (1 / 2 : ℝ) * evalMonoList LQ2S ξ + (-(5 / 2) : ℝ) * evalMonoList LQ2 ξ := by
      ext ξ
      have h1 : evalMonoList LQ2 ξ = (ξ 0 ^ 2 + ξ 1 ^ 2 - 2 * ξ 2 ^ 2) ^ 2 * maxwellian3D ξ := by
        simp only [evalMonoList, evalMono, LQ2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
      have h2 : evalMonoList LQ2S ξ =
          (ξ 0 ^ 2 + ξ 1 ^ 2 - 2 * ξ 2 ^ 2) ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) * maxwellian3D ξ := by
        simp only [evalMonoList, evalMono, LQ2S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
      rw [h1, h2]; ring
    rw [hfn, integral_add ((integrable_evalMonoList LQ2S).const_mul _) ((integrable_evalMonoList LQ2).const_mul _),
        integral_const_mul, integral_const_mul, hQ2S, hQ2]
    norm_num

/-- Half-range normalization `⟨1, 1⟩_{H_+} = (√(2π))⁻¹`. -/
theorem halfRangeInner_one_one :
    halfRangeInner (fun _ => 1) (fun _ => 1) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold halfRangeInner
  have h := H3 1 0 0
  simp only [pow_one, pow_zero, mul_one, one_mul, halfM_vals.2.1, fullM_vals.1] at h
  convert h using 2; ext ξ; ring

/-- Wall-thermal centering `⟨1, e_T⟩_{H_+} = 0`. -/
theorem halfRangeInner_one_eT :
    halfRangeInner (fun _ => 1) eT = 0 := by
  unfold halfRangeInner eT velNormSq
  let L : List Mono := [(1/2, 3, 0, 0), (1/2, 1, 2, 0), (1/2, 1, 0, 2), (-2, 1, 0, 0)]
  have hfn : (fun ξ : Vel3 => 1 * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 2) * ξ 0 * maxwellian3D ξ) =
      evalMonoList L := by
    ext ξ; simp only [evalMonoList, evalMono, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [hfn, setIntegral_half_evalMonoList]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, pow_one, one_mul,
    halfM_vals.2.1, halfM_vals.2.2.2.1, fullM_vals.1, fullM_vals.2.2.1]
  ring

/-- Half-range thermal norm `⟨e_T, e_T⟩_{H_+} = √(2/π)` (Theorems 4, 5). -/
theorem halfRangeInner_eT_eT :
    halfRangeInner eT eT = Real.sqrt (2 / Real.pi) := by
  unfold halfRangeInner eT velNormSq
  let L : List Mono :=
    [(1/4, 5, 0, 0), (1/4, 1, 4, 0), (1/4, 1, 0, 4),
     (1/2, 3, 2, 0), (1/2, 3, 0, 2), (1/2, 1, 2, 2),
     (-2, 3, 0, 0), (-2, 1, 2, 0), (-2, 1, 0, 2), (4, 1, 0, 0)]
  have hfn : (fun ξ : Vel3 =>
      (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 2) *
        (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 2) * ξ 0 * maxwellian3D ξ) = evalMonoList L := by
    ext ξ; simp only [evalMonoList, evalMono, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [hfn, setIntegral_half_evalMonoList]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, pow_one, one_mul,
    halfM_vals.2.1, halfM_vals.2.2.2.1, halfM_vals.2.2.2.2.2.1,
    fullM_vals.1, fullM_vals.2.2.1, fullM_vals.2.2.2.2.1]
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs2, hsp]; nlinarith

/-- Half-range centering/prism moment `⟨ξ₀, e_T⟩_{H_+} = 1/4` (Theorem 1(b) & Theorem 5(b)(iii)). -/
theorem halfRangeInner_xi0_eT :
    halfRangeInner (fun ξ => ξ 0) eT = 1 / 4 := by
  unfold halfRangeInner eT velNormSq
  let L : List Mono := [(1/2, 4, 0, 0), (1/2, 2, 2, 0), (1/2, 2, 0, 2), (-2, 2, 0, 0)]
  have hfn : (fun ξ : Vel3 => ξ 0 * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 2) * ξ 0 * maxwellian3D ξ) =
      evalMonoList L := by
    ext ξ; simp only [evalMonoList, evalMono, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [hfn, setIntegral_half_evalMonoList]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, one_mul,
    halfM_vals.2.2.1, halfM_vals.2.2.2.2.1, fullM_vals.1, fullM_vals.2.2.1]
  norm_num

/-- Tangential velocity half-range norm `⟨ξ₁, ξ₁⟩_{H_+} = (√(2π))⁻¹` (Maxwell slip length). -/
theorem halfRangeInner_xi1_xi1 :
    halfRangeInner (fun ξ => ξ 1) (fun ξ => ξ 1) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold halfRangeInner
  have h := H3 1 2 0
  simp only [pow_one, pow_zero, mul_one, one_mul, halfM_vals.2.1, fullM_vals.1, fullM_vals.2.2.1] at h
  convert h using 2; ext ξ; ring

/-- Normal velocity half-range moments `⟨1, ξ₀⟩_{H_+} = 1/2` and `⟨ξ₀, ξ₀⟩_{H_+} = √(2/π)`
(Epstein sphere drag integral, Theorem 3(b)). -/
theorem halfRangeInner_normal_vel :
    halfRangeInner (fun _ => 1) (fun ξ => ξ 0) = 1 / 2 ∧
    halfRangeInner (fun ξ => ξ 0) (fun ξ => ξ 0) = Real.sqrt (2 / Real.pi) := by
  constructor
  · unfold halfRangeInner
    have h := H3 2 0 0
    simp only [pow_zero, mul_one, one_mul, halfM_vals.2.2.1, fullM_vals.1] at h
    convert h using 2; ext ξ; ring
  · unfold halfRangeInner
    have h := H3 3 0 0
    simp only [pow_zero, mul_one, one_mul, halfM_vals.2.2.2.1, fullM_vals.1] at h
    have heq : (∫ ξ in {ξ : Vel3 | 0 < ξ 0}, ξ 0 * ξ 0 * ξ 0 * maxwellian3D ξ) =
        2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
      convert h using 2; ext ξ; ring
    rw [heq]
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
    have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hs2, hsp]; nlinarith

/-- Shear Burnett half-range norm `⟨ξ₀ ξ₂, ξ₀ ξ₂⟩_{H_+} = √(2/π)` (Kramers upper bound `2/√π`). -/
theorem halfRangeInner_xi0_xi2_sq :
    halfRangeInner (fun ξ => ξ 0 * ξ 2) (fun ξ => ξ 0 * ξ 2) = Real.sqrt (2 / Real.pi) := by
  unfold halfRangeInner
  have h := H3 3 0 2
  simp only [pow_zero, mul_one, one_mul, halfM_vals.2.2.2.1, fullM_vals.1, fullM_vals.2.2.1] at h
  have heq : (∫ ξ in {ξ : Vel3 | 0 < ξ 0}, ξ 0 * ξ 2 * (ξ 0 * ξ 2) * ξ 0 * maxwellian3D ξ) =
      2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
    convert h using 2; ext ξ; ring
  rw [heq]
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs2, hsp]; nlinarith

/-- Normal heat-flux half-range norm `⟨ξ₀ E₅, ξ₀ E₅⟩_{H_+} = 13√2 / (4√π)` (Theorem 4(b)). -/
theorem halfRangeInner_xi0_E5_sq :
    halfRangeInner (fun ξ => ξ 0 * E5 ξ) (fun ξ => ξ 0 * E5 ξ) =
      13 * Real.sqrt 2 / (4 * Real.sqrt Real.pi) := by
  unfold halfRangeInner E5 velNormSq
  let L : List Mono :=
    [(1/4, 7, 0, 0), (1/4, 3, 4, 0), (1/4, 3, 0, 4),
     (1/2, 5, 2, 0), (1/2, 5, 0, 2), (1/2, 3, 2, 2),
     (-(5/2), 5, 0, 0), (-(5/2), 3, 2, 0), (-(5/2), 3, 0, 2), (25/4, 3, 0, 0)]
  have hfn : (fun ξ : Vel3 =>
      ξ 0 * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 5 / 2) *
        (ξ 0 * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 5 / 2)) * ξ 0 * maxwellian3D ξ) =
      evalMonoList L := by
    ext ξ; simp only [evalMonoList, evalMono, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [hfn, setIntegral_half_evalMonoList]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, one_mul,
    halfM_vals.2.2.2.1, halfM_vals.2.2.2.2.2.1, halfM_vals.2.2.2.2.2.2.2.1,
    fullM_vals.1, fullM_vals.2.2.1, fullM_vals.2.2.2.2.1]
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  rw [Real.sqrt_mul (by norm_num)]
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs2, hsp]; nlinarith

/-- Tangential heat-flux half-range norm `⟨ξ₁ E₅, ξ₁ E₅⟩_{H_+} = 13√2 / (8√π)` (Theorem 4(b)). -/
theorem halfRangeInner_xi1_E5_sq :
    halfRangeInner (fun ξ => ξ 1 * E5 ξ) (fun ξ => ξ 1 * E5 ξ) =
      13 * Real.sqrt 2 / (8 * Real.sqrt Real.pi) := by
  unfold halfRangeInner E5 velNormSq
  let L : List Mono :=
    [(1/4, 5, 2, 0), (1/4, 1, 6, 0), (1/4, 1, 2, 4),
     (1/2, 3, 4, 0), (1/2, 3, 2, 2), (1/2, 1, 4, 2),
     (-(5/2), 3, 2, 0), (-(5/2), 1, 4, 0), (-(5/2), 1, 2, 2), (25/4, 1, 2, 0)]
  have hfn : (fun ξ : Vel3 =>
      ξ 1 * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 5 / 2) *
        (ξ 1 * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 5 / 2)) * ξ 0 * maxwellian3D ξ) =
      evalMonoList L := by
    ext ξ; simp only [evalMonoList, evalMono, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [hfn, setIntegral_half_evalMonoList]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, pow_one, one_mul,
    halfM_vals.2.1, halfM_vals.2.2.2.1, halfM_vals.2.2.2.2.2.1,
    fullM_vals.1, fullM_vals.2.2.1, fullM_vals.2.2.2.2.1, fullM_vals.2.2.2.2.2.2.1]
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  rw [Real.sqrt_mul (by norm_num)]
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs2, hsp]; nlinarith

/-- Work half-range pairing `⟨e_T, ξ₀ E₅⟩_{H_+} = 5/4` (Theorem 4(b), Eq. (D.1)). -/
theorem halfRangeInner_eT_xi0_E5 :
    halfRangeInner eT (fun ξ => ξ 0 * E5 ξ) = 5 / 4 := by
  unfold halfRangeInner eT E5 velNormSq
  let L : List Mono :=
    [(1/4, 6, 0, 0), (1/4, 2, 4, 0), (1/4, 2, 0, 4),
     (1/2, 4, 2, 0), (1/2, 4, 0, 2), (1/2, 2, 2, 2),
     (-(9/4), 4, 0, 0), (-(9/4), 2, 2, 0), (-(9/4), 2, 0, 2), (5, 2, 0, 0)]
  have hfn : (fun ξ : Vel3 =>
      (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 2) *
        (ξ 0 * (1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) - 5 / 2)) * ξ 0 * maxwellian3D ξ) =
      evalMonoList L := by
    ext ξ; simp only [evalMonoList, evalMono, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [hfn, setIntegral_half_evalMonoList]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, one_mul,
    halfM_vals.2.2.1, halfM_vals.2.2.2.2.1, halfM_vals.2.2.2.2.2.2.1,
    fullM_vals.1, fullM_vals.2.2.1, fullM_vals.2.2.2.2.1]
  norm_num

/-- Transverse-speed expectation `𝔼[f(u)] = ∫_0^∞ f(u) u exp(-u²/2) du`. -/
def transExp (f : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), f u * u * Real.exp (-(u ^ 2) / 2)

/-- Transverse-speed moments `𝔼[1] = 1`, `𝔼[u] = √(π/2)`, `𝔼[u²] = 2`, `𝔼[u⁻¹] = √(π/2)`. -/
theorem transExp_moments :
    transExp (fun _ => 1) = 1 ∧
    transExp (fun u => u) = Real.sqrt (Real.pi / 2) ∧
    transExp (fun u => u ^ 2) = 2 ∧
    transExp (fun u => u⁻¹) = Real.sqrt (Real.pi / 2) := by
  unfold transExp
  rcases halfExp_vals with ⟨h0, h1, h2, h3, _⟩
  have hsqrt : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (le_of_lt Real.pi_pos)]
    have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hs2]; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h1
  · convert h2.trans hsqrt using 2; ext u; ring
  · convert h3 using 2; ext u; ring
  · have hcongr : (∫ u in Set.Ioi (0 : ℝ), u⁻¹ * u * Real.exp (-(u ^ 2) / 2)) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2) / 2) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      rw [inv_mul_cancel₀ (ne_of_gt (Set.mem_Ioi.mp hu)), one_mul]
    rw [hcongr, h0, hsqrt]

end Moments

end RarefiedGasSlip

end