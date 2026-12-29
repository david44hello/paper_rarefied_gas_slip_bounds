-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RarefiedGasSlip.Defs
import RarefiedGasSlip.Proofs.Moments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified Proof of the 1909 BGK Circular-Pipe Knudsen Minimum (Theorem 2(c), Eq. (5.10))

Proves unconditionally from Lean's three standard foundations (zero external computer check,
pure kernel arithmetic):
1. `pipeDenomIntegral_quarter_gt`: `0.7414432 < pipeDenomIntegral (1 / 4) 1` via a 128-interval
   integer-certified Taylor + FTC + AM-GM + quadratic-minorant lower bound on `[0, 6]`;
2. `pipeUpperBound_quarter_lt`: `pipeUpperBound (1 / 4) 1 < 1.394884`;
3. `pipeFM_one_gt`: `1.504505 < pipeFM 1 = 8 / (3 * √π)`;
4. `knudsen_minimum_depth_gt`: `(pipeFM 1 - pipeUpperBound (1/4) 1) / pipeFM 1 > 0.0728` (> 7.28%);
5. `knudsen_minimum_1909` and `continuousOn_of_lsc_usc`: Weierstrass attainment of a global
   interior minimum `δ_min ∈ (0, ∞)` with depth > 7.28%.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace RarefiedGasSlip

namespace KnudsenMinimum

/-! ## 1. Pure integer certified evaluator for `pipeDenomIntegral (1 / 4) 1` on `[0, 6]` -/

private def S : ℕ := 100000000000000 -- 10^14
private def SI : ℤ := 100000000000000 -- 10^14
private def S10 : ℤ := 10000000000 -- 10^10
private def D : ℕ := 589824 -- 64 * 96^2

private def ceilDivZ (a b : ℤ) : ℤ :=
  (a + b - 1) / b

private def gridNum (j : ℕ) : ℕ :=
  if j < 48 then 2 * j
  else if j < 80 then 96 + 3 * (j - 48)
  else if j < 112 then 192 + 6 * (j - 80)
  else 384 + 12 * (j - 112)

private def termLo (n2 : ℕ) : ℕ → ℕ
  | 0 => S
  | k + 1 => (termLo n2 k * n2) / (D * (k + 1))

private def termHi (n2 : ℕ) : ℕ → ℕ
  | 0 => S
  | k + 1 => (termHi n2 k * n2 + D * (k + 1) - 1) / (D * (k + 1))

private def s0LoZ (n : ℕ) : ℤ :=
  let n2 := n * n
  let err : ℤ := ((termHi n2 12 * 13 + 11) / 12 : ℕ)
  ((termLo n2 0 + termLo n2 2 + termLo n2 4 + termLo n2 6 + termLo n2 8 + termLo n2 10 : ℕ) : ℤ) -
  ((termHi n2 1 + termHi n2 3 + termHi n2 5 + termHi n2 7 + termHi n2 9 + termHi n2 11 : ℕ) : ℤ) -
  err

private def s0HiZ (n : ℕ) : ℤ :=
  let n2 := n * n
  let err : ℤ := ((termHi n2 12 * 13 + 11) / 12 : ℕ)
  ((termHi n2 0 + termHi n2 2 + termHi n2 4 + termHi n2 6 + termHi n2 8 + termHi n2 10 : ℕ) : ℤ) +
  err -
  ((termLo n2 1 + termLo n2 3 + termLo n2 5 + termLo n2 7 + termLo n2 9 + termLo n2 11 : ℕ) : ℤ)

private def sqLoZ (x : ℤ) : ℤ := (x * x) / SI
private def sqHiZ (x : ℤ) : ℤ := ceilDivZ (x * x) SI

private def pow32LoZ (x : ℤ) : ℤ := sqLoZ (sqLoZ (sqLoZ (sqLoZ (sqLoZ x))))
private def pow32HiZ (x : ℤ) : ℤ := sqHiZ (sqHiZ (sqHiZ (sqHiZ (sqHiZ x))))

private def eLoZ (n : ℕ) : ℤ := pow32LoZ (s0LoZ n)
private def eHiZ (n : ℕ) : ℤ := pow32HiZ (s0HiZ n)

private def mLo10 (j : ℕ) : ℤ :=
  let a : ℤ := gridNum j
  let b : ℤ := gridNum (j + 1)
  ((a ^ 2 + 18432) * eLoZ (gridNum j) - (b ^ 2 + 18432) * eHiZ (gridNum (j + 1))) / 92160000

private def mHi10 (j : ℕ) : ℤ :=
  let a : ℤ := gridNum j
  let b : ℤ := gridNum (j + 1)
  ceilDivZ ((a ^ 2 + 18432) * eHiZ (gridNum j) - (b ^ 2 + 18432) * eLoZ (gridNum (j + 1))) 92160000

private def vHi10 (j : ℕ) : ℤ :=
  let a : ℤ := gridNum j
  let b : ℤ := gridNum (j + 1)
  ceilDivZ ((a ^ 4 + 36864 * a ^ 2 + 679477248) * eHiZ (gridNum j) -
    (b ^ 4 + 36864 * b ^ 2 + 679477248) * eLoZ (gridNum (j + 1))) 849346560000

private def al10 (j : ℕ) : ℤ :=
  let rN : ℤ := (gridNum j + gridNum (j + 1) : ℕ)
  ceilDivZ ((3750000 + 93783 * rN) * S10) 120000000

private def be10 (j : ℕ) : ℤ :=
  let rN : ℤ := (gridNum j + gridNum (j + 1) : ℕ)
  ceilDivZ ((312500 * rN + 9003168) * S10) (312500 * rN)

private def den10 (j : ℕ) : ℤ :=
  ceilDivZ (al10 j * mHi10 j + be10 j * vHi10 j) S10

private def t6 (j : ℕ) : ℤ :=
  (mLo10 j * 1000000) / den10 j

private def contrib10 (j : ℕ) : ℤ :=
  (2 * t6 j * mLo10 j) / 1000000 - ceilDivZ (t6 j * t6 j * den10 j) 1000000000000

private def intervalOk (j : ℕ) : Bool :=
  decide (0 ≤ s0LoZ (gridNum j)) &&
  decide (0 ≤ s0LoZ (gridNum (j + 1))) &&
  decide (0 < den10 j) &&
  decide (0 ≤ t6 j) &&
  decide (0 ≤ mLo10 j) &&
  decide (0 ≤ mHi10 j) &&
  decide (0 ≤ vHi10 j)

private def okBlock (start : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => intervalOk (start + n) && okBlock start n

private def sumBlock (start : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => contrib10 (start + n) + sumBlock start n

private def allCertOk : Bool :=
  okBlock 0 16 && okBlock 16 16 && okBlock 32 16 && okBlock 48 16 &&
  okBlock 64 16 && okBlock 80 16 && okBlock 96 16 && okBlock 112 16 &&
  decide (7414432000 <
    sumBlock 0 16 + sumBlock 16 16 + sumBlock 32 16 + sumBlock 48 16 +
    sumBlock 64 16 + sumBlock 80 16 + sumBlock 96 16 + sumBlock 112 16)

private lemma cert_valid : allCertOk = true := by decide

private lemma okBlock_spec (start len : ℕ) (h : okBlock start len = true) :
    ∀ j, start ≤ j → j < start + len → intervalOk j = true := by
  induction len with
  | zero => intro j h1 h2; omega
  | succ n ih =>
    simp only [okBlock, Bool.and_eq_true] at h
    intro j h1 h2
    by_cases hlast : j = start + n
    · rw [hlast]; exact h.1
    · exact ih h.2 j h1 (by omega)

private lemma sumBlock_eq_finset (start len : ℕ) :
    sumBlock start len = ∑ k ∈ Finset.range len, contrib10 (start + k) := by
  induction len with
  | zero => simp [sumBlock]
  | succ n ih =>
    rw [Finset.sum_range_succ, sumBlock, ih, add_comm]

/-! ## 2. Soundness lemmas linking integer arithmetic to real analysis -/

private lemma ediv_cast_le {a b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have h1 : (a / b) * b ≤ a := Int.ediv_mul_le a (ne_of_gt hb)
  exact_mod_cast h1

private lemma le_ceilDivZ_cast {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((ceilDivZ a b : ℤ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  unfold ceilDivZ
  have hmod : (a + b - 1) % b < b := Int.emod_lt_of_pos _ hb
  have hdiv : (a + b - 1) / b * b + (a + b - 1) % b = a + b - 1 := by
    rw [mul_comm]; exact Int.mul_ediv_add_emod (a + b - 1) b
  have h1 : a ≤ (a + b - 1) / b * b := by omega
  exact_mod_cast h1

private lemma nat_div_cast_le {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma nat_le_ceil_div_cast {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.mod_lt (a + b - 1) hb
    have hdiv : ((a + b - 1) / b) * b + (a + b - 1) % b = a + b - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (a + b - 1) b
    omega
  exact_mod_cast h1

private lemma termBounds_sound (n k : ℕ) :
    ((termLo (n * n) k : ℝ) / (S : ℝ)) ≤
      (((n : ℝ) / 96) ^ 2 / 64) ^ k / (k.factorial : ℝ) ∧
    (((n : ℝ) / 96) ^ 2 / 64) ^ k / (k.factorial : ℝ) ≤
      ((termHi (n * n) k : ℝ) / (S : ℝ)) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have hy_eq : ((n : ℝ) / 96) ^ 2 / 64 = ((n * n : ℕ) : ℝ) / (D : ℝ) := by
    unfold D; push_cast; ring
  rw [hy_eq]
  induction k with
  | zero =>
    simp [termLo, termHi, div_self (ne_of_gt hS)]
  | succ k ih =>
    have hDk : 0 < D * (k + 1) := by unfold D; positivity
    have hDkR : (0 : ℝ) < ((D * (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hDk
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by unfold D; positivity
    have hstep_eq : (((n * n : ℕ) : ℝ) / (D : ℝ)) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ) =
        ((((n * n : ℕ) : ℝ) / (D : ℝ)) ^ k / (k.factorial : ℝ)) *
          (((n * n : ℕ) : ℝ) / ((D * (k + 1) : ℕ) : ℝ)) := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      field_simp [ne_of_gt hD_pos, ne_of_gt hfac]
    rw [hstep_eq]
    constructor
    · unfold termLo
      have h1 := nat_div_cast_le (a := termLo (n * n) k * (n * n)) (b := D * (k + 1)) hDk
      have h2 : ((termLo (n * n) k * (n * n) / (D * (k + 1)) : ℕ) : ℝ) / (S : ℝ) ≤
          ((termLo (n * n) k : ℝ) / (S : ℝ)) * (((n * n : ℕ) : ℝ) / ((D * (k + 1) : ℕ) : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hS)
        rw [Nat.cast_mul] at hdiv
        calc ((termLo (n * n) k * (n * n) / (D * (k + 1)) : ℕ) : ℝ) / (S : ℝ)
            ≤ ((termLo (n * n) k : ℝ) * ((n * n : ℕ) : ℝ) / ((D * (k + 1) : ℕ) : ℝ)) / (S : ℝ) := hdiv
          _ = ((termLo (n * n) k : ℝ) / (S : ℝ)) * (((n * n : ℕ) : ℝ) / ((D * (k + 1) : ℕ) : ℝ)) := by ring
      exact h2.trans (mul_le_mul_of_nonneg_right ih.1 (by positivity))
    · unfold termHi
      have h1 := nat_le_ceil_div_cast (a := termHi (n * n) k * (n * n)) (b := D * (k + 1)) hDk
      have h2 : ((termHi (n * n) k : ℝ) / (S : ℝ)) * (((n * n : ℕ) : ℝ) / ((D * (k + 1) : ℕ) : ℝ)) ≤
          (((termHi (n * n) k * (n * n) + D * (k + 1) - 1) / (D * (k + 1)) : ℕ) : ℝ) / (S : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hS)
        rw [Nat.cast_mul] at hdiv
        calc ((termHi (n * n) k : ℝ) / (S : ℝ)) * (((n * n : ℕ) : ℝ) / ((D * (k + 1) : ℕ) : ℝ))
            = ((termHi (n * n) k : ℝ) * ((n * n : ℕ) : ℝ) / ((D * (k + 1) : ℕ) : ℝ)) / (S : ℝ) := by ring
          _ ≤ (((termHi (n * n) k * (n * n) + D * (k + 1) - 1) / (D * (k + 1)) : ℕ) : ℝ) / (S : ℝ) := hdiv
      exact (mul_le_mul_of_nonneg_right ih.2 (by positivity)).trans h2

private lemma sqLoZ_sound {x : ℤ} {r : ℝ} (hx0 : 0 ≤ x) (hxr : (x : ℝ) / (SI : ℝ) ≤ r) :
    0 ≤ sqLoZ x ∧ ((sqLoZ x : ℝ) / (SI : ℝ)) ≤ r ^ 2 := by
  have hSI : (0 : ℤ) < SI := by decide
  have hSIR : (0 : ℝ) < (SI : ℝ) := Int.cast_pos.mpr hSI
  refine ⟨Int.ediv_nonneg (mul_nonneg hx0 hx0) (le_of_lt hSI), ?_⟩
  unfold sqLoZ
  have h1 := ediv_cast_le (a := x * x) (b := SI) hSI
  have h2 : (((x * x / SI : ℤ) : ℝ) / (SI : ℝ)) ≤ ((x : ℝ) / (SI : ℝ)) ^ 2 := by
    have hd := div_le_div_of_nonneg_right h1 (le_of_lt hSIR)
    push_cast at hd
    calc (((x * x / SI : ℤ) : ℝ) / (SI : ℝ))
        ≤ ((x : ℝ) * (x : ℝ) / (SI : ℝ)) / (SI : ℝ) := hd
      _ = ((x : ℝ) / (SI : ℝ)) ^ 2 := by ring
  have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have hnn : (0 : ℝ) ≤ (x : ℝ) / (SI : ℝ) := div_nonneg hxR (le_of_lt hSIR)
  exact h2.trans (pow_le_pow_left₀ hnn hxr 2)

private lemma sqHiZ_sound {x : ℤ} {r : ℝ} (hr0 : 0 ≤ r) (hrx : r ≤ (x : ℝ) / (SI : ℝ)) :
    0 ≤ r ^ 2 ∧ r ^ 2 ≤ ((sqHiZ x : ℝ) / (SI : ℝ)) := by
  have hSI : (0 : ℤ) < SI := by decide
  have hSIR : (0 : ℝ) < (SI : ℝ) := Int.cast_pos.mpr hSI
  refine ⟨sq_nonneg r, ?_⟩
  unfold sqHiZ
  have h1 := le_ceilDivZ_cast (a := x * x) (b := SI) hSI
  have h2 : ((x : ℝ) / (SI : ℝ)) ^ 2 ≤ ((ceilDivZ (x * x) SI : ℝ) / (SI : ℝ)) := by
    have hd := div_le_div_of_nonneg_right h1 (le_of_lt hSIR)
    push_cast at hd
    calc ((x : ℝ) / (SI : ℝ)) ^ 2
        = ((x : ℝ) * (x : ℝ) / (SI : ℝ)) / (SI : ℝ) := by ring
      _ ≤ ((ceilDivZ (x * x) SI : ℝ) / (SI : ℝ)) := hd
  exact (pow_le_pow_left₀ hr0 hrx 2).trans h2

private lemma expBounds_sound (n : ℕ) (hn : n ≤ 576) (hlo_nn : 0 ≤ s0LoZ n) :
    ((eLoZ n : ℝ) / (SI : ℝ)) ≤ Real.exp (-(((n : ℝ) / 96) ^ 2) / 2) ∧
    Real.exp (-(((n : ℝ) / 96) ^ 2) / 2) ≤ ((eHiZ n : ℝ) / (SI : ℝ)) := by
  set y : ℝ := ((n : ℝ) / 96) ^ 2 / 64
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    have hnR : (n : ℝ) ≤ 576 := by exact_mod_cast hn
    have h1 : (n : ℝ) / 96 ≤ 6 := by linarith
    have h2 : ((n : ℝ) / 96) ^ 2 ≤ 36 := by nlinarith [show (0 : ℝ) ≤ (n : ℝ) / 96 by positivity]
    dsimp [y]; linarith
  have habs : |-y| ≤ 1 := by rw [abs_neg, abs_of_nonneg hy0]; exact hy1
  have hbd := Real.exp_bound habs (n := 12) (by norm_num)
  rw [abs_neg, abs_of_nonneg hy0] at hbd
  -- Unpack `Finset.range 12` alternating sum:
  have hsum_eq : (∑ k ∈ Finset.range 12, (-y) ^ k / (k.factorial : ℝ)) =
      (y ^ 0 / ((0 : ℕ).factorial : ℝ) + y ^ 2 / ((2 : ℕ).factorial : ℝ) +
       y ^ 4 / ((4 : ℕ).factorial : ℝ) + y ^ 6 / ((6 : ℕ).factorial : ℝ) +
       y ^ 8 / ((8 : ℕ).factorial : ℝ) + y ^ 10 / ((10 : ℕ).factorial : ℝ)) -
      (y ^ 1 / ((1 : ℕ).factorial : ℝ) + y ^ 3 / ((3 : ℕ).factorial : ℝ) +
       y ^ 5 / ((5 : ℕ).factorial : ℝ) + y ^ 7 / ((7 : ℕ).factorial : ℝ) +
       y ^ 9 / ((9 : ℕ).factorial : ℝ) + y ^ 11 / ((11 : ℕ).factorial : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  have htb := fun k => termBounds_sound n k
  have hSI_eq : (SI : ℝ) = (S : ℝ) := by unfold SI S; norm_num
  have herr : y ^ 12 * ((12 : ℝ) + 1) / ((12 : ℕ).factorial * (12 : ℝ)) ≤
      (((termHi (n * n) 12 * 13 + 11) / 12 : ℕ) : ℝ) / (S : ℝ) := by
    have h12 := (htb 12).2
    have hceil := nat_le_ceil_div_cast (a := termHi (n * n) 12 * 13) (b := 12) (by norm_num)
    have hSpos : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
    have h2 : (y ^ 12 / ((12 : ℕ).factorial : ℝ)) * (13 / 12 : ℝ) ≤
        ((termHi (n * n) 12 : ℝ) / (S : ℝ)) * (13 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_right h12 (by norm_num)
    have h3 : ((termHi (n * n) 12 : ℝ) / (S : ℝ)) * (13 / 12 : ℝ) ≤
        (((termHi (n * n) 12 * 13 + 11) / 12 : ℕ) : ℝ) / (S : ℝ) := by
      have hd := div_le_div_of_nonneg_right hceil (le_of_lt hSpos)
      have hcast : (((termHi (n * n) 12 * 13 : ℕ) : ℝ) / (12 : ℝ)) / (S : ℝ) =
          ((termHi (n * n) 12 : ℝ) / (S : ℝ)) * (13 / 12 : ℝ) := by push_cast; ring
      have hadd : termHi (n * n) 12 * 13 + 12 - 1 = termHi (n * n) 12 * 13 + 11 := by omega
      rw [← hadd]
      linarith
    have hL : y ^ 12 * ((12 : ℝ) + 1) / ((12 : ℕ).factorial * (12 : ℝ)) =
        (y ^ 12 / ((12 : ℕ).factorial : ℝ)) * (13 / 12 : ℝ) := by ring
    linarith
  have hlo0 : ((s0LoZ n : ℝ) / (SI : ℝ)) ≤ Real.exp (-y) := by
    rw [abs_le] at hbd
    have hleft := hbd.1
    rw [hsum_eq] at hleft
    dsimp only [y] at hleft herr
    unfold s0LoZ
    rw [hSI_eq]
    have h0 := (htb 0).1; have h1 := (htb 1).2; have h2 := (htb 2).1; have h3 := (htb 3).2
    have h4 := (htb 4).1; have h5 := (htb 5).2; have h6 := (htb 6).1; have h7 := (htb 7).2
    have h8 := (htb 8).1; have h9 := (htb 9).2; have h10 := (htb 10).1; have h11 := (htb 11).2
    set errN : ℕ := (termHi (n * n) 12 * 13 + 11) / 12
    have hcast : (((((termLo (n * n) 0 + termLo (n * n) 2 + termLo (n * n) 4 +
        termLo (n * n) 6 + termLo (n * n) 8 + termLo (n * n) 10 : ℕ) : ℤ) -
        ((termHi (n * n) 1 + termHi (n * n) 3 + termHi (n * n) 5 +
        termHi (n * n) 7 + termHi (n * n) 9 + termHi (n * n) 11 : ℕ) : ℤ) -
        (errN : ℤ)) : ℤ) : ℝ) / (S : ℝ) =
        ((termLo (n * n) 0 : ℝ) / S + termLo (n * n) 2 / S + termLo (n * n) 4 / S +
         termLo (n * n) 6 / S + termLo (n * n) 8 / S + termLo (n * n) 10 / S) -
        ((termHi (n * n) 1 : ℝ) / S + termHi (n * n) 3 / S + termHi (n * n) 5 / S +
         termHi (n * n) 7 / S + termHi (n * n) 9 / S + termHi (n * n) 11 / S) -
        (errN : ℝ) / S := by push_cast; ring
    dsimp only at hcast ⊢
    rw [hcast]
    linarith
  have hhi0 : Real.exp (-y) ≤ ((s0HiZ n : ℝ) / (SI : ℝ)) := by
    rw [abs_le] at hbd
    have hright := hbd.2
    rw [hsum_eq] at hright
    dsimp only [y] at hright herr
    unfold s0HiZ
    rw [hSI_eq]
    have h0 := (htb 0).2; have h1 := (htb 1).1; have h2 := (htb 2).2; have h3 := (htb 3).1
    have h4 := (htb 4).2; have h5 := (htb 5).1; have h6 := (htb 6).2; have h7 := (htb 7).1
    have h8 := (htb 8).2; have h9 := (htb 9).1; have h10 := (htb 10).2; have h11 := (htb 11).1
    set errN : ℕ := (termHi (n * n) 12 * 13 + 11) / 12
    have hcast : (((((termHi (n * n) 0 + termHi (n * n) 2 + termHi (n * n) 4 +
        termHi (n * n) 6 + termHi (n * n) 8 + termHi (n * n) 10 : ℕ) : ℤ) +
        (errN : ℤ) -
        ((termLo (n * n) 1 + termLo (n * n) 3 + termLo (n * n) 5 +
        termLo (n * n) 7 + termLo (n * n) 9 + termLo (n * n) 11 : ℕ) : ℤ)) : ℤ) : ℝ) / (S : ℝ) =
        ((termHi (n * n) 0 : ℝ) / S + termHi (n * n) 2 / S + termHi (n * n) 4 / S +
         termHi (n * n) 6 / S + termHi (n * n) 8 / S + termHi (n * n) 10 / S) +
        (errN : ℝ) / S -
        ((termLo (n * n) 1 : ℝ) / S + termLo (n * n) 3 / S + termLo (n * n) 5 / S +
         termLo (n * n) 7 / S + termLo (n * n) 9 / S + termLo (n * n) 11 / S) := by push_cast; ring
    dsimp only at hcast ⊢
    rw [hcast]
    linarith
  have hexp32 : (((((Real.exp (-y)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 =
      Real.exp (-(((n : ℝ) / 96) ^ 2) / 2) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← Real.exp_natCast_mul]
    congr 1; dsimp [y]; norm_num; ring
  constructor
  · unfold eLoZ pow32LoZ
    have h1 := sqLoZ_sound hlo_nn hlo0
    have h2 := sqLoZ_sound h1.1 h1.2
    have h3 := sqLoZ_sound h2.1 h2.2
    have h4 := sqLoZ_sound h3.1 h3.2
    have h5 := sqLoZ_sound h4.1 h4.2
    rw [hexp32] at h5
    exact h5.2
  · unfold eHiZ pow32HiZ
    have h1 := sqHiZ_sound (le_of_lt (Real.exp_pos _)) hhi0
    have h2 := sqHiZ_sound h1.1 h1.2
    have h3 := sqHiZ_sound h2.1 h2.2
    have h4 := sqHiZ_sound h3.1 h3.2
    have h5 := sqHiZ_sound h4.1 h4.2
    rw [hexp32] at h5
    exact h5.2

private lemma ftc_u3 (a b : ℝ) :
    (∫ u in a..b, u ^ 3 * Real.exp (-(u ^ 2) / 2)) =
      (a ^ 2 + 2) * Real.exp (-(a ^ 2) / 2) - (b ^ 2 + 2) * Real.exp (-(b ^ 2) / 2) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(x ^ 2 + 2) * Real.exp (-(x ^ 2) / 2))
        (u ^ 3 * Real.exp (-(u ^ 2) / 2)) u := by
    intro u _
    have hp : HasDerivAt (fun x : ℝ => -(x ^ 2 + 2)) (-(2 * u)) u := by
      have := ((hasDerivAt_pow 2 u).add_const 2).neg
      convert this using 1; ring
    have he : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) (-u * Real.exp (-(u ^ 2) / 2)) u := by
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-u) u := by
        have := ((hasDerivAt_pow 2 u).neg).div_const 2
        convert this using 1; ring
      have hc := (Real.hasDerivAt_exp (-(u ^ 2) / 2)).comp u h1
      rw [mul_comm] at hc
      exact hc
    have hm := hp.mul he
    have heq : -(2 * u) * Real.exp (-(u ^ 2) / 2) + -(u ^ 2 + 2) * (-u * Real.exp (-(u ^ 2) / 2)) =
        u ^ 3 * Real.exp (-(u ^ 2) / 2) := by ring
    rwa [heq] at hm
  have hint : IntervalIntegrable (fun u : ℝ => u ^ 3 * Real.exp (-(u ^ 2) / 2)) volume a b :=
    ((continuous_pow 3).mul (Real.continuous_exp.comp
      (((continuous_pow 2).neg).div_const 2))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma ftc_u5 (a b : ℝ) :
    (∫ u in a..b, u ^ 5 * Real.exp (-(u ^ 2) / 2)) =
      (a ^ 4 + 4 * a ^ 2 + 8) * Real.exp (-(a ^ 2) / 2) -
      (b ^ 4 + 4 * b ^ 2 + 8) * Real.exp (-(b ^ 2) / 2) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(x ^ 4 + 4 * x ^ 2 + 8) * Real.exp (-(x ^ 2) / 2))
        (u ^ 5 * Real.exp (-(u ^ 2) / 2)) u := by
    intro u _
    have hp : HasDerivAt (fun x : ℝ => -(x ^ 4 + 4 * x ^ 2 + 8)) (-(4 * u ^ 3 + 8 * u)) u := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 4 + 4 * x ^ 2 + 8) (4 * u ^ 3 + 8 * u) u := by
        have ha := hasDerivAt_pow 4 u
        have hb := (hasDerivAt_pow 2 u).const_mul 4
        convert (ha.add hb).add_const 8 using 1; ring
      exact h1.neg
    have he : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) (-u * Real.exp (-(u ^ 2) / 2)) u := by
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-u) u := by
        have := ((hasDerivAt_pow 2 u).neg).div_const 2
        convert this using 1; ring
      have hc := (Real.hasDerivAt_exp (-(u ^ 2) / 2)).comp u h1
      rw [mul_comm] at hc
      exact hc
    have hm := hp.mul he
    have heq : -(4 * u ^ 3 + 8 * u) * Real.exp (-(u ^ 2) / 2) +
        -(u ^ 4 + 4 * u ^ 2 + 8) * (-u * Real.exp (-(u ^ 2) / 2)) =
        u ^ 5 * Real.exp (-(u ^ 2) / 2) := by ring
    rwa [heq] at hm
  have hint : IntervalIntegrable (fun u : ℝ => u ^ 5 * Real.exp (-(u ^ 2) / 2)) volume a b :=
    ((continuous_pow 5).mul (Real.continuous_exp.comp
      (((continuous_pow 2).neg).div_const 2))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private def fPipe (u : ℝ) : ℝ :=
  (u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (1 / 32 + (2 * Real.sqrt 2 / (3 * Real.pi)) * u + u ^ 2)

private lemma pipeDenomIntegral_quarter_eq :
    pipeDenomIntegral (1 / 4) 1 = ∫ u in Set.Ioi (0 : ℝ), fPipe u := by
  unfold pipeDenomIntegral fPipe
  congr 1; ext u; congr 1; ring

private lemma pipe_c_pos : 0 < 2 * Real.sqrt 2 / (3 * Real.pi) :=
  div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    (mul_pos (by norm_num) Real.pi_pos)

private lemma pipe_c_lt :
    2 * Real.sqrt 2 / (3 * Real.pi) < (3001056 / 10000000 : ℝ) := by
  have hs2 : Real.sqrt 2 < (1.41421357 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpipos : (0 : ℝ) < 3 * Real.pi := by linarith
  rw [div_lt_iff₀ hpipos]
  nlinarith

private lemma gridNum_mono_and_le (j : ℕ) (hj : j < 128) :
    gridNum j < gridNum (j + 1) ∧ gridNum (j + 1) ≤ 576 := by
  unfold gridNum
  split_ifs <;> omega

private lemma subinterval_lower_bound (j : ℕ) (hj : j < 128)
    (hok : intervalOk j = true) :
    ((contrib10 j : ℝ) / (S10 : ℝ)) ≤
      ∫ u in ((gridNum j : ℝ) / 96)..((gridNum (j + 1) : ℝ) / 96), fPipe u := by
  simp only [intervalOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hsLoA, hsLoB⟩, hdenPos⟩, htNN⟩, hmLoNN⟩, hmHiNN⟩, hvHiNN⟩
  have hmono := gridNum_mono_and_le j hj
  have ha_le : gridNum j ≤ 576 := le_trans (le_of_lt hmono.1) hmono.2
  have hb_le : gridNum (j + 1) ≤ 576 := hmono.2
  set a : ℝ := (gridNum j : ℝ) / 96
  set b : ℝ := (gridNum (j + 1) : ℝ) / 96
  have hab : a ≤ b := by
    dsimp [a, b]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hmono.1)) (by norm_num)
  have ha0 : 0 ≤ a := by positivity
  have hr_pos : 0 < (a + b) / 2 := by
    have hlt : a < b := by
      dsimp [a, b]; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hmono.1) (by norm_num)
    linarith
  set r : ℝ := (a + b) / 2
  set cHi : ℝ := 3001056 / 10000000
  set α : ℝ := 1 / 32 + cHi * r / 2
  set β : ℝ := 1 + cHi / (2 * r)
  set t : ℝ := (t6 j : ℝ) / 1000000
  have ht0 : 0 ≤ t := div_nonneg (by exact_mod_cast htNN) (by norm_num)
  have heA := expBounds_sound (gridNum j) ha_le hsLoA
  have heB := expBounds_sound (gridNum (j + 1)) hb_le hsLoB
  set m : ℝ := ∫ u in a..b, u ^ 3 * Real.exp (-(u ^ 2) / 2)
  set v : ℝ := ∫ u in a..b, u ^ 5 * Real.exp (-(u ^ 2) / 2)
  have hpt : ∀ u ∈ Set.Icc a b,
      (2 * t - t ^ 2 * α) * (u ^ 3 * Real.exp (-(u ^ 2) / 2)) -
        (t ^ 2 * β) * (u ^ 5 * Real.exp (-(u ^ 2) / 2)) ≤ fPipe u := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans ha0 hu.1
    set d : ℝ := 1 / 32 + (2 * Real.sqrt 2 / (3 * Real.pi)) * u + u ^ 2
    have hc_pos : 0 < 2 * Real.sqrt 2 / (3 * Real.pi) := pipe_c_pos
    have hd_pos : 0 < d := by dsimp [d]; nlinarith only [hc_pos, hu0, sq_nonneg u]
    have hamgm : u ≤ (r + u ^ 2 / r) / 2 := by
      have hsq : 0 ≤ (u - r) ^ 2 := sq_nonneg _
      have hmul : 2 * r * u ≤ r ^ 2 + u ^ 2 := by nlinarith only [hsq]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have h1 : r + u ^ 2 / r = (r ^ 2 + u ^ 2) / r := by field_simp [ne_of_gt hr_pos]
      rw [h1, le_div_iff₀ hr_pos]; linarith
    have hd_le : d ≤ α + β * u ^ 2 := by
      have hc := pipe_c_lt
      have hcu : (2 * Real.sqrt 2 / (3 * Real.pi)) * u ≤ cHi * u :=
        mul_le_mul_of_nonneg_right (le_of_lt hc) hu0
      have hcu2 : cHi * u ≤ cHi * ((r + u ^ 2 / r) / 2) :=
        mul_le_mul_of_nonneg_left hamgm (by dsimp [cHi]; norm_num)
      have hEq : 1 / 32 + cHi * ((r + u ^ 2 / r) / 2) + u ^ 2 = α + β * u ^ 2 := by
        dsimp [α, β]; field_simp [ne_of_gt hr_pos]; ring
      dsimp [d]; linarith
    have hquad : 2 * t - t ^ 2 * d ≤ 1 / d := by
      rw [le_div_iff₀ hd_pos]
      have hsq : 0 ≤ (1 - t * d) ^ 2 := sq_nonneg _
      nlinarith only [hsq]
    have hquad2 : 2 * t - t ^ 2 * (α + β * u ^ 2) ≤ 1 / d := by
      have : t ^ 2 * d ≤ t ^ 2 * (α + β * u ^ 2) := mul_le_mul_of_nonneg_left hd_le (sq_nonneg t)
      linarith
    have hw_nn : 0 ≤ u ^ 3 * Real.exp (-(u ^ 2) / 2) :=
      mul_nonneg (pow_nonneg hu0 3) (le_of_lt (Real.exp_pos _))
    have hmul := mul_le_mul_of_nonneg_right hquad2 hw_nn
    have hL : (2 * t - t ^ 2 * (α + β * u ^ 2)) * (u ^ 3 * Real.exp (-(u ^ 2) / 2)) =
        (2 * t - t ^ 2 * α) * (u ^ 3 * Real.exp (-(u ^ 2) / 2)) -
          (t ^ 2 * β) * (u ^ 5 * Real.exp (-(u ^ 2) / 2)) := by ring
    have hR : 1 / d * (u ^ 3 * Real.exp (-(u ^ 2) / 2)) = fPipe u := by
      unfold fPipe; dsimp [d]; ring
    linarith
  have hcont_exp : Continuous (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) :=
    Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)
  have hint_lhs : IntervalIntegrable (fun u : ℝ =>
      (2 * t - t ^ 2 * α) * (u ^ 3 * Real.exp (-(u ^ 2) / 2)) -
        (t ^ 2 * β) * (u ^ 5 * Real.exp (-(u ^ 2) / 2))) volume a b :=
    (((continuous_pow 3).mul hcont_exp).const_mul _).sub
      (((continuous_pow 5).mul hcont_exp).const_mul _) |>.intervalIntegrable a b
  have hint_rhs : IntervalIntegrable fPipe volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div ((continuous_pow 3).mul hcont_exp).continuousOn
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).add (continuous_pow 2)).continuousOn
    · intro u hu
      rw [Set.uIcc_of_le hab] at hu
      have hu0 : 0 ≤ u := le_trans ha0 hu.1
      have hc_pos := pipe_c_pos
      exact ne_of_gt (by nlinarith only [hc_pos, hu0, sq_nonneg u])
  have hint_mono := intervalIntegral.integral_mono_on hab hint_lhs hint_rhs hpt
  have hint_eval : (∫ u in a..b,
      (2 * t - t ^ 2 * α) * (u ^ 3 * Real.exp (-(u ^ 2) / 2)) -
        (t ^ 2 * β) * (u ^ 5 * Real.exp (-(u ^ 2) / 2))) =
      2 * t * m - t ^ 2 * (α * m + β * v) := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ 3 * Real.exp (-(u ^ 2) / 2)) volume a b :=
      ((continuous_pow 3).mul hcont_exp).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun u : ℝ => u ^ 5 * Real.exp (-(u ^ 2) / 2)) volume a b :=
      ((continuous_pow 5).mul hcont_exp).intervalIntegrable a b
    rw [intervalIntegral.integral_sub (h1.const_mul _) (h2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp [m, v]; ring
  rw [hint_eval] at hint_mono
  -- Relate `m, v, α, β` to our integer bounds `mLo10, mHi10, vHi10, al10, be10, den10`:
  have hS10pos : (0 : ℝ) < (S10 : ℝ) := by unfold S10; norm_num
  have hm_lo : (mLo10 j : ℝ) / (S10 : ℝ) ≤ m := by
    dsimp [m]; rw [ftc_u3]
    unfold mLo10
    have hdiv := ediv_cast_le (a := ((gridNum j : ℤ) ^ 2 + 18432) * eLoZ (gridNum j) -
      ((gridNum (j + 1) : ℤ) ^ 2 + 18432) * eHiZ (gridNum (j + 1))) (b := 92160000) (by norm_num)
    have hdivS := div_le_div_of_nonneg_right hdiv (le_of_lt hS10pos)
    have ha_fac : a ^ 2 + 2 = (((gridNum j : ℤ) ^ 2 + 18432 : ℤ) : ℝ) / 9216 := by
      dsimp [a]; push_cast; ring
    have hb_fac : b ^ 2 + 2 = (((gridNum (j + 1) : ℤ) ^ 2 + 18432 : ℤ) : ℝ) / 9216 := by
      dsimp [b]; push_cast; ring
    have hL : ((((gridNum j : ℤ) ^ 2 + 18432) * eLoZ (gridNum j) -
        ((gridNum (j + 1) : ℤ) ^ 2 + 18432) * eHiZ (gridNum (j + 1)) : ℤ) : ℝ) / 92160000 / (S10 : ℝ) =
        (a ^ 2 + 2) * ((eLoZ (gridNum j) : ℝ) / (SI : ℝ)) -
        (b ^ 2 + 2) * ((eHiZ (gridNum (j + 1)) : ℝ) / (SI : ℝ)) := by
      rw [ha_fac, hb_fac]; unfold S10 SI; push_cast; ring
    have h1 := mul_le_mul_of_nonneg_left heA.1 (by positivity : 0 ≤ a ^ 2 + 2)
    have h2 := mul_le_mul_of_nonneg_left heB.2 (by positivity : 0 ≤ b ^ 2 + 2)
    linarith
  have hm_hi : m ≤ (mHi10 j : ℝ) / (S10 : ℝ) := by
    dsimp [m]; rw [ftc_u3]
    unfold mHi10
    have hdiv := le_ceilDivZ_cast (a := ((gridNum j : ℤ) ^ 2 + 18432) * eHiZ (gridNum j) -
      ((gridNum (j + 1) : ℤ) ^ 2 + 18432) * eLoZ (gridNum (j + 1))) (b := 92160000) (by norm_num)
    have hdivS := div_le_div_of_nonneg_right hdiv (le_of_lt hS10pos)
    have ha_fac : a ^ 2 + 2 = (((gridNum j : ℤ) ^ 2 + 18432 : ℤ) : ℝ) / 9216 := by
      dsimp [a]; push_cast; ring
    have hb_fac : b ^ 2 + 2 = (((gridNum (j + 1) : ℤ) ^ 2 + 18432 : ℤ) : ℝ) / 9216 := by
      dsimp [b]; push_cast; ring
    have hR : ((((gridNum j : ℤ) ^ 2 + 18432) * eHiZ (gridNum j) -
        ((gridNum (j + 1) : ℤ) ^ 2 + 18432) * eLoZ (gridNum (j + 1)) : ℤ) : ℝ) / 92160000 / (S10 : ℝ) =
        (a ^ 2 + 2) * ((eHiZ (gridNum j) : ℝ) / (SI : ℝ)) -
        (b ^ 2 + 2) * ((eLoZ (gridNum (j + 1)) : ℝ) / (SI : ℝ)) := by
      rw [ha_fac, hb_fac]; unfold S10 SI; push_cast; ring
    have h1 := mul_le_mul_of_nonneg_left heA.2 (by positivity : 0 ≤ a ^ 2 + 2)
    have h2 := mul_le_mul_of_nonneg_left heB.1 (by positivity : 0 ≤ b ^ 2 + 2)
    linarith
  have hv_hi : v ≤ (vHi10 j : ℝ) / (S10 : ℝ) := by
    dsimp [v]; rw [ftc_u5]
    unfold vHi10
    have hdiv := le_ceilDivZ_cast
      (a := ((gridNum j : ℤ) ^ 4 + 36864 * (gridNum j : ℤ) ^ 2 + 679477248) * eHiZ (gridNum j) -
        ((gridNum (j + 1) : ℤ) ^ 4 + 36864 * (gridNum (j + 1) : ℤ) ^ 2 + 679477248) *
          eLoZ (gridNum (j + 1))) (b := 849346560000) (by norm_num)
    have hdivS := div_le_div_of_nonneg_right hdiv (le_of_lt hS10pos)
    have ha_fac : a ^ 4 + 4 * a ^ 2 + 8 =
        (((gridNum j : ℤ) ^ 4 + 36864 * (gridNum j : ℤ) ^ 2 + 679477248 : ℤ) : ℝ) / 84934656 := by
      dsimp [a]; push_cast; ring
    have hb_fac : b ^ 4 + 4 * b ^ 2 + 8 =
        (((gridNum (j + 1) : ℤ) ^ 4 + 36864 * (gridNum (j + 1) : ℤ) ^ 2 + 679477248 : ℤ) : ℝ) /
          84934656 := by
      dsimp [b]; push_cast; ring
    have hR : ((((gridNum j : ℤ) ^ 4 + 36864 * (gridNum j : ℤ) ^ 2 + 679477248) * eHiZ (gridNum j) -
        ((gridNum (j + 1) : ℤ) ^ 4 + 36864 * (gridNum (j + 1) : ℤ) ^ 2 + 679477248) *
          eLoZ (gridNum (j + 1)) : ℤ) : ℝ) / 849346560000 / (S10 : ℝ) =
        (a ^ 4 + 4 * a ^ 2 + 8) * ((eHiZ (gridNum j) : ℝ) / (SI : ℝ)) -
        (b ^ 4 + 4 * b ^ 2 + 8) * ((eLoZ (gridNum (j + 1)) : ℝ) / (SI : ℝ)) := by
      rw [ha_fac, hb_fac]; unfold S10 SI; push_cast; ring
    have h1 := mul_le_mul_of_nonneg_left heA.2 (by positivity : 0 ≤ a ^ 4 + 4 * a ^ 2 + 8)
    have h2 := mul_le_mul_of_nonneg_left heB.1 (by positivity : 0 ≤ b ^ 4 + 4 * b ^ 2 + 8)
    linarith
  have hrN_pos : 0 < ((gridNum j + gridNum (j + 1) : ℕ) : ℤ) := by
    have : 0 < gridNum (j + 1) := lt_of_le_of_lt (Nat.zero_le _) hmono.1
    omega
  have hrN_posR : (0 : ℝ) < ((gridNum j + gridNum (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast hrN_pos
  have hal_hi : α ≤ (al10 j : ℝ) / (S10 : ℝ) := by
    unfold al10
    have hdiv := le_ceilDivZ_cast
      (a := (3750000 + 93783 * ((gridNum j + gridNum (j + 1) : ℕ) : ℤ)) * S10)
      (b := 120000000) (by norm_num)
    have hdivS := div_le_div_of_nonneg_right hdiv (le_of_lt hS10pos)
    have hEq : α = (((3750000 + 93783 * ((gridNum j + gridNum (j + 1) : ℕ) : ℤ)) * S10 : ℤ) : ℝ) /
        120000000 / (S10 : ℝ) := by
      dsimp [α, cHi, r, a, b]; unfold S10; push_cast; ring
    linarith
  have hbe_hi : β ≤ (be10 j : ℝ) / (S10 : ℝ) := by
    unfold be10
    have hdiv := le_ceilDivZ_cast
      (a := (312500 * ((gridNum j + gridNum (j + 1) : ℕ) : ℤ) + 9003168) * S10)
      (b := 312500 * ((gridNum j + gridNum (j + 1) : ℕ) : ℤ)) (by positivity)
    have hdivS := div_le_div_of_nonneg_right hdiv (le_of_lt hS10pos)
    have hEq : β = (((312500 * ((gridNum j + gridNum (j + 1) : ℕ) : ℤ) + 9003168) * S10 : ℤ) : ℝ) /
        ((312500 * ((gridNum j + gridNum (j + 1) : ℕ) : ℤ) : ℤ) : ℝ) / (S10 : ℝ) := by
      dsimp [β, cHi, r, a, b]; unfold S10; push_cast
      have hne : (gridNum j : ℝ) + (gridNum (j + 1) : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (gridNum j : ℝ) + (gridNum (j + 1) : ℝ) := by
          simpa [Nat.cast_add] using hrN_posR
        exact ne_of_gt this
      field_simp [hne]; ring
    linarith
  have hα_pos : 0 < α := by dsimp [α, cHi]; positivity
  have hβ_pos : 0 < β := by dsimp [β, cHi]; positivity
  have hm_nn : 0 ≤ m := le_trans (div_nonneg (by exact_mod_cast hmLoNN) (le_of_lt hS10pos)) hm_lo
  have hv_nn : 0 ≤ v := by
    dsimp [v]
    exact intervalIntegral.integral_nonneg hab fun u hu => by
      have hu0 : 0 ≤ u := le_trans ha0 hu.1; positivity
  have hden_hi : α * m + β * v ≤ (den10 j : ℝ) / (S10 : ℝ) := by
    unfold den10
    have hdiv := le_ceilDivZ_cast (a := al10 j * mHi10 j + be10 j * vHi10 j) (b := S10) (by unfold S10; norm_num)
    have hdivS := div_le_div_of_nonneg_right hdiv (le_of_lt hS10pos)
    have h1 : α * m ≤ ((al10 j : ℝ) / (S10 : ℝ)) * ((mHi10 j : ℝ) / (S10 : ℝ)) :=
      mul_le_mul hal_hi hm_hi hm_nn (le_trans (le_of_lt hα_pos) hal_hi)
    have h2 : β * v ≤ ((be10 j : ℝ) / (S10 : ℝ)) * ((vHi10 j : ℝ) / (S10 : ℝ)) :=
      mul_le_mul hbe_hi hv_hi hv_nn (le_trans (le_of_lt hβ_pos) hbe_hi)
    have hR : ((al10 j * mHi10 j + be10 j * vHi10 j : ℤ) : ℝ) / (S10 : ℝ) / (S10 : ℝ) =
        ((al10 j : ℝ) / (S10 : ℝ)) * ((mHi10 j : ℝ) / (S10 : ℝ)) +
        ((be10 j : ℝ) / (S10 : ℝ)) * ((vHi10 j : ℝ) / (S10 : ℝ)) := by push_cast; ring
    linarith
  have hcontrib_le : (contrib10 j : ℝ) / (S10 : ℝ) ≤ 2 * t * m - t ^ 2 * (α * m + β * v) := by
    unfold contrib10
    have h1 := ediv_cast_le (a := 2 * t6 j * mLo10 j) (b := 1000000) (by norm_num)
    have h2 := le_ceilDivZ_cast (a := t6 j * t6 j * den10 j) (b := 1000000000000) (by norm_num)
    have h1S := div_le_div_of_nonneg_right h1 (le_of_lt hS10pos)
    have h2S := div_le_div_of_nonneg_right h2 (le_of_lt hS10pos)
    have hL1 : ((2 * t6 j * mLo10 j : ℤ) : ℝ) / 1000000 / (S10 : ℝ) =
        2 * t * ((mLo10 j : ℝ) / (S10 : ℝ)) := by dsimp [t]; push_cast; ring
    have hL2 : ((t6 j * t6 j * den10 j : ℤ) : ℝ) / 1000000000000 / (S10 : ℝ) =
        t ^ 2 * ((den10 j : ℝ) / (S10 : ℝ)) := by dsimp [t]; push_cast; ring
    have hA : 2 * t * ((mLo10 j : ℝ) / (S10 : ℝ)) ≤ 2 * t * m :=
      mul_le_mul_of_nonneg_left hm_lo (by linarith)
    have hB : t ^ 2 * (α * m + β * v) ≤ t ^ 2 * ((den10 j : ℝ) / (S10 : ℝ)) :=
      mul_le_mul_of_nonneg_left hden_hi (sq_nonneg t)
    push_cast
    have hsub_split : (((2 * t6 j * mLo10 j / 1000000 : ℤ) : ℝ) -
        ((ceilDivZ (t6 j * t6 j * den10 j) 1000000000000 : ℤ) : ℝ)) / (S10 : ℝ) =
        ((2 * t6 j * mLo10 j / 1000000 : ℤ) : ℝ) / (S10 : ℝ) -
        ((ceilDivZ (t6 j * t6 j * den10 j) 1000000000000 : ℤ) : ℝ) / (S10 : ℝ) := by ring
    rw [hsub_split]
    linarith
  exact hcontrib_le.trans hint_mono

private lemma pipeF_bound (u : ℝ) (hu : 0 ≤ u) :
    fPipe u ≤ 2 * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
  have hc_pos : 0 < 2 * Real.sqrt 2 / (3 * Real.pi) := pipe_c_pos
  have hd_pos : 0 < 1 / 32 + (2 * Real.sqrt 2 / (3 * Real.pi)) * u + u ^ 2 := by
    nlinarith [sq_nonneg u]
  have hd : u ^ 2 ≤ 1 / 32 + (2 * Real.sqrt 2 / (3 * Real.pi)) * u + u ^ 2 := by
    linarith [mul_nonneg hc_pos.le hu]
  have h₁ : fPipe u ≤ u * Real.exp (-(u ^ 2) / 2) := by
    unfold fPipe
    rw [div_le_iff₀ hd_pos]
    calc
      u ^ 3 * Real.exp (-(u ^ 2) / 2) =
          (u * Real.exp (-(u ^ 2) / 2)) * u ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have h₂ : u ≤ 2 * Real.exp (u ^ 2 / 4) := by
    nlinarith only [Real.add_one_le_exp (u ^ 2 / 4), sq_nonneg (u - 1)]
  calc
    fPipe u ≤ u * Real.exp (-(u ^ 2) / 2) := h₁
    _ ≤ 2 * Real.exp (u ^ 2 / 4) * Real.exp (-(u ^ 2) / 2) :=
      mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
    _ = 2 * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      rw [show u ^ 2 / 4 + -(u ^ 2) / 2 = -(1 / 4 : ℝ) * u ^ 2 by ring]

private lemma pipeF_integrable : IntegrableOn fPipe (Set.Ioi (0 : ℝ)) := by
  have hg : Integrable (fun u : ℝ => 2 * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul 2
  have hcont_exp : Continuous (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) :=
    Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)
  have hcont : ContinuousOn fPipe (Set.Ioi 0) := by
    apply ContinuousOn.div ((continuous_pow 3).mul hcont_exp).continuousOn
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_pow 2)).continuousOn
    · intro u hu
      have hu0 : 0 < u := hu
      have hc := pipe_c_pos
      exact ne_of_gt (by nlinarith)
  refine hg.integrableOn.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 ≤ u := le_of_lt hu
  have hc := pipe_c_pos
  have hf_nn : 0 ≤ fPipe u := by
    unfold fPipe
    exact div_nonneg (by positivity) (by nlinarith [sq_nonneg u])
  rw [Real.norm_eq_abs, abs_of_nonneg hf_nn]
  exact pipeF_bound u hu'

private lemma pipeF_truncate (c : ℝ) (hc : 0 ≤ c) :
    (∫ u in (0 : ℝ)..c, fPipe u) ≤ ∫ u in Set.Ioi (0 : ℝ), fPipe u := by
  rw [intervalIntegral.integral_of_le hc]
  apply MeasureTheory.setIntegral_mono_set pipeF_integrable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 ≤ u := le_of_lt hu
    have hc_pos := pipe_c_pos
    unfold fPipe
    exact div_nonneg (by positivity) (by nlinarith [sq_nonneg u])
  · exact Filter.Eventually.of_forall fun _ hu => hu.1

/-- Certified lower bound on the circular-pipe denominator integral at `δ = 1/4, α = 1`:
`0.7414432 < pipeDenomIntegral (1 / 4) 1`, yielding `pipeUpperBound (1 / 4) 1 < 1.394884`. -/
theorem pipeDenomIntegral_quarter_gt :
    (0.7414432 : ℝ) < pipeDenomIntegral (1 / 4) 1 := by
  rw [pipeDenomIntegral_quarter_eq]
  have hcert := cert_valid
  unfold allCertOk at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩, hsum_gt⟩
  have hall : ∀ j < 128, intervalOk j = true := by
    intro j hj
    by_cases h0 : j < 16
    · exact okBlock_spec 0 16 hb0 j (by omega) (by omega)
    · by_cases h1 : j < 32
      · exact okBlock_spec 16 16 hb1 j (by omega) (by omega)
      · by_cases h2 : j < 48
        · exact okBlock_spec 32 16 hb2 j (by omega) (by omega)
        · by_cases h3 : j < 64
          · exact okBlock_spec 48 16 hb3 j (by omega) (by omega)
          · by_cases h4 : j < 80
            · exact okBlock_spec 64 16 hb4 j (by omega) (by omega)
            · by_cases h5 : j < 96
              · exact okBlock_spec 80 16 hb5 j (by omega) (by omega)
              · by_cases h6 : j < 112
                · exact okBlock_spec 96 16 hb6 j (by omega) (by omega)
                · exact okBlock_spec 112 16 hb7 j (by omega) (by omega)
  have hcont_exp : Continuous (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) :=
    Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)
  have hIoc_le : (∫ u in (0 : ℝ)..6, fPipe u) ≤ ∫ u in Set.Ioi (0 : ℝ), fPipe u :=
    pipeF_truncate 6 (by norm_num)
  have hcont_06 : ∀ j < 128, IntervalIntegrable fPipe volume
      ((gridNum j : ℝ) / 96) ((gridNum (j + 1) : ℝ) / 96) := by
    intro j hj
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div ((continuous_pow 3).mul hcont_exp).continuousOn
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).add (continuous_pow 2)).continuousOn
    · intro u hu
      have hmono := gridNum_mono_and_le j hj
      have hab : (gridNum j : ℝ) / 96 ≤ (gridNum (j + 1) : ℝ) / 96 :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hmono.1)) (by norm_num)
      rw [Set.uIcc_of_le hab] at hu
      have hu0 : 0 ≤ u := le_trans (by positivity) hu.1
      have hc := pipe_c_pos
      exact ne_of_gt (by nlinarith)
  have hteles : (∑ j ∈ Finset.range 128,
      ∫ u in ((gridNum j : ℝ) / 96)..((gridNum (j + 1) : ℝ) / 96), fPipe u) =
      ∫ u in (0 : ℝ)..6, fPipe u := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 128)
      (f := fPipe) (a := fun k => (gridNum k : ℝ) / 96) (fun j hj => hcont_06 j hj)
    have h0 : (gridNum 0 : ℝ) / 96 = 0 := by unfold gridNum; norm_num
    have h128 : (gridNum 128 : ℝ) / 96 = 6 := by unfold gridNum; norm_num
    rwa [h0, h128] at hsum
  have hsum_le : (∑ j ∈ Finset.range 128, ((contrib10 j : ℝ) / (S10 : ℝ))) ≤
      ∑ j ∈ Finset.range 128,
        ∫ u in ((gridNum j : ℝ) / 96)..((gridNum (j + 1) : ℝ) / 96), fPipe u :=
    Finset.sum_le_sum fun j hj => subinterval_lower_bound j (Finset.mem_range.mp hj)
      (hall j (Finset.mem_range.mp hj))
  have hblocks_eq : (∑ j ∈ Finset.range 128, contrib10 j) =
      sumBlock 0 16 + sumBlock 16 16 + sumBlock 32 16 + sumBlock 48 16 +
      sumBlock 64 16 + sumBlock 80 16 + sumBlock 96 16 + sumBlock 112 16 := by
    simp only [sumBlock_eq_finset]
    have hsplit : ∀ a b : ℕ, (∑ j ∈ Finset.range (a + b), contrib10 j) =
        (∑ j ∈ Finset.range a, contrib10 j) + (∑ k ∈ Finset.range b, contrib10 (a + k)) :=
      fun a b => Finset.sum_range_add contrib10 a b
    have h128 : (128 : ℕ) = 112 + 16 := rfl
    have h112 : (112 : ℕ) = 96 + 16 := rfl
    have h96 : (96 : ℕ) = 80 + 16 := rfl
    have h80 : (80 : ℕ) = 64 + 16 := rfl
    have h64 : (64 : ℕ) = 48 + 16 := rfl
    have h48 : (48 : ℕ) = 32 + 16 := rfl
    have h32 : (32 : ℕ) = 16 + 16 := rfl
    rw [h128, hsplit, h112, hsplit, h96, hsplit, h80, hsplit, h64, hsplit, h48, hsplit, h32, hsplit]
    simp only [zero_add]
  have hlist_eq : (∑ j ∈ Finset.range 128, ((contrib10 j : ℝ) / (S10 : ℝ))) =
      (((sumBlock 0 16 + sumBlock 16 16 + sumBlock 32 16 + sumBlock 48 16 +
        sumBlock 64 16 + sumBlock 80 16 + sumBlock 96 16 + sumBlock 112 16 : ℤ) : ℝ)) / (S10 : ℝ) := by
    rw [← Finset.sum_div, ← Int.cast_sum, hblocks_eq]
  have hnum_gt : (0.7414432 : ℝ) <
      (((sumBlock 0 16 + sumBlock 16 16 + sumBlock 32 16 + sumBlock 48 16 +
        sumBlock 64 16 + sumBlock 80 16 + sumBlock 96 16 + sumBlock 112 16 : ℤ) : ℝ)) / (S10 : ℝ) := by
    have hS10pos : (0 : ℝ) < (S10 : ℝ) := by unfold S10; norm_num
    rw [lt_div_iff₀ hS10pos]
    have hgtR : (7414432000 : ℝ) <
        (((sumBlock 0 16 + sumBlock 16 16 + sumBlock 32 16 + sumBlock 48 16 +
          sumBlock 64 16 + sumBlock 80 16 + sumBlock 96 16 + sumBlock 112 16 : ℤ) : ℝ)) := by
      exact_mod_cast hsum_gt
    unfold S10
    linarith
  linarith

/-- Certified upper bound at `δ = 1/4, α = 1`: `pipeUpperBound (1 / 4) 1 < 1.394884`. -/
theorem pipeUpperBound_quarter_lt :
    pipeUpperBound (1 / 4) 1 < (1.394884 : ℝ) := by
  have hI : (0.7414432 : ℝ) < pipeDenomIntegral (1 / 4) 1 := pipeDenomIntegral_quarter_gt
  have hpos : (0 : ℝ) < pipeDenomIntegral (1 / 4) 1 := by linarith
  unfold pipeUpperBound
  have hdiv : 4 / pipeDenomIntegral (1 / 4) 1 < 4 / (0.7414432 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hI
  norm_num at hdiv ⊢
  linarith

/-- Exact comparison with the diffuse free-molecular limit `G_FM(1) = 8 / (3 √π) > 1.504505`. -/
theorem pipeFM_one_gt :
    (1.504505 : ℝ) < pipeFM 1 := by
  unfold pipeFM
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_lt : Real.sqrt Real.pi < (1.772454 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsqrt_pos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  norm_num
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- Certified relative Knudsen-minimum depth strictly exceeds `7.28%` (`0.0728`). -/
theorem knudsen_minimum_depth_gt :
    (0.0728 : ℝ) < (pipeFM 1 - pipeUpperBound (1 / 4) 1) / pipeFM 1 := by
  have hU := pipeUpperBound_quarter_lt
  have hF := pipeFM_one_gt
  have hFpos : (0 : ℝ) < pipeFM 1 := by linarith
  rw [lt_div_iff₀ hFpos]
  nlinarith

/-- Full Theorem 2(c) Eq. (5.10) Weierstrass attainment of the 1909 BGK circular-pipe
Knudsen minimum: if `G_P : ℝ → ℝ` is continuous on `(0, ∞)` (automatic from simultaneous
lower and upper semicontinuity as supremum/infimum of continuous functionals in Theorem 1(c)),
obeys the two-sided enclosure `δ/4 + √π/2 ≤ G_P δ ≤ pipeUpperBound δ 1` for all `δ > 0`,
and approaches `pipeFM 1 = 8/(3√π)` as `δ → 0⁺`, then `G_P` attains a global interior minimum
on `(0, ∞)` strictly below `1.394884` with depth `> 7.28%` below `pipeFM 1`. -/
theorem knudsen_minimum_1909
    (G_P : ℝ → ℝ)
    (hcont : ContinuousOn G_P (Set.Ioi (0 : ℝ)))
    (hlo : ∀ δ : ℝ, 0 < δ → δ / 4 + Real.sqrt Real.pi / 2 ≤ G_P δ)
    (hhi : ∀ δ : ℝ, 0 < δ → G_P δ ≤ pipeUpperBound δ 1)
    (hlim : Tendsto G_P (𝓝[>] (0 : ℝ)) (𝓝 (pipeFM 1))) :
    G_P (1 / 4) < (1.394884 : ℝ) ∧
    (1.394884 : ℝ) < (1.504505 : ℝ) ∧
    (1.504505 : ℝ) < pipeFM 1 ∧
    ∃ δ_min ∈ Set.Ioi (0 : ℝ),
      (∀ δ ∈ Set.Ioi (0 : ℝ), G_P δ_min ≤ G_P δ) ∧
      G_P δ_min < (1.394884 : ℝ) ∧
      (0.0728 : ℝ) < (pipeFM 1 - G_P δ_min) / pipeFM 1 := by
  have hU := pipeUpperBound_quarter_lt
  have hF := pipeFM_one_gt
  have hG4 : G_P (1 / 4) < (1.394884 : ℝ) := lt_of_le_of_lt (hhi (1 / 4) (by norm_num)) hU
  refine ⟨hG4, by norm_num, hF, ?_⟩
  have hev : ∀ᶠ (δ : ℝ) in 𝓝[>] (0 : ℝ), (1.4 : ℝ) < G_P δ :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hεpos, hε⟩
  set δ₁ : ℝ := min (1 / 4) (ε / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by linarith)
  have hδ₁_le : δ₁ ≤ 1 / 4 := min_le_left _ _
  have hδ₁_lt_ε : δ₁ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hleft : ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → G_P (1 / 4) ≤ G_P δ := by
    intro δ hδ0 hδle
    have hdist : dist δ (0 : ℝ) < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact lt_of_le_of_lt hδle hδ₁_lt_ε
    have hgt : (1.4 : ℝ) < G_P δ := hε hdist hδ0
    linarith
  set δ₂ : ℝ := 6
  have hright : ∀ δ : ℝ, δ₂ ≤ δ → G_P (1 / 4) ≤ G_P δ := by
    intro δ hδ
    have h1 := hlo δ (by linarith)
    have hsq : (0 : ℝ) ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
    linarith
  have hsub : Set.Icc δ₁ δ₂ ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hδ₁_pos hx.1
  have hne : (Set.Icc δ₁ δ₂).Nonempty := ⟨1 / 4, hδ₁_le, by norm_num⟩
  obtain ⟨δ_min, hmem, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hcont.mono hsub)
  refine ⟨δ_min, hsub hmem, ?_, ?_, ?_⟩
  · intro δ hδ0
    by_cases h1 : δ ≤ δ₁
    · exact le_trans (hmin ⟨hδ₁_le, by norm_num⟩) (hleft δ hδ0 h1)
    · by_cases h2 : δ₂ ≤ δ
      · exact le_trans (hmin ⟨hδ₁_le, by norm_num⟩) (hright δ h2)
      · exact hmin ⟨le_of_not_ge h1, le_of_not_ge h2⟩
  · exact lt_of_le_of_lt (hmin ⟨hδ₁_le, by norm_num⟩) hG4
  · have hle : G_P δ_min ≤ pipeUpperBound (1 / 4) 1 :=
      (hmin ⟨hδ₁_le, by norm_num⟩).trans (hhi (1 / 4) (by norm_num))
    have hdepth := knudsen_minimum_depth_gt
    have hFpos : (0 : ℝ) < pipeFM 1 := by linarith
    calc (0.0728 : ℝ) < (pipeFM 1 - pipeUpperBound (1 / 4) 1) / pipeFM 1 := hdepth
      _ ≤ (pipeFM 1 - G_P δ_min) / pipeFM 1 := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hFpos)
          linarith

/-- Continuity from simultaneous lower and upper semicontinuity on `(0, ∞)` (used in
Theorem 2(c) where `G_P(δ, 1)` is simultaneously a supremum and an infimum of continuous
functions of `δ`). -/
theorem continuousOn_of_lsc_usc {f : ℝ → ℝ}
    (hlsc : LowerSemicontinuousOn f (Set.Ioi (0 : ℝ)))
    (husc : UpperSemicontinuousOn f (Set.Ioi (0 : ℝ))) :
    ContinuousOn f (Set.Ioi (0 : ℝ)) := by
  intro x hx
  have hcont_at : ContinuousAt f x := by
    have hl : LowerSemicontinuousAt f x := by
      intro y hy
      have h1 := hlsc x hx y hy
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1, isOpen_Ioi.mem_nhds hx] with z hz1 hz2
      exact hz1 hz2
    have hu : UpperSemicontinuousAt f x := by
      intro y hy
      have h1 := husc x hx y hy
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1, isOpen_Ioi.mem_nhds hx] with z hz1 hz2
      exact hz1 hz2
    exact continuousAt_iff_lower_upperSemicontinuousAt.mpr ⟨hl, hu⟩
  exact hcont_at.continuousWithinAt

/-- Unconditional proof of the exact free-molecular circular-pipe limit of Eq. (5.9):
for every uniform Maxwell accommodation `α ∈ (0, 1]`,
`Tendsto (fun δ => pipeUpperBound δ α) (𝓝[>] 0) (𝓝 (pipeFM α))` (`= ((2-α)/α) (8/(3√π))`). -/
theorem pipeUpperBound_tendsto_pipeFM (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun δ : ℝ => pipeUpperBound δ α) (𝓝[>] (0 : ℝ)) (𝓝 (pipeFM α)) := by
  set c : ℝ := (8 * Real.sqrt 2 / (3 * Real.pi)) * ((2 - α) / α)
  have hc_pos : 0 < c := by
    have h2α : 0 < (2 - α) / α := div_pos (by linarith) hα0
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hcont_exp : Continuous (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) :=
    Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)
  have hexp_int : IntegrableOn (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) (Set.Ioi (0 : ℝ)) := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
    have heq : (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) =
        (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) := by ext u; congr 1; ring
    rw [heq] at h
    exact h.integrableOn
  have huexp_int : IntegrableOn (fun u : ℝ => u * Real.exp (-(u ^ 2) / 2)) (Set.Ioi (0 : ℝ)) := by
    have hdom : Integrable (fun u : ℝ => 2 * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) :=
      (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul 2
    refine hdom.integrableOn.mono' (continuous_id.mul hcont_exp).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu0 (Real.exp_pos _).le)]
    have h1 : u ≤ 2 * Real.exp (u ^ 2 / 4) := by
      nlinarith only [Real.add_one_le_exp (u ^ 2 / 4), sq_nonneg (u - 1)]
    calc u * Real.exp (-(u ^ 2) / 2)
        ≤ 2 * Real.exp (u ^ 2 / 4) * Real.exp (-(u ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hI_uexp : (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(u ^ 2) / 2)) = 1 := by
    have h := Moments.transExp_moments.1
    unfold Moments.transExp at h
    simpa using h
  have hI_exp : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2) / 2)) = Real.sqrt (Real.pi / 2) := by
    have h := Moments.transExp_moments.2.2.2
    unfold Moments.transExp at h
    have hcongr : (∫ u in Set.Ioi (0 : ℝ), u⁻¹ * u * Real.exp (-(u ^ 2) / 2)) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2) / 2) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      rw [inv_mul_cancel₀ (ne_of_gt hu), one_mul]
    rwa [hcongr] at h
  -- Define normalized denominator `J δ` and numerator `K δ`:
  let fJ : ℝ → ℝ → ℝ := fun δ u => (u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (δ ^ 2 / 2 + c * δ * u + u ^ 2)
  let fK : ℝ → ℝ → ℝ := fun δ u =>
    u * Real.exp (-(u ^ 2) / 2) * ((δ / 2 + c * u) / (δ ^ 2 / 2 + c * δ * u + u ^ 2))
  let J : ℝ → ℝ := fun δ => ∫ u in Set.Ioi (0 : ℝ), fJ δ u
  let K : ℝ → ℝ := fun δ => ∫ u in Set.Ioi (0 : ℝ), fK δ u
  have hd_pos : ∀ δ u : ℝ, 0 < δ → 0 < u → 0 < δ ^ 2 / 2 + c * δ * u + u ^ 2 :=
    fun δ u hδ hu => by positivity
  have hJ_int : ∀ δ : ℝ, 0 < δ → IntegrableOn (fJ δ) (Set.Ioi (0 : ℝ)) := by
    intro δ hδ
    have hcont : ContinuousOn (fJ δ) (Set.Ioi (0 : ℝ)) := by
      apply ContinuousOn.div ((continuous_pow 3).mul hcont_exp).continuousOn
      · exact ((continuous_const.add (continuous_const.mul continuous_id)).add
          (continuous_pow 2)).continuousOn
      · intro u hu; exact ne_of_gt (hd_pos δ u hδ hu)
    refine huexp_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hupos : 0 < u := hu
    have hdp := hd_pos δ u hδ hupos
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) hdp.le)]
    rw [div_le_iff₀ hdp]
    have h3 : 0 < c * δ * u := by positivity
    have hle : u ^ 2 ≤ δ ^ 2 / 2 + c * δ * u + u ^ 2 := by nlinarith
    calc u ^ 3 * Real.exp (-(u ^ 2) / 2)
        = (u * Real.exp (-(u ^ 2) / 2)) * u ^ 2 := by ring
      _ ≤ (u * Real.exp (-(u ^ 2) / 2)) * (δ ^ 2 / 2 + c * δ * u + u ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
  have hK_int : ∀ δ : ℝ, 0 < δ → IntegrableOn (fK δ) (Set.Ioi (0 : ℝ)) := by
    intro δ hδ
    have hcont : ContinuousOn (fK δ) (Set.Ioi (0 : ℝ)) := by
      apply ContinuousOn.mul (continuous_id.mul hcont_exp).continuousOn
      apply ContinuousOn.div (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      · exact ((continuous_const.add (continuous_const.mul continuous_id)).add
          (continuous_pow 2)).continuousOn
      · intro u hu; exact ne_of_gt (hd_pos δ u hδ hu)
    refine (hexp_int.const_mul (1 + c)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hupos : 0 < u := hu
    have hdp := hd_pos δ u hδ hupos
    have hfnn : 0 ≤ fK δ u := by dsimp [fK]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
    dsimp [fK]
    have hfrac : u * ((δ / 2 + c * u) / (δ ^ 2 / 2 + c * δ * u + u ^ 2)) ≤ 1 + c := by
      rw [mul_div_assoc', div_le_iff₀ hdp]
      have h1 : u * (δ / 2) ≤ δ ^ 2 / 2 + u ^ 2 := by nlinarith [sq_nonneg (u - δ / 2)]
      have h2 : 0 ≤ c * (δ ^ 2 / 2) + (1 + c) * (c * δ * u) := by positivity
      nlinarith
    calc u * Real.exp (-(u ^ 2) / 2) * ((δ / 2 + c * u) / (δ ^ 2 / 2 + c * δ * u + u ^ 2))
        = (u * ((δ / 2 + c * u) / (δ ^ 2 / 2 + c * δ * u + u ^ 2))) * Real.exp (-(u ^ 2) / 2) := by
          ring
      _ ≤ (1 + c) * Real.exp (-(u ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
  -- Dominated convergence for `J δ → 1`:
  have hJ_lim : Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← hI_uexp]
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => u * Real.exp (-(u ^ 2) / 2))
    · exact eventually_nhdsWithin_of_forall fun δ hδ => (hJ_int δ hδ).1
    · exact eventually_nhdsWithin_of_forall fun δ hδ => by
        have hδpos : 0 < δ := hδ
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hupos : 0 < u := hu
        have hdp := hd_pos δ u hδpos hupos
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) hdp.le), div_le_iff₀ hdp]
        have h3 : 0 < c * δ * u := by positivity
        have hle : u ^ 2 ≤ δ ^ 2 / 2 + c * δ * u + u ^ 2 := by nlinarith
        calc u ^ 3 * Real.exp (-(u ^ 2) / 2)
            = (u * Real.exp (-(u ^ 2) / 2)) * u ^ 2 := by ring
          _ ≤ (u * Real.exp (-(u ^ 2) / 2)) * (δ ^ 2 / 2 + c * δ * u + u ^ 2) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
    · exact huexp_int
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hupos : 0 < u := hu
      have hden_lim : Tendsto (fun δ : ℝ => δ ^ 2 / 2 + c * δ * u + u ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ 2 / 2 + c * 0 * u + u ^ 2)) :=
        ((((continuous_pow 2).div_const 2).add ((continuous_const.mul continuous_id).mul continuous_const)).add
          continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun δ : ℝ => fJ δ u) (𝓝[>] (0 : ℝ))
          (𝓝 ((u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (0 ^ 2 / 2 + c * 0 * u + u ^ 2))) :=
        (tendsto_const_nhds (x := u ^ 3 * Real.exp (-(u ^ 2) / 2))).div hden_lim
          (by simp [ne_of_gt hupos])
      have hval : (u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (0 ^ 2 / 2 + c * 0 * u + u ^ 2) =
          u * Real.exp (-(u ^ 2) / 2) := by
        have hune : u ≠ 0 := ne_of_gt hupos
        field_simp [hune]; ring
      rwa [hval] at hlim
  -- Dominated convergence for `K δ → c * √(π/2) = pipeFM α`:
  have hc_eq : c * Real.sqrt (Real.pi / 2) = pipeFM α := by
    simp only [c, pipeFM]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hsp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hspsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
    rw [Real.sqrt_div hpi.le]
    field_simp [ne_of_gt hpi, hsp, hs2, ne_of_gt hα0]
    rw [hspsq]; ring
  have hK_lim : Tendsto K (𝓝[>] (0 : ℝ)) (𝓝 (pipeFM α)) := by
    have htarget : (∫ u in Set.Ioi (0 : ℝ), c * Real.exp (-(u ^ 2) / 2)) = pipeFM α := by
      rw [MeasureTheory.integral_const_mul, hI_exp, hc_eq]
    rw [← htarget]
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => (1 + c) * Real.exp (-(u ^ 2) / 2))
    · exact eventually_nhdsWithin_of_forall fun δ hδ => (hK_int δ hδ).1
    · exact eventually_nhdsWithin_of_forall fun δ hδ => by
        have hδpos : 0 < δ := hδ
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hupos : 0 < u := hu
        have hdp := hd_pos δ u hδpos hupos
        have hfnn : 0 ≤ fK δ u := by dsimp [fK]; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
        dsimp [fK]
        have hfrac : u * ((δ / 2 + c * u) / (δ ^ 2 / 2 + c * δ * u + u ^ 2)) ≤ 1 + c := by
          rw [mul_div_assoc', div_le_iff₀ hdp]
          have h1 : u * (δ / 2) ≤ δ ^ 2 / 2 + u ^ 2 := by nlinarith [sq_nonneg (u - δ / 2)]
          have h2 : 0 ≤ c * (δ ^ 2 / 2) + (1 + c) * (c * δ * u) := by positivity
          nlinarith
        calc u * Real.exp (-(u ^ 2) / 2) * ((δ / 2 + c * u) / (δ ^ 2 / 2 + c * δ * u + u ^ 2))
            = (u * ((δ / 2 + c * u) / (δ ^ 2 / 2 + c * δ * u + u ^ 2))) *
                Real.exp (-(u ^ 2) / 2) := by ring
          _ ≤ (1 + c) * Real.exp (-(u ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
    · exact hexp_int.const_mul (1 + c)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hupos : 0 < u := hu
      have hnum_lim : Tendsto (fun δ : ℝ => δ / 2 + c * u) (𝓝[>] (0 : ℝ)) (𝓝 (0 / 2 + c * u)) :=
        ((continuous_id.div_const 2).add continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hden_lim : Tendsto (fun δ : ℝ => δ ^ 2 / 2 + c * δ * u + u ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ 2 / 2 + c * 0 * u + u ^ 2)) :=
        ((((continuous_pow 2).div_const 2).add ((continuous_const.mul continuous_id).mul continuous_const)).add
          continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun δ : ℝ => fK δ u) (𝓝[>] (0 : ℝ))
          (𝓝 (u * Real.exp (-(u ^ 2) / 2) * ((0 / 2 + c * u) / (0 ^ 2 / 2 + c * 0 * u + u ^ 2)))) :=
        (tendsto_const_nhds (x := u * Real.exp (-(u ^ 2) / 2))).mul
          (hnum_lim.div hden_lim (by simp [ne_of_gt hupos]))
      have hval : u * Real.exp (-(u ^ 2) / 2) * ((0 / 2 + c * u) / (0 ^ 2 / 2 + c * 0 * u + u ^ 2)) =
          c * Real.exp (-(u ^ 2) / 2) := by
        have hune : u ≠ 0 := ne_of_gt hupos
        field_simp [hune]; ring
      rwa [hval] at hlim
  -- Identify `pipeUpperBound δ α = K δ / J δ` for all `δ > 0`:
  have heq : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), pipeUpperBound δ α = K δ / J δ := by
    have hJpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < J δ :=
      hJ_lim.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hJpos] with δ hδ hJhalf
    have hδpos : (0 : ℝ) < δ := hδ
    have hI_eq : pipeDenomIntegral δ α = (4 * δ) * J δ := by
      unfold pipeDenomIntegral
      dsimp only [J, fJ]
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hdp : δ ^ 2 / 2 + c * δ * u + u ^ 2 ≠ 0 := ne_of_gt (hd_pos δ u hδpos hu)
      have hden_eq : δ / 8 + 2 * Real.sqrt 2 / (3 * Real.pi) * ((2 - α) / α) * u + u ^ 2 / (4 * δ) =
          (δ ^ 2 / 2 + c * δ * u + u ^ 2) / (4 * δ) := by
        dsimp only [c]; field_simp [ne_of_gt hδpos, ne_of_gt Real.pi_pos, ne_of_gt hα0]; ring
      rw [hden_eq]; field_simp [ne_of_gt hδpos, hdp]
    have hdiff : 1 - J δ = δ * K δ := by
      rw [← hI_uexp]
      dsimp only [J, K]
      rw [← MeasureTheory.integral_sub huexp_int (hJ_int δ hδpos),
          ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hdp : δ ^ 2 / 2 + c * δ * u + u ^ 2 ≠ 0 := ne_of_gt (hd_pos δ u hδpos hu)
      dsimp only [fJ, fK]
      apply mul_right_cancel₀ hdp
      have h1 : (u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (δ ^ 2 / 2 + c * δ * u + u ^ 2) *
          (δ ^ 2 / 2 + c * δ * u + u ^ 2) = u ^ 3 * Real.exp (-(u ^ 2) / 2) :=
        div_mul_cancel₀ _ hdp
      have h2 : (δ / 2 + c * u) / (δ ^ 2 / 2 + c * δ * u + u ^ 2) *
          (δ ^ 2 / 2 + c * δ * u + u ^ 2) = δ / 2 + c * u :=
        div_mul_cancel₀ _ hdp
      calc (u * Real.exp (-(u ^ 2) / 2) -
            (u ^ 3 * Real.exp (-(u ^ 2) / 2)) / (δ ^ 2 / 2 + c * δ * u + u ^ 2)) *
            (δ ^ 2 / 2 + c * δ * u + u ^ 2)
          = u * Real.exp (-(u ^ 2) / 2) * (δ ^ 2 / 2 + c * δ * u + u ^ 2) -
              u ^ 3 * Real.exp (-(u ^ 2) / 2) := by rw [sub_mul, h1]
        _ = δ * (u * Real.exp (-(u ^ 2) / 2) * (δ / 2 + c * u)) := by ring
        _ = δ * (u * Real.exp (-(u ^ 2) / 2) *
              ((δ / 2 + c * u) / (δ ^ 2 / 2 + c * δ * u + u ^ 2))) *
              (δ ^ 2 / 2 + c * δ * u + u ^ 2) := by
            have h3 : δ * (u * Real.exp (-(u ^ 2) / 2) *
                ((δ / 2 + c * u) / (δ ^ 2 / 2 + c * δ * u + u ^ 2))) *
                (δ ^ 2 / 2 + c * δ * u + u ^ 2) =
              δ * (u * Real.exp (-(u ^ 2) / 2) *
                (((δ / 2 + c * u) / (δ ^ 2 / 2 + c * δ * u + u ^ 2)) *
                  (δ ^ 2 / 2 + c * δ * u + u ^ 2))) := by ring
            rw [h3, h2]
    unfold pipeUpperBound
    rw [hI_eq]
    have hJne : J δ ≠ 0 := by linarith
    have hδne : δ ≠ 0 := ne_of_gt hδpos
    field_simp [hδne, hJne]
    linarith
  have hdiv : Tendsto (fun δ : ℝ => K δ / J δ) (𝓝[>] (0 : ℝ)) (𝓝 (pipeFM α / 1)) :=
    hK_lim.div hJ_lim one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr' (heq.mono fun _ h => h.symm)

end KnudsenMinimum

end RarefiedGasSlip

end