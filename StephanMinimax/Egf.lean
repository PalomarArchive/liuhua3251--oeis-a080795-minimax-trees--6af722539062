/-
Copyright 2026 liuhua.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Exponential generating functions over `ℚ`

Formal power series used in the proof of Stephan's identity. Everything takes place in `ℚ⟦X⟧`.

* `egf u` is the exponential generating function of `u : ℕ → ℚ`.
* `ch q` and `sh q` are the series $\cosh(\sqrt{q} x)$ and $\sinh(\sqrt{q} x) / \sqrt{q}$, whose
  coefficients are rational.
* `twist f` multiplies the coefficient of `x ^ n` by `2 ^ (n / 2)`. It is multiplicative as soon as
  one factor is even (`twist_mul`).
* `eq_zero_of_mul_derivative` is uniqueness for a linear differential equation of order one.
-/

@[expose] public section

namespace StephanMinimax

open Finset PowerSeries
open scoped Nat

noncomputable section

/-- The derivative of formal power series over `ℚ`. -/
local notation "D" => PowerSeries.derivative (R := ℚ)

/-! ### Exponential generating functions -/

/-- The exponential generating function $\sum_n u_n x^n / n!$. -/
def egf (u : ℕ → ℚ) : ℚ⟦X⟧ := mk fun n ↦ u n / n !

theorem coeff_egf (u : ℕ → ℚ) (n : ℕ) : coeff n (egf u) = u n / n ! := coeff_mk ..

theorem constantCoeff_egf (u : ℕ → ℚ) : constantCoeff (egf u) = u 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf, Nat.factorial_zero, Nat.cast_one, div_one]

theorem coeff_egf_mul (u v : ℕ → ℚ) (n : ℕ) :
    coeff n (egf u * egf v) =
      (∑ k ∈ range (n + 1), (n.choose k : ℚ) * (u k * v (n - k))) / n ! := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_div]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  simp only [coeff_egf]
  rw [Nat.cast_choose ℚ hk]
  have h1 : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp

theorem derivative_egf (u : ℕ → ℚ) : D (egf u) = egf fun n ↦ u (n + 1) := by
  ext n
  rw [coeff_derivative, coeff_egf, coeff_egf, Nat.factorial_succ]
  have h1 : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem rescale_egf (c : ℚ) (u : ℕ → ℚ) : rescale c (egf u) = egf fun n ↦ c ^ n * u n := by
  ext n
  rw [coeff_rescale, coeff_egf, coeff_egf, mul_div_assoc]

theorem rescale_exp (c : ℚ) : rescale c (exp ℚ) = egf fun n ↦ c ^ n := by
  ext n
  simp [coeff_rescale, coeff_egf, div_eq_mul_inv]

theorem rescale_C (c r : ℚ) : rescale c (C r) = C r := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h <;> simp [h]

theorem C_mul_egf (c : ℚ) (u : ℕ → ℚ) : C c * egf u = egf fun n ↦ c * u n := by
  ext n
  rw [coeff_C_mul, coeff_egf, coeff_egf, mul_div_assoc]

theorem egf_add (u v : ℕ → ℚ) : egf u + egf v = egf fun n ↦ u n + v n := by
  ext n
  simp only [map_add, coeff_egf, add_div]

theorem egf_sub (u v : ℕ → ℚ) : egf u - egf v = egf fun n ↦ u n - v n := by
  ext n
  simp only [map_sub, coeff_egf, sub_div]

/-- A solution of the differential equation $U Q' = G Q$ with $Q(0) = 0$ vanishes if
$U(0) \ne 0$. -/
theorem eq_zero_of_mul_derivative {U G Q : ℚ⟦X⟧} (hU : constantCoeff U ≠ 0)
    (h : U * D Q = G * Q) (h0 : constantCoeff Q = 0) : Q = 0 := by
  have h' : D Q = U⁻¹ * G * Q := by
    rw [mul_assoc, ← h, ← mul_assoc, PowerSeries.inv_mul_cancel _ hU, one_mul]
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rwa [coeff_zero_eq_constantCoeff_apply]
    · have h1 := congrArg (coeff n) h'
      rw [coeff_derivative, coeff_mul, sum_eq_zero] at h1
      · exact (mul_eq_zero.1 h1).resolve_right (by positivity)
      · intro p hp
        have hp := mem_antidiagonal.1 hp
        rw [ih p.2 (by omega), mul_zero]

/-! ### Hyperbolic series -/

/-- The series $\cosh(\sqrt{q} x) = \sum_k q^k x^{2k} / (2k)!$. -/
def ch (q : ℚ) : ℚ⟦X⟧ := egf fun n ↦ if Even n then q ^ (n / 2) else 0

/-- The series $\sinh(\sqrt{q} x) / \sqrt{q} = \sum_k q^k x^{2k+1} / (2k+1)!$. -/
def sh (q : ℚ) : ℚ⟦X⟧ := egf fun n ↦ if Odd n then q ^ (n / 2) else 0

theorem constantCoeff_ch (q : ℚ) : constantCoeff (ch q) = 1 := by simp [ch, constantCoeff_egf]

theorem constantCoeff_sh (q : ℚ) : constantCoeff (sh q) = 0 := by simp [sh, constantCoeff_egf]

theorem derivative_sh (q : ℚ) : D (sh q) = ch q := by
  rw [sh, ch, derivative_egf]
  congr 1
  ext n
  by_cases hn : Even n
  · have h : (n + 1) / 2 = n / 2 := by obtain ⟨m, rfl⟩ := hn; omega
    simp [hn, hn.add_one, h]
  · simp [hn, Nat.odd_add_one, Nat.not_even_iff_odd.1 hn]

theorem derivative_ch (q : ℚ) : D (ch q) = C q * sh q := by
  rw [sh, ch, derivative_egf, C_mul_egf]
  congr 1
  ext n
  by_cases hn : Odd n
  · have h : (n + 1) / 2 = n / 2 + 1 := by obtain ⟨m, rfl⟩ := hn; omega
    simp [hn, hn.add_one, h, pow_succ']
  · simp [hn, Nat.even_add_one, Nat.not_odd_iff_even.1 hn]

theorem rescale_neg_ch (q : ℚ) : rescale (-1) (ch q) = ch q := by
  rw [ch, rescale_egf]
  congr 1
  ext n
  by_cases hn : Even n
  · simp [hn, hn.neg_one_pow]
  · simp [hn]

theorem rescale_neg_sh (q : ℚ) : rescale (-1) (sh q) = -sh q := by
  have : -sh q = C (-1) * sh q := by simp
  rw [this, sh, rescale_egf, C_mul_egf]
  congr 1
  ext n
  by_cases hn : Odd n
  · simp [hn, hn.neg_one_pow]
  · simp [hn]

/-- $\cosh^2 = 1 + \sinh^2$. -/
theorem ch_sq (q : ℚ) : ch q ^ 2 = 1 + C q * sh q ^ 2 := by
  refine derivative.ext ?_ ?_
  · simp only [map_add, derivative_pow, Derivation.leibniz, derivative_ch, derivative_sh,
      derivative_one, derivative_C, smul_eq_mul]
    ring
  · simp [constantCoeff_ch, constantCoeff_sh]

/-- $2 \sinh x = e^x - e^{-x}$. -/
theorem two_mul_sh_one : C 2 * sh 1 = rescale 1 (exp ℚ) - rescale (-1) (exp ℚ) := by
  rw [rescale_exp, rescale_exp, egf_sub, sh, C_mul_egf]
  congr 1
  ext n
  by_cases hn : Odd n
  · simp [hn, hn.neg_one_pow]
    norm_num
  · simp [hn, (Nat.not_odd_iff_even.1 hn).neg_one_pow]

/-- $2 \cosh 2x = e^{2x} + e^{-2x}$. -/
theorem two_mul_ch_four : C 2 * ch 4 = rescale 2 (exp ℚ) + rescale (-2) (exp ℚ) := by
  rw [rescale_exp, rescale_exp, egf_add, ch, C_mul_egf]
  congr 1
  ext n
  by_cases hn : Even n
  · have h : (4 : ℚ) ^ (n / 2) = 2 ^ n := by
      obtain ⟨m, rfl⟩ := hn
      rw [← two_mul, Nat.mul_div_cancel_left m two_pos, pow_mul]
      norm_num
    simp [hn, hn.neg_pow, h, two_mul]
  · simp [hn, (Nat.not_even_iff_odd.1 hn).neg_pow]

theorem C_ne_zero {c : ℚ} (hc : c ≠ 0) : (C c : ℚ⟦X⟧) ≠ 0 := fun h ↦ hc <| by
  simpa using congrArg constantCoeff h

/-- $2 \sinh^2 x = \cosh 2x - 1$. -/
theorem two_mul_sh_one_sq : C 2 * sh 1 ^ 2 = ch 4 - 1 := by
  have h1 := two_mul_sh_one
  have h2 := two_mul_ch_four
  have h3 : rescale 1 (exp ℚ) * rescale 1 (exp ℚ) = rescale 2 (exp ℚ) := by
    rw [exp_mul_exp_eq_exp_add]
    norm_num
  have h4 : rescale (-1) (exp ℚ) * rescale (-1) (exp ℚ) = rescale (-2) (exp ℚ) := by
    rw [exp_mul_exp_eq_exp_add]
    norm_num
  have h5 : rescale 1 (exp ℚ) * rescale (-1) (exp ℚ) = 1 := by
    rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero_apply, constantCoeff_exp, map_one]
  refine mul_left_cancel₀ (C_ne_zero two_ne_zero) ?_
  simp only [map_ofNat] at h1 h2 ⊢
  linear_combination (2 * sh 1 + rescale 1 (exp ℚ) - rescale (-1) (exp ℚ)) * h1 + h3 + h4 -
    2 * h5 - h2

/-! ### Multiplying the coefficient of `x ^ n` by `2 ^ (n / 2)` -/

/-- Multiply the coefficient of $x^n$ by $2^{\lfloor n / 2 \rfloor}$. -/
def twist (f : ℚ⟦X⟧) : ℚ⟦X⟧ := mk fun n ↦ 2 ^ (n / 2) * coeff n f

theorem coeff_twist (f : ℚ⟦X⟧) (n : ℕ) : coeff n (twist f) = 2 ^ (n / 2) * coeff n f :=
  coeff_mk ..

theorem twist_mul {f g : ℚ⟦X⟧} (hg : ∀ n, Odd n → coeff n g = 0) :
    twist (f * g) = twist f * twist g := by
  ext n
  rw [coeff_twist, coeff_mul, coeff_mul, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [coeff_twist, coeff_twist]
  by_cases h : Odd p.2
  · rw [hg _ h, mul_zero, mul_zero, mul_zero, mul_zero]
  · have h2 : n / 2 = p.1 / 2 + p.2 / 2 := by
      have := mem_antidiagonal.1 hp
      obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.1 h
      omega
    rw [h2, pow_add]
    ring

theorem twist_C (c : ℚ) : twist (C c) = C c := by
  ext n
  rw [coeff_twist, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem twist_C_sub_ch (c q : ℚ) : twist (C c - ch q) = C c - ch (2 * q) := by
  ext n
  rw [coeff_twist, map_sub, map_sub, mul_sub, ← coeff_twist, twist_C, ch, ch, coeff_egf, coeff_egf]
  congr 1
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte, ← mul_div_assoc, ← mul_pow]
  · simp [hn]

theorem coeff_C_sub_ch_of_odd (c q : ℚ) {n : ℕ} (hn : Odd n) : coeff n (C c - ch q) = 0 := by
  rw [map_sub, coeff_C, ch, coeff_egf]
  simp [hn.pos.ne', Nat.not_even_iff_odd.2 hn]

end

end StephanMinimax
