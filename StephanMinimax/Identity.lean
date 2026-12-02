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

public import StephanMinimax.Egf
public import StephanMinimax.OrderedPartitions
public import StephanMinimax.Trees

/-!
# Stephan's identity

Let $A$ and $B$ be the exponential generating functions of `a` (A080795) and `b` (A006154). The
recurrences of `a` and `b` give $A' = 2 A^2 - 1$ and $B (1 - \sinh x) = 1$. In terms of the rational
series `ch q` $= \cosh(\sqrt{q} x)$ and `sh q` $= \sinh(\sqrt{q} x) / \sqrt{q}$:

* $A (3 - \mathrm{ch}_8) = 2 (1 + \mathrm{sh}_8)$, by uniqueness for a linear differential equation,
  hence $(A(x) + A(-x)) (3 - \mathrm{ch}_8) = 4$;
* $(B(x) + B(-x)) (3 - \mathrm{ch}_4) = 4$, because $2 (1 - \sinh^2 x) = 3 - \cosh 2x$.

Multiplying the coefficient of $x^n$ by $2^{\lfloor n / 2 \rfloor}$ turns the second equation into
$T (3 - \mathrm{ch}_8) = 4$, so $A(x) + A(-x) = T$. The coefficients of $x^{2n}$ give
$a(2n) = 2^n b(2n)$.
-/

@[expose] public section

namespace StephanMinimax

open Finset PowerSeries
open scoped Nat

noncomputable section

/-- The derivative of formal power series over `ℚ`. -/
local notation "D" => PowerSeries.derivative (R := ℚ)

/-! ### Minimax trees -/

/-- The exponential generating function of `a`. -/
def A : ℚ⟦X⟧ := egf fun n ↦ a n

/-- The differential equation $A' = 2 A^2 - 1$ (OEIS A080795, Peter Bala). -/
theorem derivative_A : D A = C 2 * A ^ 2 - 1 := by
  ext n
  rw [A, derivative_egf, coeff_egf, map_sub, coeff_C_mul, sq, coeff_egf_mul, coeff_one, a_succ']
  rcases n with _ | n
  · simp [a_zero]
    norm_num
  · simp [mul_div_assoc]

/-- The closed form $A = 2 (1 + \mathrm{sh}_8) / (3 - \mathrm{ch}_8)$. -/
theorem A_mul : A * (C 3 - ch 8) = C 2 * (1 + sh 8) := by
  have hA := derivative_A
  have hs := ch_sq 8
  refine sub_eq_zero.1 (eq_zero_of_mul_derivative (U := C 3 - ch 8)
    (G := C 2 * A * (C 3 - ch 8) + C 4 - C 4 * sh 8) ?_ ?_ ?_)
  · rw [map_sub, constantCoeff_C, constantCoeff_ch]
    norm_num
  · simp only [map_add, map_sub, Derivation.leibniz, derivative_ch, derivative_sh, hA,
      derivative_one, derivative_C, smul_eq_mul]
    simp only [map_ofNat] at hs ⊢
    linear_combination hs
  · simp only [A, map_add, map_sub, map_mul, map_one, constantCoeff_egf, constantCoeff_C,
      constantCoeff_ch, constantCoeff_sh, a_zero]
    norm_num

theorem A_add_rescale : (A + rescale (-1) A) * (C 3 - ch 8) = C 4 := by
  have h := A_mul
  have h' := congrArg (rescale (-1 : ℚ)) h
  simp only [map_mul, map_sub, map_add, map_one, rescale_C, rescale_neg_ch, rescale_neg_sh] at h'
  simp only [map_ofNat] at h h' ⊢
  linear_combination h + h'

/-! ### Ordered partitions into odd parts -/

/-- The exponential generating function of `b`. -/
def B : ℚ⟦X⟧ := egf fun n ↦ b n

/-- The closed form $B = 1 / (1 - \sinh x)$. -/
theorem B_mul : B * (1 - sh 1) = 1 := by
  rw [mul_sub, mul_one, mul_comm, sub_eq_iff_eq_add]
  ext n
  rw [map_add, coeff_one, sh, B, coeff_egf_mul, coeff_egf]
  rcases n with _ | n
  · simp [b_zero]
  · rw [b_succ, sum_filter]
    push_cast
    simp [ite_mul]

theorem B_add_rescale : (B + rescale (-1) B) * (C 3 - ch 4) = C 4 := by
  have h := B_mul
  have h' := congrArg (rescale (-1 : ℚ)) h
  have hs := two_mul_sh_one_sq
  simp only [map_mul, map_sub, map_one, rescale_neg_sh] at h'
  simp only [map_ofNat] at hs ⊢
  linear_combination (2 * (1 + sh 1)) * h + (2 * (1 - sh 1)) * h' + (B + rescale (-1) B) * hs

/-! ### Comparison of the even parts -/

theorem A_add_rescale_eq_twist : A + rescale (-1) A = twist (B + rescale (-1) B) := by
  have h : twist (C 3 - ch 4) = C 3 - ch 8 := by
    rw [twist_C_sub_ch]
    norm_num
  have hne : (C 3 - ch 8 : ℚ⟦X⟧) ≠ 0 := fun h ↦ by
    have := congrArg constantCoeff h
    rw [map_sub, constantCoeff_C, constantCoeff_ch, map_zero] at this
    norm_num at this
  refine mul_right_cancel₀ hne ?_
  rw [A_add_rescale, ← h, ← twist_mul fun n hn ↦ coeff_C_sub_ch_of_odd 3 4 hn, B_add_rescale,
    twist_C]

/-- Stephan's identity: the number of minimax trees on `2 * n` nodes is `2 ^ n` times the number of
ordered partitions of a set with `2 * n` elements into odd parts. -/
theorem a_two_mul (n : ℕ) : a (2 * n) = 2 ^ n * b (2 * n) := by
  have h := congrArg (coeff (2 * n)) A_add_rescale_eq_twist
  have hf : ((2 * n)! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [coeff_twist, map_add, map_add, coeff_rescale, coeff_rescale, A, B, coeff_egf, coeff_egf,
    (even_two_mul n).neg_one_pow, Nat.mul_div_cancel_left n two_pos] at h
  have h' : (a (2 * n) : ℚ) = 2 ^ n * b (2 * n) := by
    field_simp at h
    linarith
  exact_mod_cast h'

/-! ### The exponential generating function `1 / (1 - sinh x)` -/

/-- The formal power series $\sinh x = (e^x - e^{-x}) / 2$. -/
def sinh : ℚ⟦X⟧ := C (1 / 2) * (exp ℚ - rescale (-1) (exp ℚ))

theorem sinh_eq_sh : sinh = sh 1 := by
  have h := two_mul_sh_one
  rw [rescale_one, RingHom.id_apply] at h
  rw [sinh, ← h, ← mul_assoc, ← map_mul]
  norm_num

theorem B_eq_inv : B = (1 - sinh)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one, sinh_eq_sh, B_mul]
  rw [sinh_eq_sh, map_sub, map_one, constantCoeff_sh]
  norm_num

/-- The exponential generating function of A006154 is $1 / (1 - \sinh x)$. -/
theorem b_egf : PowerSeries.mk (fun n ↦ (b n : ℚ) / n !) = (1 - sinh)⁻¹ :=
  B_eq_inv

/-- Stephan's identity in terms of the coefficients of $1 / (1 - \sinh x)$. -/
theorem a_two_mul_eq_coeff (n : ℕ) :
    (a (2 * n) : ℚ) = 2 ^ n * ((2 * n)! * coeff (2 * n) (1 - sinh)⁻¹) := by
  have hf : ((2 * n)! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← B_eq_inv, B, coeff_egf, mul_div_cancel₀ _ hf, a_two_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

end

end StephanMinimax
