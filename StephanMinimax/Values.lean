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

public import StephanMinimax.OrderedPartitions
public import StephanMinimax.Trees

/-!
# The first terms

Checks of the definitions against the data of OEIS A080795 (1, 1, 4, 20, 128, 1024, 9856, ...) and
A006154 (1, 1, 2, 7, 32, 181, 1232, ...). The terms with index at most `4` are obtained by
evaluating the explicit finite sets `minimaxTrees n univ` and `oddPartitions n univ` in the kernel,
without using the recurrences. The two following terms are obtained from the recurrences.
-/

@[expose] public section

namespace StephanMinimax

open Finset

/-! ### Minimax trees -/

theorem a_one : a 1 = 1 := by
  rw [a_eq_card le_rfl]
  decide +kernel

theorem a_two : a 2 = 4 := by
  rw [a_eq_card le_rfl]
  decide +kernel

theorem a_three : a 3 = 20 := by
  rw [a_eq_card le_rfl]
  decide +kernel

theorem a_four : a 4 = 128 := by
  rw [a_eq_card le_rfl]
  decide +kernel

/-- The terms of A080795 with index at most `6`. -/
theorem a_initial_values :
    a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 20 ∧ a 4 = 128 ∧ a 5 = 1024 ∧ a 6 = 9856 := by
  have h5 : a 5 = 1024 := by
    rw [a_succ]
    simp [sum_range_succ, Nat.choose, a_zero, a_one, a_two, a_three, a_four]
  refine ⟨a_zero, a_one, a_two, a_three, a_four, h5, ?_⟩
  rw [a_succ]
  simp [sum_range_succ, Nat.choose, a_zero, a_one, a_two, a_three, a_four, h5]

/-! ### Ordered partitions into odd parts -/

theorem b_one : b 1 = 1 := by
  rw [b_eq_card le_rfl]
  decide +kernel

theorem b_two : b 2 = 2 := by
  rw [b_eq_card le_rfl]
  decide +kernel

theorem b_three : b 3 = 7 := by
  rw [b_eq_card le_rfl]
  decide +kernel

theorem b_four : b 4 = 32 := by
  rw [b_eq_card le_rfl]
  decide +kernel

/-- The terms of A006154 with index at most `6`. -/
theorem b_initial_values :
    b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 2 ∧ b 3 = 7 ∧ b 4 = 32 ∧ b 5 = 181 ∧ b 6 = 1232 := by
  have h5 : b 5 = 181 := by
    rw [b_succ]
    simp [sum_filter, sum_range_succ, Nat.odd_iff, Nat.choose, b_zero, b_two, b_four]
  refine ⟨b_zero, b_one, b_two, b_three, b_four, h5, ?_⟩
  rw [b_succ]
  simp [sum_filter, sum_range_succ, Nat.odd_iff, Nat.choose, b_one, b_three, h5]

end StephanMinimax
