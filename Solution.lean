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

public import StephanMinimax

@[expose] public section

/-!
# OEIS A080795: Stephan's identity for minimax trees (solution)

This module restates the definitions of `Challenge.lean` verbatim and proves the advertised theorems
from the library `StephanMinimax`, whose definitions have the same bodies.

* `StephanMinimax/Trees.lean`: the minimax trees with a given set of labels form an explicit finite
  set, and removing the root gives the recurrence of `a`.
* `StephanMinimax/OrderedPartitions.lean`: likewise for the ordered partitions into odd parts, where
  removing the first part gives the recurrence of `b`.
* `StephanMinimax/Egf.lean`: exponential generating functions over `ℚ`.
* `StephanMinimax/Identity.lean`: closed forms of the two exponential generating functions, and the
  comparison of their even parts.
* `StephanMinimax/Values.lean`: the first terms, by enumeration in the kernel for indices up to `4`.
-/

namespace OeisA80795

open Finset PowerSeries
open scoped Nat

/-- The labels of the nodes of a binary tree, from left to right. -/
def labels {α : Type*} : BinaryTree α → List α
  | .nil => []
  | .node x l r => labels l ++ x :: labels r

/-- A labelled binary tree is *minimax* if the label of every node is the minimum or the maximum of
the labels of the nodes in the subtree rooted at that node. -/
def IsMinimax {α : Type*} [LE α] : BinaryTree α → Prop
  | .nil => True
  | .node x l r =>
    ((∀ y ∈ labels (.node x l r), x ≤ y) ∨ ∀ y ∈ labels (.node x l r), y ≤ x) ∧
      IsMinimax l ∧ IsMinimax r

/-- The number of minimax trees on $n$ nodes, that is, of minimax binary trees with labels in
`Fin n`, every label being used exactly once. The left son is different from the right son. -/
noncomputable def a (n : ℕ) : ℕ :=
  {t : BinaryTree (Fin n) | (∀ i, (labels t).count i = 1) ∧ IsMinimax t}.ncard

/-- The list `L` is an *ordered partition of `s` into odd parts*: its members have odd size (in
particular they are nonempty), are pairwise disjoint and have union `s`. -/
def IsOddOrderedPartition {α : Type*} (s : Finset α) (L : List (Finset α)) : Prop :=
  (∀ B ∈ L, Odd #B) ∧ L.Pairwise Disjoint ∧ ∀ i, i ∈ s ↔ ∃ B ∈ L, i ∈ B

/-- The number of ordered partitions of `Fin n` into odd parts (A006154). -/
noncomputable def b (n : ℕ) : ℕ :=
  {L : List (Finset (Fin n)) | IsOddOrderedPartition univ L}.ncard

/-- The formal power series $\sinh x = (e^x - e^{-x}) / 2$. -/
noncomputable def sinh : ℚ⟦X⟧ := C (1 / 2) * (exp ℚ - rescale (-1) (exp ℚ))

set_option smartUnfolding false in
/-- The definition of `a` agrees with that of the library, by unfolding: `labels` and `IsMinimax`
are structural recursions with the same bodies in both places. -/
theorem a_eq : a = StephanMinimax.a :=
  rfl

/-- The terms of A080795 with index at most $6$. -/
theorem a_initial_values :
    a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 20 ∧ a 4 = 128 ∧ a 5 = 1024 ∧ a 6 = 9856 :=
  a_eq ▸ StephanMinimax.a_initial_values

/-- The terms of A006154 with index at most $6$. -/
theorem b_initial_values :
    b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 2 ∧ b 3 = 7 ∧ b 4 = 32 ∧ b 5 = 181 ∧ b 6 = 1232 :=
  StephanMinimax.b_initial_values

/-- $a(n+1) = 2 \sum_{k=0}^{n} \binom{n}{k} a(k) a(n-k) - 0^n$ (OEIS A080795): the label of the root
of a minimax tree is the minimum or the maximum of its labels. -/
theorem a_succ (n : ℕ) :
    a (n + 1) = 2 * ∑ k ∈ range (n + 1), n.choose k * a k * a (n - k) - 0 ^ n :=
  a_eq ▸ StephanMinimax.a_succ n

/-- $b(n+1) = \sum_{k \text{ odd}} \binom{n+1}{k} b(n+1-k)$ (OEIS A006154): $k$ is the size of the
first part. -/
theorem b_succ (n : ℕ) :
    b (n + 1) = ∑ k ∈ range (n + 2) with Odd k, (n + 1).choose k * b (n + 1 - k) :=
  StephanMinimax.b_succ n

/-- The exponential generating function of A006154 is $1 / (1 - \sinh x)$ (OEIS A006154). -/
theorem b_egf : PowerSeries.mk (fun n ↦ (b n : ℚ) / n !) = (1 - sinh)⁻¹ :=
  StephanMinimax.b_egf

/--
"a(2*n) = 2^n * A006154(2*n), n>0 (conjectured)."
- Ralf Stephan, Apr 29 2004

The number of minimax trees on $2n$ nodes is $2^n$ times the number of ordered partitions of a
$2n$-set into odd parts. This is Conjecture 85 of [St04], which writes "$n$ nodes" for $2n$ nodes.
For $n = 0$ both sides are $1$.
-/
theorem conjecture (n : ℕ) : a (2 * n) = 2 ^ n * b (2 * n) :=
  a_eq ▸ StephanMinimax.a_two_mul n

/--
The conjecture in terms of generating functions, as in [St04]: the number of minimax trees on $2n$
nodes is $2^n \left[\frac{x^{2n}}{(2n)!}\right] \frac{1}{1 - \sinh x}$.
-/
theorem conjecture.variants.egf (n : ℕ) :
    (a (2 * n) : ℚ) = 2 ^ n * ((2 * n)! * coeff (2 * n) (1 - sinh)⁻¹) :=
  a_eq ▸ StephanMinimax.a_two_mul_eq_coeff n

end OeisA80795
