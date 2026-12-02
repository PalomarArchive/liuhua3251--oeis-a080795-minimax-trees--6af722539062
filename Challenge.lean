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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Tree.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-!
# OEIS A080795: Stephan's identity for minimax trees (statement)

A minimax tree [FH01] is a rooted binary tree, in which the left son is different from the right
son, whose nodes are labelled bijectively by a finite totally ordered set, such that the label of
every node is the minimum or the maximum of the labels in the subtree rooted at that node.
[A080795](https://oeis.org/A080795) counts the minimax trees on $n$ nodes, and
[A006154](https://oeis.org/A006154) counts the ordered partitions of an $n$-set into odd parts. Both
sequences are defined here by the objects that they count. The theorems `a_initial_values` and
`b_initial_values` give their first terms, `a_succ`, `b_succ` and `b_egf` are formulas from the two
OEIS entries, and `conjecture` is Conjecture 85 of [St04].

The six definitions, `conjecture` and `conjecture.variants.egf` are the same as in the file
`FormalConjectures/OEIS/80795.lean` prepared for `google-deepmind/formal-conjectures` (issue #1473).

*References:*
- [A080795](https://oeis.org/A080795)
- [A006154](https://oeis.org/A006154)
- [FH01] D. Foata and G.-N. Han,
  [*Arbres minimax et polynômes d'André*](https://doi.org/10.1006/aama.2001.0740),
  Adv. in Appl. Math. 27 (2001), 367–389.
- [St04] R. Stephan,
  [*Prove or disprove. 100 conjectures from the OEIS*](https://arxiv.org/abs/math/0409509),
  arXiv:math/0409509 (2004).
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

/-- The terms of A080795 with index at most $6$. -/
theorem a_initial_values :
    a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 20 ∧ a 4 = 128 ∧ a 5 = 1024 ∧ a 6 = 9856 := by
  sorry

/-- The terms of A006154 with index at most $6$. -/
theorem b_initial_values :
    b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 2 ∧ b 3 = 7 ∧ b 4 = 32 ∧ b 5 = 181 ∧ b 6 = 1232 := by
  sorry

/-- $a(n+1) = 2 \sum_{k=0}^{n} \binom{n}{k} a(k) a(n-k) - 0^n$ (OEIS A080795): the label of the root
of a minimax tree is the minimum or the maximum of its labels. -/
theorem a_succ (n : ℕ) :
    a (n + 1) = 2 * ∑ k ∈ range (n + 1), n.choose k * a k * a (n - k) - 0 ^ n := by
  sorry

/-- $b(n+1) = \sum_{k \text{ odd}} \binom{n+1}{k} b(n+1-k)$ (OEIS A006154): $k$ is the size of the
first part. -/
theorem b_succ (n : ℕ) :
    b (n + 1) = ∑ k ∈ range (n + 2) with Odd k, (n + 1).choose k * b (n + 1 - k) := by
  sorry

/-- The exponential generating function of A006154 is $1 / (1 - \sinh x)$ (OEIS A006154). -/
theorem b_egf : PowerSeries.mk (fun n ↦ (b n : ℚ) / n !) = (1 - sinh)⁻¹ := by
  sorry

/--
"a(2*n) = 2^n * A006154(2*n), n>0 (conjectured)."
- Ralf Stephan, Apr 29 2004

The number of minimax trees on $2n$ nodes is $2^n$ times the number of ordered partitions of a
$2n$-set into odd parts. This is Conjecture 85 of [St04], which writes "$n$ nodes" for $2n$ nodes.
For $n = 0$ both sides are $1$.
-/
theorem conjecture (n : ℕ) : a (2 * n) = 2 ^ n * b (2 * n) := by
  sorry

/--
The conjecture in terms of generating functions, as in [St04]: the number of minimax trees on $2n$
nodes is $2^n \left[\frac{x^{2n}}{(2n)!}\right] \frac{1}{1 - \sinh x}$.
-/
theorem conjecture.variants.egf (n : ℕ) :
    (a (2 * n) : ℚ) = 2 ^ n * ((2 * n)! * coeff (2 * n) (1 - sinh)⁻¹) := by
  sorry

end OeisA80795
