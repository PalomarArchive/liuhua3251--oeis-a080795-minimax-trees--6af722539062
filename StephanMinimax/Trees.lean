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

public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Tree.Basic

/-!
# Minimax trees

A minimax tree on `n` nodes is a rooted binary tree, in which the left son is different from the
right son, whose nodes are labelled bijectively by `Fin n` in such a way that the label of every
node is the minimum or the maximum of the labels in the subtree rooted at it. The number of these
trees is `StephanMinimax.a n` (OEIS A080795), with the same body as `OeisA80795.a` in
`Challenge.lean`.

* `minimaxTrees k s` is an explicit finite set. By `mem_minimaxTrees`, for `#s ≤ k` it consists of
  the minimax trees whose set of labels is `s`, so `a n = #(minimaxTrees k univ)` for `n ≤ k`
  (`a_eq_card`).
* Removing the root, whose label is the minimum or the maximum of all labels, gives the recurrence
  `a (n + 1) = 2 * ∑ k ∈ range (n + 1), n.choose k * a k * a (n - k) - 0 ^ n` (`a_succ`).
-/

@[expose] public section

namespace StephanMinimax

open Finset

/-! ### Definitions -/

/-- The labels of the nodes of a binary tree, from left to right. -/
def labels {α : Type*} : BinaryTree α → List α
  | .nil => []
  | .node x l r => labels l ++ x :: labels r

/-- A labelled binary tree is minimax if the label of every node is the minimum or the maximum of
the labels of the nodes in the subtree rooted at that node. -/
def IsMinimax {α : Type*} [LE α] : BinaryTree α → Prop
  | .nil => True
  | .node x l r =>
    ((∀ y ∈ labels (.node x l r), x ≤ y) ∨ ∀ y ∈ labels (.node x l r), y ≤ x) ∧
      IsMinimax l ∧ IsMinimax r

/-- The number of minimax trees on $n$ nodes: binary trees with labels in `Fin n`, every label being
used exactly once, that are minimax. -/
noncomputable def a (n : ℕ) : ℕ :=
  {t : BinaryTree (Fin n) | (∀ i, (labels t).count i = 1) ∧ IsMinimax t}.ncard

/-! ### The minimax trees with a given set of labels -/

theorem coe_labels_node {α : Type*} (x : α) (l r : BinaryTree α) :
    (labels (.node x l r) : Multiset α) = x ::ₘ (↑(labels l) + ↑(labels r)) := by
  rw [labels, Multiset.coe_add, Multiset.cons_coe, Multiset.coe_eq_coe]
  exact List.perm_middle

section enumeration

variable {α : Type*} [LinearOrder α]

/-- The minimax trees whose set of labels is `s`, for `#s ≤ k` (see `mem_minimaxTrees`). -/
def minimaxTrees : ℕ → Finset α → Finset (BinaryTree α)
  | 0, _ => {.nil}
  | k + 1, s =>
    if s = ∅ then {.nil} else
      {x ∈ s | (∀ y ∈ s, x ≤ y) ∨ ∀ y ∈ s, y ≤ x}.biUnion fun x ↦
        (s.erase x).powerset.biUnion fun u ↦
          image₂ (.node x) (minimaxTrees k u) (minimaxTrees k (s.erase x \ u))

/-- The labels of a tree are the elements of `s`, each used once, if and only if its root is an
element `x` of `s` and its two subtrees use the elements of `s.erase x`, each once. -/
theorem coe_labels_node_eq_val_iff {x : α} {l r : BinaryTree α} {s : Finset α} :
    (labels (.node x l r) : Multiset α) = s.val ↔
      x ∈ s ∧ ∃ u ⊆ s.erase x, (labels l : Multiset α) = u.val ∧
        (labels r : Multiset α) = (s.erase x \ u).val := by
  rw [coe_labels_node]
  constructor
  · intro h
    have hx : x ∈ s := by
      rw [← mem_val, ← h]
      exact Multiset.mem_cons_self ..
    have he : (↑(labels l) + ↑(labels r) : Multiset α) = (s.erase x).val := by
      rw [erase_val, ← h, Multiset.erase_cons_head]
    have hl : (labels l : Multiset α) ≤ (s.erase x).val := he ▸ Multiset.le_add_right _ _
    have hr : (s.erase x).val - labels l = labels r := by rw [← he, add_tsub_cancel_left]
    refine ⟨hx, ⟨labels l, Multiset.nodup_of_le hl (s.erase x).nodup⟩, val_le_iff.1 hl, rfl, ?_⟩
    rw [sdiff_val]
    exact hr.symm
  · rintro ⟨hx, u, hu, hl, hr⟩
    rw [hl, hr, sdiff_val, add_tsub_cancel_of_le (val_le_iff.2 hu), erase_val,
      Multiset.cons_erase hx]

theorem card_lt_of_subset_erase {s u : Finset α} {x : α} (hx : x ∈ s) (hu : u ⊆ s.erase x) :
    #u < #s :=
  (card_le_card hu).trans_lt (card_erase_lt_of_mem hx)

/-- For `#s ≤ k`, `minimaxTrees k s` is the set of the minimax trees whose labels are the elements
of `s`, each used once. -/
theorem mem_minimaxTrees {k : ℕ} {s : Finset α} (hs : #s ≤ k) {t : BinaryTree α} :
    t ∈ minimaxTrees k s ↔ (labels t : Multiset α) = s.val ∧ IsMinimax t := by
  induction k generalizing s t with
  | zero =>
    obtain rfl : s = ∅ := by simpa using hs
    cases t <;> simp [minimaxTrees, labels, IsMinimax]
  | succ k ih =>
    by_cases h0 : s = ∅
    · subst h0
      cases t <;> simp [minimaxTrees, labels, IsMinimax]
    cases t with
    | nil => simp [minimaxTrees, h0, labels, eq_comm (a := (0 : Multiset α))]
    | node x l r =>
      have hk : ∀ u ⊆ s.erase x, x ∈ s → #u ≤ k := fun u hu hx ↦
        Nat.le_of_lt_succ ((card_lt_of_subset_erase hx hu).trans_le hs)
      have key : (labels (.node x l r) : Multiset α) = s.val →
          ∀ y, y ∈ labels (.node x l r) ↔ y ∈ s := fun h y ↦ by
        rw [← Multiset.mem_coe, h, mem_val]
      simp only [minimaxTrees, h0, ↓reduceIte, mem_biUnion, mem_filter, mem_powerset, mem_image₂,
        BinaryTree.node.injEq]
      constructor
      · rintro ⟨x, ⟨hx, hm⟩, u, hu, l, hl, r, hr, rfl, rfl, rfl⟩
        rw [ih (hk u hu hx)] at hl
        rw [ih (hk _ sdiff_subset hx)] at hr
        have h := coe_labels_node_eq_val_iff.2 ⟨hx, u, hu, hl.1, hr.1⟩
        exact ⟨h, by simpa only [key h] using hm, hl.2, hr.2⟩
      · rintro ⟨h, hm, hl, hr⟩
        obtain ⟨hx, u, hu, hul, hur⟩ := coe_labels_node_eq_val_iff.1 h
        exact ⟨x, ⟨hx, by simpa only [key h] using hm⟩, u, hu, l, (ih (hk u hu hx)).2 ⟨hul, hl⟩,
          r, (ih (hk _ sdiff_subset hx)).2 ⟨hur, hr⟩, rfl, rfl, rfl⟩

end enumeration

/-- The number of minimax trees on `n` nodes, as the cardinality of an explicit finite set. -/
theorem a_eq_card {n k : ℕ} (h : n ≤ k) : a n = #(minimaxTrees k (univ : Finset (Fin n))) := by
  rw [a, ← Set.ncard_coe_finset]
  congr 1
  ext t
  rw [mem_coe, mem_minimaxTrees ((card_fin n).trans_le h)]
  exact and_congr_left fun _ ↦ by simp [Multiset.ext, Multiset.count_univ]

/-! ### The recurrence -/

section counting

variable {α : Type*} [LinearOrder α]

/-- A nonempty finite set has one or two elements that are its minimum or its maximum. -/
theorem card_minmax {s : Finset α} {n : ℕ} (hs : #s = n + 1) :
    #{x ∈ s | (∀ y ∈ s, x ≤ y) ∨ ∀ y ∈ s, y ≤ x} = if n = 0 then 1 else 2 := by
  have hne : s.Nonempty := card_pos.1 (by omega)
  have h : {x ∈ s | (∀ y ∈ s, x ≤ y) ∨ ∀ y ∈ s, y ≤ x} = {s.min' hne, s.max' hne} := by
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, h | h⟩
      · exact .inl (le_antisymm (h _ (min'_mem ..)) (min'_le _ _ hx))
      · exact .inr (le_antisymm (le_max' _ _ hx) (h _ (max'_mem ..)))
    · rintro (rfl | rfl)
      · exact ⟨min'_mem .., .inl fun y hy ↦ min'_le _ _ hy⟩
      · exact ⟨max'_mem .., .inr fun y hy ↦ le_max' _ _ hy⟩
  rw [h]
  split_ifs with hn
  · obtain ⟨x, rfl⟩ := card_eq_one.1 (hs.trans (by rw [hn]))
    simp
  · exact card_pair (min'_lt_max'_of_card s (by omega)).ne

/-- A minimax tree is given by its root and by the two subtrees of the root. If the number of
minimax trees with label set `u` is `f #u` for the sets `u` with at most `k` elements, this counts
the minimax trees whose label set has `n + 1 ≤ k + 1` elements. -/
theorem card_minimaxTrees_succ {k n : ℕ} {s : Finset α} (hs : #s = n + 1) (hn : n ≤ k)
    {f : ℕ → ℕ} (hf : ∀ u : Finset α, #u ≤ k → #(minimaxTrees k u) = f #u) :
    #(minimaxTrees (k + 1) s) =
      (if n = 0 then 1 else 2) * ∑ j ∈ range (n + 1), n.choose j * (f j * f (n - j)) := by
  have h0 : s ≠ ∅ := by
    rintro rfl
    simp at hs
  have he : ∀ x ∈ s, #(s.erase x) = n := fun x hx ↦ by
    rw [card_erase_of_mem hx, hs, Nat.add_sub_cancel]
  have hk : ∀ x ∈ s, ∀ u ⊆ s.erase x, #u ≤ k := fun x hx u hu ↦
    (card_le_card hu).trans ((he x hx).le.trans hn)
  simp only [minimaxTrees, h0, ↓reduceIte]
  rw [card_biUnion, ← card_minmax hs, card_eq_sum_ones, sum_mul]
  · refine sum_congr rfl fun x hx ↦ ?_
    have hx := (mem_filter.1 hx).1
    rw [one_mul, card_biUnion]
    · calc ∑ u ∈ (s.erase x).powerset,
            #(image₂ (BinaryTree.node x) (minimaxTrees k u) (minimaxTrees k (s.erase x \ u)))
          = ∑ u ∈ (s.erase x).powerset, f #u * f (#(s.erase x) - #u) := by
            refine sum_congr rfl fun u hu ↦ ?_
            rw [mem_powerset] at hu
            rw [card_image₂ (fun _ _ _ _ h ↦ by simpa using h), hf u (hk x hx u hu),
              hf _ (hk x hx _ sdiff_subset), card_sdiff_of_subset hu]
        _ = _ := by
            rw [sum_powerset_apply_card (fun j ↦ f j * f (#(s.erase x) - j)), he x hx]
            simp only [nsmul_eq_mul, Nat.cast_id]
    · intro u hu v hv huv
      rw [mem_coe, mem_powerset] at hu hv
      refine disjoint_left.2 fun t ht ht' ↦ huv (val_injective ?_)
      obtain ⟨l, hl, r, -, rfl⟩ := mem_image₂.1 ht
      obtain ⟨l', hl', r', -, h⟩ := mem_image₂.1 ht'
      obtain ⟨-, rfl, -⟩ := BinaryTree.node.inj h
      rw [← ((mem_minimaxTrees (hk x hx u hu)).1 hl).1,
        ← ((mem_minimaxTrees (hk x hx v hv)).1 hl').1]
  · intro x _ y _ hxy
    refine disjoint_left.2 fun t ht ht' ↦ hxy ?_
    simp only [mem_biUnion, mem_image₂] at ht ht'
    obtain ⟨_, _, l, _, r, _, rfl⟩ := ht
    obtain ⟨_, _, l', _, r', _, h⟩ := ht'
    exact (BinaryTree.node.inj h).1.symm

end counting

theorem a_zero : a 0 = 1 := by
  rw [a_eq_card le_rfl]
  rfl

/-- The number of minimax trees with label set `s` only depends on the number of elements of `s`. -/
theorem card_minimaxTrees (k : ℕ) {α : Type} [LinearOrder α] (s : Finset α) (hs : #s ≤ k) :
    #(minimaxTrees k s) = a #s := by
  induction k generalizing α with
  | zero =>
    obtain rfl : s = ∅ := by simpa using hs
    rw [card_empty, a_zero]
    rfl
  | succ k ih =>
    rcases h : #s with _ | n
    · obtain rfl : s = ∅ := by simpa using h
      rw [a_zero]
      rfl
    · rw [a_eq_card (h ▸ hs), card_minimaxTrees_succ h (by omega) ih,
        card_minimaxTrees_succ (card_fin _) (by omega) ih]

/-- The recurrence of A080795, with the factor `2` (the root is the minimum or the maximum of the
labels) replaced by `1` when the tree has a single node. -/
theorem a_succ' (n : ℕ) :
    a (n + 1) =
      (if n = 0 then 1 else 2) * ∑ k ∈ range (n + 1), n.choose k * (a k * a (n - k)) := by
  rw [a_eq_card le_rfl, card_minimaxTrees_succ (card_fin _) le_rfl (card_minimaxTrees n)]

/-- The recurrence of A080795, as stated in the OEIS. -/
theorem a_succ (n : ℕ) :
    a (n + 1) = 2 * ∑ k ∈ range (n + 1), n.choose k * a k * a (n - k) - 0 ^ n := by
  rw [a_succ']
  rcases n with _ | n
  · simp [a_zero]
  · simp [mul_assoc]

end StephanMinimax
