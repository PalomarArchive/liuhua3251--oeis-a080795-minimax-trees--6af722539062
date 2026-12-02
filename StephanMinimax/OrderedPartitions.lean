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
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Set.Card

/-!
# Ordered partitions into odd parts

`StephanMinimax.b n` is the number of ordered partitions of `Fin n` into odd parts (OEIS A006154),
that is, of lists of pairwise disjoint sets of odd size with union `Fin n`. It has the same body as
`OeisA80795.b` in `Challenge.lean`.

* `oddPartitions k s` is an explicit finite set. By `mem_oddPartitions`, for `#s ≤ k` it consists of
  the ordered partitions of `s` into odd parts, so `b n = #(oddPartitions k univ)` for `n ≤ k`
  (`b_eq_card`).
* Removing the first block gives the recurrence
  `b (n + 1) = ∑ k ∈ range (n + 2) with Odd k, (n + 1).choose k * b (n + 1 - k)` (`b_succ`).
-/

@[expose] public section

namespace StephanMinimax

open Finset

/-! ### Definitions -/

/-- The list `L` is an *ordered partition of `s` into odd parts*: its members have odd size (in
particular they are nonempty), are pairwise disjoint and have union `s`. -/
def IsOddOrderedPartition {α : Type*} (s : Finset α) (L : List (Finset α)) : Prop :=
  (∀ B ∈ L, Odd #B) ∧ L.Pairwise Disjoint ∧ ∀ i, i ∈ s ↔ ∃ B ∈ L, i ∈ B

/-- The number of ordered partitions of `Fin n` into odd parts. -/
noncomputable def b (n : ℕ) : ℕ :=
  {L : List (Finset (Fin n)) | IsOddOrderedPartition univ L}.ncard

/-! ### The ordered partitions of a given set -/

section enumeration

variable {α : Type*}

theorem isOddOrderedPartition_nil {s : Finset α} : IsOddOrderedPartition s [] ↔ s = ∅ := by
  simp [IsOddOrderedPartition, eq_empty_iff_forall_notMem]

theorem isOddOrderedPartition_empty {L : List (Finset α)} :
    IsOddOrderedPartition ∅ L ↔ L = [] := by
  refine ⟨fun ⟨ho, _, hc⟩ ↦ List.eq_nil_iff_forall_not_mem.2 fun B hB ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := card_pos.1 (ho B hB).pos
    exact notMem_empty i ((hc i).2 ⟨B, hB, hi⟩)
  · rintro rfl
    exact isOddOrderedPartition_nil.2 rfl

variable [DecidableEq α]

/-- The first block `B` of an ordered partition of `s` is a subset of `s` of odd size, and the other
blocks form an ordered partition of `s \ B`. -/
theorem isOddOrderedPartition_cons {s B : Finset α} {L : List (Finset α)} :
    IsOddOrderedPartition s (B :: L) ↔ B ⊆ s ∧ Odd #B ∧ IsOddOrderedPartition (s \ B) L := by
  simp only [IsOddOrderedPartition, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp,
    List.pairwise_cons, mem_sdiff]
  constructor
  · rintro ⟨⟨ho, h1⟩, ⟨hd, h2⟩, h3⟩
    refine ⟨fun i hi ↦ (h3 i).2 (.inl hi), ho, h1, h2, fun i ↦ ?_⟩
    rw [h3 i]
    constructor
    · rintro ⟨hi | hi, hB⟩
      · exact absurd hi hB
      · exact hi
    · rintro ⟨C, hC, hi⟩
      exact ⟨.inr ⟨C, hC, hi⟩, fun hB ↦ disjoint_left.1 (hd C hC) hB hi⟩
  · rintro ⟨hB, ho, h1, h2, h3⟩
    refine ⟨⟨ho, h1⟩, ⟨fun C hC ↦ disjoint_left.2 fun i hi hi' ↦ ?_, h2⟩, fun i ↦ ?_⟩
    · exact ((h3 i).2 ⟨C, hC, hi'⟩).2 hi
    · rw [← h3 i]
      by_cases hi : i ∈ B
      · simp [hi, hB hi]
      · simp [hi]

/-- The ordered partitions of `s` into odd parts, for `#s ≤ k` (see `mem_oddPartitions`). -/
def oddPartitions : ℕ → Finset α → Finset (List (Finset α))
  | 0, _ => {[]}
  | k + 1, s =>
    if s = ∅ then {[]} else
      {B ∈ s.powerset | Odd #B}.biUnion fun B ↦ (oddPartitions k (s \ B)).image (List.cons B)

theorem card_sdiff_lt_of_odd {s B : Finset α} (hB : B ⊆ s) (ho : Odd #B) : #(s \ B) < #s :=
  card_lt_card (sdiff_ssubset hB (card_pos.1 ho.pos))

/-- For `#s ≤ k`, `oddPartitions k s` is the set of the ordered partitions of `s` into odd parts. -/
theorem mem_oddPartitions {k : ℕ} {s : Finset α} (hs : #s ≤ k) {L : List (Finset α)} :
    L ∈ oddPartitions k s ↔ IsOddOrderedPartition s L := by
  induction k generalizing s L with
  | zero =>
    obtain rfl : s = ∅ := by simpa using hs
    rw [isOddOrderedPartition_empty, oddPartitions, mem_singleton]
  | succ k ih =>
    by_cases h0 : s = ∅
    · subst h0
      rw [isOddOrderedPartition_empty]
      simp [oddPartitions]
    have hk : ∀ B ⊆ s, Odd #B → #(s \ B) ≤ k := fun B hB ho ↦
      Nat.le_of_lt_succ ((card_sdiff_lt_of_odd hB ho).trans_le hs)
    simp only [oddPartitions, h0, ↓reduceIte, mem_biUnion, mem_filter, mem_powerset, mem_image]
    cases L with
    | nil => simp [isOddOrderedPartition_nil, h0]
    | cons B L =>
      simp only [isOddOrderedPartition_cons, List.cons.injEq]
      constructor
      · rintro ⟨B, ⟨hB, ho⟩, L, hL, rfl, rfl⟩
        exact ⟨hB, ho, (ih (hk B hB ho)).1 hL⟩
      · rintro ⟨hB, ho, hL⟩
        exact ⟨B, ⟨hB, ho⟩, L, (ih (hk B hB ho)).2 hL, rfl, rfl⟩

end enumeration

/-- The number of ordered partitions of `Fin n` into odd parts, as the cardinality of an explicit
finite set. -/
theorem b_eq_card {n k : ℕ} (h : n ≤ k) : b n = #(oddPartitions k (univ : Finset (Fin n))) := by
  rw [b, ← Set.ncard_coe_finset]
  congr 1
  ext L
  rw [mem_coe, mem_oddPartitions ((card_fin n).trans_le h)]
  rfl

/-! ### The recurrence -/

/-- An ordered partition into odd parts is given by its first block and by the ordered partition of
the rest. If the number of ordered partitions of `u` into odd parts is `f #u` for the sets `u` with
at most `k` elements, this counts those of a set with `n + 1 ≤ k + 1` elements. -/
theorem card_oddPartitions_succ {α : Type*} [DecidableEq α] {k n : ℕ} {s : Finset α}
    (hs : #s = n + 1) (hn : n ≤ k) {f : ℕ → ℕ}
    (hf : ∀ u : Finset α, #u ≤ k → #(oddPartitions k u) = f #u) :
    #(oddPartitions (k + 1) s) =
      ∑ j ∈ range (n + 2) with Odd j, (n + 1).choose j * f (n + 1 - j) := by
  have h0 : s ≠ ∅ := by
    rintro rfl
    simp at hs
  simp only [oddPartitions, h0, ↓reduceIte]
  rw [card_biUnion]
  · calc ∑ B ∈ s.powerset with Odd #B, #((oddPartitions k (s \ B)).image (List.cons B))
        = ∑ B ∈ s.powerset with Odd #B, f (#s - #B) := by
          refine sum_congr rfl fun B hB ↦ ?_
          rw [mem_filter, mem_powerset] at hB
          rw [card_image_of_injective _ List.cons_injective, hf, card_sdiff_of_subset hB.1]
          exact Nat.le_of_lt_succ ((card_sdiff_lt_of_odd hB.1 hB.2).trans_le (by omega))
      _ = _ := by
          rw [sum_filter, sum_powerset_apply_card (fun j ↦ if Odd j then f (#s - j) else 0), hs,
            sum_filter]
          simp only [nsmul_eq_mul, Nat.cast_id, mul_ite, mul_zero]
  · intro B _ C _ hBC
    refine disjoint_left.2 fun L hL hL' ↦ hBC ?_
    obtain ⟨_, _, rfl⟩ := mem_image.1 hL
    obtain ⟨_, _, h⟩ := mem_image.1 hL'
    exact (List.cons.inj h).1.symm

theorem b_zero : b 0 = 1 := by
  rw [b_eq_card le_rfl]
  rfl

/-- The number of ordered partitions of `s` into odd parts only depends on the number of elements
of `s`. -/
theorem card_oddPartitions (k : ℕ) {α : Type} [DecidableEq α] (s : Finset α) (hs : #s ≤ k) :
    #(oddPartitions k s) = b #s := by
  induction k generalizing α with
  | zero =>
    obtain rfl : s = ∅ := by simpa using hs
    rw [card_empty, b_zero]
    rfl
  | succ k ih =>
    rcases h : #s with _ | n
    · obtain rfl : s = ∅ := by simpa using h
      rw [b_zero]
      rfl
    · rw [b_eq_card (h ▸ hs), card_oddPartitions_succ h (by omega) ih,
        card_oddPartitions_succ (card_fin _) (by omega) ih]

/-- The recurrence of A006154: `k` is the size of the first block. -/
theorem b_succ (n : ℕ) :
    b (n + 1) = ∑ k ∈ range (n + 2) with Odd k, (n + 1).choose k * b (n + 1 - k) := by
  rw [b_eq_card le_rfl, card_oddPartitions_succ (card_fin _) le_rfl (card_oddPartitions n)]

end StephanMinimax
