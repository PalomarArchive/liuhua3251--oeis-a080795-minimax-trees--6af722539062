# OEIS A080795 in Lean 4: Stephan's identity for minimax trees

A complete Lean 4 / Mathlib formalization, with no `sorry` and only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`, of **Conjecture 85** of Ralf Stephan's list
[*Prove or disprove. 100 conjectures from the OEIS*](https://arxiv.org/abs/math/0409509) (2004):

> `a(2n) = 2ⁿ b(2n)`,

where `a(n)` is the number of minimax trees on `n` nodes
([OEIS A080795](https://oeis.org/A080795)) and `b(n)` the number of ordered partitions of an
`n`-set into odd parts ([OEIS A006154](https://oeis.org/A006154)). Both sequences are defined by
the objects that they count; their recurrences and generating functions are theorems. The
repository is prepared for the [Palomar Registry](https://palomar-registry.org/).

As of December 2026 the identity is still listed as a conjecture in Stephan (2004) and in OEIS
A080795 (entry last modified on May 30 2026). Two public Lean developments of November 2026 prove it
for sequences given by recurrences or by generating functions; see [Prior work](#prior-work).

## Statement

```lean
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

noncomputable def a (n : ℕ) : ℕ :=
  {t : BinaryTree (Fin n) | (∀ i, (labels t).count i = 1) ∧ IsMinimax t}.ncard

/-- The list `L` is an *ordered partition of `s` into odd parts*: its members have odd size (in
particular they are nonempty), are pairwise disjoint and have union `s`. -/
def IsOddOrderedPartition {α : Type*} (s : Finset α) (L : List (Finset α)) : Prop :=
  (∀ B ∈ L, Odd #B) ∧ L.Pairwise Disjoint ∧ ∀ i, i ∈ s ↔ ∃ B ∈ L, i ∈ B

noncomputable def b (n : ℕ) : ℕ :=
  {L : List (Finset (Fin n)) | IsOddOrderedPartition univ L}.ncard

noncomputable def sinh : ℚ⟦X⟧ := C (1 / 2) * (exp ℚ - rescale (-1) (exp ℚ))
```

`BinaryTree` is Mathlib's type of binary trees (`nil` or `node x l r`), so the left son of a node
is different from its right son, as in the OEIS entry. The minimax trees are those of
[Foata and Han (2001)](https://doi.org/10.1006/aama.2001.0740); Hetyei and Reiner use the word for a
smaller class.

| Lean declaration (in `Challenge.lean`) | Statement |
| --- | --- |
| `OeisA80795.conjecture` | `a (2 * n) = 2 ^ n * b (2 * n)` |
| `OeisA80795.conjecture.variants.egf` | `(a (2 * n) : ℚ) = 2 ^ n * ((2 * n)! * coeff (2 * n) (1 - sinh)⁻¹)` |
| `OeisA80795.a_succ` | `a (n + 1) = 2 * ∑ k ∈ range (n + 1), n.choose k * a k * a (n - k) - 0 ^ n` |
| `OeisA80795.b_succ` | `b (n + 1) = ∑ k ∈ range (n + 2) with Odd k, (n + 1).choose k * b (n + 1 - k)` |
| `OeisA80795.b_egf` | `PowerSeries.mk (fun n ↦ (b n : ℚ) / n !) = (1 - sinh)⁻¹` |
| `OeisA80795.a_initial_values` | `a 0, …, a 6` are `1, 1, 4, 20, 128, 1024, 9856` |
| `OeisA80795.b_initial_values` | `b 0, …, b 6` are `1, 1, 2, 7, 32, 181, 1232` |

`conjecture` holds for every `n`; the OEIS states the formula for `n > 0`, and for `n = 0` both
sides are `1`. Stephan's paper writes "n nodes" for `2n` nodes. The definitions, `conjecture` and
`conjecture.variants.egf` are the same as in the file `FormalConjectures/OEIS/80795.lean` prepared
for [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(issue [#1473](https://github.com/google-deepmind/formal-conjectures/issues/1473)), on branch
`oeis-80795` of `liuhua3251/formal-conjectures` (commit `8e11876c`).

## Proof outline

**1. Minimax trees** (`StephanMinimax/Trees.lean`). `minimaxTrees k s` is an explicit finite set;
for `#s ≤ k` it consists of the minimax trees with set of labels `s` (`mem_minimaxTrees`). The root
of a tree with at least two nodes is the minimum or the maximum of `s`, two choices; the other
labels are shared between the left and the right subtree. Their number depends only on `#s`
(`card_minimaxTrees`), which gives the recurrence `a_succ`.

**2. Ordered partitions** (`StephanMinimax/OrderedPartitions.lean`). In the same way, removing the
first part of an ordered partition into odd parts gives the recurrence `b_succ`.

**3. Generating functions** (`StephanMinimax/Egf.lean`, `StephanMinimax/Identity.lean`). Everything
takes place in `ℚ⟦X⟧`, with the rational series

> `ch_q = Σ qᵏ x²ᵏ/(2k)!` and `sh_q = Σ qᵏ x²ᵏ⁺¹/(2k+1)!`

(that is, `cosh(√q x)` and `sinh(√q x)/√q`), which satisfy `ch_q' = q sh_q`, `sh_q' = ch_q` and
`ch_q² = 1 + q sh_q²`. Let `A` and `B` be the exponential generating functions of `a` and `b`.

* `A' = 2A² − 1` and `A(0) = 1`. The series `Q = A (3 − ch₈) − 2 (1 + sh₈)` satisfies
  `(3 − ch₈) Q' = (2A (3 − ch₈) + 4 − 4 sh₈) Q` and `Q(0) = 0`, so `Q = 0`. Adding the image under
  `x ↦ −x` gives `(A(x) + A(−x)) (3 − ch₈) = 4`.
* `B (1 − sinh x) = 1`. With `2 sinh² x = cosh 2x − 1 = ch₄ − 1` this gives
  `(B(x) + B(−x)) (3 − ch₄) = 4`.
* Let `T` multiply the coefficient of `xᵐ` by `2^⌊m/2⌋`. It is multiplicative as soon as one factor
  is even (`twist_mul`) and turns `ch₄` into `ch₈`, so `T(B(x) + B(−x)) (3 − ch₈) = 4`. Hence
  `A(x) + A(−x) = T(B(x) + B(−x))`, and the coefficient of `x²ⁿ` is `a(2n) = 2ⁿ b(2n)`.

## First terms

`StephanMinimax/Values.lean` checks the definitions against the OEIS data. For `n ≤ 4` the sets
`minimaxTrees n univ` and `oddPartitions n univ` are evaluated in the kernel (`decide +kernel`, up to
128 trees and 32 partitions), without the recurrences; the next two terms come from the
recurrences. `scripts/enumerate_terms.py` lists the trees for `n ≤ 6` and the partitions for `n ≤ 7`
independently of Lean.

One run of `lake comparator` (export of `Challenge` and `Solution`, then the kernels) on an 8 GB
Apple Silicon Mac:

| Kernels | CPU time (user) | Wall clock | Peak memory |
| --- | ---: | ---: | ---: |
| Lean | 16.8 s | 98 s | 1.52 GB |
| NanoDa, Lean | 22.0 s | 126 s | 1.47 GB |
| con-ron (11,939 declarations), Lean | 36.0 s | 113 s | 1.42 GB |

Most of the wall clock time is paging; about 5 GB were in swap.

## Layout

| File | Lines | Content |
| --- | ---: | --- |
| `Challenge.lean` | 133 | the six definitions and the seven statements, with `sorry` (statement of record for Comparator) |
| `Solution.lean` | 124 | the same definitions and statements, proved from the library |
| `StephanMinimax.lean` | 35 | root module of the library |
| `StephanMinimax/Trees.lean` | 263 | explicit set of the minimax trees, recurrence of `a` |
| `StephanMinimax/OrderedPartitions.lean` | 200 | explicit set of the ordered partitions into odd parts, recurrence of `b` |
| `StephanMinimax/Egf.lean` | 267 | exponential generating functions over `ℚ`, the series `ch_q` and `sh_q`, the operator `T` |
| `StephanMinimax/Identity.lean` | 166 | the two generating functions and the comparison of their even parts |
| `StephanMinimax/Values.lean` | 92 | first terms |
| `scripts/enumerate_terms.py` | | listing of the trees and partitions in Python |
| `comparator.json` | | the declarations and axioms that Comparator checks |
| `formalization.yaml` | | Palomar metadata (sources, scope, automation, review) |

## Verification

All checks were run locally on Lean / Mathlib `v4.36.0`:

- `palomar-kit check --full --no-sandbox` passes 11/11. This covers the static checks, a serial
  `lake build --wfail` of all 8 modules, `pp.all` identity of the six definitions and the seven
  theorem types between `Challenge` and `Solution`, an axiom audit (only `propext`,
  `Classical.choice` and `Quot.sound`), and `lake comparator`, accepted by the Lean, NanoDa and
  con-ron kernels. CI runs the comparator in a bubblewrap sandbox.
- **`type_of%` transfer to formal-conjectures.** The library was recompiled inside
  formal-conjectures (Lean / Mathlib `v4.33.1`, without warnings from the library) against the two
  `sorry` declarations of branch `oeis-80795` (commit `8e11876c`). Both transfers hold with
  `[propext, Classical.choice, Quot.sound]`:

  ```lean
  set_option smartUnfolding false in
  theorem a_eq : OeisA80795.a = StephanMinimax.a := rfl

  theorem conjecture : type_of% @OeisA80795.conjecture :=
    fun n ↦ a_eq ▸ StephanMinimax.a_two_mul n

  theorem egf : type_of% @OeisA80795.conjecture.variants.egf :=
    fun n ↦ a_eq ▸ StephanMinimax.a_two_mul_eq_coeff n
  ```

  The two copies of `a` have the same body. `labels` and `IsMinimax` are structural recursions, and
  smart unfolding does not unfold a structural recursion on a variable, so `rfl` needs the option.
  `Solution.lean` uses the same bridge.

## Check locally

```bash
palomar-kit check --full
```

Or, with Lake only (one Lean process at a time on small machines):

```bash
lake build --wfail
```

## Submit

Push, wait for the `CI` and `Palomar preflight` workflows to pass, then submit at
<https://submit.palomar-registry.org/>.

## Prior work

The Palomar Registry has no entry for A080795 or A006154, and the author's
[status page](http://www.ark.in-berlin.de/conj.txt) for the list (last changed on 2005-10-25) leaves
number 85 blank. A prior-work search (Palomar Registry, formal-conjectures pull requests and
issues, aggregators, GitHub code search and the literature) found no published proof and two public
Lean developments:

- [Kazeshima/solved-problems](https://github.com/Kazeshima/solved-problems/tree/d3e9e4dba628c4f36e0c03dbfed30fa151199524/problems/stephan-oeis-conjectures)
  (committed 2026-11-26): a written proof and a Lean 4.19.0 proof for the sequences defined by the
  recurrences of the OEIS entries, with power series over `ℝ` and `√2`. Its README says that trees
  and set partitions are not formalized and that the proof has not been peer reviewed. Its
  generating-function argument also uses uniqueness for a linear differential equation and compares
  even parts, both equal to `4/(3 − cosh(2√2 x))`.
- [open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/7c80b498a51eb13311d72df21992d603934d8e63/proofs/oeis-a080795.lean)
  (committed 2026-11-29, credited to @rgoldman73-dev): a Lean proof for the sequences defined by
  their published exponential generating functions over `ℝ`. The statement file says that labeled
  trees and ordered set partitions are not defined or counted.

Both were found before this library was written. No code was taken from them. See
`related_formalizations` in `formalization.yaml`.

## AI assistance

This formalization was written with Claude Code (model `claude-opus-5-5`) acting as a coding agent
under the direction of the maintainer. The workflow is described in `formalization.yaml`
(`automation`).

## Licence

Apache-2.0.

## 中文简介

本仓库在 Lean 4 / Mathlib（v4.36.0）中完整证明了 Ralf Stephan 2004 年《Prove or disprove. 100 conjectures from the OEIS》的第 85 号猜想：2n 个结点的极小极大树个数 a(2n)（OEIS A080795）等于 2ⁿ 乘以 2n 元集合的奇分块有序划分个数 b(2n)（OEIS A006154）。全文不含 `sorry`，只用三条标准公理。截至 2026 年 12 月，Stephan (2004) 与 OEIS A080795 仍把它列为 conjectured。

两个数列都按所计数的对象定义：

- a(n) 数的是以 `Fin n` 为标号的二叉树（Mathlib 的 `BinaryTree`，`nil | node x l r`，区分左右儿子），每个标号恰用一次，且每个结点的标号是其子树全部标号的最小值或最大值；
- b(n) 数的是由奇数元集合组成、两两不交、并集为 `Fin n` 的列表。

证明思路：

1. **树**（`Trees.lean`）：根的标号是全部标号的最小值或最大值，去掉根后把其余标号分给左右子树，得 a(n+1) = 2 Σ C(n,k) a(k) a(n−k) − 0ⁿ。
2. **有序划分**（`OrderedPartitions.lean`）：去掉第一块，得 b(n+1) = Σ_{k 为奇数} C(n+1,k) b(n+1−k)。
3. **生成函数**（`Egf.lean`、`Identity.lean`）：全程在 ℚ⟦X⟧ 中计算，不用 √2。A' = 2A² − 1 与线性微分方程解的唯一性给出 A (3 − ch₈) = 2 (1 + sh₈)，于是 (A(x) + A(−x))(3 − ch₈) = 4；B (1 − sinh x) = 1 给出 (B(x) + B(−x))(3 − ch₄) = 4。把 xᵐ 的系数乘以 2^⌊m/2⌋ 后第二式变成第一式，比较 x²ⁿ 的系数即得结论。

n ≤ 4 的项（1, 1, 4, 20, 128 与 1, 1, 2, 7, 32）由内核枚举树和划分得到，不经过递推式；`scripts/enumerate_terms.py` 另用 Python 列举到 n = 6 与 n = 7。

在 8 GB 内存的 Apple Silicon Mac 上单跑一次 `lake comparator`（导出 Challenge 与 Solution，再过内核）：只用 Lean 内核时 CPU 16.8 秒，加 NanoDa 为 22.0 秒，加 con-ron 为 36.0 秒，峰值内存 1.4–1.5 GB；实际用时 98–126 秒，大部分花在换页上（当时交换区已用约 5 GB）。

本地 `palomar-kit check --full --no-sandbox` 11/11 全部通过；在 formal-conjectures（v4.33.1）里做的 `type_of%` 跨版本验证两条全部通过。

**已有工作**：Palomar 注册表没有这两个数列的条目，也没有找到发表过的证明。2026 年 11 月有两份公开的 Lean 工作先于本仓库：Kazeshima/solved-problems（11-26，按 OEIS 递推式定义数列，附文字证明，README 注明未经同行评审）和 open-math-agents（11-29，按已发表的指数生成函数定义数列）。两份都没有形式化树和集合划分。它们在动笔之前的查重中已经看到，代码没有使用，详见 `formalization.yaml` 的 `related_formalizations`。
