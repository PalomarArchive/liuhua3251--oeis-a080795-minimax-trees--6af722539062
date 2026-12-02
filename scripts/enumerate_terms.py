#!/usr/bin/env python3
# Copyright 2026 liuhua.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Count minimax trees and ordered partitions into odd parts by listing them.

This is independent of the Lean library: it lists all labelled binary trees on n <= 6 nodes and all
ordered partitions of an n-set into odd parts (n <= 7), compares the counts with the data of OEIS
A080795 and A006154, and then checks a(2n) = 2^n b(2n) up to 2n = 80 with the two recurrences.
"""
from functools import lru_cache
from itertools import combinations, permutations
from math import comb

A080795 = [1, 1, 4, 20, 128, 1024, 9856]
A006154 = [1, 1, 2, 7, 32, 181, 1232, 9787]


@lru_cache(maxsize=None)
def shapes(n):
    """All binary trees with n nodes: None, or a pair (left, right)."""
    if n == 0:
        return (None,)
    return tuple((l, r) for k in range(n) for l in shapes(k) for r in shapes(n - 1 - k))


def size(shape):
    return 0 if shape is None else 1 + size(shape[0]) + size(shape[1])


def is_minimax(shape, word):
    """The tree whose labels, from left to right, are `word` is a minimax tree."""
    if shape is None:
        return True
    k = size(shape[0])
    return (word[k] in (min(word), max(word)) and is_minimax(shape[0], word[:k])
            and is_minimax(shape[1], word[k + 1:]))


def count_minimax_trees(n):
    return sum(is_minimax(s, w) for s in shapes(n) for w in permutations(range(n)))


def odd_ordered_partitions(rest):
    """All lists of disjoint subsets of odd size with union `rest`."""
    if not rest:
        yield []
    for k in range(1, len(rest) + 1, 2):
        for block in combinations(sorted(rest), k):
            for blocks in odd_ordered_partitions(rest - set(block)):
                yield [block] + blocks


def main():
    a = [count_minimax_trees(n) for n in range(len(A080795))]
    b = [sum(1 for _ in odd_ordered_partitions(set(range(n)))) for n in range(len(A006154))]
    print("minimax trees:", a)
    print("ordered partitions into odd parts:", b)
    assert a == A080795 and b == A006154
    a, b, last = [1], [1], 80
    for n in range(last):
        a.append((1 if n == 0 else 2) * sum(comb(n, k) * a[k] * a[n - k] for k in range(n + 1)))
        b.append(sum(comb(n + 1, k) * b[n + 1 - k] for k in range(1, n + 2, 2)))
    assert a[:7] == A080795 and b[:8] == A006154
    assert all(a[2 * n] == 2 ** n * b[2 * n] for n in range(last // 2 + 1))
    print(f"a(2n) = 2^n b(2n) for 2n <= {last}")


if __name__ == "__main__":
    main()
