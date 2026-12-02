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
public import StephanMinimax.Identity
public import StephanMinimax.OrderedPartitions
public import StephanMinimax.Trees
public import StephanMinimax.Values

/-!
# Stephan's identity for minimax trees

* `StephanMinimax.Trees`: minimax trees, their number `StephanMinimax.a` (A080795) and its
  recurrence.
* `StephanMinimax.OrderedPartitions`: ordered partitions into odd parts, their number
  `StephanMinimax.b` (A006154) and its recurrence.
* `StephanMinimax.Egf`: exponential generating functions over `ℚ`.
* `StephanMinimax.Identity`: Stephan's identity `StephanMinimax.a_two_mul`, and its version with the
  coefficients of `1 / (1 - sinh x)`.
* `StephanMinimax.Values`: the first terms of both sequences.
-/
