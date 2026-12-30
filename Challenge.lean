/-
Copyright 2025 The Formal Conjectures Authors.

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

public import Mathlib

@[expose] public section

open Filter Set

namespace Erdos12

/--
A set `A` is "good" if it is infinite and there are no distinct `a,b,c` in `A`
such that `a ∣ (b+c)` and `b > a`, `c > a`.
-/
abbrev IsGood (A : Set ℕ) : Prop := A.Infinite ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ∣ b + c → a < b →
  a < c → b = c

/--
Let $A$ be a set of natural numbers with the property that there are no distinct $a,b,c \in A$ such
that $a \mid (b+c)$ and $b,c > a$. If all elements in $A$ are pairwise coprime then
$$\lvert A\cap\{1,\ldots,N\}\rvert \ll N^{2/3}$$
for infinitely many $N$.
-/
theorem erdos_12.variants.schoen (A : Set ℕ) (hA : IsGood A) (hA' : A.Pairwise Nat.Coprime) :
    ∃ C > (0 : ℝ), {N : ℕ | (A ∩ Icc 1 N).ncard ≤ C * (N : ℝ) ^ (2 / 3 : ℝ)}.Infinite := by
  sorry

end Erdos12
