/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open Filter Real

namespace Erdos148

/-- `F k` is the number of solutions to $1 = \frac{1}{n_1} + \cdots + \frac{1}{n_k}$ with
$1 \leq n_1 < \cdots < n_k$, that is, the number of $k$-element sets of positive integers whose
reciprocals sum to $1$. -/
noncomputable def F (k : ℕ) : ℕ :=
  {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard

/-- The sequence $u_0 = 1$, $u_{n+1} = u_n(u_n + 1)$ of Elsholtz–Planitzer (2021):
$1, 2, 6, 42, 1806, \ldots$, a shifted copy of Sylvester's sequence. -/
def u : ℕ → ℕ
  | 0 => 1
  | n + 1 => u n * (u n + 1)

/-- The constant $c_0 = \lim_{n \to \infty} u_n^{2^{-n}} = 1.5979102\ldots$,
the supremum of the increasing bounded sequence $u_n^{2^{-n}}$. -/
noncomputable def c₀ : ℝ := ⨆ n : ℕ, (u n : ℝ) ^ ((1 : ℝ) / 2 ^ n)

/--
**Elsholtz–Planitzer (2021) upper bound for Erdős Problem 148.**

The number $F(k)$ of representations of $1$ as a sum of $k$ distinct unit fractions satisfies
$$F(k) \leq c_0^{(\frac{1}{5} + o(1)) 2^k}.$$
-/
theorem erdos_148.variants.upper_bound :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ k : ℕ in atTop,
      (F k : ℝ) ≤ c₀ ^ ((1 / 5 + o k) * 2 ^ k) := by
  sorry

end Erdos148
