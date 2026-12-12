/-
Copyright 2026 The Formal Conjectures Authors.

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
import JSP737.Divisors

/- The definition and theorem statement are adapted from google-deepmind/formal-conjectures,
   ErdosProblems/886.lean. Proof by Peilin Liu with OpenAI Codex. -/
open Nat Filter

namespace Erdos886

/--
The set of divisors of $n$ in the interval $(n^{1/2}, n^{1/2} + n^{1/2-\epsilon})$.
-/
noncomputable def Erdos886Divisors (n : ℕ) (ε : ℝ) (C : ℝ) : Finset ℕ :=
  (divisors n).filter (fun d =>
    (n : ℝ) ^ (1/2 : ℝ) < d ∧ (d : ℝ) < (n : ℝ) ^ (1/2 : ℝ) + C * (n : ℝ) ^ (1/2 - ε))

/--
Let $\epsilon>0$. Is it true that, for all large $n$, the number of divisors of $n$ in
$(n^{1/2},n^{1/2}+n^{1/2-\epsilon})$ is $O_\epsilon(1)$?

Erdős attributes this conjecture to Ruzsa.
-/
theorem erdos_886 :
    ∀ ε > 0, ∃ K : ℕ, ∀ᶠ n in atTop, (Erdos886Divisors n ε 1).card ≤ K := by
  intro ε hε
  obtain ⟨K, hK⟩ := ShortDivisors.short_interval ε hε
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < n := hn
  have hnR : 0 < (n : ℝ) := by positivity
  apply hK n hn' ((n : ℝ) ^ (1/2 : ℝ)) (by positivity)
  intro d hd
  obtain ⟨hdiv, hlo, hhi⟩ := Finset.mem_filter.mp hd
  refine ⟨(Nat.mem_divisors.mp hdiv).1, hlo.le, hhi.le.trans ?_⟩
  rw [one_mul, sub_eq_add_neg, Real.rpow_add hnR, mul_add, mul_one]

end Erdos886

