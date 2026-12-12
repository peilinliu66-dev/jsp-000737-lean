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
import JSP737.Divisors

/- The definition and theorem statement are adapted from google-deepmind/formal-conjectures,
   ErdosProblems/887.lean. Proof by Peilin Liu with OpenAI Codex. -/

open Filter Finset Real

namespace Erdos887

/-- One K works simultaneously for every C > 0 and n ≥ max(1, C^8). -/
theorem uniform_bound : ∃ K : ℕ, ∀ C > (0 : ℝ), ∀ n : ℕ, 0 < n → C^8 ≤ n →
    #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ K := by
  obtain ⟨K, hK⟩ := ShortDivisors.short_interval (1/8) (by norm_num)
  refine ⟨K, ?_⟩
  intro C hC n hn hnC
  have hnR : (0 : ℝ) < n := by positivity
  have hle : C ≤ (n : ℝ) ^ (1/8 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hnC (by norm_num : (0 : ℝ) ≤ 1/8)
    rw [← Real.rpow_natCast_mul hC.le] at h
    norm_num at h
    exact h
  apply hK n hn (√n) (by positivity)
  intro d hd
  obtain ⟨hdm, hdv⟩ := mem_filter.mp hd
  obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hdm
  refine ⟨hdv, ((Nat.floor_lt (by positivity)).mp hlo).le, (Nat.lt_ceil.mp hhi).le.trans ?_⟩
  rw [mul_add, mul_one]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnR, ← Real.rpow_add hnR]
  norm_num

theorem erdos_887.parts.ii : ∃ K, ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
    #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ K := by
  obtain ⟨K, hK⟩ := uniform_bound
  refine ⟨K, fun C hC => ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈C^8⌉₊] with n hn hnC
  exact hK C hC n hn (Nat.ceil_le.mp hnC)

noncomputable def erdos_887.parts.i.answer : ℕ := Classical.choose erdos_887.parts.ii

theorem erdos_887.parts.i : ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
    #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ erdos_887.parts.i.answer := by
  exact Classical.choose_spec erdos_887.parts.ii

end Erdos887

