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
import JSP777.Upper
import JSP777.Recurrence

/- The definition and theorem statement are adapted from google-deepmind/formal-conjectures,
   ErdosProblems/935.lean. Proof by Peilin Liu with OpenAI Codex. -/

open Filter Finset Consecutive

namespace Erdos935

lemma prod_eq (n ℓ : ℕ) : F (ℓ+1) n = ∏ m ∈ Icc n (n+ℓ), m := by
  rw [F_eq, ← Nat.add_assoc, ← Ico_succ_right_eq_Icc]
  rfl

theorem erdos_935.parts.i :
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) := by
  intro ε hε ℓ hℓ
  filter_upwards [upper (ℓ+1) (by omega) ε hε] with n hn
  rwa [prod_eq] at hn

theorem erdos_935.parts.ii :
    ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ 2 < ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) := by
  intro ℓ hℓ C
  refine (lower_product (ℓ+1) (by omega) C (triples C)).mono ?_
  intro n hn
  have h := B_product 2 (S := Ico n (n+(ℓ+1))) (fun _ hm => hn.1.trans_le (mem_Ico.mp hm).1)
  rw [← F_eq, prod_eq] at h
  exact hn.2.trans_le (Nat.cast_le.mpr h)

theorem erdos_935.parts.iii :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0) := by
  intro ℓ hℓ
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/2:ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun n => by positivity)
  filter_upwards [erdos_935.parts.i (1/2) (by norm_num) ℓ (by omega),
    eventually_ge_atTop 1] with n hn hn'
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le hx
  rw [div_le_iff₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hp]
  apply hn.le.trans
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith [show (2:ℝ) ≤ ℓ by exact_mod_cast hℓ]

end Erdos935

