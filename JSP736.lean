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
import SquareGrid
import Mathlib.Data.Set.Card

/- Definition and question adapted from google-deepmind/formal-conjectures,
   ErdosProblems/885.lean. Proof by Peilin Liu with OpenAI Codex. -/
open Finset
open scoped Classical

namespace Erdos885

/--
For integer $n \geq 1$ we define the factor difference set of $n$ by
$D(n) = \{|a-b| : n=ab\}$.
-/
def factorDifferenceSet (n : ℕ) : Set ℕ :=
  {d | ∃ a b : ℕ, n = a * b ∧ (d : ℤ) = |(a : ℤ) - b|}

lemma square_of_difference {n d : ℕ} (h : d ∈ factorDifferenceSet n) :
    IsSquare (4 * (n : ℤ) + (d : ℤ)^2) := by
  obtain ⟨a,b,rfl,hd⟩ := h
  refine ⟨(a : ℤ) + b, ?_⟩
  rw [hd, sq_abs, Nat.cast_mul]
  ring

/-- Once there are K different integers, there are fewer than K common differences. -/
theorem uniform : ∃ K : ℕ, 2 ≤ K ∧ ∀ Ns : Finset ℕ, K ≤ Ns.card →
    (⋂ n ∈ Ns, factorDifferenceSet n).ncard < K := by
  obtain ⟨K,hK,h⟩ := SquareGrid.integer_bound
  refine ⟨K,hK,fun Ns hc => ?_⟩
  by_contra! he
  let S := ⋂ n ∈ Ns, factorDifferenceSet n
  have hf : S.Finite := Set.finite_of_ncard_pos (lt_of_lt_of_le (by omega : 0 < K) he)
  have hi : Function.Injective (fun n : ℕ => 4 * (n:ℤ)) := by
    intro a b hab
    dsimp at hab
    omega
  have hj : Function.Injective (fun d : ℕ => (d:ℤ)^2) := by
    intro a b hab
    dsimp at hab
    have eq : (a:ℤ) = b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab with h|h <;> omega
    exact_mod_cast eq
  apply h (Ns.image fun n : ℕ => 4 * (n:ℤ)) (hf.toFinset.image fun d : ℕ => (d:ℤ)^2)
  · rwa [card_image_of_injective _ hi]
  · rw [card_image_of_injective _ hj, ← Set.ncard_eq_toFinset_card S hf]
    exact he
  intro x hx y hy
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
  have hd' : d ∈ S := (hf.mem_toFinset).mp hd
  exact square_of_difference (Set.mem_iInter₂.mp hd' n hn)

/-- Negative answer to Erdős 885 with k distinct integers and k common differences. -/
theorem erdos_885 : ¬ (∀ k ≥ 1,
    ∃ Ns : Finset ℕ,
      (∀ n ∈ Ns, 1 ≤ n) ∧
      Ns.card = k ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k) := by
  intro h
  obtain ⟨K,hk,hK⟩ := uniform
  obtain ⟨Ns, -, hN, hd⟩ := h K (by omega)
  exact (hK Ns hN.ge).not_ge hd

end Erdos885
