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
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/- Definitions and question adapted from google-deepmind/formal-conjectures,
   ErdosProblems/145.lean. Proof by Peilin Liu with OpenAI Codex. -/
theorem Nat.squarefree_infinite : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite :=
  Nat.infinite_setOfPred_prime.mono (fun _ hp => (Nat.prime_iff.mp hp).squarefree)

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace Erdos145


/-- Let $s_1 < s_2 < \cdots$ be the sequence of squarefree numbers. -/
noncomputable abbrev s (n : ℕ) : ℕ := Nat.nth Squarefree n

/-- Let $A(x)$ denote the set of indices $n$ for which $s_n \leq x$. -/
noncomputable abbrev A (x : ℝ) : Finset ℕ :=
  (Finset.Icc 0 ⌊x⌋₊).preimage s (Nat.nth_injective Nat.squarefree_infinite).injOn


def gap (n : ℕ) := s (n+1) - s n

lemma s_sq (n : ℕ) : Squarefree (s n) :=
  Nat.nth_mem_of_infinite Nat.squarefree_infinite n

lemma s_pos (n : ℕ) : 0 < s n := Nat.pos_of_ne_zero (s_sq n).ne_zero

lemma s_mono : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite

lemma gap_eq (n : ℕ) : s n + gap n = s (n+1) :=
  Nat.add_sub_of_le (s_mono (Nat.lt_succ_self _)).le

lemma gap_pos (n : ℕ) : 0 < gap n :=
  Nat.sub_pos_of_lt (s_mono (Nat.lt_succ_self _))

lemma no_inner {n y : ℕ} (h : s n < y) (h' : y < s (n+1)) : ¬ Squarefree y :=
  fun he => h.not_ge (Nat.le_nth_of_lt_nth_succ h' he)

lemma gap_le (n : ℕ) : gap n ≤ s n := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (s n) (s_pos n).ne'
  have h : s (n+1) ≤ p :=
    le_of_not_gt fun hh => no_inner hl hh (Nat.prime_iff.mp hp).squarefree
  have := gap_eq n
  omega

def starts (X : ℕ) : Finset ℕ :=
  (Icc 1 X).preimage s (Nat.nth_injective Nat.squarefree_infinite).injOn

def hits (X d : ℕ) := (starts X).filter fun n => gap n = d

lemma mem_starts {X n : ℕ} : n ∈ starts X ↔ s n ≤ X := by
  rw [starts, mem_preimage, mem_Icc]
  exact and_iff_right (s_pos n)

lemma mem_hits {X d n : ℕ} : n ∈ hits X d ↔ s n ≤ X ∧ gap n = d := by
  simp only [hits, mem_filter, mem_starts]

lemma card_hits (X d : ℕ) : (hits X d).card ≤ X := by
  have h : (hits X d).image s ⊆ Icc 1 X := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨s_pos n,(mem_hits.mp hn).1⟩
  simpa [card_image_of_injective _ s_mono.injective, Nat.card_Icc] using card_le_card h

lemma empty_zero (X : ℕ) : hits X 0 = ∅ := by
  ext n
  simp [mem_hits,(gap_pos n).ne']

lemma mem_A {x : ℝ} {n : ℕ} : n ∈ A x ↔ s n ≤ ⌊x⌋₊ := by
  simp [A]

lemma A_eq (x : ℝ) : A x = starts ⌊x⌋₊ := by ext; rw [mem_A,mem_starts]

lemma inside_unique {n n' d t : ℕ} (hn : gap n = d) (hn' : gap n' = d)
    (ht : t ∈ Ico (s n) (s n+d)) (ht' : t ∈ Ico (s n') (s n'+d)) : n = n' := by
  rw [← hn,gap_eq,mem_Ico] at ht
  rw [← hn',gap_eq,mem_Ico] at ht'
  rcases lt_trichotomy n n' with he|he|he
  · exact (ht.2.not_ge ((s_mono.monotone he).trans ht'.1)).elim
  · exact he
  · exact (ht'.2.not_ge ((s_mono.monotone he).trans ht.1)).elim

/-- Bound a set whose positive pairwise differences are multiples of q. -/
lemma spaced {S : Finset ℕ} {m d q : ℕ} (hq : 0 < q)
    (hS : ∀ x ∈ S, m ≤ x ∧ x ≤ m+d)
    (hd : ∀ x ∈ S, ∀ y ∈ S, q ∣ x - y) :
    S.card ≤ d / q + 1 := by
  let f := fun x : ℕ => (x-m)/q
  have hi : Set.InjOn f S := by
    have aux (x) (hx : x ∈ S) (y) (hy : y ∈ S) (he : f x = f y) : x ≤ y := by
      by_contra! hl
      have ha := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (hd x hx y hy)
      have hb := Nat.lt_mul_div_succ (x-m) hq
      have hc := Nat.mul_div_le (y-m) q
      dsimp [f] at he
      rw [he, mul_add, mul_one] at hb
      have := (hS y hy).1
      omega
    exact fun x hx y hy he => le_antisymm (aux x hx y hy he) (aux y hy x hx he.symm)
  have hs : S.image f ⊆ range (d/q+1) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by have := hS x hx; omega)))
  simpa [card_image_of_injOn hi] using card_le_card hs

end Erdos145
