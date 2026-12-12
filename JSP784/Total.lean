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
import JSP784.Count

/- Definitions and sumRep_def adapted from google-deepmind/formal-conjectures,
   FormalConjecturesForMathlib/Combinatorics/Additive/Convolution.lean and Algebra/Group/Indicator.lean.
   Application by Peilin Liu with OpenAI Codex. -/

namespace Set

variable {α R : Type*} [One R] [Zero R] (A : Set α)

/-- A polymorphic indicator function `𝟙_A` which is `1` on `A` and `0` outside. -/
noncomputable def indicatorOne : α → R := indicator A (fun _ ↦ 1)

scoped notation "𝟙_" A:max => indicatorOne A

end Set

namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

/-- The sum convolution of two functions `f, g : ℕ → R`, also known as the Cauchy product.
`(f ∗ g) n = ∑_{a+b=n} f(a)g(b)`. -/
def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

infixl:70 " ∗ " => sumConv

/-- The number of sum representations is the sum convolution of `A`'s indicator
function with itself: $1_A\ast 1_A(n)$. -/
noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ := (𝟙_A ∗ 𝟙_A)

open scoped Classical in
@[simp]
lemma sumRep_def (A : Set ℕ) (n : ℕ) :
    sumRep A n = ((antidiagonal n).filter (fun (p : ℕ × ℕ) ↦ p.1 ∈ A ∧ p.2 ∈ A)).card := by
  simp only [sumRep, sumConv, indicatorOne, indicator, mul_ite, mul_one, mul_zero]
  push_cast [← ite_and, card_filter, and_comm]
  congr!

end AdditiveCombinatorics

noncomputable section

open Finset Real
open scoped Classical

namespace Erdos943

open AdditiveCombinatorics Nat

private def good (n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter fun p => 0 < p.1 ∧ 0 < p.2 ∧ Powerful p.1 ∧ Powerful p.2

/-- The formal predicate also holds at zero. Count both endpoint pairs separately. -/
lemma endpoints (n : ℕ) : sumRep Powerful n ≤ (good n).card + 2 := by
  apply (sumRep_def (Powerful : Set ℕ) n).le.trans
  have hs : ((antidiagonal n).filter (fun p : ℕ × ℕ => Powerful p.1 ∧ Powerful p.2)) ⊆
      good n ∪ {(0,n), (n,0)} := by
    rintro ⟨a,b⟩ h
    obtain ⟨hmem, ha, hb⟩ := mem_filter.mp h
    have he : a + b = n := mem_antidiagonal.mp hmem
    by_cases h₁ : a = 0
    · subst a
      have : b = n := by omega
      simp [this]
    by_cases h₂ : b = 0
    · subst b
      have : a = n := by omega
      simp [this]
    exact mem_union_left _ (mem_filter.mpr ⟨hmem, Nat.pos_of_ne_zero h₁,
      Nat.pos_of_ne_zero h₂, ha, hb⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  exact (card_insert_le _ _).trans (by simp)

private lemma primitive {n g : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ good n) (hg : Nat.gcd p.1 p.2 = g) :
    Pair n g (n/g) (p.1/g) (n/g - p.1/g) := by
  obtain ⟨hm, h₁, h₂, ha, hb⟩ := mem_filter.mp hp
  have he : p.1 + p.2 = n := mem_antidiagonal.mp hm
  have ha' : g ∣ p.1 := hg ▸ Nat.gcd_dvd_left p.1 p.2
  have hb' : g ∣ p.2 := hg ▸ Nat.gcd_dvd_right p.1 p.2
  have hg' : 0 < g := Nat.pos_of_dvd_of_pos ha' h₁
  have hgn : g ∣ n := he ▸ dvd_add ha' hb'
  have hsum : p.1/g + p.2/g = n/g := by rw [← Nat.add_div_of_dvd_right ha', he]
  rw [show n/g - p.1/g = p.2/g by rw [← hsum, Nat.add_sub_cancel_left]]
  refine ⟨Nat.div_pos (Nat.le_of_dvd h₁ ha') hg', Nat.div_pos (Nat.le_of_dvd h₂ hb') hg',
    hsum, ?_, ?_, ?_, Nat.mul_div_cancel' hgn⟩
  · subst g
    exact Nat.coprime_div_gcd_div_gcd hg'
  · rwa [Nat.mul_div_cancel' ha']
  · rwa [Nat.mul_div_cancel' hb']

theorem total_count (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ n : ℕ, 0 < n →
      sumRep Powerful n ≤ (B + (2 * n.divisors.card) * (⌊(n : ℝ)^δ⌋₊ + 1)^2) *
        n.divisors.card + 2 := by
  obtain ⟨B, hB⟩ := primitive_count δ hδ
  refine ⟨B, fun n hn => (endpoints n).trans (Nat.add_le_add_right ?_ _)⟩
  let f := fun p : ℕ × ℕ => Nat.gcd p.1 p.2
  have hmaps : ∀ p ∈ good n, f p ∈ n.divisors := by
    intro p hp
    have he := mem_antidiagonal.mp (mem_filter.mp hp).1
    exact Nat.mem_divisors.mpr ⟨he ▸ dvd_add (Nat.gcd_dvd_left p.1 p.2)
      (Nat.gcd_dvd_right p.1 p.2), hn.ne'⟩
  apply card_le_mul_card_image_of_maps_to hmaps
  intro g hg
  have hd := (Nat.mem_divisors.mp hg).1
  have hg' := Nat.pos_of_dvd_of_pos hd hn
  have hm : 0 < n/g := Nat.div_pos (Nat.le_of_dvd hn hd) hg'
  let S := (good n).filter fun p => f p = g
  let F := fun p : ℕ × ℕ => p.1/g
  have hdata (p) (hp : p ∈ S) : p.1 + p.2 = n ∧ g ∣ p.1 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact ⟨mem_antidiagonal.mp (mem_filter.mp h₁).1, h₂ ▸ Nat.gcd_dvd_left p.1 p.2⟩
  have hi : Set.InjOn F ↑S := by
    intro p hp q hq hh
    obtain ⟨he, hd₁⟩ := hdata p hp
    obtain ⟨he', hd₂⟩ := hdata q hq
    have heq : p.1 = q.1 := by
      change p.1/g = q.1/g at hh
      rw [← Nat.mul_div_cancel' hd₁, hh, Nat.mul_div_cancel' hd₂]
    exact Prod.ext heq (by omega)
  change S.card ≤ _
  rw [← Finset.card_image_of_injOn hi]
  have hc := hB n g (n/g) hn hm (S.image F) (by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact primitive (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  exact hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd hd))))) _)

end Erdos943

