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
import JSP777.Bound

/- The definition of B is adapted from google-deepmind/formal-conjectures,
   ErdosProblems/367.lean. Proof by Peilin Liu with OpenAI Codex. -/

namespace Erdos367

def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

end Erdos367

noncomputable section

open Filter Finset Real NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open scoped Classical

namespace Consecutive

open Erdos367

lemma B_pos (r n : ℕ) : 0 < B r n := by
  unfold B
  apply prod_pos
  intro p hp
  have hd := (mem_filter.mp hp).1
  rw [Nat.support_factorization] at hd
  exact pow_pos (Nat.pos_of_mem_primeFactors hd) _

lemma B_dvd (r : ℕ) {n : ℕ} (hn : 0 < n) : B r n ∣ n := by
  exact (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
    (Nat.prod_factorization_pow_eq_self hn.ne').dvd

lemma power_divides {m d r : ℕ} (hm : 0 < m) (hd : d^r ∣ m) :
    d^r ∣ B r m := by
  have ht := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hm.ne' hd) hm.ne').mpr hd
  have sub : (d^r).factorization.support ⊆
      (m.factorization.support.filter fun p => r ≤ m.factorization p) := by
    intro p hp
    apply mem_filter.mpr
    have hl := ht p
    rw [Finsupp.mem_support_iff] at hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp hl
    have hp' : 0 < d.factorization p := Nat.pos_of_ne_zero fun h => hp (by rw [h, mul_zero])
    exact ⟨Finsupp.mem_support_iff.mpr (by omega), (Nat.le_mul_of_pos_right r hp').trans hl⟩
  calc
    _ = ∏ p ∈ (d^r).factorization.support, p^(d^r).factorization p :=
      (Nat.prod_factorization_pow_eq_self (ne_zero_of_dvd_ne_zero hm.ne' hd)).symm
    _ ∣ ∏ p ∈ (d^r).factorization.support, p^m.factorization p :=
      prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (ht p)
    _ ∣ _ := prod_dvd_prod_of_subset _ _ _ sub

lemma B_lower {m d r : ℕ} (hm : 0 < m) (hd : d^r ∣ m) : d^r ≤ B r m :=
  Nat.le_of_dvd (B_pos _ _) (power_divides hm hd)

/-- The product of r-full parts divides the r-full part of the product. -/
lemma B_mul (r : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    B r a * B r b ∣ B r (a*b) := by
  let S := (a*b).factorization.support
  have expand (x : ℕ) (h : x ∣ a*b) :
      B r x = ∏ p ∈ S, p^(if r ≤ x.factorization p then x.factorization p else 0) := by
    unfold B
    rw [Finset.prod_filter]
    have hs : x.factorization.support ⊆ S := by
      unfold S
      simp only [Nat.support_factorization]
      exact Nat.primeFactors_mono h (by positivity)
    have hif (p : ℕ) : p^(if r ≤ x.factorization p then x.factorization p else 0) =
        (if r ≤ x.factorization p then p^x.factorization p else 1) := by split <;> simp
    simp_rw [hif]
    apply prod_subset hs
    intro p _ hp
    have he : x.factorization p = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using hp
    simp [he]
  rw [expand a (dvd_mul_right _ _), expand b (dvd_mul_left _ _), expand (a*b) dvd_rfl,
    ← prod_mul_distrib]
  apply prod_dvd_prod_of_dvd
  intro p _
  rw [← pow_add, Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
  apply pow_dvd_pow
  split_ifs <;> omega

lemma B_product (r : ℕ) {S : Finset ℕ} (hs : ∀ a ∈ S, 0 < a) :
    (∏ a ∈ S, B r a) ≤ B r (∏ a ∈ S, a) := by
  apply Nat.le_of_dvd (B_pos _ _)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h' (b) (hb : b ∈ S) := hs b (mem_insert_of_mem hb)
    rw [prod_insert ha, prod_insert ha]
    exact (mul_dvd_mul_left _ (ih h')).trans (B_mul r (hs _ (mem_insert_self _ _)) (prod_pos h'))

lemma B_upper {n : ℕ} (hn : 0 < n) : rad n ^ 2 * B 2 n ≤ n^2 := by
  apply Nat.le_of_dvd (pow_pos hn 2)
  conv => rhs; lhs; rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  unfold rad B Finsupp.prod
  rw [← Nat.support_factorization, ← prod_pow, prod_filter, ← prod_mul_distrib, ← prod_pow]
  apply prod_dvd_prod_of_dvd
  intro p hp
  have h : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [← pow_mul]
  split
  · rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  · rw [mul_one]
    exact pow_dvd_pow _ (by omega)

end Consecutive

