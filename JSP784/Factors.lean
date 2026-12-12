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
import JSP737.Basic

/- Full and Powerful are adapted from google-deepmind/formal-conjectures,
   FormalConjecturesForMathlib/Data/Nat/Full.lean. Proofs by Peilin Liu with OpenAI Codex. -/

namespace Nat

def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

abbrev Powerful : ℕ → Prop := (2).Full

end Nat

noncomputable section

open Finset Real
open scoped Classical

namespace Erdos943

open NumberField OAI.NumberTheory.Transcendence.Arith

/-- Product of all distinct prime factors of a outside the support of n. -/
def away (n a : ℕ) : ℕ := ∏ p ∈ a.primeFactors with ¬p ∣ n, p

/-- Remainder after extracting the square of the away radical. -/
def remPart (n a : ℕ) : ℕ := a / (away n a)^2

lemma away_sq {g n a : ℕ} (ha : 0 < a) (hg : g ∣ n) (hp : (g*a).Powerful)
    (hn : 0 < n) : (away n a)^2 ∣ a := by
  have hg' : 0 < g := Nat.pos_of_dvd_of_pos hg hn
  unfold away
  rw [← Finset.prod_pow]
  refine dvd_trans ?_ (Nat.prod_primeFactors_pow_factorization ha.ne').symm.dvd
  apply dvd_trans (b := ∏ p ∈ a.primeFactors with ¬p ∣ n, p ^ a.factorization p)
  · apply Finset.prod_dvd_prod_of_dvd
    intro p h
    obtain ⟨hpa, hpn⟩ := mem_filter.mp h
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hpa
    have hc : p.Coprime g := hpp.coprime_iff_not_dvd.mpr (fun h => hpn (h.trans hg))
    have hpa' := hp p (Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (dvd_mul_left _ _),
      by positivity⟩)
    exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization ha.ne').mp
      ((hc.pow_left 2).dvd_of_dvd_mul_left hpa'))
  · exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

lemma unit_away {n a : ℕ} (ha : 0 < a) {w : FinPlace ℚ} (hn : w.abv (n : ℚ) = 1)
    (hw : w.abv (away n a : ℚ) = 1) : w.abv (a : ℚ) = 1 := by
  have h (j : ℕ) : w.abv (j : ℚ) = 1 ↔ ¬ w.resPrime.val ∣ j := by
    simpa [w.natCast_mem] using w.abv_eq_one_iff (j : 𝓞 ℚ)
  apply (h _).mpr
  intro hd
  apply (h _).mp hw
  exact dvd_prod_of_mem (fun i => i) (mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨w.resPrime.property, hd, ha.ne'⟩, (h _).mp hn⟩)

lemma height_ratio {a m : ℕ} (ha : a ≤ m) (hm : 0 < m) (hc : a.Coprime m) :
    height ((a : ℚ)/m) = log m := by
  have hcm : (a : ℤ).natAbs.Coprime (m : ℤ).natAbs := by simpa
  have hm' : (0 : ℤ) < m := by positivity
  have hnum := Rat.num_div_eq_of_coprime hm' hcm
  have hden := Rat.den_div_eq_of_coprime hm' hcm
  push_cast at hnum hden
  have hden' : ((a : ℚ)/m).den = m := by exact_mod_cast hden
  rw [height_eq, Module.finrank_self, Rat.logHeight₁_eq_log_max, hnum, hden']
  simp [max_eq_right ha]

structure Pair (n g m a b : ℕ) : Prop where
  pos : 0 < a
  pos' : 0 < b
  sum : a + b = m
  cop : a.Coprime b
  pow : (g*a).Powerful
  pow' : (g*b).Powerful
  scale : g*m = n

lemma Pair.split {n g m a b : ℕ} (h : Pair n g m a b) (hn : 0 < n) :
    remPart n a * (away n a)^2 = a := by
  have hg : g ∣ n := ⟨m, h.scale.symm⟩
  exact Nat.div_mul_cancel (away_sq h.pos hg h.pow hn)

lemma Pair.flip {n g m a b : ℕ} (h : Pair n g m a b) : Pair n g m b a :=
  ⟨h.pos', h.pos, (Nat.add_comm _ _).trans h.sum, h.cop.symm, h.pow', h.pow, h.scale⟩

lemma Pair.cop_m {n g m a b : ℕ} (h : Pair n g m a b) : a.Coprime m :=
  h.sum ▸ Nat.coprime_self_add_right.mpr h.cop

lemma Pair.positive {n g m a b : ℕ} (h : Pair n g m a b) (hn : 0 < n) :
    0 < remPart n a ∧ 0 < away n a := by
  have hp : 0 < remPart n a * (away n a)^2 := by rw [h.split hn]; exact h.pos
  constructor <;> apply Nat.pos_of_ne_zero <;> intro he <;> simp [he] at hp

end Erdos943

