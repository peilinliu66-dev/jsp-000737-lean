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
   ErdosProblems/873.lean. Proof by Peilin Liu with OpenAI Codex. -/

noncomputable section

open Finset Filter Real
open scoped Classical

namespace Erdos873

/-- Let $a$ be some sequence of natural numbers. We set $F(A,X,k)$ to be the count of
the number of $i$ such that $[a_i,a_{i+1}, \dots ,a_{i+k−1}] < X$,
where the left-hand side is the least common multiple. -/
noncomputable abbrev F (a : ℕ → ℕ) (X : ℝ) (k : ℕ) : ℕ∞ :=
  {i : ℕ | (Finset.range k).lcm (fun m => a (i + m)) < X}.encard

private abbrev L (a : ℕ → ℕ) (i k : ℕ) : ℕ :=
  (range k).lcm (fun m => a (i + m))

private lemma log_gain {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t / 2 ≤ log (1 + t) := by
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [le_sub_comm, inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith

/-- Bounding the total increase of the truncated logarithm over all shifts. -/
private lemma shifts (g : ℕ → ℝ) {U : ℝ} (h₀ : ∀ i, 0 ≤ g i) (hU : ∀ i, g i ≤ U)
    (N r : ℕ) : ∑ i ∈ range N, (g (i + r) - g i) ≤ r * U := by
  have h1 := sum_range_add g N r
  have h2 := sum_range_add g r N
  rw [Nat.add_comm r N] at h2
  have h₃ := sum_nonneg (s := range r) (fun i _ => h₀ i)
  have h₄ : ∑ j ∈ range r, g (N + j) ≤ r * U := by
    simpa using sum_le_sum (s := range r) (fun j _ => hU (N + j))
  rw [sum_sub_distrib]
  simp_rw [Nat.add_comm _ r]
  linarith

private lemma growth {δ ε : ℝ} (hδ : 0 < δ) (he : ε = 4 * δ) (r : ℕ) :
    ∃ k : ℕ, r < k ∧ ∀ X : ℝ, (k : ℝ) < X → r * log X < X^ε * (X^(-δ) / 2) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < 2 * δ by positivity)).eventually
      (eventually_gt_atTop (2 * (r : ℝ) / δ)))
  refine ⟨max (r + 1) ⌈T⌉₊, by omega, ?_⟩
  intro X hX
  have hX' : 0 < X := lt_of_le_of_lt (by positivity) hX
  have hx : T ≤ X := (Nat.le_ceil T).trans
    ((Nat.cast_le.mpr (le_max_right _ _)).trans hX.le)
  have h1 := (div_lt_iff₀ hδ).mp (hT X hx)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < X ^ δ by positivity)
  rw [Real.log_rpow hX'] at h2
  rw [← mul_div_assoc, ← Real.rpow_add hX',
    show ε + -δ = 2 * δ + δ by linarith, Real.rpow_add hX']
  apply lt_of_mul_lt_mul_left _ hδ.le
  linarith only [mul_lt_mul_of_pos_right h1 (show 0 < X ^ δ by positivity),
    mul_le_mul_of_nonneg_left (h2.trans (sub_le_self _ zero_le_one)) (Nat.cast_nonneg (α := ℝ) r)]

private lemma term_pos {a : ℕ → ℕ} (h0 : 0 < a 0) (ha : StrictMono a) (i : ℕ) :
    0 < a i := h0.trans_le (ha.monotone (Nat.zero_le i))

private lemma term_le {a : ℕ → ℕ} (h0 : 0 < a 0) (ha : StrictMono a)
    {i k j : ℕ} (hj : j < k) : a (i+j) ≤ L a i k := by
  have hl : 0 < L a i k := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr fun x _ => (term_pos h0 ha (i+x)).ne')
  exact Nat.le_of_dvd hl (dvd_lcm (f := fun j => a (i+j)) (mem_range.mpr hj))

private lemma few_close (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℕ, ∀ a : ℕ → ℕ, 0 < a 0 → StrictMono a → ∀ i k : ℕ, r < k →
      (a i : ℝ) * (1 + (L a i k : ℝ)^(-δ)) < a (i+r) := by
  obtain ⟨r, hB⟩ := ShortDivisors.short_interval δ hδ
  refine ⟨r, ?_⟩
  intro a h0 ha i k hrk
  have hl : 0 < L a i k := (term_pos h0 ha _).trans_le (term_le h0 ha hrk)
  by_contra! h
  let S := (range (r+1)).image (fun j => a (i+j))
  have hi : Function.Injective (fun j => a (i+j)) := ha.injective.comp (add_right_injective i)
  have hc : S.card ≤ r := by
    apply hB (L a i k) hl (a i) (by exact_mod_cast term_pos h0 ha i)
    intro d hd
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    have hj' : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    exact ⟨dvd_lcm (f := fun j => a (i+j)) (mem_range.mpr (hj'.trans_lt hrk)),
      by exact_mod_cast ha.monotone (Nat.le_add_right i j),
      (Nat.cast_le.mpr (ha.monotone (Nat.add_le_add_left hj' i))).trans h⟩
  rw [show S.card = r+1 by unfold S; rw [card_image_of_injective _ hi, card_range]] at hc
  omega

/-- A single k works for every sequence and every positive real threshold. -/
theorem uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ a : ℕ → ℕ, 0 < a 0 → StrictMono a → ∀ X > 0, F a X k < (X^ε).toEReal := by
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨r, hr⟩ := few_close δ hδ
  obtain ⟨k, hrk, hk⟩ := growth hδ (show ε = 4 * δ by unfold δ; ring) r
  refine ⟨k, ?_⟩
  intro a h0 ha X hX
  have hka : 0 < k := by omega
  have hbound (i : ℕ) : a i ≤ L a i k := by
    simpa using term_le h0 ha (i := i) hka
  have hig (i : ℕ) : i + 1 ≤ a i := by
    induction i with
    | zero => exact h0
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (ha (Nat.lt_succ_self i)))
  have hkX (i) (h : (L a i k : ℝ) < X) : (k : ℝ) < X := by
    apply lt_of_le_of_lt _ h
    have hle := (hig (i + (k-1))).trans (term_le h0 ha (show k-1 < k by omega))
    exact_mod_cast (show k ≤ L a i k by omega)
  let S := (range ⌈X⌉₊).filter fun i => (L a i k : ℝ) < X
  have hS : {i : ℕ | (L a i k : ℝ) < X} = (S : Set ℕ) := by
    ext i
    change (L a i k : ℝ) < X ↔ i ∈ S
    rw [show S = _ from rfl, mem_filter, mem_range, Nat.lt_ceil]
    exact ⟨fun h => ⟨lt_of_le_of_lt (by exact_mod_cast
      (show i ≤ L a i k from (ha.id_le i).trans (hbound i))) h, h⟩, And.right⟩
  have hcard : (S.card : ℝ) < X^ε := by
    by_cases hs : S.Nonempty
    · obtain ⟨j, hj⟩ := hs
      have hXL := hkX j (mem_filter.mp hj).2
      have hX1 : 1 ≤ X := le_trans (by exact_mod_cast hka : (1:ℝ) ≤ k) hXL.le
      let g : ℕ → ℝ := fun i => log (min (a i : ℝ) X)
      have hmin (i) : 1 ≤ min (a i : ℝ) X :=
        le_min (by exact_mod_cast term_pos h0 ha i) hX1
      have hg : Monotone g := fun i j hij => log_le_log
        (zero_lt_one.trans_le (hmin i)) (min_le_min (Nat.cast_le.mpr (ha.monotone hij)) le_rfl)
      have hshift := shifts g (fun i => log_nonneg (hmin i))
        (fun i => log_le_log (zero_lt_one.trans_le (hmin i)) (min_le_right _ _)) ⌈X⌉₊ r
      have hi (i) (his : i ∈ S) : X^(-δ) / 2 ≤ g (i+r) - g i := by
        have hl := (mem_filter.mp his).2
        have hiX : (a i : ℝ) ≤ X := (Nat.cast_le.mpr (hbound i)).trans hl.le
        have hirX : (a (i+r) : ℝ) ≤ X :=
          (Nat.cast_le.mpr (term_le h0 ha hrk)).trans hl.le
        have hai : (0:ℝ) < a i := by exact_mod_cast term_pos h0 ha i
        have hL : (0:ℝ) < L a i k := hai.trans_le (Nat.cast_le.mpr (hbound i))
        have hex := Real.rpow_le_rpow_of_nonpos hL hl.le (neg_nonpos.mpr hδ.le)
        have hlog := log_le_log (by positivity)
          ((mul_le_mul_of_nonneg_left (add_le_add_right hex 1) hai.le).trans
            (hr a h0 ha i k hrk).le)
        rw [log_mul hai.ne' (by positivity)] at hlog
        unfold g
        rw [min_eq_left hiX, min_eq_left hirX]
        exact (log_gain (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hX1
          (neg_nonpos.mpr hδ.le))).trans (by linarith)
      have hsum := sum_le_sum hi
      rw [sum_const, nsmul_eq_mul] at hsum
      have hsub : S ⊆ range ⌈X⌉₊ := filter_subset _ _
      have hle := hsum.trans (sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => sub_nonneg.mpr (hg (Nat.le_add_right i r))))
      exact lt_of_mul_lt_mul_right ((hle.trans hshift).trans_lt (hk X hXL)) (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
      positivity
  change (({i : ℕ | (L a i k : ℝ) < X}.encard : ℕ∞) : EReal) < (X^ε).toEReal
  rw [hS, Set.encard_coe_eq_coe_finsetCard]
  simp
  exact EReal.coe_lt_coe_iff.mpr hcard

theorem erdos_873 : ∀ (a : ℕ → ℕ) (ε : ℝ), 0 < ε → 0 < a 0 → StrictMono a →
    ∃ k, ∀ X > 0, F a X k < (X^ε).toEReal := by
  intro a ε hε h0 ha
  obtain ⟨k, hk⟩ := uniform ε hε
  exact ⟨k, hk a h0 ha⟩

end Erdos873

