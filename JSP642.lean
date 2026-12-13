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
import Mathlib.Combinatorics.Pigeonhole

/- Definitions and questions adapted from google-deepmind/formal-conjectures,
   ErdosProblems/782.lean. Proofs by Peilin Liu with OpenAI Codex. -/

open Finset
open scoped Classical
namespace Erdos782

/-- `ContainsQuasiProgression S C k` says that `S` contains a $k$-term quasi-progression of
diameter $C$: terms $x_1,\ldots,x_k\in S$ and a difference $d\geq 1$ with
$x_i+d\leq x_{i+1}\leq x_i+d+C$ for all $1\leq i<k$ (indexed from $0$ in Lean). The condition
$d\geq 1$ makes the terms strictly increasing, as in [BFS03]. -/
def ContainsQuasiProgression (S : Set ℕ) (C k : ℕ) : Prop :=
  ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < k, x i ∈ S) ∧
    ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + C

/-- The Hilbert cube with presentation $(a_0; b_1,\ldots,b_d)$, that is,
$$a_0+\left\{ \sum_i \epsilon_ib_i : \epsilon_i\in \{0,1\}\right\}.$$
The index set of the sum is the set of $i$ with $\epsilon_i=1$. -/
def hilbertCube {d : ℕ} (a₀ : ℤ) (b : Fin d → ℤ) : Set ℤ :=
  {x | ∃ ε : Finset (Fin d), x = a₀ + ∑ i ∈ ε, b i}

private lemma increasing {x : ℕ → ℕ} {d C k : ℕ} (hd : 0 < d)
    (h : ∀ i, i + 1 < k → x i + d ≤ x (i+1) ∧ x (i+1) ≤ x i + d + C)
    {i j : ℕ} (hij : i < j) (hj : j < k) : x i < x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := (h j hj).1
    by_cases he : i = j
    · subst i; omega
    · have hh := ih (by omega) (by omega)
      omega

/-- Repeated strings of step errors give a rectangle of squares. -/
theorem erdos_782.parts.i : ¬ (∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ContainsQuasiProgression {n : ℕ | IsSquare n} C k) := by
  rintro ⟨C, -, hall⟩
  obtain ⟨K,hK,hrect⟩ := SquareGrid.integer_bound
  let T := Fin K → Fin (C+1)
  let N := Fintype.card T * K
  obtain ⟨x,d,hd,hx,h⟩ := hall (N+K)
  let color : ℕ → T := fun t i =>
    ⟨(x (t+i.val+1) - (x (t+i.val) + d)) % (C+1), Nat.mod_lt _ (by omega)⟩
  have err (t : ℕ) (ht : t < N) (i : Fin K) :
      x (t + i.val + 1) = x (t + i.val) + d + (color t i).val := by
    have step := h (t+i.val) (by omega)
    dsimp [color]
    rw [Nat.mod_eq_of_lt (by omega : x (t + i.val + 1) - (x (t+i.val) + d) < C+1)]
    omega
  obtain ⟨y, -, hy⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := range N)
    (t := univ) (n := K) (f := color) (fun t _ => mem_univ _) univ_nonempty
    (by rw [card_range, card_univ])
  let S := (range N).filter fun t => color t = y
  change K ≤ S.card at hy
  have mem {t : ℕ} (ht : t ∈ S) : t < N ∧ color t = y :=
    ⟨mem_range.mp (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < S.card)
  have hu' := (mem hu).1
  have eq (t : ℕ) (ht : t ∈ S) (i : ℕ) (hi : i < K) :
      (x t : ℤ) + ((x (u+i) : ℤ) - x u) = x (t+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i < K := by omega
      have ht' := err t (mem ht).1 ⟨i,hi'⟩
      have hu'' := err u hu' ⟨i,hi'⟩
      rw [(mem ht).2] at ht'
      rw [(mem hu).2] at hu''
      dsimp only at ht' hu''
      have hprev := ih hi'
      rw [← Nat.add_assoc, ← Nat.add_assoc t i 1]
      omega
  let f := fun t : ℕ => (x t : ℤ)
  let g := fun i : ℕ => (x (u+i) : ℤ) - x u
  have hinj {i j : ℕ} (hi : i < N+K) (hj : j < N+K) (he : x i = x j) : i = j := by
    rcases lt_trichotomy i j with hlt|heq|hgt
    · exact ((increasing hd h hlt hj).ne he).elim
    · exact heq
    · exact ((increasing hd h hgt hi).ne he.symm).elim
  have hf : Set.InjOn f S := by
    intro i hi j hj he
    have hi' := (mem hi).1
    have hj' := (mem hj).1
    exact hinj (by omega) (by omega) (by exact_mod_cast (show (x i : ℤ) = x j from he))
  have hg : Set.InjOn g (range K) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    dsimp [g] at he
    have := hinj (i := u+i) (j := u+j) (by omega) (by omega) (by omega)
    omega
  apply hrect (S.image f) ((range K).image g)
  · rwa [card_image_of_injOn hf]
  · rw [card_image_of_injOn hg, card_range]
  intro a ha b hb
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  have hi' := mem_range.mp hi
  change IsSquare ((x t : ℤ) + ((x (u+i) : ℤ) - x u))
  rw [eq t ht i hi']
  have ht' := (mem ht).1
  obtain ⟨v,hv⟩ := hx (t+i) (by omega)
  exact ⟨(v:ℤ), by exact_mod_cast hv⟩

private def subs {d : ℕ} (b : Fin d → ℤ) (s : Finset (Fin d)) : Finset ℤ :=
  s.powerset.image fun t => ∑ i ∈ t, b i

private lemma mem_subs {d : ℕ} (b : Fin d → ℤ) (s : Finset (Fin d)) (x : ℤ) :
    x ∈ subs b s ↔ ∃ t ⊆ s, ∑ i ∈ t, b i = x := by
  simp [subs]

/-- Each new nonzero direction extends one of the two extremes.
The directions are allowed to repeat and have arbitrary signs. -/
private lemma many_subs {d : ℕ} {b : Fin d → ℤ} (hb : ∀ i, b i ≠ 0)
    (s : Finset (Fin d)) : s.card < (subs b s).card := by
  induction s using Finset.induction_on with
  | empty => simp [subs]
  | @insert i s hi ih =>
    have hsub : subs b s ⊆ subs b (insert i s) := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := (mem_subs _ _ _).mp hx
      exact (mem_subs _ _ _).mpr ⟨t, ht.trans (subset_insert _ _), rfl⟩
    have hshift (x : ℤ) (hx : x ∈ subs b s) : b i + x ∈ subs b (insert i s) := by
      obtain ⟨t,ht,rfl⟩ := (mem_subs _ _ _).mp hx
      exact (mem_subs _ _ _).mpr ⟨insert i t, insert_subset_insert i ht,
        sum_insert (fun h => hi (ht h))⟩
    have hn : (subs b s).Nonempty := card_pos.mp (Nat.zero_lt_of_lt ih)
    have hh : subs b s ⊂ subs b (insert i s) := by
      rw [ssubset_iff_of_subset hsub]
      rcases (hb i).lt_or_gt with hneg|hpos
      · obtain ⟨u,hu,hmin⟩ := exists_min_image (subs b s) id hn
        refine ⟨b i + u,hshift u hu, fun h => ?_⟩
        have : u ≤ b i + u := hmin _ h
        omega
      · obtain ⟨u,hu,hmax⟩ := exists_max_image (subs b s) id hn
        refine ⟨b i + u,hshift u hu, fun h => ?_⟩
        have : b i + u ≤ u := hmax _ h
        omega
    rw [card_insert_of_notMem hi]
    exact Nat.lt_of_le_of_lt ih (card_lt_card hh)

/-- Splitting the directions into two groups gives a rectangle of square sums. -/
theorem erdos_782.parts.ii : ¬ (∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
      (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n}) := by
  intro hall
  obtain ⟨K,hK,hrect⟩ := SquareGrid.integer_bound
  obtain ⟨a,b,hb,h⟩ := hall (K+K)
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (K+K))))
    (n := K) (by simp)
  let t := univ \ s
  have ht : t.card = K := by
    unfold t
    rw [card_sdiff_of_subset hs, card_univ, Fintype.card_fin, hc]
    omega
  have hd : Disjoint s t := disjoint_sdiff
  apply hrect ((subs b s).image fun x => a + x) (subs b t)
  · rw [card_image_of_injective _ (show Function.Injective (fun x : ℤ => a + x) from
      fun _ _ he => add_left_cancel he)]
    exact hc.ge.trans (many_subs hb s).le
  · exact ht.ge.trans (many_subs hb t).le
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨p,hp,rfl⟩ := (mem_subs _ _ _).mp hu
  obtain ⟨q,hq,rfl⟩ := (mem_subs _ _ _).mp hy
  apply h
  refine ⟨p ∪ q, ?_⟩
  rw [sum_union (Disjoint.mono hp hq hd), add_assoc]

end Erdos782
