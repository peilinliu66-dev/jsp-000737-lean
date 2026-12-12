import JSP737.Grid
import JSP737.Tuple
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

noncomputable section

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Real
open scoped Classical

namespace ShortDivisors

open OAI.NumberTheory.Vojta.Unbounded (cost)

private lemma large_grid {n m : ℕ} {X δ : ℝ} (hn : 0 < n) (hX : 0 < X)
    {S : Finset ℕ} (hS : ∀ d ∈ S, d ∣ n ∧ X ≤ d ∧ (d : ℝ) ≤ X * (1 + (n : ℝ)^(-δ)))
    {P : MvPolynomial (Fin m) ℚ} (hp : P ≠ 0) (hcard : P.totalDegree + 1 < S.card) :
    ∃ z : Fin m → ℚ, MvPolynomial.aeval z P ≠ 0 ∧ (∀ i, 1 < z i) ∧
      (∑ i, height (z i)) ≤ m * log n ∧
      Gauge.mean (jointRad z) ≤ log n + (∑ i, height (z i)) - m * (δ * log n) := by
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  let b := S.min' hs
  have hbS : b ∈ S := S.min'_mem hs
  obtain ⟨hb', hXb, -⟩ := hS b hbS
  have hb : 0 < b := by exact_mod_cast hX.trans_le hXb
  let T := (S.erase b).image (fun d : ℕ => (d : ℚ) / b)
  have ht : T.card = S.card - 1 := by
    unfold T
    rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hbS]
    intro d _ e _ he
    exact_mod_cast (div_left_inj' (by positivity : (b : ℚ) ≠ 0)).mp he
  obtain ⟨z, hz, hzP⟩ := avoid hp T (by omega)
  have hd (i) : 1 < z i ∧ ∃ a c : ℕ, 0 < c ∧ c < a ∧ a ∣ n ∧ c ∣ n ∧
      z i = (a : ℚ) / c ∧ height (z i) = log a ∧
      log ((a - c : ℕ) : ℝ) ≤ height (z i) - δ * log n := by
    obtain ⟨d, hd, he⟩ := Finset.mem_image.mp (hz i)
    obtain ⟨hdb, hds⟩ := Finset.mem_erase.mp hd
    have hbd : b < d := lt_of_le_of_ne (S.min'_le d hds) (Ne.symm hdb)
    obtain ⟨hd', -, hdX⟩ := hS d hds
    rw [← he]
    exact ratio_data (δ := δ) hb hbd hb' hd' hn
      (hdX.trans (mul_le_mul_of_nonneg_right hXb (by positivity)))
  exact ⟨z, hzP, fun i => (hd i).1, tuple_bound hn (fun i => (hd i).1) (fun i => (hd i).2)⟩

/-- Uniform bound in every interval of relative length n^(-δ), including endpoints. -/
theorem short_interval (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ n : ℕ, 0 < n → ∀ X : ℝ, 0 < X → ∀ S : Finset ℕ,
      (∀ d ∈ S, d ∣ n ∧ X ≤ d ∧ (d : ℝ) ≤ X * (1 + (n : ℝ)^(-δ))) → S.card ≤ B := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hm' : 0 < (m : ℝ) * (δ - δ / 2) - 1 := by
    linarith [(div_lt_iff₀ hδ).mp hm]
  obtain ⟨P, hp, hc⟩ := jointRadicalBound (Fin m) (δ / 2) (by positivity)
  obtain ⟨C, huv⟩ := hc 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (C * cost 1 ℚ / (m * (δ - δ / 2) - 1)))
  refine ⟨max N (P.totalDegree + 1), ?_⟩
  intro n hn X hX S hS
  by_cases hnN : n < N
  · have hsub : S ⊆ Finset.range N := fun d hd =>
      Finset.mem_range.mpr ((Nat.le_of_dvd hn (hS d hd).1).trans_lt hnN)
    exact (Finset.card_le_card hsub).trans (by simp)
  refine le_trans ?_ (le_max_right _ _)
  by_contra! hcard
  obtain ⟨z, hzP, hz, hh, hr⟩ := large_grid hn hX hS hp hcard
  have hl := huv ℚ z hzP (fun i => (zero_lt_one.trans (hz i)).ne') (fun i => (hz i).ne')
  have hlarge : C * cost 1 ℚ < (log n) * (m * (δ - δ / 2) - 1) := by
    rw [← div_lt_iff₀ hm', Real.lt_log_iff_exp_lt (by positivity)]
    exact hN.trans_le (by exact_mod_cast le_of_not_gt hnN)
  linarith only [hlarge, hl, hr, mul_le_mul_of_nonneg_left hh hδ.le]

end ShortDivisors

