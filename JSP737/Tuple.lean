import JSP737.Ratio

noncomputable section

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Real
open scoped Classical

namespace ShortDivisors

/-- A tuple of distinct-from-one ratios pays at most log n jointly for primes
in n, plus the logarithms of the reduced numerator-denominator differences. -/
lemma tuple_bound {m n : ℕ} (hn : 0 < n) {δ : ℝ} {z : Fin m → ℚ}
    (hz : ∀ i, 1 < z i)
    (hd : ∀ i, ∃ a c : ℕ, 0 < c ∧ c < a ∧ a ∣ n ∧ c ∣ n ∧
      z i = (a : ℚ) / c ∧ height (z i) = log a ∧
      log ((a - c : ℕ) : ℝ) ≤ height (z i) - δ * log n) :
    (∑ i, height (z i)) ≤ m * log n ∧
    Gauge.mean (jointRad z) ≤ log n + (∑ i, height (z i)) - m * (δ * log n) := by
  choose a c hc hca ha hc' hq hh hsave using hd
  have ha₀ (i) : 0 < a i := (hc i).trans (hca i)
  have hf (i) : 0 < a i - c i := Nat.sub_pos_of_lt (hca i)
  constructor
  · have h (i) : height (z i) ≤ log n := by
      rw [hh i]
      exact log_le_log (by exact_mod_cast ha₀ i) (by exact_mod_cast Nat.le_of_dvd hn (ha i))
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  let M := n * ∏ i, (a i - c i)
  have hM : 0 < M := Nat.mul_pos hn (Finset.prod_pos fun i _ => hf i)
  have hdiv : n ∣ M := dvd_mul_right _ _
  have hgood (w : FinPlace ℚ) (hw : w.abv (M : ℚ) = 1) (i) :
      w.abv (z i) = 1 ∧ w.abv (1 - z i) = 1 := by
    have hu := unit_of_dvd w hw ((ha i).trans hdiv)
    have hv := unit_of_dvd w hw ((hc' i).trans hdiv)
    have hdi : a i - c i ∣ M :=
      (Finset.dvd_prod_of_mem (fun j => a j - c j) (Finset.mem_univ i)).trans
        (dvd_mul_left _ _)
    have hdiff := unit_of_dvd w hw hdi
    rw [Nat.cast_sub (hca i).le] at hdiff
    rw [hq i]
    constructor
    · rw [map_div₀, hu, hv, div_one]
    · rw [w.abv.map_sub, div_sub_one (by exact_mod_cast (hc i).ne'), map_div₀, hdiff, hv, div_one]
  have hrad := radical_le z (fun i => (zero_lt_one.trans (hz i)).ne')
    (fun i => (hz i).ne') hM hgood
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin m)), ((a i - c i : ℕ) : ℝ) ≠ 0 :=
    fun i _ => by exact_mod_cast (hf i).ne'
  have hl : log (M : ℝ) = log n + ∑ i, log ((a i - c i : ℕ) : ℝ) := by
    unfold M
    rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hp),
      Real.log_prod hp]
  rw [hl] at hrad
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hsave i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  exact hrad.trans ((add_le_add_right hs (log n)).trans_eq (by ring))

end ShortDivisors

