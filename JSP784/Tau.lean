import JSP737.Divisors

noncomputable section

open Finset Real
open scoped Classical

namespace Erdos943

/-- Bound the whole divisor count by applying the relative-interval result
to bins of width 1/(2 n^δ) on the logarithmic scale. -/
theorem tau_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) ≤ K * ((n : ℝ) ^ δ)^2 := by
  obtain ⟨B, hB⟩ := ShortDivisors.short_interval δ hδ
  refine ⟨(B + 1 : ℝ) * (2/δ + 1), by positivity, ?_⟩
  intro n hn
  let x := (n : ℝ)^δ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ x := Real.one_le_rpow hn' hδ.le
  have hxp : 0 < x := zero_lt_one.trans_le hx
  let f := fun d : ℕ => ⌊log d * (2*x)⌋₊
  let R := range (f n + 1)
  have hmaps (a) (ha : a ∈ n.divisors) : f a ∈ R := by
    have hd := (Nat.mem_divisors.mp ha).1
    have hap := Nat.pos_of_dvd_of_pos hd hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd hn hd)) (by positivity))))
  have hg : 1/(2*x) ≤ log (1 + (n:ℝ)^(-δ)) := by
    rw [Real.rpow_neg (by positivity)]
    have ht : 0 < x⁻¹ := by positivity
    have hle : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x⁻¹ by positivity)
    apply le_trans _ h
    rw [show 1/(2*x) = x⁻¹ / 2 by ring, le_sub_comm, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have hc : n.divisors.card ≤ B * (f n + 1) := by
    rw [← card_range (f n+1)]
    apply card_le_mul_card_image_of_maps_to hmaps
    intro i _
    apply hB n hn (exp (i / (2*x))) (exp_pos _)
    intro d hd
    obtain ⟨hdiv, he⟩ := mem_filter.mp hd
    have hd' := (Nat.mem_divisors.mp hdiv).1
    have hdp := Nat.pos_of_dvd_of_pos hd' hn
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hdp
    have hd0 : 0 < (d:ℝ) := by positivity
    subst i
    refine ⟨hd', ?_, ?_⟩
    · rw [← Real.le_log_iff_exp_le hd0, div_le_iff₀ (by positivity)]
      exact Nat.floor_le (mul_nonneg (Real.log_nonneg hd1) (by positivity))
    · rw [← Real.log_le_log_iff hd0 (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_exp]
      refine le_trans ?_ (add_le_add_right hg _)
      rw [← add_div, le_div_iff₀ (by positivity)]
      exact (Nat.lt_floor_add_one _).le
  have hc' : (n.divisors.card : ℝ) ≤ (B:ℝ) * ((f n : ℝ) + 1) := by exact_mod_cast hc
  have hlog := Real.log_le_sub_one_of_pos hxp
  change log ((n : ℝ)^δ) ≤ x - 1 at hlog
  rw [Real.log_rpow (by positivity)] at hlog
  have h₁ : (f n : ℝ) ≤ log n * (2*x) := Nat.floor_le
    (mul_nonneg (Real.log_nonneg hn') (by positivity))
  have h₂ : log n * (2*x) ≤ 2/δ * x^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_right hlog hxp.le]
  have h₃ : (f n : ℝ) + 1 ≤ (2/δ + 1) * x^2 := by
    nlinarith [h₁.trans h₂, one_le_pow₀ hx (n := 2)]
  rw [mul_assoc]
  exact hc'.trans (mul_le_mul (by linarith) h₃ (by positivity) (by positivity))

end Erdos943

