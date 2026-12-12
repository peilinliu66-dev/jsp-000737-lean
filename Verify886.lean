import JSP737

open Nat Filter Erdos886

example : ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ((divisors n).filter (fun d : ℕ =>
      (n : ℝ) ^ (1/2 : ℝ) < d ∧ (d : ℝ) < (n : ℝ) ^ (1/2 : ℝ) +
        (n : ℝ) ^ (1/2 - ε))).card ≤ K := by
  simpa only [Erdos886Divisors, one_mul] using erdos_886

#print axioms ShortDivisors.short_interval
#print axioms Erdos886.erdos_886

