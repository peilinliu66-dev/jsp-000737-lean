import JSP303

open Filter Asymptotics Finset

example : ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n in atTop,
      ((∏ m ∈ Ico n (n+k),
        ∏ p ∈ m.factorization.support with 2 ≤ m.factorization p, p ^ m.factorization p : ℕ) : ℝ) ≤
        (n:ℝ) ^ (2 + e n) :=
  Erdos367.erdos_367.parts.i

#print axioms Erdos367.erdos_367.parts.i
#print axioms Erdos367.erdos_367.parts.ii
#print axioms Erdos367.not_quadratic
#print axioms Erdos367.erdos_367.variants.k_le_two
#print axioms Erdos367.erdos_367.variants.higher_full_parts
#print axioms Erdos367.universal_counterexample

