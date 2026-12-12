import JSP777

open Filter Finset

example : ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    let N := ∏ m ∈ Icc n (n+ℓ), m
    ((∏ p ∈ N.factorization.support with 2 ≤ N.factorization p,
      p ^ N.factorization p : ℕ) : ℝ) < (n:ℝ) ^ (2+ε) :=
  Erdos935.erdos_935.parts.i

#print axioms Erdos935.erdos_935.parts.i
#print axioms Erdos935.erdos_935.parts.ii
#print axioms Erdos935.erdos_935.parts.iii

