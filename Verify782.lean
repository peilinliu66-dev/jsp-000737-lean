import JSP642

example : ¬ (∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧
    (∀ i < k, IsSquare (x i)) ∧
    ∀ i, i + 1 < k → x i + d ≤ x (i+1) ∧ x (i+1) ≤ x i + d + C) :=
  Erdos782.erdos_782.parts.i

example : ¬ (∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ), (∀ i, b i ≠ 0) ∧
    {x : ℤ | ∃ ε : Finset (Fin d), x = a + ∑ i ∈ ε, b i} ⊆ {n : ℤ | IsSquare n}) :=
  Erdos782.erdos_782.parts.ii

#print axioms Erdos782.erdos_782.parts.i
#print axioms Erdos782.erdos_782.parts.ii
