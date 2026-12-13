import JSP736

example : ¬ (∀ k ≥ 1, ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = k ∧
    (⋂ n ∈ Ns, {d : ℕ | ∃ a b : ℕ, n = a * b ∧ (d : ℤ) = |(a : ℤ) - b|}).ncard ≥ k) :=
  Erdos885.erdos_885

#print axioms SquareGrid.rational_bound
#print axioms Erdos885.uniform
#print axioms Erdos885.erdos_885
