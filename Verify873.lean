import JSP724

example : ∀ ε > (0 : ℝ), ∃ k : ℕ,
    ∀ a : ℕ → ℕ, 0 < a 0 → StrictMono a → ∀ X > (0 : ℝ),
      ({i : ℕ | ((Finset.range k).lcm (fun m => a (i + m)) : ℕ) < X}.encard : EReal) <
        (X^ε).toEReal :=
  Erdos873.uniform

#print axioms Erdos873.uniform
#print axioms Erdos873.erdos_873

