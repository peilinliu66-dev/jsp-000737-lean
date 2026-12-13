import JSP146

open Filter
open scoped Topology

example : ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
    Tendsto (fun x : ℝ => 1 / x * ∑ n ∈
      (Finset.Icc 0 ⌊x⌋₊).preimage (Nat.nth Squarefree)
        (Nat.nth_injective Nat.squarefree_infinite).injOn,
        ((Nat.nth Squarefree (n + 1) : ℝ) - Nat.nth Squarefree n) ^ α)
      atTop (𝓝 β) :=
  Erdos145.erdos_145

#print axioms Erdos145.tail
#print axioms Erdos145.density
#print axioms Erdos145.erdos_145
