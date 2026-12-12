import JSP784

open AdditiveCombinatorics Nat Filter

example : ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
    ((((Finset.antidiagonal n).filter (fun p : ℕ × ℕ =>
      (∀ q ∈ p.1.primeFactors, q^2 ∣ p.1) ∧
      (∀ q ∈ p.2.primeFactors, q^2 ∣ p.2))).card : ℕ) : ℝ) ≤ (n : ℝ) ^ (o n) := by
  obtain ⟨o, ho, ht⟩ := Erdos943.erdos_943
  refine ⟨o, ho, ?_⟩
  filter_upwards [ht] with n hn
  have he := sumRep_def (Nat.Powerful : Set ℕ) n
  apply le_trans _ hn
  apply Nat.cast_le.mpr
  refine le_trans ?_ he.ge
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp
  classical
  rw [Finset.mem_filter]
  exact hp

#print axioms Erdos943.total_count
#print axioms Erdos943.subpower
#print axioms Erdos943.erdos_943

