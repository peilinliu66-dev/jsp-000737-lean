import JSP738

open Filter Finset Real Erdos887

example : ∃ K : ℕ, ∀ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ((Nat.divisors n).filter (fun d : ℕ =>
      √n < d ∧ (d : ℝ) < √n + C * n^((1 : ℝ) / 4))).card ≤ K := by
  obtain ⟨K, hK⟩ := erdos_887.parts.ii
  refine ⟨K, fun C hC => ?_⟩
  filter_upwards [hK C hC] with n hn
  refine le_trans (Finset.card_le_card ?_) hn
  intro d hd
  obtain ⟨h, h₁, h₂⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
    ⟨(Nat.floor_lt (by positivity)).mpr h₁, Nat.lt_ceil.mpr h₂⟩, (Nat.mem_divisors.mp h).1⟩

#print axioms Erdos887.uniform_bound
#print axioms Erdos887.erdos_887.parts.i
#print axioms Erdos887.erdos_887.parts.ii

