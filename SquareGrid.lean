import SquareGrid.Avoid
import SquareGrid.Height

/-!
A bound on the smaller side of an additive rectangle of rational squares.
The proof uses OpenAI's linear forms bound, then Northcott and Schwartz–Zippel.
-/

noncomputable section
open Finset
open scoped Classical
namespace SquareGrid


/-- No arbitrarily large complete bipartite graphs of square sums in ℚ.
No restriction on the signs of the summands or on zero sums. -/
theorem rational_bound :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ A B : Finset ℚ, K ≤ A.card → K ≤ B.card →
      (∀ a ∈ A, ∀ b ∈ B, IsSquare (a + b)) → False := by
  obtain ⟨P,hp,ho⟩ := obstruction
  obtain ⟨K,hK⟩ := avoid_rectangle hp
  refine ⟨max 2 K, le_max_left _ _, ?_⟩
  intro A B hA hB hs
  obtain ⟨z,ha,hb,hn,he⟩ := hK A B ((le_max_right _ _).trans hA) ((le_max_right _ _).trans hB)
  exact he (ho _ (table_rect z) hn (fun p => hs _ (ha p.1) _ (hb p.2)))

theorem integer_bound :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ A B : Finset ℤ, K ≤ A.card → K ≤ B.card →
      (∀ a ∈ A, ∀ b ∈ B, IsSquare (a + b)) → False := by
  obtain ⟨K,hk,h⟩ := rational_bound
  refine ⟨K,hk,?_⟩
  intro A B hA hB hs
  have hi : Function.Injective (fun x : ℤ => (x : ℚ)) := Int.cast_injective
  apply h (A.image fun a : ℤ => (a:ℚ)) (B.image fun b : ℤ => (b:ℚ))
  · rwa [card_image_of_injective _ hi]
  · rwa [card_image_of_injective _ hi]
  intro a ha b hb
  obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
  obtain ⟨t,ht⟩ := hs m hm n hn
  exact ⟨(t:ℚ), by exact_mod_cast ht⟩

end SquareGrid
