import SquareGrid.Local
import Mathlib.NumberTheory.Height.NumberField

noncomputable section
open Finset
open scoped Classical
namespace SquareGrid

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open NumberField Real

open MvPolynomial

variable {x : Cell → ℚ}

lemma ratio_bound (hn : ∀ i, x i ≠ 0) (i j : Cell) :
    height (x i / x j) ≤ projectiveHeight x := by
  apply (OAI.NumberTheory.ABC.hasMean_height_div (x i) (x j)).le
    (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range x))
  intro v
  exact log_le_log ((v.abv.pos (hn i)).trans_le (le_max_left _ _))
    (max_le (v.le_abvMax (Set.finite_range _) _) (v.le_abvMax (Set.finite_range _) _))

/-- Apply OpenAI's linear forms estimate with 7 basis coordinates and 16 values.
    All but a fixed hypersurface of square rectangles have bounded height. -/
theorem bounded :
    ∃ (P : MvPolynomial Coord ℚ) (B : ℝ), P ≠ 0 ∧
    ∀ x : Cell → ℚ, Rect x → (∀ i, x i ≠ 0) → (∀ i, IsSquare (x i)) →
    aeval (x ∘ idx base) P ≠ 0 → projectiveHeight x ≤ B := by
  obtain ⟨P,hp,-,h⟩ := (uniformFormsBound Coord Frame).2 Cell idx base matrix 1411200
    (by simp [Coord, I, Fintype.card_sum])
  obtain ⟨C,hC⟩ := h 1 (by norm_num)
  refine ⟨P, 18 * (C * cost 1 ℚ), hp, ?_⟩
  intro x hx hn hs hne
  obtain ⟨sel,hsel⟩ := global_selection hx hn hs
  have hu := hC ℚ x hne hn (fun b => frame_relation b hx) sel
  have hfac : factor Coord Cell 1411200 = (7:ℝ) + 1/18 := by
    norm_num [factor, Coord, Cell, I, Fintype.card_sum, Fintype.card_prod]
  rw [hfac] at hu
  linarith

/-- One polynomial (also excluding finitely many coordinate ratios) vanishes on
    every nonzero rational square rectangle. -/
theorem obstruction :
    ∃ P : MvPolynomial Coord ℚ, P ≠ 0 ∧
    ∀ x : Cell → ℚ, Rect x → (∀ i, x i ≠ 0) → (∀ i, IsSquare (x i)) →
    aeval (x ∘ idx base) P = 0 := by
  obtain ⟨P,B,hp,h⟩ := bounded
  have hf : {q : ℚ | Height.logHeight₁ q ≤ B}.Finite := Northcott.finite_le _
  let f : ℚ → MvPolynomial Coord ℚ := fun q => X (.inl 1) - C q * X (.inl 0)
  have fn (q : ℚ) : f q ≠ 0 := by
    intro he
    have hh := congrArg (aeval (fun k : Coord => if k = Sum.inl 1 then (1:ℚ) else 0)) he
    norm_num [f] at hh
  refine ⟨P * ∏ q ∈ hf.toFinset, f q, mul_ne_zero hp
    (prod_ne_zero_iff.mpr fun q _ => fn q), ?_⟩
  intro x hx hn hs
  rw [map_mul]
  by_cases h0 : aeval (x ∘ idx base) P = 0
  · rw [h0, zero_mul]
  apply mul_eq_zero_of_right
  rw [map_prod]
  let q := x (1,0) / x (0,0)
  have hq : q ∈ hf.toFinset := by
    rw [Set.Finite.mem_toFinset]
    change Height.logHeight₁ q ≤ B
    have hle : height q ≤ B := (ratio_bound hn _ _).trans (h x hx hn hs h0)
    simpa [height_eq] using hle
  refine prod_eq_zero hq ?_
  simp only [f, map_sub, aeval_X, map_mul, aeval_C, Function.comp_apply]
  change x (1,0) - q * x (0,0) = 0
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hn _)).symm

end SquareGrid
