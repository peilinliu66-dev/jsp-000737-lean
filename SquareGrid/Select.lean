import SquareGrid.Weights

noncomputable section
open Finset
open scoped Classical
namespace SquareGrid

variable (w : Cell → ℝ)

def score (b : Frame) : ℝ := ∑ i, w (idx b i)

lemma score_formula (o : Bool) (c : I) (f : I → I) :
    score w (o,c,f) + w (turn o (f c,c)) =
      col (w ∘ turn o) c + ∑ j, w (turn o (f j,j)) := by
  let g : I → ℝ := fun j => w (turn o (f j,j))
  have h := Equiv.sum_comp (Equiv.swap (0:I) c) g
  rw [Fin.sum_univ_succ, Equiv.swap_apply_left] at h
  unfold score
  rw [Fintype.sum_sum_type, ← h]
  simp only [idx, col, Function.comp_apply, g]
  ring

lemma score_average (o : Bool) {M : ℝ} (hM : ∀ b, score w b ≤ M) :
    7 * total (w ∘ turn o) + 3 * loss (w ∘ turn o) ≤ 16 * M := by
  let v := w ∘ turn o
  choose f hf using peak_attained v
  have he : ∀ j, w (turn o (f j,j)) = peak v j := hf
  have hi (c : I) : col v c + (∑ j, peak v j) - peak v c ≤ M := by
    have h := score_formula w o c f
    simp only [he] at h
    change score w (o,c,f) + peak v c = col v c + ∑ j, peak v j at h
    linarith [hM (o,c,f)]
  have hs := sum_le_sum (s := univ) (fun j _ => hi j)
  rw [sum_sub_distrib, sum_add_distrib, col_sum] at hs
  simp only [sum_const, card_univ, I, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  change 7 * total v + 3 * loss v ≤ 16 * M
  unfold loss
  linarith

/-- At every place a basis pays the radical with a strict margin above 7/16. -/
lemma select_basis (hw : ∀ p, 0 ≤ w p) (hz : ∃ p, w p = 0)
    (r : ℝ) (hr0 : 0 ≤ r)
    (hfin : 0 < r → (∃ p, 0 < w p) ∧ (∀ p, 0 < w p → 2*r ≤ w p) ∧
        ((∀ j : I, ∃ i : I, w (i,j) = 0) ∨ (∀ i : I, ∃ j : I, w (i,j) = 0))) :
    ∃ b, 4/9 * total w + r ≤ score w b := by
  obtain ⟨b, -, hb⟩ := exists_max_image univ (score w) univ_nonempty
  have hu : ∀ d, score w d ≤ score w b := fun d => hb d (mem_univ _)
  have h1 : 7 * total w + 3 * loss w ≤ 16 * score w b := score_average w false hu
  have h2 : 7 * total (flip w) + 3 * loss (flip w) ≤ 16 * score w b := score_average w true hu
  rw [total_flip] at h2
  let D := max (loss w) (loss (flip w))
  have h3 : 7 * total w + 3 * D ≤ 16 * score w b := by
    unfold D
    cases max_choice (loss w) (loss (flip w)) with
    | inl h => rwa [h]
    | inr h => rwa [h]
  have hc : loss w ≤ D := le_max_left _ _
  have hr : loss (flip w) ≤ D := le_max_right _ _
  refine ⟨b, ?_⟩
  rcases hr0.eq_or_lt with he|he
  · have hn : 0 ≤ total w := sum_nonneg (fun p _ => hw p)
    linarith [small_total w hc hr hz]
  obtain ⟨hp,hgap,ho|ho⟩ := hfin he
  · linarith [oriented_gain w hw hp hc hr hr0 hgap ho]
  · obtain ⟨p,hp⟩ := hp
    have h := oriented_gain (flip w) (fun p => hw p.swap) ⟨p.swap,hp⟩ hr hc hr0
      (fun p => hgap p.swap) ho
    rw [total_flip] at h
    linarith

end SquareGrid
