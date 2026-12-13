import SquareGrid.Frames
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Finset
open scoped Classical
namespace SquareGrid

variable (w : Cell → ℝ)

def total : ℝ := ∑ p, w p
def col (j : I) : ℝ := ∑ i : I, w (i,j)
def peak (j : I) : ℝ := (univ : Finset I).sup' univ_nonempty fun i => w (i,j)
def loss : ℝ := 4 * (∑ j, peak w j) - total w
def active : Finset I := univ.filter (fun j => 0 < peak w j)
def flip (p : Cell) : ℝ := w p.swap

lemma flip_flip : flip (flip w) = w := rfl

lemma total_flip : total (flip w) = total w :=
  Equiv.sum_comp (Equiv.prodComm I I) w

lemma col_sum : ∑ j, col w j = total w := by
  unfold col total
  rw [Fintype.sum_prod_type, sum_comm]

lemma peak_ge (i j : I) : w (i,j) ≤ peak w j :=
  le_sup' (f := fun k => w (k,j)) (mem_univ i)

lemma peak_attained (j : I) : ∃ i : I, w (i,j) = peak w j := by
  obtain ⟨i, -, h⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty (fun i => w (i,j))
  exact ⟨i,h.symm⟩

lemma loss_eq : loss w = ∑ j : I, (4 * peak w j - col w j) := by
  rw [sum_sub_distrib, ← mul_sum, col_sum]
  rfl

lemma col_loss (i j : I) : peak w j - w (i,j) ≤ 4 * peak w j - col w j := by
  have h := single_le_sum (s := univ) (f := fun k => peak w j - w (k,j))
    (fun k _ => sub_nonneg.mpr (peak_ge w k j)) (mem_univ i)
  simpa [sum_sub_distrib, col, I] using h

lemma loss_le_total_loss (j : I) : 4 * peak w j - col w j ≤ loss w := by
  rw [loss_eq]
  exact single_le_sum (f := fun c => 4 * peak w c - col w c)
    (fun c _ => (sub_nonneg.mpr (peak_ge w 0 c)).trans (col_loss w 0 c)) (mem_univ j)

/-- A zero entry gives a uniform gain even at the real place. -/
lemma small_total {D : ℝ} (hc : loss w ≤ D) (hr : loss (flip w) ≤ D)
    (hz : ∃ p, w p = 0) : total w ≤ 20 * D := by
  obtain ⟨⟨i,j⟩, he⟩ := hz
  have hj := col_loss w i j
  rw [he] at hj
  have ht := loss_le_total_loss w j
  have h1 : col w j ≤ 4 * D := by linarith [peak_ge w i j]
  have h2 := sum_le_sum (s := univ) (fun k _ => col_loss (flip w) j k)
  rw [sum_sub_distrib, ← loss_eq] at h2
  change (∑ k, peak (flip w) k) - col w j ≤ loss (flip w) at h2
  have h3 := h2.trans hr
  have h4 := (sub_nonneg.mpr (peak_ge (flip w) i j)).trans ((col_loss (flip w) i j).trans (loss_le_total_loss (flip w) j))
  unfold loss at h4
  rw [total_flip] at h4
  linarith

/-- Removing inactive rows bounds each column. -/
lemma col_sparse (hw : ∀ p, 0 ≤ w p) (j : I) :
    col w j ≤ ((active (flip w)).card : ℝ) * peak w j := by
  have hz (i : I) (hi : i ∉ active (flip w)) : w (i,j) = 0 := by
    have hn : peak (flip w) i ≤ 0 := le_of_not_gt fun h =>
      hi (mem_filter.mpr ⟨mem_univ i, h⟩)
    exact le_antisymm ((peak_ge (flip w) j i).trans hn) (hw _)
  unfold col
  rw [← sum_subset (subset_univ (active (flip w))) (fun i _ hi => hz i hi)]
  simpa using sum_le_card_nsmul (active (flip w)) (fun i => w (i,j)) (peak w j)
    (fun i _ => peak_ge w i j)

lemma loss_sparse (hw : ∀ p, 0 ≤ w p) :
    (4 - ((active (flip w)).card : ℝ)) * ∑ j, peak w j ≤ loss w := by
  have h := sum_le_sum (s := univ) (fun j _ => col_sparse w hw j)
  rw [col_sum, ← mul_sum] at h
  unfold loss
  linarith

lemma peaks_lower (hw : ∀ p, 0 ≤ w p) {r : ℝ}
    (hgap : ∀ p, 0 < w p → 2*r ≤ w p) :
    ((active w).card : ℝ) * (2*r) ≤ ∑ j, peak w j := by
  have h := sum_le_sum (s := active w) (f := fun _ => 2*r) (g := peak w) (by
    intro j hj
    obtain ⟨i,hi⟩ := peak_attained w j
    rw [← hi]
    exact hgap _ (hi.symm ▸ (mem_filter.mp hj).2 : 0 < w (i,j)))
  simpa using h.trans (sum_le_univ_sum_of_nonneg (fun j => (hw _).trans (peak_ge w 0 j)))

lemma oriented_gain {D r : ℝ} (hw : ∀ p, 0 ≤ w p) (hp : ∃ p, 0 < w p)
    (hc : loss w ≤ D) (hr : loss (flip w) ≤ D) (hr0 : 0 ≤ r)
    (hgap : ∀ p, 0 < w p → 2*r ≤ w p)
    (hz : ∀ j : I, ∃ i : I, w (i,j) = 0) :
    total w / 27 + 16/3*r ≤ D := by
  have hcol (j : I) : peak w j ≤ 4 * peak w j - col w j := by
    obtain ⟨i,hi⟩ := hz j
    simpa [hi] using col_loss w i j
  have ha := sum_le_sum (s := univ) (fun j _ => hcol j)
  rw [← loss_eq] at ha
  have hs : total w ≤ 3 * D := by unfold loss at ha hc; linarith
  have cp := peaks_lower w hw hgap
  have rp := peaks_lower (flip w) (fun p => hw p.swap) (fun p => hgap p.swap)
  obtain ⟨⟨i,j⟩,hij⟩ := hp
  have pos : (1:ℝ) ≤ (active w).card := by
    exact_mod_cast card_pos.mpr (show (active w).Nonempty from
      ⟨j, mem_filter.mpr ⟨mem_univ _, hij.trans_le (peak_ge w i j)⟩⟩)
  have pos' : (1:ℝ) ≤ (active (flip w)).card := by
    exact_mod_cast card_pos.mpr (show (active (flip w)).Nonempty from
      ⟨i, mem_filter.mpr ⟨mem_univ _, hij.trans_le (peak_ge (flip w) j i)⟩⟩)
  have hc' := loss_sparse w hw
  have hr' := loss_sparse (flip w) (fun p => hw p.swap)
  rw [flip_flip] at hr'
  have h6 : 6 * r ≤ D := by
    by_cases h : 3 ≤ (active w).card
    · have h' : (3:ℝ) ≤ (active w).card := by exact_mod_cast h
      nlinarith
    have h' : ((active w).card : ℝ) ≤ 2 := by exact_mod_cast (show (active w).card ≤ 2 by omega)
    by_cases k : 2 ≤ (active (flip w)).card
    · have k' : (2:ℝ) ≤ (active (flip w)).card := by exact_mod_cast k
      have hh : 4*r ≤ ∑ i, peak (flip w) i := by nlinarith
      nlinarith
    · have k' : ((active (flip w)).card : ℝ) ≤ 1 := by
        exact_mod_cast (show (active (flip w)).card ≤ 1 by omega)
      have hh : 2*r ≤ ∑ i, peak w i := by nlinarith
      nlinarith
  linarith

end SquareGrid
