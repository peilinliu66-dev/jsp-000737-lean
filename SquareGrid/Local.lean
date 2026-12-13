import SquareGrid.Select
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import OAI.NumberTheory.Transcendence.Arith.Place.Value

noncomputable section
open Finset
open scoped Classical
namespace SquareGrid

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open NumberField Real

private lemma log_step (v : FinPlace ℚ) : log v.step = step (Place.fin v) := by
  rw [FinPlace.step, Real.log_rpow (by exact_mod_cast v.resPrime.property.pos)]
  simp only [step, div_eq_mul_inv]
  ring

private lemma square_gap (v : FinPlace ℚ) {x y : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hsx : IsSquare x) (hsy : IsSquare y)
    (h : log (v.abv y) < log (v.abv x)) :
    2 * step (Place.fin v) ≤ log (v.abv x) - log (v.abv y) := by
  obtain ⟨a,rfl⟩ := hsx
  obtain ⟨b,rfl⟩ := hsy
  have ha := left_ne_zero_of_mul hx
  have hb := left_ne_zero_of_mul hy
  rw [← log_step v]
  simp only [map_mul, ← sq, log_pow] at h ⊢
  have hba : v.abv b < v.abv a := by
    apply (log_lt_log_iff (v.abv.pos hb) (v.abv.pos ha)).mp
    norm_num at h
    linarith
  have hv : v.step ≤ v.abv (a / b) := by
    apply le_of_not_gt
    intro he
    have hlo := (v.abv_lt_step_iff (a/b)).mp he
    rw [map_div₀] at hlo
    exact hba.not_ge ((div_le_one (v.abv.pos hb)).mp hlo)
  have hz := log_le_log v.step_pos hv
  rw [map_div₀, log_div (v.abv.pos ha).ne' (v.abv.pos hb).ne'] at hz
  norm_num
  linarith

variable {x : Cell → ℚ}

private lemma zero_lines (v : FinPlace ℚ) (hx : Rect x) :
    (∀ j : I, ∃ i : I, lam x (.fin v) (i,j) = 0) ∨
    (∀ i : I, ∃ j : I, lam x (.fin v) (i,j) = 0) := by
  by_contra! he
  obtain ⟨⟨c,hc⟩,⟨r,hr⟩⟩ := he
  let M := (Place.fin v).abvMax x
  have lt (p : Cell) (hp : lam x (.fin v) p ≠ 0) : v.abv (x p) < M :=
    lt_of_le_of_ne ((Place.fin v).le_abvMax (Set.finite_range x) p) (fun h =>
      hp (sub_eq_zero.mpr (congrArg log h.symm)))
  obtain ⟨⟨i,j⟩,hm⟩ := (Place.fin v).exists_eq_abvMax (Set.finite_range x)
  change v.abv (x (i,j)) = M at hm
  have hu (a b : ℚ) (ha : v.abv a < M) (hb : v.abv b < M) : v.abv (a+b) < M :=
    (v.isNonarchimedean a b).trans_lt (max_lt ha hb)
  have hz : v.abv (x (i,j)) < M := by
    rw [hx i j r c, sub_eq_add_neg]
    exact hu _ _ (lt _ (hc i)) (hu _ _ (lt _ (hr j)) (by simpa using lt _ (hr c)))
  exact hz.ne hm

lemma local_selection (hx : Rect x) (hn : ∀ i, x i ≠ 0) (hs : ∀ i, IsSquare (x i))
    (v : Place ℚ) :
    ∃ b, (4/9) * (∑ i, lam x v i) + localRad x v ≤ ∑ i, lam x v (idx b i) := by
  obtain ⟨k,hk⟩ := v.exists_eq_abvMax (Set.finite_range x)
  apply select_basis (lam x v) (lam_nonneg hn v)
    ⟨k, sub_eq_zero.mpr (congrArg log hk.symm)⟩ _ (localRad_nonneg _ _)
  intro hpos
  cases v with
  | inf v => simp [localRad_inf] at hpos
  | fin v =>
    refine ⟨?_, ?_, zero_lines v hx⟩
    · by_contra! he
      have hh (p : Cell) : (Place.fin v).abv (x p) = (Place.fin v).abvMax x := by
        have hp := le_antisymm (he p) (lam_nonneg hn (.fin v) p)
        have hm := (Place.fin v).abv.pos (hn k)
        rw [hk] at hm
        exact ((log_injOn_pos.eq_iff (show (Place.fin v).abvMax x ∈ Set.Ioi 0 from hm)
          (show (Place.fin v).abv (x p) ∈ Set.Ioi 0 from (Place.fin v).abv.pos (hn p))).mp
            (sub_eq_zero.mp hp)).symm
      exact hpos.ne' (localRad_eq_zero (fun i j => (hh i).trans (hh j).symm))
    · intro p hp
      unfold lam at hp ⊢
      rw [← hk] at hp ⊢
      exact (mul_le_mul_of_nonneg_left (localRad_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
        (square_gap v (hn k) (hn p) (hs k) (hs p) (sub_pos.mp hp))

lemma global_selection (hx : Rect x) (hn : ∀ i, x i ≠ 0) (hs : ∀ i, IsSquare (x i)) :
    ∃ sel : Place ℚ → Frame,
      (4/9) * (16 * projectiveHeight x) + radical x ≤
        Gauge.mean (fun v => ∑ i, lam x v (idx (sel v) i)) := by
  choose sel hsel using local_selection hx hn hs
  refine ⟨sel, ?_⟩
  have hr : Gauge.HasMean (localRad x) (radical x) :=
    ⟨localRad_fin hn, (radical_eq_mean x).symm⟩
  have h := ((Gauge.HasMean.const_mul (4/9) (hasMean_sum_lam x)).add hr).le
    (light_sum_lam x (fun v i => idx (sel v) i)).hasMean hsel
  simpa [Cell, I, Fintype.card_prod] using h

end SquareGrid
