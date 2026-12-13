import SquareGrid.Frames
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic

noncomputable section
open Finset
open scoped Classical
namespace SquareGrid


open MvPolynomial
open scoped NNRat

/-- A nonzero polynomial cannot vanish on a sufficiently large product
of finite sets. The coordinate sets need not coincide. -/
private lemma product_avoid {n : ℕ} {P : MvPolynomial (Fin n) ℚ} (hp : P ≠ 0) :
    ∃ K : ℕ, ∀ S : Fin n → Finset ℚ, (∀ i, K ≤ (S i).card) →
    ∃ z : Fin n → ℚ, (∀ i, z i ∈ S i) ∧ aeval z P ≠ 0 := by
  let K := (∑ i, P.degreeOf i) + 1
  have hk : 0 < K := Nat.succ_pos _
  refine ⟨K, fun S hs => ?_⟩
  by_contra! hz
  have h := schwartz_zippel_sum_degreeOf hp S
  have hall : ∀ z ∈ Fintype.piFinset S, eval z P = 0 := by
    intro z he
    rw [← MvPolynomial.aeval_eq_eval]
    exact hz z (Fintype.mem_piFinset.mp he)
  have hp' : (∏ i, ((S i).card : ℚ≥0)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast (hk.trans_le (hs i)).ne'
  rw [Finset.filter_true_of_mem hall, Fintype.card_piFinset, Nat.cast_prod, div_self hp'] at h
  have hk' : (0:ℚ≥0) < K := by exact_mod_cast hk
  have hh : (∑ i, ((P.degreeOf i : ℚ≥0) / (S i).card)) ≤
      ∑ i, (P.degreeOf i : ℚ≥0) / K := by
    exact sum_le_sum fun i _ => div_le_div_of_nonneg_left (by positivity) hk'
      (by exact_mod_cast hs i)
  rw [← Finset.sum_div, ← Nat.cast_sum] at hh
  have hlt : (∑ i, P.degreeOf i) < K := Nat.lt_succ_self _
  exact (h.trans hh).not_gt ((div_lt_one hk').mpr (by exact_mod_cast hlt))

lemma grid_avoid {ι : Type} [Fintype ι] {P : MvPolynomial ι ℚ} (hp : P ≠ 0) :
    ∃ K : ℕ, ∀ S : ι → Finset ℚ, (∀ i, K ≤ (S i).card) →
    ∃ z : ι → ℚ, (∀ i, z i ∈ S i) ∧ aeval z P ≠ 0 := by
  let e := Fintype.equivFin ι
  have hne : rename e P ≠ 0 := (map_ne_zero_iff _ (renameEquiv ℚ e).injective).mpr hp
  obtain ⟨K,hK⟩ := product_avoid hne
  refine ⟨K, fun S hs => ?_⟩
  obtain ⟨y,hy,h⟩ := hK (S ∘ e.symm) (fun k => hs _)
  rw [aeval_rename] at h
  exact ⟨y ∘ e, fun i => by simpa using hy (e i), h⟩

abbrev Param := I ⊕ I

def form (p : Cell) : MvPolynomial Param ℚ := X (.inl p.1) + X (.inr p.2)

def table (z : Param → ℚ) (p : Cell) : ℚ := z (.inl p.1) + z (.inr p.2)

lemma table_rect (z : Param → ℚ) : Rect (table z) := by
  intro i j r c
  simp only [table]
  ring

private def sectionMap : Param → MvPolynomial Coord ℚ
  | .inl i => X (.inl i)
  | .inr j => Fin.cases 0 (fun t => X (.inr t) - X (.inl 0)) j

lemma pull_ne {P : MvPolynomial Coord ℚ} (hp : P ≠ 0) :
    bind₁ (form ∘ idx base) P ≠ 0 := by
  have hs : (fun i => bind₁ sectionMap ((form ∘ idx base) i)) = X := by
    funext i
    cases i with
    | inl k => simp [form, idx, base, turn, sectionMap]
    | inr k => simp [form, idx, base, turn, sectionMap]
  intro he
  have hf := congrArg (bind₁ sectionMap) he
  rw [bind₁_bind₁, hs, bind₁_X_left, AlgHom.id_apply, map_zero] at hf
  exact hp hf

lemma form_ne (p : Cell) : form p ≠ 0 := by
  intro he
  have h := congrArg (aeval (fun _ : Param => (1:ℚ))) he
  norm_num [form] at h

lemma avoid_rectangle {P : MvPolynomial Coord ℚ} (hp : P ≠ 0) :
    ∃ K : ℕ, ∀ A B : Finset ℚ, K ≤ A.card → K ≤ B.card →
    ∃ z : Param → ℚ, (∀ i, z (.inl i) ∈ A) ∧ (∀ j, z (.inr j) ∈ B) ∧
      (∀ p, table z p ≠ 0) ∧ aeval (table z ∘ idx base) P ≠ 0 := by
  obtain ⟨K,hK⟩ := grid_avoid (mul_ne_zero (pull_ne hp)
    (prod_ne_zero_iff.mpr (fun p (_ : p ∈ univ) => form_ne p)))
  refine ⟨K, ?_⟩
  intro A B hA hB
  obtain ⟨z,hz,h⟩ := hK (Sum.elim (fun _ => A) (fun _ => B)) (by
    rintro (i|j)
    · exact hA
    · exact hB)
  rw [map_mul, aeval_bind₁, map_prod, mul_ne_zero_iff, prod_ne_zero_iff] at h
  have hf (p : Cell) : aeval z (form p) = table z p := by simp [form, table]
  refine ⟨z, fun i => hz (.inl i), fun j => hz (.inr j), fun p => ?_, ?_⟩
  · rw [← hf]
    exact h.2 p (mem_univ _)
  · simpa only [Function.comp_def, hf] using h.1

end SquareGrid
