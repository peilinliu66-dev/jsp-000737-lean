import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import JSP737.Basic

noncomputable section

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Real
open scoped Classical

namespace ShortDivisors

open scoped NNRat

/-- A nonzero polynomial cannot vanish on a sufficiently large Cartesian power. -/
lemma avoid {m : ℕ} {P : MvPolynomial (Fin m) ℚ} (hP : P ≠ 0) (T : Finset ℚ)
    (hcard : P.totalDegree < T.card) :
    ∃ z : Fin m → ℚ, (∀ i, z i ∈ T) ∧ MvPolynomial.aeval z P ≠ 0 := by
  by_contra! h
  have ht : 0 < T.card := Nat.zero_lt_of_lt hcard
  have hall : ∀ z ∈ Fintype.piFinset (fun _ : Fin m => T), MvPolynomial.eval z P = 0 := by
    intro z hz
    rw [← MvPolynomial.aeval_eq_eval]
    exact h z (Fintype.mem_piFinset.mp hz)
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hP T
  rw [Finset.filter_true_of_mem hall, Fintype.card_piFinset] at hsz
  have hn : (T.card : ℚ≥0) ^ m ≠ 0 := by positivity
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    div_self hn] at hsz
  exact hsz.not_gt ((div_lt_one (by positivity)).mpr (by exact_mod_cast hcard))

end ShortDivisors

