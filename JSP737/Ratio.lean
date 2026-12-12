import JSP737.Basic

noncomputable section

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Real
open scoped Classical

namespace ShortDivisors

/-- The reduced numerator and denominator both divide n. The log of their difference
saves δ log n compared with the height, uniformly in the base divisor. -/
lemma ratio_data {n b d : ℕ} {δ : ℝ} (hb : 0 < b) (hbd : b < d)
    (hb' : b ∣ n) (hd' : d ∣ n) (hn : 0 < n)
    (hclose : (d : ℝ) ≤ b * (1 + (n : ℝ) ^ (-δ))) :
    let x : ℚ := (d : ℚ) / b
    1 < x ∧ ∃ a c : ℕ, 0 < c ∧ c < a ∧ a ∣ n ∧ c ∣ n ∧
      x = (a : ℚ) / c ∧ height x = log a ∧
      log ((a - c : ℕ) : ℝ) ≤ height x - δ * log n := by
  intro x
  have hx : 1 < x := by
    unfold x
    rw [lt_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hbd
  let a := x.num.natAbs
  let c := x.den
  have hc : 0 < c := x.den_pos
  have hnum : (a : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (by linarith))
  have hr : x = (a : ℚ) / c := by
    rw [← Rat.num_div_den x, ← hnum]
    simp [c]
  have hca : c < a := by
    rw [hr, lt_div_iff₀ (by positivity), one_mul] at hx
    exact_mod_cast hx
  have hcross : a * b = d * c := by
    have hh : (a : ℚ) * b = (d : ℚ) * c :=
      (div_eq_div_iff (by positivity) (by positivity)).mp hr.symm
    exact_mod_cast hh
  have hac : Nat.Coprime a c := x.reduced
  have ha : a ∣ d := hac.dvd_of_dvd_mul_right (hcross ▸ dvd_mul_right a b)
  have hcb : c ∣ b := hac.symm.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_left c d)
  have hh : height x = log a := by
    rw [height_eq, Module.finrank_self, Rat.logHeight₁_eq_log_max, max_eq_left hca.le]
    simp [a]
  refine ⟨hx, a, c, hc, hca, ha.trans hd', hcb.trans hb', hr, hh, ?_⟩
  have hnc : (a : ℝ) * b = (d : ℝ) * c := by exact_mod_cast hcross
  have hcl : (a : ℝ) ≤ (1 + (n : ℝ)^(-δ)) * c := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < b by positivity)
    rw [hnc]
    convert mul_le_mul_of_nonneg_right hclose (show (0:ℝ) ≤ c by positivity) using 1
    ring
  have hdif : ((a - c : ℕ) : ℝ) ≤ (a : ℝ) * (n : ℝ) ^ (-δ) := by
    rw [Nat.cast_sub hca.le]
    have ht := mul_le_mul_of_nonneg_right (show (c:ℝ) ≤ a by exact_mod_cast hca.le)
      (show 0 ≤ (n : ℝ)^(-δ) by positivity)
    linarith
  have hpos : 0 < a - c := Nat.sub_pos_of_lt hca
  have hlog := log_le_log (by positivity) hdif
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)] at hlog
  rw [hh]
  linarith

end ShortDivisors

