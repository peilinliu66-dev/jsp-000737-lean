import JSP777.Parts

noncomputable section

open Filter Finset Real NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open scoped Classical

namespace Consecutive

open Erdos367

lemma F_eq (n k : ℕ) : F k n = ∏ m ∈ Ico n (n+k), m := by
  rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  exact Fin.prod_univ_eq_prod_range (fun i => n+i) _

lemma F_bound {n k : ℕ} (h : k ≤ n) : F k n ≤ (2*n)^k := by
  have hu := prod_le_pow_card univ (fun i : Fin k => n+i.val) (2*n)
    (fun i _ => by omega)
  simpa only [F, card_univ, Fintype.card_fin] using hu

/-- Uniform in the starting point for each fixed block length. -/
theorem upper (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (B 2 (F k n) : ℝ) < (n:ℝ) ^ (2+ε) := by
  let η := min (ε/4) 1
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := min_le_right _ _
  have hη'' : η ≤ ε/4 := min_le_left _ _
  letI : NeZero k := ⟨by omega⟩
  letI : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  obtain ⟨A, hA⟩ := bound k η hη hη'
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hA, eventually_ge_atTop k,
    hl.eventually (eventually_gt_atTop ((2*A + 2*k*log 2)/(ε - 2*η)))] with n hrad hkn hlong
  have hn : 0 < n := by omega
  have hnR : (0:ℝ) < n := by positivity
  have hF : 0 < F k n := F_pos _ hn
  have hB := B_pos 2 (F k n)
  have hr := rad_pos (F k n)
  have hlog := Real.log_le_log (show (0:ℝ) < (rad (F k n) : ℝ)^2 * B 2 (F k n) by positivity)
    (show (rad (F k n) : ℝ)^2 * B 2 (F k n) ≤ (F k n : ℝ)^2 by exact_mod_cast B_upper hF)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hlog
  have hlog' := Real.log_le_log (show (0:ℝ) < F k n by positivity)
    (show (F k n:ℝ) ≤ (2*(n:ℝ))^k by exact_mod_cast F_bound hkn)
  rw [log_pow, log_mul (by norm_num) hnR.ne'] at hlog'
  have he := (div_lt_iff₀ (show 0 < ε-2*η by linarith)).mp hlong
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_rpow hnR]
  norm_num at hlog
  linarith only [hlog, hlog', hrad, he]

lemma lower_product (k : ℕ) (hk : 3 ≤ k) (C : ℝ)
    (ht : ∃ᶠ n : ℕ in atTop, 0 < n ∧ C * (n:ℝ)^2 <
      (B 2 n : ℝ) * B 2 (n+1) * B 2 (n+2)) :
    ∃ᶠ n : ℕ in atTop, 0 < n ∧ C * (n:ℝ)^2 <
      ((∏ m ∈ Ico n (n+k), B 2 m : ℕ) : ℝ) := by
  refine ht.mono ?_
  intro n h
  refine ⟨h.1, h.2.trans_le ?_⟩
  have hsub : Ico n (n+3) ⊆ Ico n (n+k) := by
    intro x hx
    have := mem_Ico.mp hx
    exact mem_Ico.mpr (by omega)
  have hu := prod_le_prod_of_subset_of_one_le (f := B 2) hsub
    (fun m _ _ => show 1 ≤ B 2 m from B_pos 2 m)
  rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, prod_range_succ, prod_range_succ,
    prod_range_one, Nat.add_zero] at hu
  exact_mod_cast hu

end Consecutive

