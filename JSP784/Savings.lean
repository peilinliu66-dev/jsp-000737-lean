import JSP784.Factors
import JSP737.Grid
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

noncomputable section

open Finset Real
open scoped Classical

namespace Erdos943

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Unbounded (cost)
open ShortDivisors

/-- A large residual factor saves height in the contribution of primes outside n. -/
lemma saving {n g m a b : ℕ} (hn : 0 < n) (h : Pair n g m a b) {δ : ℝ}
    (he : (n : ℝ) ^ δ < (remPart n a : ℝ) ∨ (n : ℝ) ^ δ < (remPart n b : ℝ)) :
    log ((away n a * away n b : ℕ) : ℝ) ≤ log m - δ / 2 * log n := by
  obtain ⟨hp, hx⟩ := h.positive hn
  obtain ⟨hq, hy⟩ := h.flip.positive hn
  have hm : 0 < m := h.sum ▸ Nat.add_pos_left h.pos _
  have ha : (remPart n a : ℝ) * (away n a : ℝ)^2 ≤ (m:ℝ) := by
    exact_mod_cast (h.split hn).le.trans (by have := h.sum; omega)
  have hb : (remPart n b : ℝ) * (away n b : ℝ)^2 ≤ (m:ℝ) := by
    exact_mod_cast (h.flip.split hn).le.trans (by have := h.sum; omega)
  have h₁ := Real.log_le_log (by positivity) ha
  have h₂ := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h₁ h₂
  have hs : (n : ℝ) ^ δ ≤ (remPart n a : ℝ) * remPart n b := by
    rcases he with hl|hl
    · exact hl.le.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hq))
    · exact hl.le.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hp))
  have h₃ := Real.log_le_log (by positivity) hs
  rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity)] at h₃
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  norm_num at h₁ h₂
  linarith

/-- Uniformly few exceptional primitive pairs for each common divisor. -/
theorem exceptional (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ n g m : ℕ, 0 < n → ∀ S : Finset ℕ,
      (∀ a ∈ S, Pair n g m a (m-a) ∧
        ((n : ℝ)^δ < remPart n a ∨ (n : ℝ)^δ < remPart n (m-a))) → S.card ≤ B := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / δ)
  have hk' : 0 < (k : ℝ) * (δ / 2 - δ / 4) - 1 := by
    linarith [(div_lt_iff₀ hδ).mp hk]
  obtain ⟨P, hp, hc⟩ := jointRadicalBound (Fin k) (δ / 4) (by positivity)
  obtain ⟨C, huv⟩ := hc 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (C * cost 1 ℚ / (k * (δ / 2 - δ / 4) - 1)))
  refine ⟨max N P.totalDegree, ?_⟩
  intro n g m hn S hS
  by_cases hem : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hem]
  obtain ⟨u, hu⟩ := hem
  have hu' := (hS u hu).1
  have hm : 0 < m := by have := hu'.sum; have := hu'.pos; omega
  have hmn : m ∣ n := hu'.scale ▸ dvd_mul_left _ _
  have hmle := Nat.le_of_dvd hn hmn
  have hlt (a) (ha : a ∈ S) : a < m := by have := (hS a ha).1.pos'; omega
  by_cases hnN : n < N
  · have hsub : S ⊆ range N := fun d hd => mem_range.mpr ((hlt d hd).trans (hmle.trans_lt hnN))
    exact (card_le_card hsub).trans (by simp)
  refine le_trans ?_ (le_max_right _ _)
  by_contra! hcard
  let T := S.image (fun a : ℕ => (a : ℚ)/m)
  have ht : T.card = S.card := by
    apply card_image_of_injOn
    intro d _ e _ he
    exact_mod_cast (div_left_inj' (by positivity : (m : ℚ) ≠ 0)).mp he
  obtain ⟨z, hz, hzP⟩ := avoid hp T (by omega)
  choose a ha he using (fun i => mem_image.mp (hz i))
  let b := fun i => m - a i
  have hh (i) : Pair n g m (a i) (b i) := (hS _ (ha i)).1
  have hz₀ (i) : z i ≠ 0 := by
    rw [← he i]
    have := (hh i).pos
    positivity
  have hz₁ (i) : z i ≠ 1 := by
    rw [← he i]
    exact ((div_lt_one (by positivity)).mpr (by exact_mod_cast hlt _ (ha i))).ne
  have hs : (∑ i, height (z i)) = k * log m := by
    have h (i) : height (z i) = log m := by
      rw [← he i, height_ratio (hlt _ (ha i)).le hm (hh i).cop_m]
    simp [h]
  let D (i) := away n (a i) * away n (b i)
  let M := n * ∏ i, D i
  have hd (i) : 0 < D i := Nat.mul_pos ((hh i).positive hn).2 ((hh i).flip.positive hn).2
  have hM : 0 < M := Nat.mul_pos hn (prod_pos fun i _ => hd i)
  have hgood (w : FinPlace ℚ) (hw : w.abv (M : ℚ) = 1) (i) :
      w.abv (z i) = 1 ∧ w.abv (1 - z i) = 1 := by
    have hw₀ := unit_of_dvd w hw (show n ∣ M from dvd_mul_right _ _)
    have hw₁ := unit_of_dvd w hw₀ hmn
    have hD : D i ∣ M := (dvd_prod_of_mem D (mem_univ i)).trans (dvd_mul_left _ _)
    have hwa := unit_away (hh i).pos hw₀ (unit_of_dvd w hw ((dvd_mul_right _ _).trans hD))
    have hwb := unit_away (hh i).pos' hw₀ (unit_of_dvd w hw ((dvd_mul_left _ _).trans hD))
    rw [← he i]
    have heq : 1 - (a i : ℚ) / m = (b i : ℚ) / m := by
      rw [one_sub_div (by positivity), show b i = m - a i from rfl, Nat.cast_sub (hlt _ (ha i)).le]
    rw [heq, map_div₀, map_div₀, hwa, hwb, hw₁, div_one]
    exact ⟨rfl,rfl⟩
  have hrad := radical_le z hz₀ hz₁ hM hgood
  have hp' : ∀ i ∈ (univ : Finset (Fin k)), (D i : ℝ) ≠ 0 :=
    fun i _ => by exact_mod_cast (hd i).ne'
  unfold M at hrad
  rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul (by positivity) (prod_ne_zero_iff.mpr hp'),
    Real.log_prod hp'] at hrad
  have hsave : ∑ i, log (D i : ℝ) ≤ k * (log m - δ / 2 * log n) := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => saving hn (hh i) (hS _ (ha i)).2)
  have hl := huv ℚ z hzP hz₀ hz₁
  rw [hs] at hl
  have hlarge : C * cost 1 ℚ < (log n) * (k * (δ / 2 - δ / 4) - 1) := by
    rw [← div_lt_iff₀ hk', Real.lt_log_iff_exp_lt (by positivity)]
    exact hN.trans_le (by exact_mod_cast le_of_not_gt hnN)
  have hlog := Real.log_le_log (show (0:ℝ) < m by positivity)
    (show (m:ℝ) ≤ n by exact_mod_cast hmle)
  linarith only [hlarge, hl, hrad, hsave,
    mul_le_mul_of_nonneg_left hlog (show 0 ≤ k * δ by positivity)]

end Erdos943

