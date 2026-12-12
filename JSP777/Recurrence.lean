import JSP777.Parts

noncomputable section

open Filter Finset Real NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open scoped Classical

namespace Consecutive

open Erdos367

/-- Use the fifth Chebyshev polynomial. Its two neighbours are each
the original neighbour times an explicit square. -/
private lemma climb (x : ℕ) (hx : 5 ≤ x) (hx' : 5 ∣ x) :
    ∃ z : ℕ, 5*x ∣ z ∧ x < z ∧ ∃ u v : ℕ, z-1 = (x-1)*u^2 ∧ z+1 = (x+1)*v^2 := by
  let z := x*(16*x^4-20*x^2+5)
  have h₁ : 20*x^2 ≤ 16*x^4 := by
    have h : 20 ≤ 16*x^2 := by nlinarith
    convert Nat.mul_le_mul_right (x^2) h using 1
    ring
  have h₂ : 1 ≤ 4*x^2+2*x := by nlinarith
  have h₃ : 2*x+1 ≤ 4*x^2 := by nlinarith
  have h₄ : 5*x ≤ z := by
    unfold z
    rw [mul_comm 5]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨z, ?_, by omega, 4*x^2+2*x-1, 4*x^2-(2*x+1), ?_, ?_⟩
  · have hd : 5 ∣ 16*x^4-20*x^2+5 :=
      dvd_add (Nat.dvd_sub ((dvd_pow hx' (by decide : 4 ≠ 0)).trans (dvd_mul_left _ _))
        (dvd_mul_of_dvd_left (by decide : 5 ∣ 20) _)) dvd_rfl
    exact (mul_comm 5 x) ▸ mul_dvd_mul_left x hd
  · apply Nat.sub_eq_of_eq_add
    unfold z
    zify [h₁, h₂, show 1 ≤ x by omega]
    ring
  · unfold z
    zify [h₁, h₃]
    ring

theorem sequence (j : ℕ) : ∃ x a b : ℕ, 5 ≤ x ∧ 5^(j+1) ∣ x ∧
    x-1 = a^2 ∧ x+1 = 6*b^2 := by
  induction j with
  | zero => exact ⟨5, 2, 1, by decide, by decide, by decide, by decide⟩
  | succ j ih =>
    obtain ⟨x, a, b, hx, hd, ha, hb⟩ := ih
    obtain ⟨z, hz, hzx, u, v, hu, hv⟩ := climb x hx ((dvd_pow_self _ (by omega)).trans hd)
    refine ⟨z, a*u, b*v, by omega, ?_, ?_, ?_⟩
    · rw [pow_succ']
      exact (mul_dvd_mul_left 5 hd).trans hz
    · rw [hu, ha, mul_pow]
    · rw [hv, hb, mul_pow, mul_assoc]

/-- Unbounded quadratic ratio already for the product of the three individual parts. -/
theorem triples (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, 0 < n ∧ C * (n:ℝ)^2 <
      (B 2 n : ℝ) * B 2 (n+1) * B 2 (n+2) := by
  rw [frequently_atTop]
  intro N
  obtain ⟨K, hK⟩ := exists_nat_gt (6*C)
  let j := N+K+1
  obtain ⟨x, a, b, hx, hd, ha, hb⟩ := sequence (2*j-1)
  rw [show 2*j-1+1 = j*2 by unfold j; omega, pow_mul] at hd
  have hj : j < 5^j := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
  have hj' : j < (5^j)^2 := hj.trans_le (Nat.le_self_pow (by decide) _)
  have hxx := Nat.le_of_dvd (by omega : 0 < x) hd
  let n := x-1
  have hn : 0 < n := by unfold n; omega
  have h₀ : n ≤ B 2 n := B_lower hn (show a^2 ∣ n by rw [show n = a^2 from ha])
    |>.trans' ha.le
  have h₁ : (5^j)^2 ≤ B 2 (n+1) := B_lower (by omega)
    (by rw [show n+1 = x by unfold n; omega]; exact hd)
  have h₂ : 6*b^2 = n+2 := hb.symm.trans (by unfold n; omega)
  have h₃ : b^2 ≤ B 2 (n+2) := B_lower (by omega) (by rw [← h₂]; exact dvd_mul_left _ _)
  refine ⟨n, by unfold n; unfold j at hj' hxx; omega, hn, ?_⟩
  have h₄ : 6*C < B 2 (n+1) :=
    hK.trans_le (by exact_mod_cast (show K ≤ B 2 (n+1) by unfold j at hj' h₁; omega))
  have hn' : (0:ℝ) < n := by positivity
  have hc : (n:ℝ) ≤ 6 * B 2 (n+2) := by exact_mod_cast (show n ≤ 6 * B 2 (n+2) by omega)
  have hd' : (n:ℝ) ≤ B 2 n := by exact_mod_cast h₀
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 6)
  calc
    _ = 6*C*(n:ℝ)^2 := by ring
    _ < (B 2 (n+1) : ℝ)*n*n := by
      rw [mul_assoc (B 2 (n+1) : ℝ), ← sq]
      exact mul_lt_mul_of_pos_right h₄ (by positivity)
    _ ≤ (B 2 (n+1) : ℝ) * B 2 n * (6 * B 2 (n+2)) := by gcongr
    _ = _ := by ring

end Consecutive

