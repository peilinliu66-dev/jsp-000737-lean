/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import JSP777.Upper
import JSP777.Recurrence

/- The definition and theorem statement are adapted from google-deepmind/formal-conjectures,
   ErdosProblems/367.lean. Proof by Peilin Liu with OpenAI Codex. -/

open Asymptotics Filter Finset Real Consecutive
noncomputable section

namespace Erdos367

def block (r k n : ℕ) : ℕ := ∏ m ∈ Ico n (n+k), B r m

lemma block_pos (r k n : ℕ) : 0 < block r k n := prod_pos fun _ _ => B_pos _ _

lemma block_le {k n : ℕ} (hn : 0 < n) (r : ℕ) : block r k n ≤ F k n := by
  rw [F_eq]
  exact prod_le_prod fun i hi =>
    Nat.le_of_dvd (hn.trans_le (mem_Ico.mp hi).1) (B_dvd r (hn.trans_le (mem_Ico.mp hi).1))

lemma block_mono (r n : ℕ) {k l : ℕ} (h : k ≤ l) : block r k n ≤ block r l n := by
  unfold block
  refine prod_le_prod_of_subset_of_one_le ?_ (fun i _ _ => B_pos _ _)
  intro i hi
  have := mem_Ico.mp hi
  exact mem_Ico.mpr (by omega)

lemma eventual (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (block 2 k n : ℝ) ≤ (n:ℝ) ^ (2+ε) := by
  filter_upwards [upper (max k 2) (le_max_right _ _) ε hε, eventually_ge_atTop 1] with n hu hn
  have hb : block 2 (max k 2) n ≤ B 2 (F (max k 2) n) := by
    rw [F_eq]
    exact B_product 2 (fun i hi => lt_of_lt_of_le (show 0 < n from hn) (mem_Ico.mp hi).1)
  exact (Nat.cast_le.mpr ((block_mono 2 n (le_max_left k 2)).trans hb)).trans hu.le

def excess (k n : ℕ) : ℝ := max 0 (log (block 2 k n) / log n - 2)

theorem erdos_367.parts.i : ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  intro k _
  refine ⟨excess k, (isLittleO_one_iff ℝ).mpr ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventual k (ε/2) (by positivity), eventually_gt_atTop 1] with n hn hn'
    have hnR : (1:ℝ) < n := by exact_mod_cast hn'
    have hp := block_pos 2 k n
    have hlog := log_le_log (by positivity) hn
    rw [Real.log_rpow (zero_lt_one.trans hnR)] at hlog
    rw [Real.dist_eq, sub_zero, excess, abs_of_nonneg (le_max_left _ _), max_lt_iff]
    exact ⟨hε, by linarith [(div_le_iff₀ (log_pos hnR)).mpr hlog]⟩
  filter_upwards [eventually_gt_atTop 1] with n hn
  change (block 2 k n : ℝ) ≤ _
  have hnR : (1:ℝ) < n := by exact_mod_cast hn
  have hp := block_pos 2 k n
  rw [← log_le_log_iff (by positivity) (by positivity), log_rpow (zero_lt_one.trans hnR),
    ← div_le_iff₀ (log_pos hnR)]
  exact (sub_le_iff_le_add'.mp (le_max_right 0 _))

lemma not_quadratic (k : ℕ) (hk : 3 ≤ k) :
    ¬ (fun n => (block 2 k n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ (2 : ℝ) := by
  intro h
  obtain ⟨C, _, hC⟩ := h.exists_pos
  obtain ⟨n, ⟨_, hn⟩, hle⟩ := ((lower_product k hk C (triples C)).and_eventually hC.bound).exists
  simp only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (sq_nonneg (n:ℝ))] at hle
  exact hn.not_ge hle

theorem erdos_367.parts.ii : ¬ ∀ k : ℕ, 1 ≤ k →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  exact fun h => not_quadratic 3 le_rfl (h 3 (by decide))

theorem erdos_367.variants.k_le_two : ∀ k : ℕ, k ≤ 2 →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  intro k hk
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 0 < n := by omega
  have hu := ((block_mono 2 n hk).trans (block_le hn' 2)).trans (F_bound hn)
  simp only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (sq_nonneg (n:ℝ))]
  rw [show 4 * (n:ℝ)^2 = (2*(n:ℝ))^2 by ring]
  exact_mod_cast hu

/-- Two consecutive integers already suffice. Use x=t^r+1 so that
a full r-th power divides each of x^r-1 and x^r. -/
lemma higher_witness (r k : ℕ) (hr : 3 ≤ r) (hk : 2 ≤ k) (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, C ≤ (block r k n : ℝ) / (n : ℝ) ^ (1 + 1/(2*(r:ℝ))) := by
  rw [frequently_atTop]
  intro N
  obtain ⟨T,hT⟩ := exists_nat_gt (2*C^2)
  let t := T+N+1
  let y := t^r
  let x := y+1
  let n := x^r-1
  have hty : t ≤ y := Nat.le_self_pow (by omega) t
  have hy : 0 < y := by unfold t at hty; omega
  have hxn : x ≤ x^r := Nat.le_self_pow (by omega) x
  have hyn : y ≤ n := by unfold n; unfold x at hxn ⊢; omega
  have hn : 0 < n := hy.trans_le hyn
  have hnx : n+1 = x^r := by unfold n; omega
  have hmod : 1 ≡ x [MOD y] := by
    rw [Nat.modEq_iff_dvd' (by unfold x; omega), show x-1 = y by unfold x; omega]
  have hd : t^r ∣ n := by
    have hh := hmod.pow r
    rw [one_pow, Nat.modEq_iff_dvd' (by omega)] at hh
    exact hh
  have hb : y * (n+1) ≤ block r k n := by
    apply le_trans _ (block_mono r n hk)
    unfold block
    rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, prod_range_succ, prod_range_one,
      Nat.add_zero]
    refine Nat.mul_le_mul (B_lower hn hd) ?_
    exact hnx.le.trans (B_lower (by omega) hnx.symm.dvd)
  have hyR : (1:ℝ) ≤ y := by exact_mod_cast hy
  have hlarge : 2*C^2 < y := hT.trans_le
    (by exact_mod_cast (show T ≤ y by unfold t at hty; omega))
  have hyC : C * √(y+1:ℝ) ≤ y := by
    have h₁ := mul_le_mul_of_nonneg_right hlarge.le
      (show 0 ≤ (y:ℝ)+1 by positivity)
    have h₂ : (C * √(y+1:ℝ))^2 ≤ (y:ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith
  have hnR : (0:ℝ) < n := by positivity
  have hrR : (0:ℝ) < r := by positivity
  have hpow : (n:ℝ) ^ (1/(2*(r:ℝ))) ≤ √(y+1:ℝ) := by
    have hh : (n:ℝ) ≤ ((y:ℝ)+1)^r := by
      exact_mod_cast (show n ≤ (y+1)^r by change n ≤ x^r; omega)
    refine (Real.rpow_le_rpow hnR.le hh (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity), Real.sqrt_eq_rpow]
    congr 1
    field_simp
  refine ⟨n, by unfold t at hty; omega, ?_⟩
  rw [le_div_iff₀ (by positivity), Real.rpow_add hnR, Real.rpow_one]
  by_cases hC : 0 ≤ C
  · calc
      _ = C * (n:ℝ) ^ (1/(2*(r:ℝ))) * n := by ring
      _ ≤ (y:ℝ) * (n+1) := mul_le_mul ((mul_le_mul_of_nonneg_left hpow hC).trans hyC)
        (by linarith) hnR.le (by positivity)
      _ ≤ _ := by exact_mod_cast hb
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (by positivity)).trans
      (by positivity)

theorem erdos_367.variants.higher_full_parts :
    ∀ r k : ℕ, 3 ≤ r → 2 ≤ k → ∃ ε : ℝ, 0 < ε ∧
      atTop.limsup (fun n ↦
        ((∏ m ∈ .Ico n (n + k), B r m : ℕ) / (n : ℝ) ^ (1 + ε) |>.toEReal)) = ⊤ := by
  intro r k hr hk
  refine ⟨1/(2*(r:ℝ)), by positivity, ?_⟩
  by_contra h
  obtain ⟨C,hC,-⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
  apply hC.not_ge
  exact le_limsup_of_frequently_le ((higher_witness r k hr hk C).mono
    (fun _ h => EReal.coe_le_coe_iff.mpr h))

/-- For the literal universal reading, r=3, k=2 and ε=1 give a finite bound. -/
theorem universal_counterexample :
    atTop.limsup (fun n : ℕ =>
      ((block 3 2 n : ℝ) / (n : ℝ) ^ (1 + (1:ℝ))).toEReal) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := ((4 : ℝ) : EReal)) (EReal.coe_ne_top _)
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 0 < n := by omega
  have h := (block_le hn' 3).trans (F_bound hn)
  apply EReal.coe_le_coe_iff.mpr
  rw [div_le_iff₀ (by positivity), show (1+1:ℝ) = 2 by norm_num, Real.rpow_two,
    show 4*(n:ℝ)^2 = (2*(n:ℝ))^2 by ring]
  exact_mod_cast h

end Erdos367

