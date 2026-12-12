/-
Copyright 2025 The Formal Conjectures Authors.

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
import JSP784.Total
import JSP784.Tau

/- The definition and theorem statement are adapted from google-deepmind/formal-conjectures,
   ErdosProblems/943.lean. Proof by Peilin Liu with OpenAI Codex. -/

noncomputable section

open AdditiveCombinatorics Nat Filter Real
open scoped Classical

namespace Erdos943

private lemma estimate {x t k a b : ℝ} (hx : 1 ≤ x) (hk : 0 < k) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ k * x^2) (ha : 0 ≤ a) (ha' : a ≤ x + 1) :
    (b + 2*t*a^2)*t + 2 ≤ (b*k + 8*k^2 + 2)*x^6 := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have ha'' : a^2 ≤ (2*x)^2 := pow_le_pow_left₀ ha (by linarith) 2
  calc
    _ ≤ (b + 2*(k*x^2)*(2*x)^2)*(k*x^2) + 2 := by
      gcongr
    _ = b*k*x^2 + 8*k^2*x^6 + 2 := by ring
    _ ≤ b*k*x^6 + 8*k^2*x^6 + 2*x^6 := by
      have h₁ : x^2 ≤ x^6 := pow_le_pow_right₀ hx (by decide)
      have h₂ : (2 : ℝ) ≤ 2*x^6 := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hx)
      gcongr
    _ = _ := by ring

/-- For every fixed positive exponent the ordered representation count
is eventually bounded by the corresponding power, with coefficient one. -/
theorem subpower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (sumRep Powerful n : ℝ) ≤ (n : ℝ)^ε := by
  let δ := ε/7
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨B, hB⟩ := total_count δ hδ
  obtain ⟨K, hK, ht⟩ := tau_bound δ hδ
  let c : ℝ := B*K + 8*K^2 + 2
  have hl : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hl.eventually (eventually_ge_atTop c)] with n hn hlarge
  have hn' : 0 < n := hn
  have hnR : 0 < (n : ℝ) := by positivity
  let x := (n : ℝ)^δ
  have hx : 1 ≤ x := one_le_rpow (by exact_mod_cast hn) hδ.le
  have hq := Nat.cast_le (α := ℝ) |>.mpr (hB n hn')
  push_cast at hq
  refine hq.trans ((estimate hx hK (by positivity) (by positivity) (ht n hn') (by positivity)
    (add_le_add_left (Nat.floor_le (by positivity)) 1)).trans ?_)
  calc
    c * x^6 ≤ x * x^6 := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = x^7 := by ring
    _ = (n : ℝ)^ε := by
      unfold x
      rw [← Real.rpow_mul_natCast hnR.le]
      congr 1
      unfold δ
      norm_num

/-- A single exponent function for the pointwise bound. -/
def exponent (n : ℕ) : ℝ :=
  Real.log (max 1 (sumRep Powerful n : ℝ)) / Real.log n

theorem erdos_943 :
    ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n in atTop, (sumRep Powerful n) ≤ (n : ℝ)^(o n) := by
  refine ⟨exponent, (Asymptotics.isLittleO_one_iff ℝ).mpr ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_gt_atTop 1, subpower (ε/2) (by positivity)] with n hn hh
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hlog := Real.log_pos hn'
    have hmax : 1 ≤ max 1 (sumRep Powerful n : ℝ) := le_max_left _ _
    have he : 0 ≤ exponent n := div_nonneg (log_nonneg hmax) hlog.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg he]
    apply lt_of_le_of_lt _ (show ε/2 < ε by linarith)
    rw [exponent, div_le_iff₀ hlog, ← log_rpow (zero_lt_one.trans hn')]
    exact log_le_log (zero_lt_one.trans_le hmax)
      (max_le (one_le_rpow hn'.le (by positivity)) hh)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hnR := zero_lt_one.trans hn'
    have hmax : 1 ≤ max 1 (sumRep Powerful n : ℝ) := le_max_left _ _
    refine (le_max_right (1 : ℝ) _).trans ?_
    rw [← Real.log_le_log_iff (zero_lt_one.trans_le hmax) (by positivity),
      Real.log_rpow hnR, exponent, div_mul_cancel₀ _ (Real.log_pos hn').ne']

end Erdos943

