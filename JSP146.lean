import JSP146.Tail
import JSP146.Density
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# All fixed nonnegative real moments of squarefree gaps
The statement is adapted from Formal Conjectures, ErdosProblems/145.lean.
See JSP146/Basic.lean for the original license and definitions.
-/

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace Erdos145

private def term (α : ℝ) (X d : ℕ) := freq X d * (d:ℝ)^α

private lemma group_by_gap (α : ℝ) (X : ℕ) :
    (∑' d, term α X d) =
      1 / (X:ℝ) * ∑ n ∈ starts X, ((gap n:ℕ) : ℝ)^α := by
  have ht (n) (hn : n ∈ starts X) : gap n ∈ range (X+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((gap_le n).trans (mem_starts.mp hn)))
  rw [tsum_eq_sum (s := range (X+1)), ← sum_fiberwise_of_maps_to' ht (fun d : ℕ => (d:ℝ)^α),
    mul_sum]
  · refine sum_congr rfl fun d _ => ?_
    rw [sum_const,nsmul_eq_mul]
    unfold term freq hits
    ring
  · intro d hd
    have he : hits X d = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      exact hd (he ▸ ht n hn)
    simp [term,freq,he]

private lemma integer_moment (α : ℝ) (ha : 0 ≤ α) :
    ∃ β : ℝ, Tendsto (fun X : ℕ => 1 / (X:ℝ) * ∑ n ∈ starts X, (gap n : ℝ)^α)
      atTop (𝓝 β) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (α+1)
  have hk' : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  obtain ⟨C,hC,h⟩ := tail k hk'
  choose δ hδ using density
  let g (d : ℕ) := δ d * (d:ℝ)^α
  let b (d : ℕ) := C * (d:ℝ)^(α-(k:ℝ))
  have hb : Summable b :=
    (Real.summable_nat_rpow.mpr (show α-(k:ℝ) < -1 by linarith)).mul_left C
  have hf (d) : Tendsto (fun X => term α X d) atTop (𝓝 (g d)) :=
    (hδ d).mul_const _
  have hbound : ∀ᶠ X : ℕ in atTop, ∀ d, ‖term α X d‖ ≤ b d := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX d
    have hx : (0:ℝ) < X := by positivity
    have hnn : 0 ≤ term α X d := by unfold term freq; positivity
    rw [Real.norm_of_nonneg hnn]
    rcases eq_zero_or_pos d with rfl|hd
    · have hh : term α X 0 = 0 := by simp [term,freq,empty_zero]
      rw [hh]
      exact mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
    have hd' : (0:ℝ) < d := by positivity
    have hl : freq X d ≤ C / (d:ℝ)^k := by
      rw [freq, div_le_div_iff₀ hx (by positivity)]
      exact h X d hd
    unfold term b
    rw [Real.rpow_sub hd',Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg (Nat.cast_nonneg d) α)).trans ?_
    exact le_of_eq (by ring)
  have ht := tendsto_tsum_of_dominated_convergence (f := term α) (g := g) hb hf hbound
  simp_rw [group_by_gap] at ht
  exact ⟨_,ht⟩

/-- The normalized power sum over squarefree starting points has a finite limit. -/
theorem erdos_145 :
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β) := by
  intro α ha
  obtain ⟨β,hβ⟩ := integer_moment α ha
  refine ⟨β,?_⟩
  have h := (tendsto_nat_floor_div_atTop (R := ℝ)).mul
    (hβ.comp (tendsto_nat_floor_atTop (α := ℝ)))
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hp : 0 < ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hne : (⌊x⌋₊ : ℝ) ≠ 0 := by positivity
  have he (n) : (gap n : ℝ) = (s (n+1) - s n : ℝ) :=
    Nat.cast_sub (s_mono (Nat.lt_succ_self n)).le
  simp only [Function.comp_apply, A_eq, he]
  rw [← mul_assoc, ← mul_div_assoc, div_mul_eq_mul_div, mul_one]
  field_simp

end Erdos145
