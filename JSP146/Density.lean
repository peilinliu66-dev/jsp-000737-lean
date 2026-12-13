import JSP146.Pattern
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace Erdos145

lemma count_le (P : ℕ → Prop) (X : ℕ) : count P X ≤ X :=
  (card_filter_le _ _).trans_eq (card_range _)

lemma period_bound {T : ℕ} (hT : 0 < T) {P : ℕ → Prop}
    (hp : ∀ x, P (T+x) ↔ P x) {X : ℕ} (hX : 0 < X) :
    |(count P X : ℝ) / X - (count P T : ℝ)/T| ≤ T/(X:ℝ) := by
  have hstep (m : ℕ) : count P (T+m) = count P T + count P m := by
    simp only [count,card_filter,sum_range_add]
    simp only [hp]
  have hm (q r : ℕ) : count P (r+T*q) = count P r + count P T*q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [mul_add, mul_one, show r+(T*q+T) = T+(r+T*q) by omega, hstep, ih,
        mul_add,mul_one]
      omega
  let r := X % T
  let q := X / T
  have he : r + T*q = X := Nat.mod_add_div X T
  have hc : count P X = count P r + count P T*q := by
    exact (congrArg (count P) he.symm).trans (hm _ _)
  have hr : (r:ℝ) ≤ T := by exact_mod_cast (Nat.mod_lt X hT).le
  have ht : (0:ℝ) < T := by positivity
  have hratio : (count P T:ℝ)/T ≤ 1 :=
    (div_le_one ht).mpr (by exact_mod_cast count_le P T)
  have ha : (count P r:ℝ) ≤ r := by exact_mod_cast count_le P r
  have hb : (r:ℝ) * ((count P T:ℝ)/T) ≤ r := by
    simpa using mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg (α := ℝ) r)
  have hmain : |(count P r:ℝ) - (r:ℝ) * ((count P T:ℝ)/T)| ≤ T :=
    abs_sub_le_iff.mpr ⟨by exact (sub_le_self _ (by positivity)).trans (ha.trans hr),
      by exact (sub_le_self _ (by positivity)).trans (hb.trans hr)⟩
  have hx : (0:ℝ) < X := by positivity
  have hident : (count P X:ℝ)/X - (count P T:ℝ)/T =
      ((count P r:ℝ) - (r:ℝ)*((count P T:ℝ)/T))/X := by
    have he' : (r:ℝ) + (T:ℝ)*q = X := by exact_mod_cast he
    rw [hc]
    push_cast
    field_simp
    rw [← he']
    ring
  rw [hident,abs_div,abs_of_pos hx]
  exact div_le_div_of_nonneg_right hmain hx.le

def freq (X d : ℕ) : ℝ := ((hits X d).card : ℝ)/X

private lemma approx {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ᶠ X : ℕ in atTop, |freq X d - L| < ε := by
  have hh := tendsto_const_div_atTop_nhds_zero_nat (2 * ((d:ℝ)+1))
  obtain ⟨w,hw,hw'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hh.eventually (gt_mem_nhds (half_pos hε)))).exists
  let P := pattern (sieve w) d
  obtain ⟨T,hT,hp⟩ := periodic w d
  refine ⟨(count P T : ℝ) / T, ?_⟩
  filter_upwards [eventually_ge_atTop d,
    (tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).eventually (gt_mem_nhds (half_pos hε))]
    with X hx hx'
  have hx0 : 0 < X := hd.trans_le hx
  have hxR : (0:ℝ) < X := by positivity
  have h1 : |freq X d - (count P X:ℝ)/X| ≤ 2*((d:ℝ)+1)/w := by
    unfold freq
    rw [hit_count X hd, ← sub_div,abs_div,abs_of_pos hxR]
    refine (div_le_div_of_nonneg_right (finite_error hx hw) hxR.le).trans ?_
    apply le_of_eq
    field_simp
    <;> ring
  have h2 := period_bound hT (P := P) hp hx0
  refine (abs_sub_le _ ((count P X:ℝ)/X) _).trans_lt ?_
  have h3 := h1.trans_lt hw'
  have h4 := h2.trans_lt hx'
  linarith

/-- Limiting frequency for a prescribed gap, by finite periodic sieving. -/
theorem density (d : ℕ) : ∃ β : ℝ, Tendsto (fun X => freq X d) atTop (𝓝 β) := by
  rcases eq_zero_or_pos d with rfl|hd
  · exact ⟨0, by simpa [freq,empty_zero] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))⟩
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨L,hL⟩ := approx hd (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hL
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  have h := abs_sub_le (freq m d) L (freq n d)
  rw [abs_sub_comm L] at h
  exact h.trans_lt (by linarith [hN m hm,hN n hn])


end Erdos145
