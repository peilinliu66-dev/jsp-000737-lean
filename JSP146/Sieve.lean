import JSP146.Basic

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace Erdos145

def wt (p : ℕ) : ℝ := 1 / (p:ℝ)^2

lemma wpos (p : ℕ) : 0 ≤ wt p := by unfold wt; positivity

lemma tail_weight {a b : ℕ} (ha : 0 < a) :
    ∑ p ∈ Ico (a+1) b, wt p ≤ 1 / (a:ℝ) := by
  by_cases h : a+1 ≤ b
  · let f (n : ℕ) : ℝ := -(1/((n:ℝ)-1))
    have le (i : ℕ) (hi : i ∈ Ico (a+1) b) : wt i ≤ f (i+1) - f i := by
      have hi' := (mem_Ico.mp hi).1
      have hr : (1:ℝ) < i := by exact_mod_cast (show 1 < i by omega)
      have hp : 0 < (i:ℝ) - 1 := by linarith
      have hi0 : 0 < (i:ℝ) := by linarith
      unfold wt f
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      nlinarith
    refine (sum_le_sum le).trans ?_
    rw [sum_Ico_sub f h]
    have hr : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have hn : 0 ≤ 1/((b:ℝ)-1) := by
      have : 0 < (b:ℝ) - 1 := by linarith
      positivity
    simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    linarith
  · rw [Ico_eq_empty_of_le (by omega),sum_empty]; positivity

lemma initial_weight {w : ℕ} (hw : 2 ≤ w) :
    ∑ p ∈ Ico 2 (w+1), wt p ≤ 3/4 := by
  rw [sum_eq_sum_Ico_succ_bot (by omega : 2 < w+1)]
  have h := tail_weight (a := 2) (b := w+1) (by omega)
  have he : wt 2 = 1/4 := by norm_num [wt]
  norm_num only [Nat.cast_ofNat] at h
  linarith

def small (w m : ℕ) := ∃ p, 2 ≤ p ∧ p ≤ w ∧ p^2 ∣ m

lemma small_count {m d w : ℕ} (hw : 2 ≤ w) :
    4 * ((Ico m (m+d)).filter (small w)).card ≤ 3*d + 4*w := by
  let F (p : ℕ) := (Ico m (m+d)).filter fun x => p^2 ∣ x
  have hsub : (Ico m (m+d)).filter (small w) ⊆ (Ico 2 (w+1)).biUnion F := by
    intro x hx
    obtain ⟨hm,p,hp,hw',hd⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨p,mem_Ico.mpr ⟨hp,by omega⟩,mem_filter.mpr ⟨hm,hd⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hle (p : ℕ) (hp : p ∈ Ico 2 (w+1)) : ((F p).card : ℝ) ≤ d * wt p + 1 := by
    have hp' := (mem_Ico.mp hp).1
    have hc : (F p).card ≤ d/(p^2) + 1 := by
      apply spaced (m := m) (by
        have : 0 < p := by omega
        positivity)
      · intro x hx
        have := mem_Ico.mp (mem_filter.mp hx).1
        omega
      · exact fun _ hx _ hy => Nat.dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hh : ((F p).card : ℝ) ≤ ((d/(p^2):ℕ):ℝ) + 1 := by exact_mod_cast hc
    have hd := Nat.cast_div_le (α := ℝ) (m := d) (n := p^2)
    rw [Nat.cast_pow] at hd
    rw [wt, ← mul_div_assoc, mul_one]
    exact hh.trans (add_le_add_left hd 1)
  have h' := sum_le_sum hle
  rw [← Nat.cast_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
    Nat.card_Ico] at h'
  have h₁ : (((Ico m (m+d)).filter (small w)).card : ℝ) ≤ (↑(∑ p ∈ Ico 2 (w+1), (F p).card) : ℝ) :=
    by exact_mod_cast hcard
  have h₂ : ((w+1-2 : ℕ) : ℝ) ≤ w := by exact_mod_cast (show w+1-2 ≤ w by omega)
  have h₃ := mul_le_mul_of_nonneg_left (initial_weight hw) (Nat.cast_nonneg (α := ℝ) d)
  have he : 4 * (((Ico m (m+d)).filter (small w)).card : ℝ) ≤ 3*(d:ℝ)+4*(w:ℝ) := by linarith
  exact_mod_cast he


end Erdos145
