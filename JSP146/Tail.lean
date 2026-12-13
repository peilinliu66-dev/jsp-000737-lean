import JSP146.Tuples

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace Erdos145

lemma cover_bound {X d k : ℕ} (hk : 0 < k) (hd : 1024*k ≤ d) :
    ((cover X d k).card : ℝ) ≤ Fintype.card (Offsets k) * (4 * X * (32/(d:ℝ))^k) := by
  let P := Fintype.piFinset (fun _ : Fin k => primeset X d)
  let U := (univ : Finset (Offsets k))
  have hd' : 0 < d/16 := by omega
  have hsum : ∑ p ∈ primeset X d, wt p ≤ 32/(d:ℝ) := by
    refine (tail_weight hd').trans ?_
    have ht : (0:ℝ) < ((d/16:ℕ):ℝ) := by positivity
    have hu : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [div_le_div_iff₀ ht hu, one_mul]
    exact_mod_cast (show d ≤ 32*(d/16) by omega)
  have hs (h : Offsets k) :
      ((P.biUnion fun p => roots X h p).card : ℝ) ≤ 4 * X * (32/(d:ℝ))^k := by
    have hle : (P.biUnion fun p => roots X h p).card ≤ ∑ p ∈ P, (roots X h p).card :=
      card_biUnion_le
    calc
      _ ≤ (↑(∑ p ∈ P, (roots X h p).card) : ℝ) := by exact_mod_cast hle
      _ = ∑ p ∈ P, ((roots X h p).card : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ p ∈ P, 4 * (X:ℝ) * ∏ i, wt (p i) :=
        sum_le_sum (fun p _ => root_count hk h p)
      _ = 4 * X * (∑ p ∈ primeset X d, wt p)^k := by
        rw [← mul_sum, ← prod_univ_sum (fun _ : Fin k => primeset X d) (fun _ p => wt p)]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg (fun i _ => wpos i)) hsum k) (by positivity)
  have ht : (cover X d k).card ≤ ∑ h ∈ U, (P.biUnion fun p => roots X h p).card :=
    card_biUnion_le
  have hreal : ((cover X d k).card : ℝ) ≤
      ∑ h ∈ U, ((P.biUnion fun p => roots X h p).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast ht
  refine hreal.trans ((sum_le_sum (fun h _ => hs h)).trans ?_)
  simp [U]

/-- For any positive integral exponent k, the frequency of gaps of size d
is bounded by a constant times d to the power -k, uniformly in the cutoff. -/
theorem tail (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X d : ℕ, 0 < d →
      ((hits X d).card : ℝ) * (d:ℝ)^k ≤ C * X := by
  obtain ⟨D,hD,h⟩ := good_gap k hk
  let R : ℝ := (Fintype.card (Offsets k) : ℝ) * 4 * 32^k
  refine ⟨max R ((D:ℝ)^k), le_max_of_le_right (by positivity), ?_⟩
  intro X d hd
  rcases le_total D d with hl|hl
  · have h1 := hit_cover hk (hD.trans hl) (h X d hl)
    have h2 : ((hits X d).card : ℝ) ≤ (cover X d k).card := by exact_mod_cast h1
    have h3 := h2.trans (cover_bound hk (hD.trans hl))
    refine (mul_le_mul_of_nonneg_right h3 (pow_nonneg (Nat.cast_nonneg _) k)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg X))
    unfold R
    have hd' : (0:ℝ) < d := by positivity
    rw [div_pow]
    apply le_of_eq
    field_simp
    <;> ring
  · rw [mul_comm]
    exact mul_le_mul (le_max_of_le_right (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hl) k)) (by exact_mod_cast card_hits X d)
      (by positivity) (le_max_of_le_right (by positivity))


end Erdos145
