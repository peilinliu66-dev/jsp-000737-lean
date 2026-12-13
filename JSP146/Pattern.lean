import JSP146.Sieve

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace Erdos145

/-- The predicate looks at the d+1 integers starting at m+1. -/
def pattern (P : ℕ → Prop) (d m : ℕ) : Prop :=
  ∀ j ≤ d, P (m+1+j) ↔ j = 0 ∨ j = d

def sieve (w x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ w → ¬p^2 ∣ x

def count (P : ℕ → Prop) (X : ℕ) : ℕ := ((range X).filter P).card

lemma actual {n m d : ℕ} (hm : s n = m+1) (hd : 0 < d) :
    gap n = d ↔ pattern Squarefree d m := by
  have h₀ := gap_eq n
  constructor
  · intro he j hj
    constructor
    · intro hs
      by_contra! hh
      exact no_inner (n := n) (by omega) (by omega) hs
    · rintro (rfl|rfl)
      · rw [add_zero,← hm]
        exact s_sq n
      · rw [← hm,← he,gap_eq]
        exact s_sq _
  · intro h
    have hs := (h d le_rfl).mpr (Or.inr rfl)
    have hle : gap n ≤ d := le_of_not_gt fun he =>
      no_inner (n := n) (by omega) (by omega) hs
    have hr := (h (gap n) hle).mp (by rw [← hm,gap_eq]; exact s_sq _)
    exact hr.resolve_left (gap_pos _).ne'

lemma hit_count (X : ℕ) {d : ℕ} (hd : 0 < d) :
    (hits X d).card = count (pattern Squarefree d) X := by
  let f := fun n => s n - 1
  have hi : Function.Injective f := by
    intro x y he
    apply s_mono.injective
    have hx := s_pos x
    have hy := s_pos y
    dsimp [f] at he
    omega
  have h : (hits X d).image f = (range X).filter (pattern Squarefree d) := by
    ext m
    rw [mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨hs,hg⟩ := mem_hits.mp hn
      have he : s n = f n + 1 := by unfold f; have := s_pos n; omega
      exact ⟨by omega,(actual he hd).mp hg⟩
    · rintro ⟨hm,hp⟩
      have ha : Squarefree (m+1) := (hp 0 (Nat.zero_le _)).mpr (Or.inl rfl)
      obtain ⟨n,-,hn⟩ := Nat.exists_lt_card_nth_eq ha
      change s n = m+1 at hn
      exact ⟨n,mem_hits.mpr ⟨by omega,(actual hn hd).mpr hp⟩,by unfold f; omega⟩
  rw [← card_image_of_injective _ hi,h]
  rfl

lemma periodic (w d : ℕ) :
    ∃ T : ℕ, 0 < T ∧ ∀ m, pattern (sieve w) d (T+m) ↔ pattern (sieve w) d m := by
  let T := (w.factorial)^2
  refine ⟨T, pow_pos (Nat.factorial_pos _) _, fun m => ?_⟩
  have he (a : ℕ) : sieve w (T+a) ↔ sieve w a := by
    unfold sieve
    refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hw => ?_
    have hc : p^2 ∣ T := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hw) _
    exact not_congr (Nat.dvd_add_iff_right hc).symm
  simp only [pattern, add_assoc, he]

def bad (w M : ℕ) := (range (M+1)).filter fun m => m ≠ 0 ∧
    ∃ p : ℕ, w < p ∧ p^2 ∣ m

lemma bad_le (M : ℕ) {w : ℕ} (hw : 0 < w) :
    ((bad w M).card : ℝ) ≤ M * (1/(w:ℝ)) := by
  let F := fun p : ℕ => (range M.succ).filter fun m => m ≠ 0 ∧ p^2 ∣ m
  let P := Ico (w+1) (M+1)
  have hsub : bad w M ⊆ P.biUnion F := by
    intro m hm
    obtain ⟨hl, hn, p, hp, hd⟩ := mem_filter.mp hm
    have hu := (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
    have := mem_range.mp hl
    exact mem_biUnion.mpr ⟨p,mem_Ico.mpr ⟨hp,by omega⟩,mem_filter.mpr ⟨hl,hn,hd⟩⟩
  have h := (card_le_card hsub).trans card_biUnion_le
  have h' : ((bad w M).card : ℝ) ≤ ∑ p ∈ P, ((F p).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast h
  have hle (p : ℕ) : ((F p).card : ℝ) ≤ M * wt p := by
    unfold F
    rw [Nat.card_multiples',wt,← mul_div_assoc,mul_one,← Nat.cast_pow]
    exact Nat.cast_div_le
  refine h'.trans ((sum_le_sum (fun p _ => hle p)).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (tail_weight hw) (Nat.cast_nonneg M)

lemma finite_error {X d w : ℕ} (hd : d ≤ X) (hw : 0 < w) :
    |(count (pattern Squarefree d) X : ℝ) - count (pattern (sieve w) d) X| ≤
      ((d:ℝ)+1) * (2*X * (1/(w:ℝ))) := by
  let F := fun j : ℕ => (range X).filter fun m => m+1+j ∈ bad w (2*X)
  let E := (range (d+1)).biUnion F
  have hf (j : ℕ) (_ : j ∈ range (d+1)) : (F j).card ≤ (bad w (2*X)).card := by
    apply card_le_card_of_injOn (fun x => x+1+j)
    · exact fun _ hm => (mem_filter.mp hm).2
    · intro a _ b _ he
      dsimp at he
      omega
  have hh : E.card ≤ (d+1)*(bad w (2*X)).card := by
    simpa [E] using card_biUnion_le_card_mul _ F _ hf
  have same (m : ℕ) (hm : m ∈ range X) (hne : m ∉ E) :
      pattern Squarefree d m ↔ pattern (sieve w) d m := by
    unfold pattern
    refine forall_congr' fun j => forall_congr' fun hj => iff_congr ?_ Iff.rfl
    rw [Nat.squarefree_iff_prime_squarefree]
    constructor
    · intro h p hp _
      rw [sq]
      exact h p hp
    · intro h p hp hp'
      rw [← sq] at hp'
      by_cases hle : p ≤ w
      · exact h p hp hle hp'
      apply hne
      have hl := mem_range.mp hm
      exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr
        ⟨hm,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,p,by omega,hp'⟩⟩⟩
  have aux (P Q : ℕ → Prop) (h : ∀ m ∈ range X, m ∉ E → (P m ↔ Q m)) :
      (count P X : ℝ) - count Q X ≤ E.card := by
    have hsub : (range X).filter P ⊆ (range X).filter Q ∪ E := by
      intro m hm
      obtain ⟨hm,hp⟩ := mem_filter.mp hm
      by_cases he : m ∈ E
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,(h m hm he).mp hp⟩)
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast hu
  refine (abs_sub_le_iff.mpr ⟨aux _ _ same,aux _ _ (fun m h h' => (same m h h').symm)⟩).trans ?_
  have hz := bad_le (2*X) hw
  push_cast at hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ (d:ℝ)+1))
  exact_mod_cast hh


end Erdos145
