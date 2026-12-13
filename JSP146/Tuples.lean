import JSP146.Blocks
import Mathlib.Data.Nat.GCD.BigOperators

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace Erdos145

abbrev Offsets (k : ℕ) := Fin k → Fin (64*k)

def primeset (X d : ℕ) := Ico (d/16+1) (2*X+1)

def roots (X : ℕ) {k : ℕ} (h : Offsets k) (p : Fin k → ℕ) :=
  (range (2*X+1)).filter fun t =>
    Function.Injective p ∧ ∀ i, (p i).Prime ∧ ((p i)^2)^k ≤ 2*X ∧
      (p i)^2 ∣ t + (1 + (h i).val)

private lemma big_sq {k d p : ℕ} (hk : 0 < k) (hd : 1024*k ≤ d) (hp : d/16 < p) :
    64*k < p^2 := by
  have hl : 64*k < p := by omega
  exact hl.trans_le (Nat.le_self_pow (by decide) p)

lemma witness {k d X t : ℕ} (hk : 0 < k) (hd : 1024*k ≤ d)
    (ht : t ≤ 2*X) (hg : good X d k t) :
    ∃ h : Offsets k, ∃ p ∈ Fintype.piFinset (fun _ : Fin k => primeset X d),
    t ∈ roots X h p := by
  let S := (Ico (t+1) (t+1+64*k)).filter (medium X d k)
  have he : Fintype.card (Fin k) ≤ Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hg
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  let a (i : Fin k) := (e i).val
  have ha (i : Fin k) : t+1 ≤ a i ∧ a i < t+1+64*k :=
    mem_Ico.mp (mem_filter.mp (e i).property).1
  let h : Offsets k := fun i => ⟨a i - (t+1),by have := ha i; omega⟩
  have hh (i) : t + (1 + (h i).val) = a i := by
    have := ha i
    dsimp [h]
    omega
  have hmed (i) : medium X d k (a i) := (mem_filter.mp (e i).property).2
  unfold medium at hmed
  choose p hp hpl hpu hpd using hmed
  have inj : Function.Injective p := by
    have aux (i j) (heq : p i = p j) : a i ≤ a j := by
      by_contra! hlt
      have hv := hpd i
      rw [heq] at hv
      have hdv := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hv (hpd j))
      have hb := big_sq hk hd (hpl j)
      have h1 := ha i
      have h2 := ha j
      omega
    intro i j hij
    exact e.injective (Subtype.ext (le_antisymm (aux i j hij) (aux j i hij.symm)))
  refine ⟨h,p,Fintype.mem_piFinset.mpr ?_,mem_filter.mpr
    ⟨mem_range.mpr (by omega),inj,fun i => ⟨hp i,hpu i,by rw [hh]; exact hpd i⟩⟩⟩
  intro i
  have hu := (Nat.le_self_pow (by decide : 2 ≠ 0) (p i)).trans
    ((Nat.le_self_pow hk.ne' _).trans (hpu i))
  exact mem_Ico.mpr ⟨hpl i,by omega⟩

private lemma together {k y : ℕ} {p : Fin k → ℕ} (hin : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hd : ∀ i, (p i)^2 ∣ y) :
    (∏ i, (p i)^2) ∣ y := by
  suffices h : ∀ S : Finset (Fin k), (∏ i ∈ S, (p i)^2) ∣ y from h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    have hc : ((p i)^2).Coprime (∏ j ∈ S, (p j)^2) := by
      rw [Nat.coprime_prod_right_iff]
      intro j hj
      exact (((Nat.coprime_primes (hp i) (hp j)).mpr
        (fun he => hi (hin he ▸ hj))).pow_left 2).pow_right 2
    exact hc.mul_dvd_of_dvd_of_dvd (hd i) ih

lemma root_count {k X : ℕ} (hk : 0 < k) (h : Offsets k) (p : Fin k → ℕ) :
    ((roots X h p).card : ℝ) ≤ 4 * X * ∏ i, wt (p i) := by
  rcases (roots X h p).eq_empty_or_nonempty with he|⟨t,ht⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => wpos _)
  let Q := ∏ i, (p i)^2
  obtain ⟨-,hin,hp⟩ := mem_filter.mp ht
  have hQ : 0 < Q := prod_pos fun i _ => pow_pos (hp i).1.pos _
  have hle : Q ≤ 2*X := by
    have hu : Q^k ≤ (2*X)^k := by
      unfold Q
      rw [← prod_pow]
      simpa using prod_le_pow_card univ (fun i => ((p i)^2)^k) (2*X) (fun i _ => (hp i).2.1)
    exact le_of_not_gt fun hl => hu.not_gt (Nat.pow_lt_pow_left hl hk.ne')
  have hc : (roots X h p).card ≤ 2*X / Q + 1 := by
    apply spaced (m := 0) hQ
    · intro x hx
      have := mem_range.mp (mem_filter.mp hx).1
      omega
    · intro x hx y hy
      apply together hin (fun i => (hp i).1)
      intro i
      have hz := Nat.dvd_sub ((mem_filter.mp hx).2.2 i).2.2 ((mem_filter.mp hy).2.2 i).2.2
      rwa [Nat.add_sub_add_right] at hz
  have h1 : ((roots X h p).card : ℝ) ≤ ((2*X / Q : ℕ):ℝ) + 1 := by exact_mod_cast hc
  have h2 := Nat.cast_div_le (α := ℝ) (m := 2*X) (n := Q)
  have h3 : (0 : ℝ) < Q := by positivity
  have h4 : (Q:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hle
  have heq : ∏ i, wt (p i) = 1 / (Q:ℝ) := by simp [wt,Q,prod_div_distrib]
  rw [heq, ← mul_div_assoc, mul_one]
  refine h1.trans ((add_le_add_left h2 1).trans ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat,div_add_one h3.ne',div_le_div_iff_of_pos_right h3]
  linarith

def cover (X d k : ℕ) :=
  (univ : Finset (Offsets k)).biUnion fun h =>
    (Fintype.piFinset (fun _ : Fin k => primeset X d)).biUnion fun p => roots X h p

lemma hit_cover {X d k : ℕ} (hk : 0 < k) (hd : 1024*k ≤ d)
    (hw : ∀ n ∈ hits X d, ∃ t ∈ Ico (s n) (s n+d), good X d k t) :
    (hits X d).card ≤ (cover X d k).card := by
  choose! t ht hg using hw
  apply card_le_card_of_injOn t
  · intro n hn
    obtain ⟨hs,he⟩ := mem_hits.mp hn
    have hb := gap_le n
    have hl := mem_Ico.mp (ht n hn)
    obtain ⟨h,p,hp,hm⟩ := witness hk hd (by omega : t n ≤ 2*X) (hg n hn)
    exact mem_biUnion.mpr ⟨h,mem_univ _,mem_biUnion.mpr ⟨p,hp,hm⟩⟩
  · intro n hn m hm he
    exact inside_unique (mem_hits.mp hn).2 (mem_hits.mp hm).2 (ht n hn)
      (by rw [he]; exact ht m hm)


end Erdos145
