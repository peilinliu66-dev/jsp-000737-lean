import JSP146.Sieve
import JSP777.Upper

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace Erdos145

/-- A long gap has a block of a fixed length with many non-squarefree entries
which are not explained by small squares. The block start, shifted back by one,
lies in the original half-open gap. -/
lemma rich_block {k n d : ℕ} (hk : 0 < k) (hd : 1024*k ≤ d) (hg : gap n = d) :
    ∃ t ∈ Ico (s n) (s n+d),
      4*k < ((Ico (t+1) (t+1 + 64*k)).filter
        (fun x => ¬Squarefree x ∧ ¬small (d/16) x)).card := by
  let m := s n + 1
  let L := 64*k
  let D := d-1
  let P := fun x => ¬Squarefree x ∧ ¬small (d/16) x
  have hL : 0 < L := by unfold L; omega
  let J := range (D/L+1)
  let F := fun j => (Ico (m + j*L) (m+j*L+L)).filter P
  have hc := small_count (m := m) (d := D) (w := d/16) (by omega)
  let S := Ico m (m+D)
  have hs : S.card = D := by simp [S]
  have hsub : S.filter (fun x => ¬small (d/16) x) ⊆ J.biUnion F := by
    intro x hx
    obtain ⟨hu,hx⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := mem_Ico.mp hu
    let j := (x-m)/L
    have hj : j ≤ D/L := Nat.div_le_div_right (by omega)
    have lo : j*L ≤ x-m := Nat.div_mul_le_self _ _
    have hi : x-m < j*L+L := by
      have h' := Nat.lt_mul_div_succ (x-m) hL
      rw [mul_add,mul_one,mul_comm L] at h'
      exact h'
    have he : s n + d = s (n+1) := by rw [← hg,gap_eq]
    have hn : ¬Squarefree x := no_inner (n := n) (by unfold m at *; omega)
      (by unfold m D at *; omega)
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr
      ⟨mem_Ico.mpr ⟨by omega,by omega⟩, hn,hx⟩⟩
  by_contra! hbad
  have hh (j) (hj : j ∈ J) : (F j).card ≤ 4*k := by
    have hu := Nat.le_of_lt_succ (mem_range.mp hj)
    have hv := (Nat.le_div_iff_mul_le hL).mp hu
    have h' := hbad (s n+j*L) (mem_Ico.mpr ⟨by omega,by unfold D at hv; omega⟩)
    simpa only [F, m, L, P, add_assoc, add_comm, add_left_comm] using h'
  have hf := (card_le_card hsub).trans (card_biUnion_le_card_mul J F (4*k) hh)
  have he := card_filter_add_card_filter_not (s := S) (small (d/16))
  have hm : 16 * (J.card * (4*k)) ≤ D + 64*k := by
    have hu := Nat.div_mul_le_self D L
    unfold J
    rw [card_range]
    change 16 * ((D/L+1) * (4*k)) ≤ D + L
    calc
      _ = (D/L)*L+L := by unfold L; ring
      _ ≤ _ := Nat.add_le_add_right hu _
  change 4 * (S.filter (small (d/16))).card ≤ 3*D + 4*(d/16) at hc
  unfold D at *
  omega

def medium (X d k x : ℕ) :=
  ∃ p : ℕ, p.Prime ∧ d/16 < p ∧ (p^2)^k ≤ 2*X ∧ p^2 ∣ x

def good (X d k t : ℕ) := k ≤
    ((Ico (t+1) (t+1+64*k)).filter (medium X d k)).card

open Consecutive Erdos367

private lemma few_large {k X t : ℕ} (hk : 0 < k) (ht : t+1 ≤ 2*X)
    (hu : B 2 (F (64*k) (t+1)) < (t+1)^3) :
    ((Ico (t+1) (t+1+64*k)).filter (fun x => 2*X < (B 2 x)^k)).card ≤ 3*k := by
  let T := Ico (t+1) (t+1+64*k)
  let S := T.filter fun x => 2*X < (B 2 x)^k
  by_contra! h
  change 3*k < S.card at h
  have hx : 0 < 2*X := by omega
  have hn : ∀ x ∈ T, 0 < x := by
    intro x h'
    have := (mem_Ico.mp h').1
    omega
  have hle : (2*X)^(3*k) ≤ (∏ x ∈ T, B 2 x)^k := by
    calc
      _ ≤ (2*X)^S.card := Nat.pow_le_pow_right hx h.le
      _ = ∏ _x ∈ S, 2*X := by rw [prod_const]
      _ ≤ ∏ x ∈ S, (B 2 x)^k := prod_le_prod' (fun x hh => (mem_filter.mp hh).2.le)
      _ = (∏ x ∈ S, B 2 x)^k := by rw [prod_pow]
      _ ≤ _ := Nat.pow_le_pow_left
        (prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun x _ _ => B_pos _ _)) _
  rw [F_eq] at hu
  have hlt : (∏ x ∈ T, B 2 x) < (2*X)^3 :=
    (B_product 2 hn).trans_lt (hu.trans_le (Nat.pow_le_pow_left ht _))
  rw [pow_mul] at hle
  exact (Nat.pow_lt_pow_left hlt hk.ne').not_ge hle

theorem good_gap (k : ℕ) (hk : 0 < k) :
    ∃ D : ℕ, 1024*k ≤ D ∧ ∀ X d : ℕ, D ≤ d → ∀ n ∈ hits X d,
    ∃ t ∈ Ico (s n) (s n+d), good X d k t := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (upper (64*k) (by omega) 1 (by norm_num))
  refine ⟨max (1024*k) N, le_max_left _ _, ?_⟩
  intro X d hd n hn
  obtain ⟨hs,hg⟩ := mem_hits.mp hn
  have hh := gap_le n
  obtain ⟨t,ht,hb⟩ := rich_block hk (by omega : 1024*k ≤ d) hg
  refine ⟨t,ht,?_⟩
  have hm := mem_Ico.mp ht
  have hu : B 2 (F (64*k) (t+1)) < (t+1)^3 := by
    have h := hN (t+1) (by omega)
    rw [show (2:ℝ)+1 = (3:ℕ) by norm_num, Real.rpow_natCast] at h
    exact_mod_cast h
  let T := Ico (t+1) (t+1+64*k)
  have hc := few_large hk (by omega : t+1 ≤ 2*X) hu
  have hsub : T.filter (fun x => ¬Squarefree x ∧ ¬small (d/16) x) ⊆
      T.filter (medium X d k) ∪ T.filter (fun x => 2*X < (B 2 x)^k) := by
    intro x h
    obtain ⟨hx,hf,hw⟩ := mem_filter.mp h
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    push Not at hf
    obtain ⟨p,hp,hp'⟩ := hf
    rw [← sq] at hp'
    have hlo : d/16 < p := lt_of_not_ge fun hle => hw ⟨p,hp.two_le,hle,hp'⟩
    by_cases he : (p^2)^k ≤ 2*X
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,p,hp,hlo,he,hp'⟩)
    · have hxp : 0 < x := by have := (mem_Ico.mp hx).1; omega
      exact mem_union_right _ (mem_filter.mpr ⟨hx,(lt_of_not_ge he).trans_le
        (Nat.pow_le_pow_left (B_lower hxp hp') k)⟩)
  have hsum := (card_le_card hsub).trans (card_union_le _ _)
  unfold good
  unfold T at hsum
  omega


end Erdos145
