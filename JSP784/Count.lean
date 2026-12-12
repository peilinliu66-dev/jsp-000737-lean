import JSP784.Roots
import JSP784.Savings

noncomputable section

open Finset Real
open scoped Classical

namespace Erdos943

lemma Pair.facts {n g m a b : ℕ} (hn : 0 < n) (h : Pair n g m a b) :
    (away n a).Coprime m ∧ (remPart n a).Coprime m ∧ (away n a)^2 < m := by
  have hd : (away n a)^2 ∣ a := ⟨remPart n a, by rw [mul_comm, h.split hn]⟩
  have hd' : remPart n a ∣ a := ⟨_, (h.split hn).symm⟩
  refine ⟨h.cop_m.of_dvd_left ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd),
    h.cop_m.of_dvd_left hd', (Nat.le_of_dvd h.pos hd).trans_lt ?_⟩
  have := h.pos'
  have := h.sum
  omega

private def label (n m a : ℕ) : ℕ := slope m (away n a) (away n (m-a))

private lemma label_data {n g m a : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : Pair n g m a (m-a)) :
    label n m a < m ∧ (label n m a).Coprime m ∧
    remPart n a * (label n m a)^2 + remPart n (m-a) ≡ 0 [MOD m] := by
  have ha := (h.facts hn).1
  have hb := (h.flip.facts hn).1
  have hs := slope_spec hm ha hb
  refine ⟨hs.1, hs.2.1, slope_eq hm ?_ ha hb⟩
  rw [h.split hn, h.flip.split hn, h.sum]

private lemma same_label {n g m a b : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ha : Pair n g m a (m-a)) (hb : Pair n g m b (m-b))
    (hs : remPart n a = remPart n b) (ht : remPart n (m-a) = remPart n (m-b))
    (hl : label n m a = label n m b) : a = b := by
  have h₁ := ha.facts hn
  have h₂ := ha.flip.facts hn
  have h₃ := hb.facts hn
  have h₄ := hb.flip.facts hn
  have hcross := slope_unique hm h₁.1 h₂.1 h₃.1 h₄.1 h₁.2.2 h₂.2.2 h₃.2.2 h₄.2.2 hl
  have h₅ : a * (m-b) = b * (m-a) := by
    calc
      _ = (remPart n a * (away n a)^2) * (remPart n (m-b) * (away n (m-b))^2) := by
        rw [ha.split hn, hb.flip.split hn]
      _ = remPart n a * remPart n (m-b) * (away n a * away n (m-b))^2 := by ring
      _ = (remPart n b * (away n b)^2) * (remPart n (m-a) * (away n (m-a))^2) := by
        rw [hcross, hs, ht]; ring
      _ = _ := by rw [hb.split hn, ha.flip.split hn]
  apply Nat.eq_of_mul_eq_mul_right hm
  calc
    a*m = a*b + a*(m-b) := by rw [← mul_add, hb.sum]
    _ = b*m := by rw [h₅, mul_comm a b, ← mul_add, ha.sum]

private lemma fixed_count {n g m s t : ℕ} (hn : 0 < n) (hm : 0 < m) {S : Finset ℕ}
    (h : ∀ a ∈ S, Pair n g m a (m-a) ∧ remPart n a = s ∧ remPart n (m-a) = t) :
    S.card ≤ 2 * m.divisors.card := by
  have hi : Set.InjOn (label n m) ↑S := by
    intro a ha b hb
    obtain ⟨ha', has, hat⟩ := h a ha
    obtain ⟨hb', hbs, hbt⟩ := h b hb
    exact same_label hn hm ha' hb' (has.trans hbs.symm) (hat.trans hbt.symm)
  rw [← card_image_of_injOn hi]
  apply root_count hm
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have he := label_data hn hm (h a ha).1
    exact ⟨he.1, he.2.1⟩
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  obtain ⟨ha', has, hat⟩ := h a ha
  obtain ⟨hb', hbs, hbt⟩ := h b hb
  have hx' := (label_data hn hm ha').2.2
  have hy' := (label_data hn hm hb').2.2
  rw [← has] at hbs
  rw [← hat] at hbt
  rw [hbs, hbt] at hy'
  exact Nat.ModEq.cancel_left_of_coprime (ha'.facts hn).2.1.symm.gcd_eq_one
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hx'.trans hy'.symm))

theorem primitive_count (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ n g m : ℕ, 0 < n → 0 < m → ∀ S : Finset ℕ,
      (∀ a ∈ S, Pair n g m a (m-a)) →
      S.card ≤ B + (2 * m.divisors.card) * (⌊(n : ℝ)^δ⌋₊ + 1)^2 := by
  obtain ⟨B, hB⟩ := exceptional δ hδ
  refine ⟨B, ?_⟩
  intro n g m hn hm S hS
  let p (a : ℕ) := (n : ℝ)^δ < remPart n a ∨ (n : ℝ)^δ < remPart n (m-a)
  have he : (S.filter p).card ≤ B := by
    apply hB n g m hn
    intro a ha
    exact ⟨hS _ (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  rw [← card_filter_add_card_filter_not (s := S) p]
  apply Nat.add_le_add he
  let R := range (⌊(n : ℝ)^δ⌋₊ + 1)
  let f (a : ℕ) := (remPart n a, remPart n (m-a))
  have hmaps : ∀ a ∈ S.filter (fun a => ¬p a), f a ∈ R ×ˢ R := by
    intro a ha
    obtain ⟨ha₁, ha₂⟩ := not_or.mp (mem_filter.mp ha).2
    exact mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_gt ha₁))),
       mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_gt ha₂)))⟩
  rw [show (⌊(n : ℝ)^δ⌋₊ + 1)^2 = (R ×ˢ R).card by simp [R, sq]]
  apply card_le_mul_card_image_of_maps_to hmaps
  intro st _
  refine fixed_count (s := st.1) (t := st.2) (g := g) hn hm ?_
  intro a ha
  obtain ⟨ha₁, ha₂⟩ := mem_filter.mp ha
  exact ⟨hS _ (mem_filter.mp ha₁).1, congrArg Prod.fst ha₂, congrArg Prod.snd ha₂⟩

end Erdos943

