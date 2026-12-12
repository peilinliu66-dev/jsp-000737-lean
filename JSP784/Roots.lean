import JSP737.Basic

noncomputable section

open Finset Real
open scoped Classical

namespace Erdos943

/-- Take out the common divisor of an integer coefficient and the modulus. -/
private lemma split_congruence {m x y : ℕ} (hm : 0 < m) (h : x^2 ≡ y^2 [MOD m]) :
    x ≡ y [MOD (m / Nat.gcd m (x+y))] := by
  let d := Nat.gcd m (x+y)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  have hd₁ : d ∣ m := Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ x+y := Nat.gcd_dvd_right _ _
  have hmul : (x+y)*x ≡ (x+y)*y [MOD m] := by
    rw [show (x+y)*x = x^2 + x*y by ring, show (x+y)*y = y^2 + x*y by ring]
    exact h.add (Nat.ModEq.refl _)
  have hmul' : d * ((x+y)/d*x) ≡ d * ((x+y)/d*y) [MOD d*(m/d)] := by
    rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hd₁, Nat.mul_div_cancel' hd₂]
    exact hmul
  exact Nat.ModEq.cancel_left_of_coprime
    (Nat.coprime_div_gcd_div_gcd (m := m) (n := x+y) hd).gcd_eq_one
    (Nat.ModEq.mul_left_cancel' hd.ne' hmul')

/-- Roots of a fixed unit square with the same gcd label agree after doubling.
The doubling accommodates the prime 2 without a separate local classification. -/
lemma double_mod {m x y z : ℕ} (hm : 0 < m) (hy : y.Coprime m)
    (hx : x^2 ≡ y^2 [MOD m]) (hz : z^2 ≡ y^2 [MOD m])
    (he : Nat.gcd m (x+y) = Nat.gcd m (z+y)) :
    2*x ≡ 2*z [MOD m] := by
  let d := Nat.gcd m (x+y)
  have hd₁ : d ∣ m := Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ x+y := Nat.gcd_dvd_right _ _
  have hd₃ : d ∣ z+y := by unfold d; rw [he]; exact Nat.gcd_dvd_right _ _
  have hxz : x ≡ z [MOD d] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl y) ((Nat.modEq_zero_iff_dvd.mpr hd₂).trans
      (Nat.modEq_zero_iff_dvd.mpr hd₃).symm)
  have hD : x ≡ y [MOD m/d] := split_congruence hm hx
  have hD' : z ≡ y [MOD m/d] := by
    unfold d
    rw [he]
    exact split_congruence hm hz
  have hD₀ : x ≡ z [MOD m/d] := hD.trans hD'.symm
  have h1 : (x+y)*x ≡ (x+y)*z [MOD m] := by
    obtain ⟨u, hu⟩ := hd₂
    have hh := (hD₀.mul_left u).mul_left' d
    rw [Nat.mul_div_cancel' hd₁, ← mul_assoc, ← mul_assoc, ← hu] at hh
    exact hh
  have h2 : y*x + x*z ≡ x*x + y*z [MOD m] := by
    rw [Nat.modEq_iff_dvd] at hxz hD ⊢
    have hp : (m : ℤ) ∣ ((z : ℤ) - x) * ((y : ℤ) - x) := by
      have := mul_dvd_mul hxz hD
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hd₁] at this
      exact this
    push_cast
    convert hp using 1
    ring
  apply Nat.ModEq.cancel_left_of_coprime hy.symm.gcd_eq_one
  rw [Nat.modEq_iff_dvd] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  convert dvd_add h1 h2 using 1
  ring

/-- Each gcd label supports at most two residues. -/
lemma root_count {m : ℕ} (hm : 0 < m) (T : Finset ℕ)
    (ht : ∀ x ∈ T, x < m ∧ x.Coprime m)
    (h : ∀ x ∈ T, ∀ y ∈ T, x^2 ≡ y^2 [MOD m]) :
    T.card ≤ 2 * m.divisors.card := by
  by_cases hT : T.Nonempty
  · obtain ⟨y, hy⟩ := hT
    let f := fun x : ℕ => (2*x/m, Nat.gcd m (x+y))
    have hf : Set.MapsTo f (↑T : Set ℕ) (↑(range 2 ×ˢ m.divisors) : Set (ℕ × ℕ)) := by
      intro x hx
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
        (Nat.mul_lt_mul_of_pos_left (ht x hx).1 (by decide))),
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hm.ne'⟩⟩
    have hi : Set.InjOn f ↑T := by
      intro x hx z hz he
      have hdiv : 2*x/m = 2*z/m := congrArg Prod.fst he
      have heq : Nat.gcd m (x+y) = Nat.gcd m (z+y) := congrArg Prod.snd he
      have hmod : 2*x%m = 2*z%m :=
        double_mod hm (ht y hy).2 (h x hx y hy) (h z hz y hy) heq
      have hx' := Nat.mod_add_div (2*x) m
      rw [hmod, hdiv, Nat.mod_add_div] at hx'
      omega
    simpa only [card_product, card_range] using card_le_card_of_injOn f hf hi
  · simp [not_nonempty_iff_eq_empty.mp hT]

/-- A primitive representation has a distinguished root x/y modulo m. -/
def slope (m x y : ℕ) : ℕ := ((x : ZMod m) * (y : ZMod m)⁻¹).val

lemma slope_spec {m x y : ℕ} (hm : 0 < m) (hx : x.Coprime m) (hy : y.Coprime m) :
    slope m x y < m ∧ (slope m x y).Coprime m ∧ slope m x y * y ≡ x [MOD m] := by
  letI : NeZero m := ⟨hm.ne'⟩
  have hs : slope m x y * y ≡ x [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
    unfold slope
    rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (y : ZMod m),
      ZMod.coe_mul_inv_eq_one _ hy, mul_one]
  have hcop : (slope m x y * y).Coprime m := hs.gcd_eq.trans hx.gcd_eq_one
  exact ⟨ZMod.val_lt _, hcop.of_dvd_left (dvd_mul_right _ _), hs⟩

lemma slope_eq {m s t x y : ℕ} (hm : 0 < m)
    (hs : s*x^2 + t*y^2 = m) (hx : x.Coprime m) (hy : y.Coprime m) :
    s * (slope m x y)^2 + t ≡ 0 [MOD m] := by
  apply Nat.ModEq.cancel_right_of_coprime (hy.pow_left 2).symm.gcd_eq_one
  rw [zero_mul, add_mul, mul_assoc, ← mul_pow]
  apply Nat.ModEq.trans (((slope_spec hm hx hy).2.2.pow 2).mul_left s |>.add
    (Nat.ModEq.refl (t*y^2)))
  rw [hs]
  exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl

lemma small_cross {x y m : ℕ} (hx : x^2 < m) (hy : y^2 < m) : x * y < m := by
  nlinarith [sq_nonneg ((x:ℤ) - y)]

lemma slope_unique {m x y u v : ℕ} (hm : 0 < m)
    (hx : x.Coprime m) (hy : y.Coprime m) (hu : u.Coprime m) (hv : v.Coprime m)
    (hx' : x^2 < m) (hy' : y^2 < m) (hu' : u^2 < m) (hv' : v^2 < m)
    (h : slope m x y = slope m u v) : x * v = u * y := by
  have h₁ := (slope_spec hm hx hy).2.2.mul_right v
  have h₂ := (slope_spec hm hu hv).2.2.mul_right y
  rw [h, mul_right_comm] at h₁
  exact (h₁.symm.trans h₂).eq_of_lt_of_lt (small_cross hx' hv') (small_cross hu' hy')

end Erdos943

