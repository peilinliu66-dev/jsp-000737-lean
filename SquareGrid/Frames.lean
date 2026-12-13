import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset
open scoped Classical
namespace SquareGrid

abbrev I := Fin 4
abbrev Cell := I × I
abbrev Coord := I ⊕ Fin 3
abbrev Frame := Bool × I × (I → I)

def turn (b : Bool) (p : Cell) : Cell := if b then p.swap else p

def idx (b : Frame) : Coord → Cell
  | .inl i => turn b.1 (i, b.2.1)
  | .inr t =>
    let c := Equiv.swap (0 : I) b.2.1 t.succ
    turn b.1 (b.2.2 c, c)

def base : Frame := (false, 0, fun _ => 0)

def Rect {R : Type} [AddCommGroup R] (x : Cell → R) : Prop :=
  ∀ i j r c : I, x (i,j) = x (i,c) + (x (r,j) - x (r,c))

lemma rect_turn {R : Type} [AddCommGroup R] {x : Cell → R} (h : Rect x) (b : Bool) :
    Rect (x ∘ turn b) := by
  cases b
  · exact h
  · intro i j r c
    change x (j,i) = x (c,i) + (x (j,r) - x (c,r))
    rw [h j i c r]
    abel

private def delta (i j : Coord) : ℤ := if i = j then 1 else 0

private def offset (f : I → I) (s : I) (t : I) : Coord → ℤ :=
  Fin.cases (fun _ => 0) (fun k l => delta (.inr k) l - delta (.inl (f s)) l) t

private def row (b : Frame) (p : Cell) (l : Coord) : ℤ :=
  let q := turn b.1 p
  delta (.inl q.1) l +
    offset b.2.2 q.2 (Equiv.swap (0 : I) b.2.1 q.2) l

private def mat (b d : Frame) : Matrix Coord Coord ℤ :=
  Matrix.of (fun k => row b (idx d k))

private lemma delta_dot {R : Type} [CommRing R] (i : Coord) (y : Coord → R) :
    ∑ l, (delta i l : R) * y l = y i := by
  simp [delta, ite_mul]

private lemma row_dot {R : Type} [CommRing R] (b : Frame) (p : Cell) {x : Cell → R}
    (hx : Rect x) :
    ∑ l, (row b p l : R) * x (idx b l) = x p := by
  rcases b with ⟨o,c,f⟩
  let y := x ∘ turn o
  have hy : Rect y := rect_turn hx o
  let z := x ∘ idx (o,c,f)
  have main (i j : I) :
      ∑ l, ((delta (.inl i) l + offset f j (Equiv.swap (0:I) c j) l : ℤ) : R) * z l =
        y (i,j) := by
    simp only [Int.cast_add, add_mul, sum_add_distrib, delta_dot]
    have hz (r : I) : z (.inl r) = y (r,c) := rfl
    rw [hz]
    generalize he : Equiv.swap (0:I) c j = t
    have h : Equiv.swap (0:I) c t = j := by rw [← he, Equiv.swap_apply_self]
    induction t using Fin.cases with
    | zero =>
      rw [Equiv.swap_apply_left] at h
      subst j
      simp [offset]
    | succ k =>
      simp only [offset, Fin.cases_succ, Int.cast_sub, sub_mul, sum_sub_distrib, delta_dot, hz]
      have hk : z (.inr k) = y (f j,j) := by
        change y (f (Equiv.swap (0:I) c k.succ),Equiv.swap (0:I) c k.succ) = _
        rw [h]
      rw [hk]
      exact (hy i j (f j) c).symm
  have h := main (turn o p).1 (turn o p).2
  rw [Prod.mk.eta] at h
  have eq : y (turn o p) = x p := by cases o <;> rfl
  exact h.trans eq

private lemma mat_rel {R : Type} [CommRing R] (b d : Frame) {x : Cell → R}
    (hx : Rect x) :
    ((mat b d).map (Int.castRingHom R)).mulVec (x ∘ idx b) = x ∘ idx d := by
  funext k
  exact row_dot b (idx d k) hx

private def fill (z : Coord → ℤ) (p : Cell) : ℤ :=
  z (.inl p.1) + Fin.cases 0 (fun t => z (.inr t) - z (.inl 0)) p.2

private lemma fill_base (z : Coord → ℤ) : fill z ∘ idx base = z := by
  funext k
  cases k with
  | inl i => simp [fill, idx, base, turn]
  | inr t => simp [fill, idx, base, turn]

private lemma mat_mul (b : Frame) : mat b base * mat base b = 1 := by
  apply Matrix.mulVec_injective
  funext z
  have hx : Rect (fill z) := by
    intro i j r c
    simp only [fill]
    abel
  have hr (a d : Frame) : (mat a d).mulVec (fill z ∘ idx a) = fill z ∘ idx d := by
    simpa using mat_rel a d hx
  have hv := hr base b
  rw [fill_base] at hv
  rw [← Matrix.mulVec_mulVec, hv, hr, fill_base, Matrix.one_mulVec]

def matrix (b : Frame) : (Matrix Coord Coord ℤ)ˣ :=
  ⟨mat b base, mat base b, mat_mul b, mul_eq_one_comm.mp (mat_mul b)⟩

lemma frame_relation (b : Frame) {x : Cell → ℚ} (hx : Rect x) :
    ((matrix b).val.map (Int.castRingHom ℚ)).mulVec (x ∘ idx b) = x ∘ idx base :=
  mat_rel b base hx

end SquareGrid
