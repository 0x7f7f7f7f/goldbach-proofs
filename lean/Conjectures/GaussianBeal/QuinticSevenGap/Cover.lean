import Conjectures.GaussianBeal.QuinticSevenGap.Tables

namespace QSG

def Segment (x lo hi : Nat) : Prop :=
  ∀ y, lo ≤ y → y < hi → spot x y = true

theorem strip (x lo n : Nat) (h : G33.spanB (spot x) lo n = true) : Segment x lo (lo+n) :=
  fun _ hl hh => G33.readSpan h hl hh

theorem join {x a b c : Nat} (h : Segment x a b) (k : Segment x b c) : Segment x a c := by
  intro y hy hy'
  exact if t : y < b then h y hy t else k y (Nat.le_of_not_lt t) hy'

def Row (x : Nat) : Prop :=
  ∀ y, y ≤ x → 2 ≤ x*x + y*y → x*x + y*y ≤ 215045 → spot x y = true

theorem row {x lo hi : Nat} (h : Segment x lo hi)
    (hl : lo = 0 ∨ x*x + (lo-1)*(lo-1) < 2)
    (hh : x < hi ∨ 215045 < x*x + hi*hi) : Row x := by
  intro y hy hlo hhi
  apply h
  · apply Nat.le_of_not_lt
    intro hl'
    have hmul := Nat.mul_le_mul (show y ≤ lo-1 by omega) (show y ≤ lo-1 by omega)
    omega
  · apply Nat.lt_of_not_ge
    intro hh'
    have hmul := Nat.mul_le_mul hh' hh'
    omega

theorem row_zero : Row 0 := by
  intro y hy hlo _
  have : y = 0 := by omega
  simp [this] at hlo

theorem cons {x : Nat} {xs : List Nat} (h : Row x) (hs : ∀ t ∈ xs, Row t) :
    ∀ t ∈ x :: xs, Row t := by
  intro t ht
  rcases List.mem_cons.mp ht with he|he
  · subst t; exact h
  · exact hs t he

theorem cat {xs ys : List Nat} (h : ∀ t ∈ xs, Row t) (k : ∀ t ∈ ys, Row t) :
    ∀ t ∈ xs ++ ys, Row t := by
  intro t ht
  rcases List.mem_append.mp ht with he|he
  · exact h t he
  · exact k t he

theorem empty : ∀ t ∈ ([] : List Nat), Row t := by
  intro _ h; cases h

end QSG
