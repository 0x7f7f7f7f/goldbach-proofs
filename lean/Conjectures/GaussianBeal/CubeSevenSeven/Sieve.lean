import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace G377
open GCL (Good sieveN gs gsOK good_of_flags)
open QSI (flagsOf multOK)

abbrev Entry := Nat × List (Nat × Nat × Int × Int)

def chk (x : Nat) : Nat → List Entry → Bool
  | _, [] => true
  | y, t :: ts => (sieveN 7 x y gs t.1 == flagsOf t.2) &&
      t.2.all (multOK x y) && chk x (y + 1) ts

theorem chk_good {x : Nat} :
    ∀ (ns : List Entry) (y0 : Nat), chk x y0 ns = true →
      ∀ y, y0 ≤ y → y < y0 + ns.length → Good 7 x y := by
  intro ns
  induction ns with
  | nil => intro y0 _ y h1 h2; simp only [List.length_nil, Nat.add_zero] at h2; omega
  | cons n ns ih =>
    intro y0 h y h1 h2
    simp only [chk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h0, hm⟩, hr⟩ := h
    by_cases hy : y = y0
    · subst hy; exact good_of_flags gsOK n.2 h0 hm
    · simp only [List.length_cons] at h2
      exact ih (y0 + 1) hr y (by omega) (by omega)

theorem range_good {x y0 L : Nat} {ns : List Entry}
    (h : chk x y0 ns = true) (hL : ns.length = L) :
    ∀ y, y0 ≤ y → y < y0 + L → Good 7 x y := by
  subst hL; exact chk_good ns y0 h

def RowGood (x : Nat) : Prop :=
  ∀ y, y ≤ x → 2 ≤ x*x + y*y → x*x + y*y ≤ 16383 → Good 7 x y

end G377
