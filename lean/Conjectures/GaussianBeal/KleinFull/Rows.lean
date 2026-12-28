import Conjectures.GaussianBeal.KleinFull.Packed
import Conjectures.GaussianBeal.KleinFull.Points
import Conjectures.GaussianBeal.KleinFull.CubicScan

namespace GKlein.Cub.Rows

open Candidates

def Shut (xs : List (G × Form)) : Prop :=
  ∀ (c x : G) (f : Form) (p q : G), (c,f) ∈ xs → Data c x f p q → Book.covered c x=true

def Span (a b : ℕ) : Prop := ∀ i : ℕ, a ≤ i → i < b → Shut (chunk i)

theorem batch (a b n : ℕ)
    (h : Packed.check Book.covered ((List.range' a (b-a)).flatMap chunk) n = true) :
    Span a b := by
  intro i hl hu c x f p q hm hit
  apply Packed.sound hit _ _ n h
  exact List.mem_flatMap.mpr ⟨i,List.mem_range'_1.mpr (by omega),hm⟩

theorem join {a b d : ℕ} (u : Span a b) (v : Span b d) : Span a d := by
  intro i hl hu
  rcases Nat.lt_or_ge i b with h | h
  · exact u i hl h
  · exact v i h hu

def Tail (i j : ℕ) : Prop := Shut ((chunk i).drop j)

theorem last (i j n : ℕ) (h : Packed.check Book.covered ((chunk i).drop j) n = true) : Tail i j := by
  intro c x f p q hm hit
  exact Packed.sound hit _ hm n h

theorem piece (i j len n : ℕ) (h : Packed.check Book.covered (((chunk i).drop j).take len) n = true)
    (hs : Tail i (j+len)) : Tail i j := by
  intro c x f p q hm hit
  rw [← List.take_append_drop len ((chunk i).drop j),List.mem_append] at hm
  rcases hm with hm | hm
  · exact Packed.sound hit _ hm n h
  · rw [List.drop_drop] at hm
    exact hs c x f p q hm hit

theorem close (i : ℕ) (h : Tail i 0) : Span i (i+1) := by
  intro j hl hu
  have he : j = i := by omega
  subst j
  simpa only [Tail,List.drop_zero] using h

end GKlein.Cub.Rows
