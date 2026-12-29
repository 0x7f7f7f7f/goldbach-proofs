import Conjectures.TriangleLogSaving.Rt08.Engine
import Conjectures.TriangleLogSaving.Rq10.Pages

noncomputable section
namespace RT8
open JR11Code Finset RQTenData RQTenRefine

abbrev Route := ℕ × ℕ × ℕ
abbrev Exchange := Route × Route

def unchangedPair : Exchange := ((0,1,2),(0,1,2))

def exch (e : Exchange) :=
  Equiv.swap e.1.1 e.2.1 * Equiv.swap e.1.2.1 e.2.2.1 * Equiv.swap e.1.2.2 e.2.2.2

def sourceF8 (e : Exchange) (x : ℕ) := fzero (exch e x)

def mapped (p : Patch) (e : Exchange) := ∀ v ∈ D,
  move p v ∈ D ∧ RGTwo.code (move p v) = RGTwo.code v ∧
  move p (move p v) = v ∧ q (move p (baseline.get v)) = sourceF8 e v

def Sealed (e : Exchange) := ∃ p, mapped p e ∧ examined p ∧ Cleared (board p) 0

def Seals (l : List Exchange) := ∀ e ∈ l, Sealed e

theorem addSeal {e : Exchange} {l : List Exchange} (h : Sealed e) (t : Seals l) :
    Seals (e :: l) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact h
  exact t _ hb

theorem combineSeal {l r : List Exchange} (h : Seals l) (t : Seals r) :
    Seals (l ++ r) := by
  intro b hb
  exact (List.mem_append.mp hb).elim (h _) (t _)

theorem noSeal : Seals [] := by simp [Seals]

lemma examined_of {p : Patch} (a : partition p = true)
    (b : (List.range 48).all (inspect p) = true) : examined p :=
  ⟨a,fun j h => List.all_eq_true.mp b j (List.mem_range.mpr h)⟩

end RT8
end
