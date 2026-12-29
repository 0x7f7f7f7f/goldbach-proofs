import Conjectures.TriangleLogSaving.Rt06.Engine
import Conjectures.TriangleLogSaving.Rq10.Pages

noncomputable section
namespace RT6
open JR11Code Finset RQTenData RQTenRefine

abbrev Route := ℕ × ℕ × ℕ
abbrev Exchange := Route × Route

def exch (e : Exchange) :=
  Equiv.swap e.1.1 e.2.1 * Equiv.swap e.1.2.1 e.2.2.1 * Equiv.swap e.1.2.2 e.2.2.2

def sourceF6 (e : Exchange) (x : ℕ) := fzero (exch e x)

def mapped (p : Patch) (e : Exchange) := ∀ v ∈ D,
  move p v ∈ D ∧ RGTwo.code (move p v) = RGTwo.code v ∧
  move p (move p v) = v ∧ q (move p (baseline.get v)) = sourceF6 e v

def Sealed (e : Exchange) (b : ℕ) := ∃ p, mapped p e ∧ examined p b ∧ Cleared (board p) 0

lemma examined_of {p : Patch} {b : ℕ} (a : partition p = true)
    (v : (List.range 60).all (inspect p b) = true) : examined p b :=
  ⟨a,fun j h => List.all_eq_true.mp v j (List.mem_range.mpr h)⟩

end RT6
end
