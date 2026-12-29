import Conjectures.TriangleLogSaving.Rt07.LocalTest

noncomputable section
namespace Crossing
open RQTenRefine RQTenLite
open RQTenData (xlist scope number nested third fixed baseline)

def slice (e : ℕ) (xs : List ℕ) (choices : List ℕ) : Bool :=
  let r := nums.get e
  let z := modes.get e
  let i := number.get r
  let j := nested.get r
  let k := third.get r
  let h := move z ∘ baseline.get
  sub (region e) (area.get r) &&
    trial (starts.get e) i j k xs
      (choices.map (showCard z i j k (xs.headD 0)) :: issue z i j k xs.tail)
      (RQTenLite.valTag h (fixed i)) (RQTenLite.valTag h (fixed j))
      (RQTenLite.valTag h (fixed k)) (raw.get e) 0

theorem mergeSlice (e x : ℕ) (xs l r : List ℕ)
    (hl : slice e (x::xs) l = true) (hr : slice e (x::xs) r = true) :
    slice e (x::xs) (l ++ r) = true := by
  simp only [slice,trial,List.map_append,List.all_append,Bool.and_eq_true,Bool.or_eq_true] at *
  refine ⟨hl.1,?_⟩
  exact hl.2.elim Or.inl fun h => hr.2.elim Or.inl fun h' => Or.inr ⟨h,h'⟩

theorem useSlice (e x : ℕ) (xs : List ℕ)
    (hx : scope (nums.get e) = x::xs) (h : slice e (x::xs) (xlist x) = true) :
    exam e = true := by
  simp only [exam,hx]
  exact h

def Window (p : ℕ → Prop) (a b : ℕ) := ∀ i, a ≤ i → i < b → p i

theorem single (p : ℕ → Prop) (a : ℕ) (h : p a) : Window p a (a+1) := by
  intro i hi hi'
  rwa [show i = a by omega]

theorem spanWindow (p : ℕ → Prop) (a b c : ℕ) (h : Window p a b) (h' : Window p b c) :
    Window p a c := by
  intro i hi hi'
  by_cases k : i < b
  · exact h i hi k
  exact h' i (le_of_not_gt k) hi'

def Fits (e : ℕ) := exam e = true

end Crossing
end
