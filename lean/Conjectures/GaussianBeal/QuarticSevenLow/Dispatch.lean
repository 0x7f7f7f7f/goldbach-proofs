import Conjectures.GaussianBeal.QuarticSevenLow.Candidates
import Conjectures.GaussianBeal.QuarticSevenLow.Lines
import Conjectures.GaussianBeal.QuarticSevenLow.Windows
import Conjectures.GaussianBeal.QuarticSevenLow.Tiny
import Conjectures.GaussianBeal.QuarticSevenLow.Grid

namespace GQ7L.Dispatch

inductive Answer where
  | regular (z : Windows.Cert) (grids : List Grid.Cert)

inductive Token where
  | small (r : G) (k : ℕ)
  | live (lines : Lines.Cert) (answers : List Answer)

private def zipAll {α β : Type} (test : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => test x y && zipAll test xs ys
  | _, _ => false

private theorem zipAll_mem {α β : Type} (test : α → β → Bool) (x : α) (xs : List α) :
    ∀ ys : List β, x ∈ xs → zipAll test xs ys = true → ∃ y, test x y = true := by
  induction xs with
  | nil =>
    intro ys hx
    simp at hx
  | cons a as' ih =>
    intro ys hx hz
    cases ys with
    | nil => simp [zipAll] at hz
    | cons b bs =>
      simp only [zipAll, Bool.and_eq_true] at hz
      rcases List.mem_cons.mp hx with he | ht
      · subst x
        exact ⟨b, hz.1⟩
      · exact ih bs ht hz.2

private def acceptAnswer (c : G) (f : Form) (r : Ray) : Answer → Bool
  | .regular z grids =>
    decide (f.a ≠ 0) &&
      (Windows.check c f z && zipAll (Grid.check c f r) (Windows.boxes z) grids)

private theorem answer_sound (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (r : Ray) (hr : OnRay c p q r) (a : Answer) (ha : acceptAnswer c f r a = true) :
    False := by
  cases a with
  | regular z grids =>
    simp only [acceptAnswer, Bool.and_eq_true] at ha
    obtain ⟨u, hu, hb⟩ := Windows.sound c f p q h (of_decide_eq_true ha.1) z ha.2.1
    obtain ⟨g, hg⟩ := zipAll_mem (Grid.check c f r) u (Windows.boxes z) grids hu ha.2.2
    exact Grid.sound c f p q h r hr u hb g hg

def accept (c : G) (f : Form) : Token → Bool
  | .small r k => Tiny.test c f r k
  | .live lines answers =>
    Lines.check c f lines &&
      zipAll (acceptAnswer c f) (Lines.rays lines) answers

theorem sound (c : G) (f : Form) (p q : G) (hit : Hit c f p q)
    (t : Token) (ht : accept c f t = true) : False := by
  cases t with
  | small r k => exact Tiny.sound c f p q hit r k ht
  | live lines answers =>
    simp only [accept, Bool.and_eq_true] at ht
    obtain ⟨r, hr, hs⟩ := Lines.sound c f p q hit lines ht.1
    obtain ⟨a, ha⟩ := zipAll_mem (acceptAnswer c f) r (Lines.rays lines) answers hr ht.2
    exact answer_sound c f p q hit r hs a ha

end GQ7L.Dispatch
