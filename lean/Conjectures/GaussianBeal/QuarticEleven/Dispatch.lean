import Conjectures.GaussianBeal.QuarticEleven.Candidates
import Conjectures.GaussianBeal.QuarticEleven.Lines
import Conjectures.GaussianBeal.QuarticEleven.Windows
import Conjectures.GaussianBeal.QuarticEleven.Zero
import Conjectures.GaussianBeal.QuarticEleven.Grid

-- Adapted to exponent eleven from rtchou67, GaussianBeal.QuarticNineteen.Dispatch.

namespace GQ11.Dispatch

inductive Answer where
  | trivial (z : ZeroCase.Cert)
  | regular (z : Windows.Cert) (grids : List Grid.Cert)

structure Token where
  lines : Lines.Cert
  answers : List Answer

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
  | .trivial z => decide (f.a = 0) && ZeroCase.check c f r z
  | .regular z grids =>
    decide (f.a ≠ 0) &&
      (Windows.check c f z && zipAll (Grid.check c f r) (Windows.boxes z) grids)

private theorem answer_sound (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (r : Ray) (hr : OnRay c p q r) (a : Answer) (ha : acceptAnswer c f r a = true) :
    False := by
  cases a with
  | trivial z =>
    simp only [acceptAnswer, Bool.and_eq_true] at ha
    exact ZeroCase.sound c f p q h (of_decide_eq_true ha.1) r hr z ha.2
  | regular z grids =>
    simp only [acceptAnswer, Bool.and_eq_true] at ha
    obtain ⟨u, hu, hb⟩ := Windows.sound c f p q h (of_decide_eq_true ha.1) z ha.2.1
    obtain ⟨g, hg⟩ := zipAll_mem (Grid.check c f r) u (Windows.boxes z) grids hu ha.2.2
    exact Grid.sound c f p q h r hr u hb g hg

private def acceptToken (cf : G × Form) (t : Token) : Bool :=
  Lines.check cf.1 cf.2 t.lines &&
    zipAll (acceptAnswer cf.1 cf.2) (Lines.rays t.lines) t.answers

def check (i : ℕ) (tokens : List Token) : Bool :=
  zipAll acceptToken (Candidates.chunk i) tokens

def Shut (i : ℕ) : Prop :=
  ∀ (c : G) (f : Form) (p q : G), (c,f) ∈ Candidates.chunk i → Hit c f p q → False

theorem sound (i : ℕ) (tokens : List Token) (h : check i tokens = true) : Shut i := by
  intro c f p q hmem hit
  obtain ⟨t, ht⟩ := zipAll_mem acceptToken (c, f) (Candidates.chunk i) tokens hmem h
  simp only [acceptToken, Bool.and_eq_true] at ht
  obtain ⟨r, hr, hs⟩ := Lines.sound c f p q hit t.lines ht.1
  obtain ⟨a, ha⟩ := zipAll_mem (acceptAnswer c f) r (Lines.rays t.lines) t.answers hr ht.2
  exact answer_sound c f p q hit r hs a ha

end GQ11.Dispatch
