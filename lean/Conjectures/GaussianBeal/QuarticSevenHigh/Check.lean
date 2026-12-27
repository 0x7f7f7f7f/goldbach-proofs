import Conjectures.GaussianBeal.QuarticSevenHigh.Candidates
import Conjectures.GaussianBeal.QuarticSevenHigh.Lines
import Conjectures.GaussianBeal.QuarticSevenHigh.FastCross
import Conjectures.GaussianBeal.QuarticSevenHigh.Tiny

namespace GQ7H.Dispatch

inductive Answer where
  | direct (g j : ℕ) (x y : G)
  | lift (g j : ℕ) (u x y : G)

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

private def quot (x t : G) : G :=
  let z := x * star t
  ⟨z.re / t.norm,z.im / t.norm⟩

private def mult (c z : G) : Bool := decide (z = c^3*quot z (c^3))

private def acceptAnswer (c : G) (f : Form) (r : Ray) : Answer → Bool
  | .direct g j x y =>
    decide (r = ⟨(g:G)*x,(g:G)*y⟩) && FastCross.test c f x y g j
  | .lift g j u x y =>
    (mult c ((g:G)*x-u*r.r) && mult c ((g:G)*y-u*r.s)) && FastCross.test c f x y g j

private theorem answer_sound (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (r : Ray) (hr : OnRay c p q r) (a : Answer) (ha : acceptAnswer c f r a = true) :
    False := by
  cases a with
  | direct g j x y =>
    simp only [acceptAnswer,Bool.and_eq_true,decide_eq_true_eq] at ha
    rw [ha.1] at hr
    exact FastCross.sound c f p q h x y g j hr ha.2
  | lift g j u x y =>
    simp only [acceptAnswer,mult,Bool.and_eq_true,decide_eq_true_eq] at ha
    obtain ⟨⟨hx,hy⟩,ht⟩ := ha
    refine FastCross.sound c f p q h x y g j ?_ ht
    obtain ⟨k,hk⟩ := hr
    refine ⟨p*quot ((g:G)*y-u*r.s) (c^3) - q*quot ((g:G)*x-u*r.r) (c^3) + u*k, ?_⟩
    change p*((g:G)*y) - q*((g:G)*x) = _
    linear_combination p*hy - q*hx + u*hk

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

end GQ7H.Dispatch
