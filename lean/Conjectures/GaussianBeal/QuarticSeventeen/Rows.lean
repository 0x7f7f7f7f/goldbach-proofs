import Conjectures.GaussianBeal.QuarticSeventeen.Dispatch

namespace GQ17.Rows

def Span (a b : ℕ) : Prop := ∀ i : ℕ, a ≤ i → i < b → Dispatch.Shut i

theorem single (i : ℕ) (xs : List Dispatch.Token) (h : Dispatch.check i xs = true) :
    Span i (i+1) := by
  intro j hl hu
  have he : j = i := by omega
  subst j
  exact Dispatch.sound i xs h

theorem join (a b d : ℕ) (u : Span a b) (v : Span b d) : Span a d := by
  intro i hl hu
  rcases Nat.lt_or_ge i b with h | h
  · exact u i hl h
  · exact v i h hu

end GQ17.Rows
