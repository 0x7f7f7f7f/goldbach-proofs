import Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration.PolynomialAction
import Conjectures.GeneralizedRamanujan.UpperStringExponential
import Conjectures.GeneralizedRamanujan.LowerStringExponential

namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

def truncated (n : ℕ) (D : Module.End ℂ V) (t : ℂ) : Module.End ℂ V :=
  ∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • D^k

theorem integrate (E H F : Module.End ℂ V)
    (ef : ∀ v, E (F v) = F (E v) + H v)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
    (hf : ∀ v, H (F v) = F (H v) - (2 : ℂ) • F v)
    (n : ℕ) (hn : E ^ n = 0) :
    ∃ ρ : SL →* Module.End ℂ V,
      (∀ t, ρ (upper t) = truncated n E t) ∧ (∀ t, ρ (lower t) = truncated n F t) ∧
      ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ p : Poly, ∀ g, l (ρ g v) = MvPolynomial.eval (entries g) p := by
  let T := fun j : Bool × ℂ => if j.1 then truncated n E j.2 else truncated n F j.2
  have act (j : Bool × ℂ) (x : StringPoint E H n) : T j (curve F x) = curve F (roots j • x) := by
    obtain ⟨he,hup,hl,hlo⟩ := stringRules E H F ef hf x.v x.m x.primitive x.wt
    let P := fun a b : ℂ => ∑ i ∈ Finset.range (x.m+1),
      (a^(x.m-i) * b^i) • dividedString F x.v i
    rcases j with ⟨b,t⟩
    cases b
    · change truncated n F t (P (x.u 0) (x.u 1)) = P ((lower t • x.u) 0) ((lower t • x.u) 1)
      rw [(lowerAct t x.u).1,(lowerAct t x.u).2]
      exact Conjectures.GeneralizedRamanujan.LowerStringExponential V F x.m n (dividedString F x.v)
        x.bound hl hlo t (x.u 0) (x.u 1)
    · change truncated n E t (P (x.u 0) (x.u 1)) = P ((upper t • x.u) 0) ((upper t • x.u) 1)
      rw [(upperAct t x.u).1,(upperAct t x.u).2]
      exact Conjectures.GeneralizedRamanujan.UpperStringExponential V E x.m n (dividedString F x.v)
        x.bound he hup t (x.u 0) (x.u 1)
  have hs := curveSpan E H F ef eh hf n hn
  obtain ⟨ρ,⟨hc,ht⟩,_⟩ := Conjectures.GeneralizedRamanujan.SpanningActionDescent V SL
    (StringPoint E H n) (Bool × ℂ) (curve F) roots T hs generate act
  exact ⟨ρ,fun t => ht (true,t),fun t => ht (false,t),algebraicFromStrings ρ hs hc⟩

end
end ResearchSupport.Defs.Ramanujan.Integration
