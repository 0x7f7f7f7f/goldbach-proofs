import Mathlib
import Mathlib.Analysis.Calculus.Deriv.Mul
open MvPolynomial
/-- Volume II, V5, line 106. Tangent space as common kernel of differentials. -/
theorem Conjectures.GeneralizedRamanujan.TangentLinearSpace : (by
  classical
  exact ∀ (A : Type) [Ring A] [Algebra ℂ A] (G : Subgroup Aˣ), let P := MvPolynomial (A →ₗ[ℂ] ℂ) ℂ; let ev := fun (p : P) (a : A) => MvPolynomial.eval (fun l => l a) p; let T := fun X : A => ∀ p : P, (∀ g ∈ G, ev p g.val = 0) → HasDerivAt (fun t : ℂ => ev p (1 + t • X)) 0 0; ∃ S : Submodule ℂ A, ∀ X, (X ∈ S ↔ T X)) := by
  classical
  intro A _ _ G P ev T
  have diff (p : P) : ∃ l : A →ₗ[ℂ] ℂ, ∀ x : A,
      HasDerivAt (fun t : ℂ => ev p (1 + t • x)) (l x) 0 := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨0,fun x => ?_⟩
      simpa [ev] using hasDerivAt_const (0 : ℂ) c
    | add p q hp hq =>
      obtain ⟨l,hl⟩ := hp
      obtain ⟨k,hk⟩ := hq
      refine ⟨l+k,fun x => ?_⟩
      simpa [ev, Pi.add_def] using (hl x).add (hk x)
    | mul_X p k hp =>
      obtain ⟨l,hl⟩ := hp
      refine ⟨k 1 • l + ev p 1 • k,fun x => ?_⟩
      have h : HasDerivAt (fun t : ℂ => k (1 + t • x)) (k x) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (k x)).const_add (k 1)
      simpa [ev, Pi.mul_def, mul_comm] using (hl x).mul h
  choose l hl using diff
  refine ⟨⨅ p : P, ⨅ _ : (∀ g ∈ G, ev p g.val = 0), LinearMap.ker (l p), fun x => ?_⟩
  simp only [Submodule.mem_iInf,LinearMap.mem_ker]
  exact ⟨fun hx p hp => (hx p hp) ▸ hl p x,fun hx p hp => (hl p x).unique (hx p hp)⟩
