import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.Ring

/- EDGE-Public, book II, V5 line 106. Right differentiation is a
derivation of the coordinate algebra. Transport the vanishing ideal
by a group element and compare the commutator on polynomial generators. -/
open MvPolynomial

namespace EdgeTan
variable {A : Type} [Ring A] [Algebra ℂ A]
private abbrev Pol (A : Type) [Ring A] [Algebra ℂ A] := MvPolynomial (A →ₗ[ℂ] ℂ) ℂ
private noncomputable def diff (u : A) : Derivation ℂ (Pol A) (Pol A) :=
  mkDerivation ℂ (fun l : A →ₗ[ℂ] ℂ => X (l.comp (LinearMap.mulRight ℂ u)))

private lemma dc (u : A) (c : ℂ) : diff u (C c) = 0 :=
  mkDerivationₗ_C _ _

private lemma dx (u : A) (l : A →ₗ[ℂ] ℂ) :
    diff u (X l) = X (l.comp (LinearMap.mulRight ℂ u)) :=
  mkDerivation_X ℂ _ l

private lemma tangent (u : A) (p : Pol A) (a : A) :
    HasDerivAt (fun t : ℂ => eval (fun l => l (a * (1 + t • u))) p)
      (eval (fun l => l a) (diff u p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C, dc, map_zero]; exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p l hp =>
    have hl : HasDerivAt (fun t : ℂ => l (a * (1 + t • u))) (l (a * u)) 0 := by
      simp only [mul_add, mul_one, mul_smul_comm, map_add, map_smul, smul_eq_mul]
      simpa only [one_mul, zero_add] using!
        (hasDerivAt_const (0:ℂ) (l a)).add ((hasDerivAt_id' (0:ℂ)).mul_const (l (a * u)))
    simp only [Derivation.leibniz, smul_eq_mul, dx, map_mul, map_add, eval_X,
      LinearMap.comp_apply, LinearMap.mulRight_apply]
    simpa only [zero_smul, add_zero, zero_add, mul_one, add_comm, mul_comm] using! hp.mul hl

private lemma comm (u v : A) (p : Pol A) (a : A) :
    eval (fun l => l a) (diff (u*v-v*u) p) =
      eval (fun l => l a) (diff u (diff v p)) - eval (fun l => l a) (diff v (diff u p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p l hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, dx, eval_X, hp,
      LinearMap.comp_apply, LinearMap.mulRight_apply, mul_sub, map_sub, mul_assoc]
    ring
end EdgeTan

open EdgeTan

theorem Conjectures.GeneralizedRamanujan.TangentCommutator : (by
  classical
  exact ∀ (A : Type) [Ring A] [Algebra ℂ A] (G : Subgroup Aˣ), let P := MvPolynomial (A →ₗ[ℂ] ℂ) ℂ; let ev := fun (p : P) (a : A) => MvPolynomial.eval (fun l => l a) p; let T := fun X : A => ∀ p : P, (∀ g ∈ G, ev p g.val = 0) → HasDerivAt (fun t : ℂ => ev p (1 + t • X)) 0 0; ∀ X Y, T X → T Y → T (X*Y - Y*X)) := by
  classical
  intro A _ _ G P ev T u v hu hv p hp
  have closed (x : A) (hx : T x) (r : P) (hr : ∀ g ∈ G, ev r g.val = 0) :
      ∀ g ∈ G, ev (diff x r) g.val = 0 := by
    intro g hg
    let l := fun k : A →ₗ[ℂ] ℂ => k.comp (LinearMap.mulLeft ℂ g.val)
    let s := bind₁ (fun k => X (l k)) r
    have h (b : A) : ev s b = ev r (g.val*b) := by
      have hw := eval₂Hom_bind₁ (RingHom.id ℂ) (fun k : A →ₗ[ℂ] ℂ => k b)
        (fun k : A →ₗ[ℂ] ℂ => X (R:=ℂ) (l k)) r
      change ev s b = MvPolynomial.eval (fun i => ev (X (l i)) b) r at hw
      simp only [ev, eval_X] at hw
      exact hw
    have he := hx s (fun w hw => (h w.val).trans (hr (g*w) (G.mul_mem hg hw)))
    simp only [h] at he
    exact (tangent x r g.val).unique he
  have h1 := closed u hu _ (closed v hv p hp) 1 G.one_mem
  have h2 := closed v hv _ (closed u hu p hp) 1 G.one_mem
  have d := tangent (u*v-v*u) p 1
  rw [EdgeTan.comm] at d
  simp only [ev, Units.val_one] at h1 h2
  simpa only [ev, h1, h2, sub_self, one_mul] using! d
