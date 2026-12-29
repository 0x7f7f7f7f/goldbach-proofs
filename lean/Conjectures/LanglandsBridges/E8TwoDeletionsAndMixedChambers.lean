import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.LinearMap.End

namespace CrossingE8

-- Eliminate the first six variables by completing squares.
theorem estimate (a b c d e f u v : ℤ)
    (h : a^2 + (b^2 + (c^2 + (d^2 + (e^2 + (f^2 + (u^2 + v^2)))))) -
      (a * (b+c+e) + c*d + e*f + f*u + u*v) = 1) :
    u^2 + 3*(u - 2*v)^2 ≤ 12 := by
  have hp : 0 ≤ 30*(a-2*b)^2 + 30*(c-2*d)^2 + 10*(2*a-3*c)^2 +
      2*(5*a-6*e)^2 + 3*(4*e-5*f)^2 + 5*(3*f-4*u)^2 := by positivity
  linarith only [h,hp]

theorem exclude (x y u v : ℤ)
    (h : u^2 + 3*(u - 2*v)^2 ≤ 12)
    (h₁ : x + y ≠ 0) (h₂ : 2*x + y ≠ 0) (h₃ : 3*x + y ≠ 0) (h₄ : 3*x + 2*y ≠ 0)
    (hz : x*u + y*v = 0) : x*u = 0 ∧ y*v = 0 := by
  have hu : u^2 ≤ 12 := by linarith only [h,sq_nonneg (u-2*v)]
  have hv : 3*v^2 ≤ 12 := by linarith only [h,sq_nonneg (2*u-3*v)]
  have ul : -3 ≤ u := by nlinarith
  have ur : u ≤ 3 := by nlinarith
  have vl : -2 ≤ v := by nlinarith
  have vr : v ≤ 2 := by nlinarith
  clear hu hv
  interval_cases v <;> interval_cases u <;> norm_num at * <;> omega

end CrossingE8

theorem Conjectures.LanglandsBridges.E8TwoDeletionsAndMixedChambers : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharP k 3] [Field E] [CharZero E],
      let root := fun v : Fin 8 → ℤ =>
        (∑ i, v i ^ 2) - (v 0 * (v 1 + v 2 + v 4) + v 2 * v 3 +
          v 4 * v 5 + v 5 * v 6 + v 6 * v 7) = 1
      let ok := fun x y : ℤ =>
        (x ≠ 0 ∨ y ≠ 0) ∧
        ∀ v, root v → (x * v 6 + y * v 7 = 0 ↔ x * v 6 = 0 ∧ y * v 7 = 0)
      let walls := fun x y : ℤ =>
        (x ≠ 0 ∨ y ≠ 0) ∧ x+y ≠ 0 ∧ 2*x+y ≠ 0 ∧ 3*x+y ≠ 0 ∧ 3*x+2*y ≠ 0
      let l := fun a : Bool => if a then (1 : ℤ) else 0
      let r := fun a : Bool => if a then (0 : ℤ) else 1
      ∀ (D : ℤ → ℤ → Bool → Type)
        (C : Type) (B : C → Type) [∀ x, AddCommGroup (B x)] [∀ x, Module E (B x)]
        (n : Bool → ℕ) (w : ∀ a, Fin (n a) → ℕ),
        let V := fun a => Fin (n a) → k
        let pow := fun (a : Bool) (x : V a) (i : Fin (n a)) => x i ^ w a i
        let G := fun a => (i : Fin (n a)) → {z : k // z ^ w a i = 1}
        ∀ (O : Bool → C → Type)
          (orb : ∀ a c, O a c → V a)
          (T : ∀ a, C → V a → Type) (M : Bool → C → Type)
          [∀ a c, AddCommGroup (M a c)] [∀ a c, Module E (M a c)]
          (act : ∀ a c, G a → Module.End E (M a c)),
          (∀ a i, 0 < w a i) →
          (∀ x y, ok x y → ∀ s, Subsingleton (D x y s)) →
          (∀ a, (∀ s, Subsingleton (D (l a) (r a) s)) → ∀ c : C,
            ∃ i : B c →ₗ[E] M a c, Function.Injective i ∧
              ∀ z, (z ∈ LinearMap.range i ↔ ∀ g, act a c g z = z)) →
          (∀ a c, (∀ x : V a, x ≠ 0 → pow a x ∉ Set.range (orb a c) →
            Subsingleton (T a c (pow a x))) → Subsingleton (M a c)) →
          (∀ x y, (ok x y ↔ walls x y)) ∧
          (∀ x y, walls x y → ∀ s, Subsingleton (D x y s)) ∧
          ∀ a, (∀ s, Subsingleton (D (l a) (r a) s)) ∧
            (∀ c : C, Nontrivial (B c) → ∃ v : V a,
              v ∉ Set.range (orb a c) ∧ Nontrivial (T a c v))) := by
  classical
  intro k E _ _ _ _ _ root ok walls l r D C B _ _ n w V pow G O orb T M _ _ act
    _ defect embed support
  have equiv (x y : ℤ) : ok x y ↔ walls x y := by
    constructor
    · rintro ⟨hne,h⟩
      have h₁ := h ![0,0,0,0,0,0,1,1] (by decide +kernel)
      have h₂ := h ![2,1,1,0,2,2,2,1] (by decide +kernel)
      have h₃ := h ![6,3,4,2,5,4,3,1] (by decide +kernel)
      have h₄ := h ![6,3,4,2,5,4,3,2] (by decide +kernel)
      norm_num at h₁ h₂ h₃ h₄
      refine ⟨hne, ?_, ?_, ?_, ?_⟩ <;> omega
    · rintro ⟨hne,h₁,h₂,h₃,h₄⟩
      refine ⟨hne, ?_⟩
      intro v hv
      have bound := CrossingE8.estimate (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
        (by simpa [root,Fin.sum_univ_succ] using hv)
      exact ⟨CrossingE8.exclude x y _ _ bound h₁ h₂ h₃ h₄, fun h => by rw [h.1,h.2,zero_add]⟩
  refine ⟨equiv,fun x y hw => defect x y ((equiv x y).mpr hw), ?_⟩
  intro a
  have hd := defect (l a) (r a) ((equiv _ _).mpr (by cases a <;> norm_num [walls,l,r]))
  refine ⟨hd, ?_⟩
  intro c hc
  obtain ⟨i,hi,_⟩ := embed a hd c
  by_contra hn
  have hM : Subsingleton (M a c) := support a c (by
    intro x _ hout
    by_contra ht
    exact hn ⟨pow a x,hout,not_subsingleton_iff_nontrivial.mp ht⟩)
  obtain ⟨u,v,huv⟩ := hc
  exact huv (hi (hM.elim _ _))
