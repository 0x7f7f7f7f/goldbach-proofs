import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Paint
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Vertical
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Stitch

open Equiv
namespace Fibre
theorem finish {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype Q] [DecidableEq Q] {t : ℕ} (a : A) (π : A → Q)
    (b : Fin t → Perm Q) (p : Fin t → Perm A)
    (ho : Function.Surjective π)
    (hs : ∀ x y, π x = π y ↔ ∃ n : ℕ, x + n • a = y)
    (hp : ∀ i x, π (p i x) = b i (π x)) (hc : ∀ i x, p i x + a = p i (x+a))
    (hn : ∀ i x, b i x ≠ x)
    (F : Fin t → Finset Q)
    (hl : ∀ f : Q → ℤ, (∀ i, ∀ q ∈ F i, f q = f (b i q)) → ∀ x y, f x = f y)
    (ht : ∀ w : Fin t → Q → ZMod 2, (∀ q, (∑ i, ∑ x ∈ F i,
          ((if x = q then w i x else 0) + (if b i x = q then w i x else 0))) = 0) →
        ∀ i, ∀ x ∈ F i, w i x = 0)
    (w : Fin t → Q → A) (hw : ∀ i, ∀ q ∈ F i, π (w i q) = q)
    (hsep : ∀ i j x y z, x ∈ F i → y ∈ F j →
      (w i x=z ∨ p i (w i x)=z) → (w j y=z ∨ p j (w j y)=z) → i=j ∧ x=y)
    (hj : ∀ i, joined a (p i) ((F i).image (w i))) (G : SimpleGraph A)
    (hit : ∀ x c d, arc a p c x = arc a p d x → c = d)
    (back : ∀ x c d, arc a p c (arc a p d x) ≠ x)
    (graph : ∀ x y, G.Adj x y ↔ ∃ c, arc a p c x = y ∨ arc a p c y = x) :
    HamDecomp.PermDecomp G (t+1)
    := by
  let M (i : Fin t) (x : A) := x ∈ (F i).image (w i)
  refine paint a p G M hit back graph hc ?_ ?_ ?_ ?_
  · intro i x hx hy
    obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp hx
    obtain ⟨r, hr, er⟩ := Finset.mem_image.mp hy
    have e : q = r := by
      rw [← hw i q hq, ← hw i r hr, eq, er]
      exact (hs _ _).mpr ⟨1, by simp⟩
    subst r
    have h : x+a = x := er.symm.trans eq
    apply back x none none
    change x+a+a = x
    rw [h, h]
  · intro i j x y z hx hy hxz hyz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨rfl, rfl⟩ := hsep i j q r z hq hr hxz hyz
    exact ⟨rfl, rfl⟩
  · intro i f keep lo hi
    exact hj i f keep (fun x hx => ⟨lo x hx, (hi x hx).trans (congrArg f (hc i x))⟩)
  · intro f keep lo hi
    refine vertical a π b p ho hs hp hc hn F hl ht w hw hsep f ?_ ?_ ?_
    · intro x h
      apply keep x
      intro i y hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact h i q hq
    · exact fun i q hq => lo i _ (Finset.mem_image_of_mem (w i) hq)
    · exact fun i q hq => hi i _ (Finset.mem_image_of_mem (w i) hq)

end Fibre
