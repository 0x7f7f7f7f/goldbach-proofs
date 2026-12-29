import Mathlib.CategoryTheory.Iso
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel

namespace NormalDirection
open CategoryTheory
variable {C : Type} [Category.{0} C] {a b c : C}

lemma tr (h : Nonempty (a ≅ b)) (g : Nonempty (b ≅ c)) : Nonempty (a ≅ c) :=
  h.elim fun x => g.elim fun y => ⟨x.trans y⟩

lemma rev (h : Nonempty (a ≅ b)) : Nonempty (b ≅ a) := h.elim fun x => ⟨x.symm⟩
end NormalDirection

open NormalDirection

theorem Conjectures.LanglandsBridges.SingleDirectionNormalPencilRecovery : (by
  classical
  exact
    (∀ (k U B : Type*) [Field k] [AddCommGroup U] [Module k U]
      [AddCommGroup B] [Module k B]
      (l : Module.Dual k B) (A : U ≃ₗ[k] U) (C : U →ₗ[k] B),
      ∃ e : Module.Dual k U ≃ Module.Dual k U,
        (∀ x u, e x (A u) = x u - l (C u)) ∧
        (∀ x b u, l (b + C u) + e x (A u) = l b + x u) ∧
        ∀ y : Module.Dual k U, ∀ x, ((∀ u, y (A u) = x u - l (C u)) → y = e x)) ∧
    ∀ (C : Type) [CategoryTheory.Category.{0} C]
      (s : ℤ → ℤ → C → C)
      (F G r pull Q line FV one add proj graph base : C → C)
      (R N : ℤ) (X J Y : Bool → C) (a : Bool → ℕ)
      (P D : Bool → ℕ → C) (op : Bool → ℕ → C → C),
      let iso := fun a b : C => Nonempty (CategoryTheory.Iso a b)
      let exactOp := fun f : C → C =>
        (∀ a b, (iso a b → iso (f a) (f b))) ∧
        (∀ h t a, iso (f (s h t a)) (s h t (f a)))
      let d := R-N
      0 < N → N ≤ R →
      (∀ a, iso (s 0 0 a) a) →
      (∀ h t h' t' a, iso (s h t (s h' t' a)) (s (h+h') (t+t') a)) →
      (∀ h t a b, (iso a b → iso (s h t a) (s h t b))) →
      exactOp FV → exactOp G → exactOp r → exactOp line → exactOp one → exactOp graph → exactOp pull →
      (∀ i, iso (G (F (J i))) (s 0 (-R) (J i))) →
      (∀ i, iso (s 1 0 (FV (P i 0))) (s R (-1) (D i 0))) →
      (∀ i j, (j < a i → exactOp (op i j) ∧
        iso (P i (j+1)) (op i j (P i j)) ∧
        iso (FV (op i j (P i j))) (op i j (FV (P i j))) ∧
        iso (D i (j+1)) (op i j (D i j)))) →
      (∀ i, iso (one (FV (P i (a i)))) (s 1 0 (F (J i))) ∧
        iso (one (D i (a i))) (X i)) →
      (∀ i, iso (add (X i)) (proj (X i)) ∧
        iso (graph (add (X i))) (X i) ∧
        iso (graph (proj (X i))) (pull (base (X i))) ∧
        iso (base (X i)) (s d 0 (Y i))) →
      (∀ i, iso (r (G (pull (Y i)))) (s (-d) (-d) (Q (Y i)))) →
      (∀ i j, (j ≤ a i → iso (s 1 0 (FV (P i j))) (s R (-1) (D i j)))) ∧
      (∀ i, iso (G (X i)) (s (2-R) (1-R) (J i))) ∧
      (∀ i, iso (Q (Y i)) (s (2-R) (1-N) (r (J i)))) ∧
      ∀ i, iso (s (1-N) 0 (line (Q (Y i))))
        (s (1-N) 0 (line (r (s (2-R) (1-N) (J i)))))) := by
  classical
  constructor
  · intro k U B _ _ _ _ _ l A C
    let e : Module.Dual k U ≃ Module.Dual k U :=
      { toFun := fun x => (x - l.comp C).comp A.symm.toLinearMap
        invFun := fun y => y.comp A.toLinearMap + l.comp C
        left_inv := by
          intro x
          apply LinearMap.ext
          intro u
          simp
        right_inv := by
          intro y
          apply LinearMap.ext
          intro u
          simp }
    have he (x : Module.Dual k U) (u : U) : e x (A u) = x u - l (C u) := by
      simp [e]
    refine ⟨e,he,?_,?_⟩
    · intro x b u
      rw [he, map_add]
      abel
    · intro y x h
      apply LinearMap.ext
      intro u
      obtain ⟨v,rfl⟩ := A.surjective u
      exact (h v).trans (he x v).symm
  intro C _ s F G r pull Q line FV one add proj graph base R N X J Y a P D op
    iso exactOp d _ _ zero shift smap hFV hG hr hline hone hgraph hpull hGF hzero hstep
    hlast hgeo hQ
  have transport (f : C → C) (hf : exactOp f) {x y : C} {h t k l : ℤ}
      (e : iso (s h t x) (s k l y)) : iso (s h t (f x)) (s k l (f y)) :=
    tr (rev (hf.2 _ _ _)) (tr (hf.1 _ _ e) (hf.2 _ _ _))
  have cancel {x y : C} {h t k l : ℤ} (e : iso (s h t x) (s k l y)) :
      iso x (s (k-h) (l-t) y) := by
    have z := tr (rev (shift (-h) (-t) h t x))
      (tr (smap (-h) (-t) _ _ e) (shift (-h) (-t) k l y))
    rw [neg_add_cancel, neg_add_cancel, show -h+k = k-h by omega, show -t+l = l-t by omega] at z
    exact tr (rev (zero x)) z
  have stages (i : Bool) (j : ℕ) (hj : j ≤ a i) :
      iso (s 1 0 (FV (P i j))) (s R (-1) (D i j)) := by
    induction j with
    | zero => exact hzero i
    | succ j ih =>
      obtain ⟨ho, hp, hf, hd⟩ := hstep i j hj
      exact tr (smap 1 0 _ _ (tr (hFV.1 _ _ hp) hf))
        (tr (transport (op i j) ho (ih (by omega))) (smap R (-1) _ _ (rev hd)))
  have recover (i : Bool) : iso (G (X i)) (s (2-R) (1-R) (J i)) := by
    obtain ⟨hf,hx⟩ := hlast i
    have oneStep := transport one hone (stages i (a i) le_rfl)
    have fg := tr (smap R (-1) _ _ (rev hx))
      (tr (rev oneStep) (tr (smap 1 0 _ _ hf) (shift 1 0 1 0 (F (J i)))))
    have gx := transport G hG fg
    have raw := cancel (tr gx (tr (smap (1+1) (0+0) _ _ (hGF i))
      (shift (1+1) (0+0) 0 (-R) (J i))))
    rw [show (1:ℤ)+1+0-R = 2-R by omega, show (0:ℤ)+0+ -R - -1 = 1-R by omega] at raw
    exact raw
  have quotient (i : Bool) : iso (Q (Y i)) (s (2-R) (1-N) (r (J i))) := by
    obtain ⟨ha, hb, hc, hd⟩ := hgeo i
    have xp := tr (rev hb) (tr (hgraph.1 _ _ ha)
      (tr hc (tr (hpull.1 _ _ hd) (hpull.2 _ _ _))))
    have gp := tr (hG.1 _ _ xp) (hG.2 _ _ _)
    have rg := transport r hr (tr (rev gp) (recover i))
    have rq := tr (smap d 0 _ _ (hQ i)) (shift d 0 (-d) (-d) (Q (Y i)))
    have raw := cancel (tr (rev rq) rg)
    rw [show 2-R-(d+ -d) = 2-R by omega, show 1-R-(0+ -d) = 1-N by omega] at raw
    exact raw
  refine ⟨stages,recover,quotient,fun i => ?_⟩
  exact smap _ _ _ _ (hline.1 _ _ (tr (quotient i) (rev (hr.2 _ _ _))))
