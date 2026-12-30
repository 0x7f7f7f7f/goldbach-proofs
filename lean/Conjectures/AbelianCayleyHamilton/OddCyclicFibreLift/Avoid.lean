import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Side
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Merge
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Tags

open Equiv
namespace Fibre
theorem avoid {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] [DecidableEq Q]
    {m g : ℕ} (a : A) (π : A → Q) (b c : Perm Q) (p s : Perm A)
    (hp : ∀ x, π (p x) = b (π x)) (hs : ∀ x, π (s x) = c (π x))
    (nz : a ≠ 0) (hπ : ∀ x, π (x+a) = π x)
    (hm : 28 ≤ m) (odd : Odd m) (hg : 0 < g) (hd : g ∣ m)
    (z : A → Fin g) (u : Perm (Fin g))
    (hu : u.IsCycleOn Set.univ) (hz : ∀ x, z (x+a) = u (z x))
    (he : ∀ x y, z x = z y ↔ s.SameCycle x y)
    (hf : ∀ q j, g * (Finset.univ.filter (fun x => π x = q ∧ z x = j)).card = m)
    (B E R : Finset Q) (hc : E.card = g-1) (hr : R ⊆ E) (hrc : g=m → R.card=4)
    (w : Q → A) (hw : ∀ q ∈ B, π (w q) = q)
    (sep : g=m → ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      ∀ X, π X = x → (∃ q ∈ B, meets p s (w q) X) →
      ∀ Y, π Y = y → (∃ q ∈ B, meets p s (w q) Y) → z X ≠ z Y) :
    ∃ v : Q → A, (∀ x ∈ E, π (v x) = x) ∧ joined a s (E.image v) ∧
      ∀ q ∈ B, ∀ x ∈ E, ¬ meets p s (w q) (v x) := by
  classical
  let bad (x : Q) := Finset.univ.filter fun X : A =>
    π X = x ∧ ∃ q ∈ B, meets p s (w q) X
  have bound (x : Q) : (bad x).card ≤ 4 := by
    let C : Finset A := {w x, p (w (b⁻¹ x)), s⁻¹ (w (c x)), s⁻¹ (p (w (b⁻¹ (c x))))}
    have sub : bad x ⊆ C := by
      intro X hX
      obtain ⟨hX,q,hq,r,h₁,h₂⟩ := (Finset.mem_filter.mp hX).2
      have choices : r = w (π r) ∨ r = p (w (b⁻¹ (π r))) := by
        rcases h₁ with e|e
        · left
          rw [← e,hw q hq]
        · right
          rw [← e,hp,hw q hq,Perm.inv_def,b.symm_apply_apply]
      simp only [C,Finset.mem_insert,Finset.mem_singleton]
      rcases h₂ with e|e
      · rw [← e,hX] at choices
        exact choices.imp_right Or.inl
      · rw [← e,hs,hX] at choices
        exact Or.inr (Or.inr (choices.imp s.eq_symm_apply.mpr s.eq_symm_apply.mpr))
    apply (Finset.card_le_card sub).trans
    unfold C
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    simp
  have apart : g=m → ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      ∀ X ∈ bad x, π X = x → ∀ Y ∈ bad y, π Y = y → z X ≠ z Y := by
    intro eq x hx y hy ne X hX ex Y hY ey
    exact sep eq x hx y hy ne X ex (Finset.mem_filter.mp hX).2.2
      Y ey (Finset.mem_filter.mp hY).2.2
  obtain ⟨v,hv,inj⟩ := side hm odd hg hd E R hc hr hrc π z bad hf bound apart
  have proj (x) (hx : x ∈ E) := (hv x hx).1
  have vi : Set.InjOn v (E : Set Q) := by
    intro x hx y hy eq
    exact (proj x hx).symm.trans ((congrArg π eq).trans (proj y hy))
  refine ⟨v,proj,merge hg a s z u hu hz he _ ?_ ?_ ?_,?_⟩
  · intro X hX hY
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hY
    have eq : y = x := by rw [← proj y hy,e,hπ,proj x hx]
    subst y
    exact nz (add_left_cancel (e.symm.trans (add_zero _).symm))
  · rw [Finset.card_image_of_injOn vi,hc]
  · intro X hX Y hY eq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hY
    exact congrArg v (inj hx hy eq)
  · intro q hq x hx h
    exact (hv x hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,proj x hx,q,hq,h⟩)

end Fibre
