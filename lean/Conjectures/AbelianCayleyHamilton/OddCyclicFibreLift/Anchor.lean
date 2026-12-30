import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Merge
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Odd

open Finset

private theorem extendSection {A Q : Type} [DecidableEq A] [DecidableEq Q]
    (π : A → Q) (P : Finset A → Prop) {H B : Finset Q} (sub : H ⊆ B)
    (v : Q → A) (hv : ∀ q ∈ H, π (v q) = q) (init : P (H.image v))
    (step : ∀ S : Finset Q, S ⊆ B → ∀ q ∈ B, q ∉ S →
      ∀ w : Q → A, (∀ i ∈ S, π (w i) = i) → P (S.image w) →
        ∃ x, π x = q ∧ P (insert x (S.image w))) :
    ∃ w : Q → A, (∀ q ∈ B, π (w q) = q) ∧ (∀ q ∈ H, w q = v q) ∧ P (B.image w) := by
  suffices aux : ∀ T ⊆ B \ H, ∃ w : Q → A, (∀ q ∈ T ∪ H, π (w q) = q) ∧
      (∀ q ∈ H, w q = v q) ∧ P ((T ∪ H).image w) by
    simpa only [sdiff_union_of_subset sub] using aux _ (Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    rw [empty_union]
    exact ⟨v, hv, fun _ _ => rfl, init⟩
  | @insert q T hq ih =>
    intro ht
    obtain ⟨qb, qh⟩ := mem_sdiff.mp (ht (mem_insert_self q T))
    have ts : T ⊆ B \ H := fun _ hi => ht (mem_insert_of_mem hi)
    obtain ⟨w, hw, eq, hP⟩ := ih ts
    have qs : q ∉ T ∪ H := by simp [hq, qh]
    have sb : T ∪ H ⊆ B := union_subset (ts.trans sdiff_subset) sub
    obtain ⟨x, hx, hnew⟩ := step _ sb q qb qs w hw hP
    let w' := Function.update w q x
    have old (i) (h : i ∈ T ∪ H) : w' i = w i :=
      Function.update_of_ne (show i ≠ q from fun e => qs (e ▸ h)) x w
    have new : w' q = x := Function.update_self ..
    rw [insert_union]
    refine ⟨w', ?_, fun i hi => (old i (mem_union_right _ hi)).trans (eq i hi), ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | h
      · rwa [new]
      · rw [old i h, hw i h]
    · rw [image_insert, new, image_congr (show Set.EqOn w' w ↑(T ∪ H) from fun i h => old i h)]
      exact hnew

open Equiv
namespace Fibre
theorem anchor {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [DecidableEq Q] {m g : ℕ} (a : A) (π : A → Q) (p : Perm A)
    (nz : a ≠ 0) (ho : Odd m) (per : m • a = 0)
    (hπ : Function.Surjective π) (hp : ∀ x, π (x+a) = π x)
    (hg : 0 < g) (z : A → Fin g) (u : Perm (Fin g))
    (hu : u.IsCycleOn Set.univ) (hz : ∀ x, z (x+a) = u (z x))
    (he : ∀ x y, z x = z y ↔ p.SameCycle x y)
    (hf : ∀ q c, ∃ x, π x = q ∧ z x = c)
    (B H : Finset Q) (hB : g-1 ≤ B.card) (hH : H ⊆ B) (hc : H.card ≤ g-1)
    (v : Q → A) (hv : ∀ q ∈ H, π (v q) = q) (hi : Set.InjOn (fun q => z (v q)) (H : Set Q)) :
    ∃ w : Q → A, (∀ q ∈ B, π (w q) = q) ∧
      (∀ q ∈ H, w q = v q) ∧ joined a p (B.image w)
    := by
  obtain ⟨K, hk, kb, kc⟩ := exists_subsuperset_card_eq hH hc hB
  have singleOf (S : Finset Q) (w : Q → A) (hw : ∀ i ∈ S, π (w i) = i) :
      single (S.image w) a := by
    intro x hx ha
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, e⟩ := mem_image.mp ha
    have ji : j = i := by rw [← hw j hj, e, hp, hw i hi']
    subst j
    exact nz (add_left_cancel (e.symm.trans (add_zero _).symm))
  let P (F : Finset A) := Set.InjOn z (F : Set A)
  have init : P (H.image v) := by
    intro x hx y hy e
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    obtain ⟨j, h', rfl⟩ := mem_image.mp hy
    exact congrArg v (hi h h' e)
  have grow (S : Finset Q) (hs : S ⊆ K) (q : Q) (_ : q ∈ K) (_ : q ∉ S)
      (w : Q → A) (_ : ∀ i ∈ S, π (w i) = i) (hP : P (S.image w)) :
      ∃ x, π x = q ∧ P (insert x (S.image w)) := by
    have lt : ((S.image w).image z).card < (univ : Finset (Fin g)).card := by
      rw [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (card_image_le.trans (card_image_le.trans (card_le_card hs))) (by omega)
    obtain ⟨c, _, hn⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨x, hx, ex⟩ := hf q c
    refine ⟨x, hx, ?_⟩
    intro y hy t ht eq
    rcases mem_insert.mp hy with rfl | hy₁ <;> rcases mem_insert.mp ht with rfl | ht₁
    · rfl
    · exact False.elim (hn (mem_image.mpr ⟨_, ht₁, eq.symm.trans ex⟩))
    · exact False.elim (hn (mem_image.mpr ⟨_, hy₁, eq.trans ex⟩))
    · exact hP hy₁ ht₁ eq
  obtain ⟨w, hw, ew, iw⟩ := extendSection π P hk v hv init grow
  have count : (K.image w).card = g-1 := by
    rw [card_image_of_injOn, kc]
    intro i hi' j hj e
    exact (hw i hi').symm.trans ((congrArg π e).trans (hw j hj))
  have base := merge hg a p z u hu hz he _ (singleOf K w hw) count iw
  have more (S : Finset Q) (_ : S ⊆ B) (q : Q) (_ : q ∈ B) (hq : q ∉ S)
      (t : Q → A) (ht : ∀ i ∈ S, π (t i) = i) (hj : joined a p (S.image t)) :
      ∃ x, π x = q ∧ joined a p (insert x (S.image t)) := by
    apply spare nz ho per hp (singleOf S t ht) hj (hπ q)
    intro x hx e
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    exact hq (((ht i h).symm.trans e) ▸ h)
  obtain ⟨t, ht, et, jt⟩ := extendSection π (joined a p) kb w hw base more
  exact ⟨t, ht, fun i h => (et i (hk h)).trans (ew i h), jt⟩

end Fibre
