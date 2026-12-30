import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusDeterminantListPacking : (by
  classical
  exact
    ∀ (m b h : ℕ) (I : Type) [Fintype I] [LinearOrder I] (bin : I → ℕ)
      (letter : I → Fin b), Monotone bin →
      (∀ t < m+b, ∀ j, h ≤ (Finset.univ.filter (fun i => bin i = t ∧ letter i = j)).card) →
      ∃ f : (Fin (m+1) × Fin h × Fin b) ↪ I,
        (∀ a r j, bin (f (a,r,j)) = a.val+j.val ∧ letter (f (a,r,j)) = j) ∧
        (∀ a r, StrictMono (fun j => f (a,r,j)))) := by
  classical
  intro m b h I _ _ bin letter hm H
  let S (a : Fin (m+1)) (j : Fin b) := univ.filter fun i => bin i = a.val+j.val ∧ letter i = j
  have ex (a : Fin (m+1)) (j : Fin b) : Nonempty (Fin h ↪ ↥(S a j)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact H _ (by omega) _)
  let f := fun a j => Classical.choice (ex a j)
  let g (x : Fin (m+1) × Fin h × Fin b) := (f x.1 x.2.2 x.2.1).val
  have gg (a r j) : bin (g (a,r,j)) = a.val+j.val ∧ letter (g (a,r,j)) = j :=
    (mem_filter.mp (f a j r).property).2
  have gi : Function.Injective g := by
    rintro ⟨a,r,j⟩ ⟨a',r',j'⟩ e
    obtain ⟨ha,hj⟩ := gg a r j
    rw [e] at ha hj
    obtain ⟨ha',hj'⟩ := gg a' r' j'
    have ej := hj.symm.trans hj'
    subst j'
    have ea : a = a' := Fin.ext (by omega)
    subst a'
    have er : r = r' := (f a j).injective (Subtype.ext e)
    rw [er]
  refine ⟨⟨g,gi⟩,gg,?_⟩
  intro a r i j h
  apply lt_of_not_ge
  intro he
  have hn : bin (g (a,r,j)) ≤ bin (g (a,r,i)) := hm he
  rw [(gg _ _ _).1,(gg _ _ _).1] at hn
  omega
