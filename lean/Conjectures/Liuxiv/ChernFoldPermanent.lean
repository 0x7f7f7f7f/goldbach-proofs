import Mathlib

open Finset in
private theorem foldK {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]
    (A : Finset I) :
    (∑ S ∈ (univ : Finset I).powerset,
      (-1 : R) ^ (Fintype.card I - S.card) * (if A ⊆ S then (1 : R) else 0)) =
    if A = univ then 1 else 0 := by
  by_cases hx : A = univ
  · subst A
    rw [if_pos rfl, sum_eq_single univ]
    · simp
    · intro s _ hn
      rw [if_neg (fun h => hn (Finset.Subset.antisymm (subset_univ _) h)), mul_zero]
    · simp
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.eq_univ_of_forall hx)
  rw [if_neg hx, ← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase i _), ← sum_add_distrib]
  apply sum_eq_zero
  intro s hs
  have hni : i ∉ s := fun h => notMem_erase i _ (mem_powerset.mp hs h)
  have hc : s.card < Fintype.card I := card_lt_univ_of_notMem hni
  have hi' : A ⊆ insert i s ↔ A ⊆ s := by
    constructor
    · intro h x hx
      rcases mem_insert.mp (h hx) with rfl|hm
      · contradiction
      · exact hm
    · exact fun h => h.trans (subset_insert _ _)
  rw [if_congr hi' rfl rfl, card_insert_of_notMem hni, show Fintype.card I - s.card =
      Fintype.card I - (s.card + 1) + 1 by omega, pow_succ]
  ring

set_option maxHeartbeats 2000000 in

theorem Conjectures.Liuxiv.ChernFoldPermanent : (∀ (R I J : Type) [CommRing R] [Fintype I] [DecidableEq I] [Fintype J]
  (a : J → I → R) (b : J → R),
  let F := ∑ S ∈ (Finset.univ : Finset I).powerset,
    (-1 : R) ^ (Fintype.card I - S.card) * ∏ j, (b j + ∑ i ∈ S, a j i)
  (Fintype.card J < Fintype.card I → F = 0) ∧
  (∀ e : J ≃ I, F = ∑ σ : Equiv.Perm I, ∏ j, a j (σ (e j))) ∧
  (Fintype.card J = Fintype.card I → ∀ x : I → R, (∀ j i, a j i = x i) →
    F = (Nat.factorial (Fintype.card I) : R) * ∏ i, x i)) := by
  classical
  intro R I J _ _ _ _ a b F
  let occ (f : J → Option I) := Finset.univ.filter fun i => ∃ j, f j = some i
  let w (j : J) (o : Option I) := o.elim (b j) (a j)
  let ok (S : Finset I) (o : Option I) := ∀ i, o = some i → i ∈ S
  have key (S : Finset I) (j : J) :
      b j + ∑ i ∈ S, a j i = ∑ o : Option I, if ok S o then w j o else 0 := by
    rw [Fintype.sum_option]
    simp [ok,w, ← Finset.sum_filter]
  have eq : F = ∑ f ∈ Finset.univ.filter (fun f => occ f = Finset.univ), ∏ j, w j (f j) := by
    unfold F
    simp_rw [key, Fintype.prod_sum, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    have cond (S : Finset I) : (∀ j ∈ (Finset.univ : Finset J), ok S (f j)) ↔ occ f ⊆ S := by
      simp [ok,occ,Finset.subset_iff]
      grind
    simp_rw [Finset.prod_ite_zero, cond]
    have aux (S : Finset I) : (if occ f ⊆ S then ∏ j, w j (f j) else 0) =
        (if occ f ⊆ S then (1:R) else 0) * ∏ j, w j (f j) := by split <;> simp
    simp_rw [aux, ← mul_assoc]
    rw [← Finset.sum_mul,foldK]
    split <;> simp
  have mk (f : J → Option I) (h : occ f = Finset.univ) :
      ∃ g : I → J, Function.Injective g ∧ ∀ i, f (g i) = some i := by
    have h1 (i : I) : ∃ j, f j = some i :=
      (Finset.mem_filter.mp (show i ∈ occ f from h.symm ▸ Finset.mem_univ i)).2
    choose g hg using h1
    exact ⟨g,fun i j h => Option.some.inj (by rw [← hg i, ← hg j,h]),hg⟩
  have perm (e : J ≃ I) : F = ∑ σ : Equiv.Perm I, ∏ j, a j (σ (e j)) := by
    rw [eq]
    symm
    apply Finset.sum_bij (fun (σ : Equiv.Perm I) _ j => some (σ (e j)))
    · intro σ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.eq_univ_of_forall fun i => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, e.symm (σ.symm i), by simp⟩
    · intro σ _ τ _ h
      exact Equiv.ext fun i => Option.some.inj (by simpa using congrFun h (e.symm i))
    · intro f hf
      obtain ⟨g,hg,hf⟩ := mk f (Finset.mem_filter.mp hf).2
      let z := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hg,(Fintype.card_congr e).symm⟩)
      refine ⟨e.symm.trans z.symm, Finset.mem_univ _, ?_⟩
      funext j
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [← hf]
      change f (z (z.symm j)) = _
      simp
    · intro σ _
      rfl
  refine ⟨?_,perm,?_⟩
  · intro h
    rw [eq]
    refine Finset.sum_eq_zero fun f hf => ?_
    obtain ⟨g,hg,_⟩ := mk f (Finset.mem_filter.mp hf).2
    exact False.elim (h.not_ge (Fintype.card_le_of_injective g hg))
  · intro h x hx
    let e := Fintype.equivOfCardEq h
    rw [perm e]
    simp_rw [hx, show ∀ σ : Equiv.Perm I, (∏ j, x (σ (e j))) = ∏ i, x i from
      fun σ => Equiv.prod_comp (e.trans σ) x]
    simp [Fintype.card_perm]
