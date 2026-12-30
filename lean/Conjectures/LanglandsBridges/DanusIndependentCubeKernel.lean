import Mathlib

set_option maxHeartbeats 1000000 in

theorem Conjectures.LanglandsBridges.DanusIndependentCubeKernel : (by
  classical
  exact
    ∀ (k I V : Type) [Field k] [Fintype I] [DecidableEq I] [AddCommGroup V] [Module k V],
      let L := Submodule.span k
        {f : Finset I → V | ∃ i : I, ∀ s : Finset I, f (insert i s) = f s}
      let A := fun f : Finset I → V => ∑ s : Finset I, ((-1 : k)^s.card) • f s
      (∀ f, f ∈ L ↔ A f = 0) ∧
      ∀ f : Finset I → V, ∃! v : V,
        (fun s : Finset I => f s - if s = ∅ then v else 0) ∈ L) := by
  classical
  intro k I V _ _ _ _ _ L A
  let D (s : Finset I) (v : V) := fun t : Finset I => if t = s then v else 0
  let a : (Finset I → V) →ₗ[k] V :=
    { toFun := A
      map_add' := by intros;simp [A,smul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        simp only [A,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
        exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _) }
  have le : L ≤ LinearMap.ker a := by
    apply Submodule.span_le.mpr
    rintro f ⟨i,h⟩
    change ∑ s : Finset I, ((-1:k)^s.card) • f s = 0
    refine Finset.sum_involution (fun s _ => if i ∈ s then s.erase i else insert i s) ?_ ?_
      (fun _ _ => Finset.mem_univ _) ?_
    · intro s _
      by_cases m : i ∈ s
      · have e := h (s.erase i)
        rw [Finset.insert_erase m] at e
        rw [ite_eq_left m,←e,←Finset.card_erase_add_one m,pow_succ]
        simp
      rw [ite_eq_right m,Finset.card_insert_of_notMem m,pow_succ,h]
      simp
    · intro s _ _ e
      by_cases m : i ∈ s
      · rw [ite_eq_left m] at e
        exact Finset.notMem_erase _ _ (e.symm ▸ m)
      rw [ite_eq_right m] at e
      exact m (e ▸ Finset.mem_insert_self _ _)
    intro s _
    by_cases m : i ∈ s <;> simp [m,Finset.insert_erase]
  have red (s : Finset I) (v : V) : D s v - D ∅ (((-1:k)^s.card) • v) ∈ L := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s ni ih =>
      have gen : (fun t : Finset I => if t.erase i = s then v else 0) ∈ L := by
        exact Submodule.subset_span ⟨i,fun t => by simp [Finset.erase_insert_eq_erase]⟩
      convert L.sub_mem gen ih using 1
      funext t
      simp only [Pi.sub_apply,D,Finset.card_insert_of_notMem ni,pow_succ,mul_neg_one,neg_smul]
      by_cases m : i ∈ t
      · have ne : t ≠ s := by rintro rfl;exact ni m
        simp only [Finset.erase_eq_iff_eq_insert m ni]
        have n : t ≠ ∅ := Finset.ne_empty_of_mem m
        simp [ne,n]
      have ne : t ≠ insert i s := by rintro rfl;exact m (Finset.mem_insert_self _ _)
      rw [Finset.erase_eq_of_notMem m]
      simp only [ite_eq_right ne,zero_sub]
      split_ifs <;> abel
  have corr (f : Finset I → V) : f - D ∅ (a f) ∈ L := by
    have z := L.sum_mem (t := Finset.univ) (fun s _ => red s (f s))
    rw [Finset.sum_sub_distrib] at z
    convert z using 1
    funext t
    by_cases e : t = ∅ <;> simp [D,a,A,Finset.sum_apply,e]
  have aa (v : V) : a (D ∅ v) = v := by simp [a,A,D,smul_ite]
  constructor
  · intro f
    change f ∈ L ↔ a f = 0
    exact ⟨fun h => le h,fun h => by simpa [h,show D ∅ 0 = 0 by funext t;simp [D]] using corr f⟩
  intro f
  refine ⟨a f,corr f,?_⟩
  intro v hv
  have u : a (f - D ∅ v) = 0 := le hv
  rw [map_sub,aa,sub_eq_zero] at u
  exact u.symm
