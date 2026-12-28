import Mathlib

set_option maxHeartbeats 2800000 in
theorem Conjectures.GeneralizedRamanujan.SolvableNilpotentProducts : (by
  classical
  exact ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSolvable L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] (l : List L), Module.finrank ℂ V ≤ l.length →
    (∀ x ∈ l, IsNilpotent (LieModule.toEnd ℂ L V x)) →
    (l.map (LieModule.toEnd ℂ L V)).prod = 0) := by
  classical
  intro L _ _ _ V _ _ _ _ _ l
  induction l generalizing V with
  | nil =>
    intro h _
    haveI : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    exact Subsingleton.elim _ _
  | cons a l ih =>
    intro h hn
    cases subsingleton_or_nontrivial V with
    | inl hv => exact Subsingleton.elim _ _
    | inr hv =>
      obtain ⟨χ,hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ L V
      let N := LieModule.weightSpace V χ
      let Q := V ⧸ N
      let q : V →ₗ[ℂ] Q := N.toSubmodule.mkQ
      have act (x : L) (v : V) : q (LieModule.toEnd ℂ L V x v) = LieModule.toEnd ℂ L Q x (q v) := rfl
      have powq (x : L) (n : ℕ) (v : V) :
          ((LieModule.toEnd ℂ L Q x)^n) (q v) = q (((LieModule.toEnd ℂ L V x)^n) v) := by
        induction n with
        | zero => simp
        | succ n e => rw [pow_succ',pow_succ' (LieModule.toEnd ℂ L V x),Module.End.mul_apply,
            Module.End.mul_apply,e,act]
      have dim : Module.finrank ℂ Q ≤ l.length := by
        haveI : Nontrivial N.toSubmodule := hχ
        have hp : 0 < Module.finrank ℂ N.toSubmodule := Module.finrank_pos
        have e := N.toSubmodule.finrank_quotient_add_finrank
        change Module.finrank ℂ (V ⧸ N.toSubmodule) ≤ _
        rw [List.length_cons] at h
        omega
      have tail := ih Q dim (by
        intro x hx
        obtain ⟨n,en⟩ := hn x (List.mem_cons_of_mem _ hx)
        refine ⟨n,?_⟩
        apply LinearMap.ext
        intro z
        obtain ⟨v,rfl⟩ := N.toSubmodule.mkQ_surjective z
        change ((LieModule.toEnd ℂ L Q x)^n) (q v) = 0
        rw [powq,en,LinearMap.zero_apply,map_zero])
      have prod (t : List L) (v : V) :
          q ((t.map (LieModule.toEnd ℂ L V)).prod v) =
          (t.map (LieModule.toEnd ℂ L Q)).prod (q v) := by
        induction t with
        | nil => rfl
        | cons x t ih' => simp only [List.map_cons,List.prod_cons,Module.End.mul_apply,act,ih']
      apply LinearMap.ext
      intro v
      let y := (l.map (LieModule.toEnd ℂ L V)).prod v
      have hz : q y = 0 := by unfold y; rw [prod,tail,LinearMap.zero_apply]
      have hy : y ∈ N := (Submodule.Quotient.mk_eq_zero N.toSubmodule).mp hz
      have e : LieModule.toEnd ℂ L V a y = χ a • y := (LieModule.mem_weightSpace χ y).mp hy a
      change LieModule.toEnd ℂ L V a y = 0
      by_cases c : χ a = 0
      · rw [e,c,zero_smul]
      obtain ⟨n,en⟩ := hn a (by simp)
      have aux (m : ℕ) : ((LieModule.toEnd ℂ L V a)^m) y = χ a ^ m • y := by
        induction m with
        | zero => simp
        | succ m ih' => rw [pow_succ',Module.End.mul_apply,ih',map_smul,e,smul_smul,← pow_succ]
      have h0 := aux n
      rw [en,LinearMap.zero_apply] at h0
      rw [show y = 0 from (smul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ c),map_zero]
