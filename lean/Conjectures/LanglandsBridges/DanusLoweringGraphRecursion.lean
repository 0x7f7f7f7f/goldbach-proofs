import Mathlib

set_option maxHeartbeats 1000000 in

theorem Conjectures.LanglandsBridges.DanusLoweringGraphRecursion : (by
  classical
  exact
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
      [Module k W] (L : ℕ → V →ₗ[k] W) (P : ℕ → Module.End k V)
      (F : ℕ → (ℕ → V) → W) (z : ℕ → V),
      (∀ i x, L i (P i x) = 0) → (∀ i x, L i x = 0 → P i x = x) →
      (∀ i, P i (z i) = z i) →
      (∀ i x y, (∀ j < i, x j = y j) → F i x = F i y) →
      ∃ x : ℕ → V, (∀ i, P i (x i) = z i) ∧
        (∀ i, F i x ∈ LinearMap.range (L i) → L i (x i) = F i x) ∧
        (∀ y : ℕ → V, (∀ i, P i (y i) = z i ∧ L i (y i) = F i y) → y = x)) := by
  classical
  intro k V W _ _ _ _ _ L P F z lp pl pz earlier
  have ex (i : ℕ) (w : W) : ∃ v, P i v = z i ∧ (w ∈ LinearMap.range (L i) → L i v = w) := by
    by_cases h : w ∈ LinearMap.range (L i)
    · obtain ⟨u,rfl⟩ := h
      refine ⟨z i + (u-P i u),?_,?_⟩
      · rw [map_add,map_sub,pz,pl i _ (lp i u),sub_self,add_zero]
      intro _
      have lz := lp i (z i)
      rw [pz] at lz
      rw [map_add,map_sub,lz,lp,sub_zero,zero_add]
    exact ⟨z i,pz i,fun t => (h t).elim⟩
  choose sol first second using ex
  let step (i : ℕ) (r : ∀ j : ℕ, j < i → V) :=
    sol i (F i (fun j => if h : j < i then r j h else 0))
  let x : ℕ → V := Nat.lt_wfRel.wf.fix (C := fun _ => V) step
  have eq (i) : x i = sol i (F i x) := by
    have h : x i = step i (fun j _ => x j) := WellFounded.fix_eq _ _ _
    rw [h]
    unfold step
    exact congrArg (sol i) (earlier i _ x (fun j hj => dite_eq_left hj))
  have px (i) : P i (x i) = z i := (congrArg (P i) (eq i)).trans (first _ _)
  have lx (i) (h : F i x ∈ LinearMap.range (L i)) : L i (x i) = F i x :=
    (congrArg (L i) (eq i)).trans (second _ _ h)
  refine ⟨x,px,lx,?_⟩
  intro y hy
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have e := (hy i).2.trans (earlier i y x ih)
    have a : L i (y i-x i) = 0 := by
      rw [map_sub,e,lx i ⟨_,e⟩,sub_self]
    have m := pl i _ a
    rw [map_sub,(hy i).1,px,sub_self] at m
    exact sub_eq_zero.mp m.symm
