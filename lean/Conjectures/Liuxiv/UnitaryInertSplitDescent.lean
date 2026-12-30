import Mathlib

theorem Conjectures.Liuxiv.UnitaryInertSplitDescent : (∀ (d : ℕ), 0 < d →
  let I := Fin d
  let G := Matrix.GeneralLinearGroup I ℂ
  let X := (Polynomial.X : Polynomial ℂ)
  let E := fun (a : I → ℂ) (T : Polynomial ℂ) => ∏ i, (1 - Polynomial.C (a i) * T)
  let θ := fun (a : I → ℂ) (i : I) => (a i.rev)⁻¹
  let L := fun (a : I → ℂ) => E (a * θ a) (X^2)
  (∀ a : I → ℂ, (∀ i, a i ≠ 0) →
    E a X * E a (-X) = E (fun i => a i ^ 2) (X^2) ∧
    (∀ z : ℂ, z ≠ 0 → L (fun i => z*a i) = L a) ∧
    (∃ b : I → ℂ, (∀ i, b i ^ 2 = a i * θ a i) ∧ L a = E b X * E b (-X)) ∧
    (L a = E a X * E a (-X) ↔ ∃ σ : Equiv.Perm I, ∀ i, a i * θ a i = a (σ i) ^ 2)) ∧
  L (fun _ => 2) ≠ E (fun _ => 2) X * E (fun _ => 2) (-X) ∧
  ∀ (W : Type) [Group W] (act : W →* MulAut G) (w : W) (J : G),
    (∀ g : G, (act w g).val = J.val * (g⁻¹).val.transpose * (J⁻¹).val) →
    ¬ ∃ φ : SemidirectProduct G W act →* G, ∀ g : G, φ (SemidirectProduct.inl g) = g) := by
  classical
  intro d hd I G X E θ L
  have hmul (a : I → ℂ) : E a X * E a (-X) = E (fun i => a i ^ 2) (X^2) := by
    unfold E
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow]
    ring
  have heq (a b : I → ℂ) (h : E a (X^2) = E b (X^2)) :
      ∃ σ : Equiv.Perm I, ∀ i, a i = b (σ i) := by
    let P := fun c : I → ℂ => ∏ i, (X - Polynomial.C (c i))
    have hP : P a = P b := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono ?_
      intro z hz
      have hn : z ≠ 0 := hz.2
      obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (z⁻¹) (show 0 < (2:ℕ) by decide)
      have hg (c : I → ℂ) : Polynomial.eval z (P c) =
          (∏ _ : I, z) * Polynomial.eval t (E c (X^2)) := by
        simp only [P,E,X,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_C,
          Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_pow,ht]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        field_simp
      exact (hg a).trans (by rw [h,hg b])
    have hroot (c : I → ℂ) : (P c).roots = Finset.univ.val.map c := by
      have hh := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map c)
      rw [Multiset.map_map] at hh
      exact hh
    have hm := (hroot a).symm.trans ((congrArg Polynomial.roots hP).trans (hroot b))
    have e (z : ℂ) : Fintype.card {i // a i = z} = Fintype.card {i // b i = z} := by
      have hcnt := congrArg (Multiset.count z) hm
      simp only [Fintype.card_subtype]
      simp only [Multiset.count_map,eq_comm (a := z)] at hcnt
      exact hcnt
    let σ := fun z => Fintype.equivOfCardEq (e z)
    exact ⟨Equiv.ofFiberEquiv σ,fun i => (Equiv.ofFiberEquiv_map σ i).symm⟩
  refine ⟨?_,?_,?_⟩
  · intro a _
    refine ⟨hmul a,?_,?_,?_⟩
    · intro z hz
      unfold L
      apply congrArg (fun v => E v (X^2))
      funext i
      simp only [Pi.mul_apply,θ,mul_inv_rev]
      field_simp
    · choose b hb using fun i => IsAlgClosed.exists_pow_nat_eq (a i * θ a i)
        (show 0 < (2:ℕ) by decide)
      exact ⟨b,hb,by rw [hmul]; simp only [hb]; rfl⟩
    · rw [hmul]
      refine ⟨heq _ _,?_⟩
      rintro ⟨σ,hσ⟩
      unfold L E
      apply Fintype.prod_equiv σ
      intro i
      rw [Pi.mul_apply,hσ]
  · rw [hmul]
    intro h
    obtain ⟨σ,hσ⟩ := heq _ _ h
    have e := hσ ⟨0,hd⟩
    norm_num [θ] at e
  · intro W _ act w J hw
    rintro ⟨φ,hφ⟩
    let z : ℂˣ := Units.mk0 2 (by norm_num)
    let c := Matrix.GeneralLinearGroup.scalar I z
    have eq : act w c = c := by
      rw [← hφ (act w c), SemidirectProduct.inl_aut,map_mul,map_mul,hφ,map_inv,map_inv]
      unfold c
      rw [← Matrix.GeneralLinearGroup.scalar_commute]
      simp [mul_assoc]
    have c' := hw c
    rw [eq] at c'
    have ht : (c⁻¹).val.transpose = (c⁻¹).val := by
      simp [c,← map_inv,Matrix.scalar_apply]
    rw [ht] at c'
    have hc : c⁻¹ * J = J * c⁻¹ := by
      unfold c
      rw [← map_inv]
      exact Matrix.GeneralLinearGroup.scalar_commute _ _
    have eq' : c = c⁻¹ := by
      apply Units.ext
      rw [c',← Units.val_mul,← Units.val_mul,← hc]
      simp [mul_assoc]
    have h := congrArg (fun g : G => g.val ⟨0,hd⟩ ⟨0,hd⟩) eq'
    norm_num [c,← map_inv,z,Matrix.scalar_apply] at h
