import Mathlib

theorem Conjectures.LanglandsBridges.ProjectiveLineDivisorDegree : (by
  classical
  exact
    ∀ (k : Type) [Field k] [Fintype k],
      let P := {p : Polynomial k // p.Monic ∧ Irreducible p}
      let ord := fun (p : P) (x : RatFunc k) =>
        (multiplicity p.val x.num : ℤ) - (multiplicity p.val x.denom : ℤ)
      ∀ x : RatFunc k, x ≠ 0 →
        (Function.support (fun p : P => ord p x)).Finite ∧
        (∑ᶠ p : P, (p.val.natDegree : ℤ) * ord p x) = x.intDegree ∧
        ∀ a : ℂˣ, (∏ᶠ p : P, (a ^ p.val.natDegree) ^ ord p x) * a ^ (-x.intDegree) = 1) := by
  classical
  intro k _ _ P ord x hx
  have key : ∀ f : Polynomial k, f ≠ 0 → (Function.support (fun p : P => (multiplicity p.val f : ℤ))).Finite ∧
      (∑ᶠ p : P, (p.val.natDegree : ℤ) * (multiplicity p.val f : ℤ)) = f.natDegree := by
    intro f
    refine UniqueFactorizationMonoid.induction_on_prime f ?_ ?_ ?_
    · exact fun h => absurd rfl h
    · intro u hu _
      have h0 : ∀ p : P, multiplicity p.val u = 0 := fun p =>
        (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit p.2.2.not_isUnit hu.ne_zero)).2 fun h => p.2.2.not_isUnit (isUnit_of_dvd_unit h hu)
      constructor
      · convert Set.finite_empty using 1
        refine Set.eq_empty_of_forall_notMem fun p hp => hp ?_
        dsimp only
        rw [h0]
        rfl
      · rw [Polynomial.natDegree_eq_zero_of_isUnit hu]
        rw [finsum_congr (g := fun _ => (0:ℤ)) fun p => by rw [h0, Nat.cast_zero, mul_zero]]
        exact finsum_zero
    · intro a q ha hq ih _
      obtain ⟨i1, i2⟩ := ih ha
      have hq0 := hq.ne_zero
      let q0 : P := ⟨normalize q, Polynomial.monic_normalize hq0, (normalize_associated q).symm.irreducible hq.irreducible⟩
      have hmq : ∀ p : P, multiplicity p.val q = if p = q0 then 1 else 0 := by
        intro p
        rw [multiplicity_eq_of_associated_right (normalize_associated q).symm]
        split_ifs with h
        · rw [h]
          exact multiplicity_self (FiniteMultiplicity.of_not_isUnit q0.2.2.not_isUnit q0.2.2.ne_zero)
        · refine (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit p.2.2.not_isUnit q0.2.2.ne_zero)).2 fun hd => h (Subtype.ext ?_)
          exact Polynomial.eq_of_monic_of_associated p.2.1 q0.2.1 (p.2.2.associated_of_dvd q0.2.2 hd)
      have hm : ∀ p : P, (multiplicity p.val (q * a) : ℤ) = (if p = q0 then 1 else 0) + (multiplicity p.val a : ℤ) := by
        intro p
        rw [multiplicity_mul p.2.2.prime (FiniteMultiplicity.of_not_isUnit p.2.2.not_isUnit (mul_ne_zero hq0 ha)), hmq]
        push_cast
        rfl
      have f1 : (Function.support (fun p : P => (p.val.natDegree : ℤ) * (if p = q0 then 1 else 0))).Finite := by
        refine (Set.finite_singleton q0).subset fun p hp => ?_
        by_contra h
        exact hp (by dsimp only; rw [if_neg (show ¬ p = q0 from h), mul_zero])
      have f2 : (Function.support (fun p : P => (p.val.natDegree : ℤ) * (multiplicity p.val a : ℤ))).Finite :=
        i1.subset fun p hp h => hp (by dsimp only at h ⊢; rw [h, mul_zero])
      constructor
      · refine (i1.union (Set.finite_singleton q0)).subset fun p hp => ?_
        by_contra h
        rw [Set.mem_union, not_or] at h
        refine hp ?_
        dsimp only
        rw [hm, if_neg (show ¬ p = q0 from h.2), zero_add]
        exact Function.notMem_support.1 h.1
      · rw [finsum_congr fun p => by rw [hm, mul_add], finsum_add_distrib f1 f2, i2, finsum_eq_single _ q0 (fun p hp => by rw [if_neg hp, mul_zero]),
          if_pos rfl, mul_one, Polynomial.natDegree_mul hq0 ha, Nat.cast_add]
        congr 2
        exact Polynomial.natDegree_eq_of_degree_eq Polynomial.degree_normalize
  obtain ⟨n1, n2⟩ := key x.num (RatFunc.num_ne_zero hx)
  obtain ⟨d1, d2⟩ := key x.denom x.denom_ne_zero
  have fin : (Function.support (fun p : P => ord p x)).Finite := by
    refine (n1.union d1).subset fun p hp => ?_
    by_contra h
    rw [Set.mem_union, not_or] at h
    refine hp ?_
    change (multiplicity p.val x.num : ℤ) - (multiplicity p.val x.denom : ℤ) = 0
    rw [Function.notMem_support.1 h.1, Function.notMem_support.1 h.2, sub_zero]
  have hsum : (∑ᶠ p : P, (p.val.natDegree : ℤ) * ord p x) = x.intDegree := by
    rw [finsum_congr (fun p => mul_sub _ _ _), finsum_sub_distrib, n2, d2]
    · rfl
    · exact n1.subset fun p hp h => hp (by dsimp only at h ⊢; rw [h, mul_zero])
    · exact d1.subset fun p hp h => hp (by dsimp only at h ⊢; rw [h, mul_zero])
  refine ⟨fin, hsum, fun a => ?_⟩
  have hs : ∀ s : Finset P, (∏ p ∈ s, (a ^ p.val.natDegree) ^ ord p x) = a ^ (∑ p ∈ s, (p.val.natDegree : ℤ) * ord p x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]
    | insert p s hp ih => rw [Finset.prod_insert hp, Finset.sum_insert hp, ih, zpow_add, zpow_mul, zpow_natCast]
  rw [finprod_eq_prod_of_mulSupport_subset (s := fin.toFinset) _ (fun p hp => fin.mem_toFinset.2 fun h => hp (by dsimp only at h ⊢; rw [h, zpow_zero])),
    hs, ← finsum_eq_sum_of_support_subset (s := fin.toFinset) _ (fun p hp => fin.mem_toFinset.2 fun h => hp (by dsimp only at h ⊢; rw [h, mul_zero])),
    hsum, ← zpow_add, add_neg_cancel, zpow_zero]
