import Mathlib

theorem Conjectures.Liuxiv.LangFiberTorsion : (∀ (K I : Type) [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
  (Φ : Matrix I I ℤ),
  (∀ x : I → ℤ, Φ.mulVec x = x → x = 0) →
  let A := Φ - 1
  let L := fun t : I → Kˣ => fun i => (∏ j, t j ^ Φ i j) / t i
  A.det ≠ 0 ∧ Function.Surjective L ∧
    ∀ y, Set.Finite {t | L t = y} ∧
      ∀ t u, L t = y → L u = y → ∀ i, (t i / u i) ^ A.det = 1) := by
  intro K I _ _ _ _ Φ hf A L
  have hd : A.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply hv
    apply hf
    simpa only [A, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] using hz
  let E := fun (M : Matrix I I ℤ) (x : I → Kˣ) (i : I) => ∏ j, x j ^ M i j
  have hsum (x : Kˣ) (f : I → ℤ) (s : Finset I) :
      x ^ (∑ j ∈ s, f j) = ∏ j ∈ s, x ^ f j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]
  have hm (M N : Matrix I I ℤ) (x : I → Kˣ) :
      E M (E N x) = E (M * N) x := by
    funext i
    simp only [E, ← Finset.prod_zpow, Matrix.mul_apply, hsum]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    intro k _
    rw [← zpow_mul, mul_comm]
  have hs (a : ℤ) (x : I → Kˣ) (i : I) :
      E (a • (1 : Matrix I I ℤ)) x i = x i ^ a := by
    dsimp only [E]
    rw [Finset.prod_eq_single i]
    · simp [Matrix.smul_apply]
    · intro j _ hj
      simp [Matrix.smul_apply, Ne.symm hj]
    · simp
  have hL (x : I → Kˣ) : L x = E A x := by
    funext i
    have h1 : (∏ j, x j ^ (1 : Matrix I I ℤ) i j) = x i := by
      simpa only [one_smul, zpow_one] using hs 1 x i
    simp only [L, E, A, Matrix.sub_apply, zpow_sub, ← div_eq_mul_inv, Finset.prod_div_distrib, h1]
  have root (y : Kˣ) : ∃ x : Kˣ, x ^ A.det = y := by
    have hp : 0 < A.det.natAbs := Int.natAbs_pos.mpr hd
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y.val hp
    have hx0 : x ≠ 0 := (pow_ne_zero_iff hp.ne').mp (hx.symm ▸ y.ne_zero)
    let u := Units.mk0 x hx0
    have hu : u ^ A.det.natAbs = y := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hx)
    rcases Int.natAbs_eq A.det with e | e
    · exact ⟨u, by rw [e, zpow_natCast, hu]⟩
    · exact ⟨u⁻¹, by rw [e, zpow_neg, zpow_natCast, inv_pow, hu, inv_inv]⟩
  have sur : Function.Surjective L := by
    intro y
    choose x hx using fun i => root (y i)
    refine ⟨E A.adjugate x, ?_⟩
    rw [hL, hm, Matrix.mul_adjugate]
    exact funext fun i => (hs _ _ _).trans (hx i)
  refine ⟨hd, sur, ?_⟩
  intro y
  have hp (t : I → Kˣ) (ht : L t = y) (i : I) : t i ^ A.det = E A.adjugate y i := by
    rw [← ht, hL, hm, Matrix.adjugate_mul, hs]
  have htors (t u : I → Kˣ) (ht : L t = y) (hu : L u = y) (i : I) :
      (t i / u i) ^ A.det = 1 := by
    rw [div_zpow, hp t ht, hp u hu, div_eq_mul_inv, mul_inv_cancel]
  refine ⟨?_, htors⟩
  obtain ⟨u, hu⟩ := sur y
  let _ : NeZero A.det.natAbs := ⟨Int.natAbs_ne_zero.mpr hd⟩
  let f : {t | L t = y} → I → rootsOfUnity A.det.natAbs K :=
    fun t i => ⟨t.val i / u i, by
      rw [mem_rootsOfUnity]
      have he := htors t.val u t.property hu i
      rcases Int.natAbs_eq A.det with e | e
      · rwa [e, zpow_natCast] at he
      · rwa [e, zpow_neg, zpow_natCast, inv_eq_one] at he⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro s t e
  apply Subtype.ext
  funext i
  exact (div_left_inj (a := u i)).mp (congrArg Subtype.val (congrFun e i))
