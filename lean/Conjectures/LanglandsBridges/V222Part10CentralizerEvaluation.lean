import Mathlib

theorem Conjectures.LanglandsBridges.V222Part10CentralizerEvaluation : (by
  classical
  exact
    ∀ (k R V I : Type) [Field k] [Ring R] [Algebra k R] [Fintype I]
      [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
      [FiniteDimensional k V] [IsSemisimpleModule R V]
      (S : I → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)] [∀ i, Module R (S i)]
      [∀ i, IsScalarTower k R (S i)] [∀ i, IsSimpleModule R (S i)],
      (∀ i j, Nonempty (S i ≃ₗ[R] S j) → i = j) →
      (∀ i, ∀ f : Module.End R (S i), ∃ c : k, f = c • LinearMap.id) →
      (∀ U : Submodule R V, IsSimpleModule R U → ∃ i, Nonempty (S i ≃ₗ[R] U)) →
      ∃ e : (∀ i, TensorProduct k (S i) (S i →ₗ[R] V)) ≃ₗ[k] V,
        ∀ i (x : S i) (f : S i →ₗ[R] V), e (Pi.single i (TensorProduct.tmul k x f)) = f x) := by
  classical
  let mkEval : ∀ {k R V I : Type} [Field k] [Ring R] [Algebra k R] [Fintype I]
      [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
      (S : I → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)] [∀ i, Module R (S i)]
      [∀ i, IsScalarTower k R (S i)],
      (∀ i, TensorProduct k (S i) (S i →ₗ[R] V)) →ₗ[k] V := by
    intro k R V I _ _ _ _ _ _ _ _ S _ _ _ _
    refine ∑ i : I, ?_
    refine (TensorProduct.lift ?_).comp (LinearMap.proj i)
    exact
      { toFun := fun x =>
          { toFun := fun f => f x
            map_add' := fun _ _ => rfl
            map_smul' := fun c f => rfl }
        map_add' := fun x y => by ext f; exact map_add f x y
        map_smul' := fun c x => by
          ext f
          change f (c • x) = c • f x
          rw [← algebraMap_smul R c x, map_smul, algebraMap_smul] }
  have mkEval_single : ∀ {k R V I : Type} [Field k] [Ring R] [Algebra k R] [Fintype I]
      [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
      (S : I → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)] [∀ i, Module R (S i)]
      [∀ i, IsScalarTower k R (S i)]
      (i : I) (x : S i) (f : S i →ₗ[R] V),
      mkEval (k := k) (R := R) (V := V) (I := I) S
        (Pi.single i (TensorProduct.tmul k x f)) = f x := by
    intro k R V I _ _ _ _ _ _ _ _ S _ _ _ _ i x f
    simp only [mkEval, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  let toKLin : ∀ {k R M N : Type} [Field k] [Ring R] [Algebra k R]
      [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
      [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N],
      (M ≃ₗ[R] N) → (M ≃ₗ[k] N) := by
    intro k R M N _ _ _ _ _ _ _ _ _ _ _ e
    exact
      { toFun := e
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv
        map_add' := e.map_add
        map_smul' := fun c x => by
          change e (c • x) = c • e x
          rw [← algebraMap_smul R c x, map_smul, algebraMap_smul] }
  have hom_zero_of_ne : ∀ {R M N : Type} [Ring R]
      [AddCommGroup M] [Module R M] [IsSimpleModule R M]
      [AddCommGroup N] [Module R N] [IsSimpleModule R N],
      (¬ Nonempty (M ≃ₗ[R] N)) → ∀ f : M →ₗ[R] N, f = 0 := by
    intro R M N _ _ _ _ _ _ _ hne f
    by_contra hf
    have hker : LinearMap.ker f = ⊥ := by
      rcases eq_bot_or_eq_top (LinearMap.ker f) with h | h
      · exact h
      · exfalso; apply hf; ext x
        have hx : x ∈ LinearMap.ker f := by rw [h]; trivial
        exact hx
    have hran : LinearMap.range f = ⊤ := by
      rcases eq_bot_or_eq_top (LinearMap.range f) with h | h
      · exfalso; apply hf; ext x
        have hx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
        rw [h] at hx
        exact hx
      · exact h
    exact hne ⟨LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker,
      LinearMap.range_eq_top.mp hran⟩⟩
  have tensorSub_of_sub : ∀ {k A B : Type} [Field k] [AddCommGroup A] [Module k A]
      [AddCommGroup B] [Module k B] [Subsingleton B],
      Subsingleton (TensorProduct k A B) := fun {k A B} _ _ _ _ _ _ =>
    ⟨fun a b => by
      have hz : ∀ t : TensorProduct k A B, t = 0 := fun t =>
        TensorProduct.inductionOn t
          (fun x y => by rw [Subsingleton.elim y 0, TensorProduct.tmul_zero])
          (fun x y hx hy => by rw [hx, hy, add_zero])
      rw [hz a, hz b]⟩
  have bijective_of_simple : ∀ {k R V I : Type} [Field k] [Ring R] [Algebra k R] [Fintype I]
      [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
      [IsSimpleModule R V]
      (S : I → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)] [∀ i, Module R (S i)]
      [∀ i, IsScalarTower k R (S i)] [∀ i, IsSimpleModule R (S i)],
      (∀ i j, Nonempty (S i ≃ₗ[R] S j) → i = j) →
      (∀ i, ∀ f : Module.End R (S i), ∃ c : k, f = c • LinearMap.id) →
      (∀ U : Submodule R V, IsSimpleModule R U → ∃ i, Nonempty (S i ≃ₗ[R] U)) →
      Function.Bijective (mkEval (k := k) (R := R) (V := V) (I := I) S) := by
    intro k R V I _ _ _ _ _ _ _ _ _ S _ _ _ _ _ hdist hend hsurj
    have htop : IsSimpleModule R (⊤ : Submodule R V) :=
      (Submodule.topEquiv (R := R) (M := V)).isSimpleModule_iff.mpr inferInstance
    obtain ⟨j, ⟨φ0⟩⟩ := hsurj ⊤ htop
    let φ : S j ≃ₗ[R] V := φ0.trans Submodule.topEquiv
    have hsub : ∀ i, i ≠ j → Subsingleton (S i →ₗ[R] V) := fun i hi => by
      constructor; intro f g
      have h0 : ∀ h : S i →ₗ[R] V, h = 0 := fun h => by
        have hcomp : φ.symm.toLinearMap.comp h = 0 :=
          hom_zero_of_ne (fun he => hi (hdist i j he)) _
        ext x
        have := LinearMap.congr_fun hcomp x
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
        exact φ.symm.injective (by simpa using this)
      rw [h0 f, h0 g]
    let ψ : k ≃ₗ[k] (S j →ₗ[R] V) :=
      LinearEquiv.ofBijective
        { toFun := fun c => c • φ.toLinearMap
          map_add' := fun c d => add_smul c d _
          map_smul' := fun c d => mul_smul c d _ }
        ⟨fun c d hcd => by
            haveI : Nontrivial (S j) := by
              by_contra h
              rw [not_nontrivial_iff_subsingleton] at h
              exact bot_ne_top (α := Submodule R (S j)) (Subsingleton.elim _ _)
            obtain ⟨x, hx⟩ := exists_ne (0 : S j)
            have h1 : c • φ x = d • φ x := by
              have := LinearMap.congr_fun hcd x
              simpa [LinearMap.smul_apply] using this
            have hfx : φ x ≠ 0 := by
              intro h0; exact hx (φ.injective (by simpa using h0))
            exact smul_left_injective k hfx h1,
          fun f => by
            obtain ⟨c, hc⟩ := hend j (φ.symm.toLinearMap.comp f)
            refine ⟨c, ?_⟩
            ext x
            have h1 := LinearMap.congr_fun hc x
            simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1
            have h2 := congr_arg φ h1
            have h3 : φ (c • x) = c • φ x := by
              rw [← algebraMap_smul R c x, map_smul, algebraMap_smul]
            simpa [LinearMap.smul_apply, h3] using h2.symm⟩
    let tensorSub_of_sub : ∀ {A B : Type} [AddCommGroup A] [Module k A]
        [AddCommGroup B] [Module k B] [Subsingleton B],
        Subsingleton (TensorProduct k A B) := fun {A B} _ _ _ _ _ =>
      ⟨fun a b => by
        have hz : ∀ t : TensorProduct k A B, t = 0 := fun t =>
          TensorProduct.inductionOn t
            (fun x y => by rw [Subsingleton.elim y 0, TensorProduct.tmul_zero])
            (fun x y hx hy => by rw [hx, hy, add_zero])
        rw [hz a, hz b]⟩
    let eProj : (∀ i, TensorProduct k (S i) (S i →ₗ[R] V)) ≃ₗ[k]
        TensorProduct k (S j) (S j →ₗ[R] V) :=
      { toFun := fun p => p j
        invFun := fun t => Pi.single j t
        left_inv := fun p => by
          funext i
          by_cases hi : i = j
          · subst hi; simp [Pi.single_eq_same]
          · haveI : Subsingleton (S i →ₗ[R] V) := hsub i hi
            haveI : Subsingleton (TensorProduct k (S i) (S i →ₗ[R] V)) := tensorSub_of_sub
            exact Subsingleton.elim _ _
        right_inv := fun t => by simp [Pi.single_eq_same]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eComp : (∀ i, TensorProduct k (S i) (S i →ₗ[R] V)) ≃ₗ[k] V :=
      eProj.trans ((LinearEquiv.lTensor (S j) ψ.symm).trans
        ((TensorProduct.rid k (S j)).trans (toKLin φ)))
    have hEq : mkEval (k := k) (R := R) (V := V) (I := I) S = eComp.toLinearMap := by
      refine LinearMap.ext fun p => ?_
      have hp : p = Pi.single j (p j) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [Pi.single_eq_same]
        · haveI : Subsingleton (S i →ₗ[R] V) := hsub i hi
          haveI : Subsingleton (TensorProduct k (S i) (S i →ₗ[R] V)) := tensorSub_of_sub
          exact Subsingleton.elim _ _
      rw [hp]
      suffices ∀ t : TensorProduct k (S j) (S j →ₗ[R] V),
          mkEval (k := k) (R := R) (V := V) (I := I) S (Pi.single j t) =
            eComp (Pi.single j t) by
        exact this (p j)
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x f =>
        rw [mkEval_single]
        obtain ⟨c, rfl⟩ := ψ.surjective f
        simp only [eComp, eProj, LinearEquiv.trans_apply, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
          LinearEquiv.lTensor_tmul, LinearEquiv.symm_apply_apply,
          TensorProduct.rid_tmul, ψ, toKLin]
        change (c • φ.toLinearMap) x = φ (c • x)
        rw [LinearMap.smul_apply, ← algebraMap_smul R c x, map_smul, algebraMap_smul]
        rfl
      | add x y hx hy =>
        simp only [Pi.single_add, map_add, hx, hy]
    rw [hEq]
    exact eComp.bijective
  have bijective_of_prod : ∀ {k R V I : Type} [Field k] [Ring R] [Algebra k R] [Fintype I]
      [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
      (S : I → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)] [∀ i, Module R (S i)]
      [∀ i, IsScalarTower k R (S i)]
      (U W : Type) [AddCommGroup U] [Module k U] [Module R U] [IsScalarTower k R U]
      [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]
      (eV : (U × W) ≃ₗ[R] V),
      Function.Bijective (mkEval (k := k) (R := R) (V := U) (I := I) S) →
      Function.Bijective (mkEval (k := k) (R := R) (V := W) (I := I) S) →
      Function.Bijective (mkEval (k := k) (R := R) (V := V) (I := I) S) := by
    intro k R V I _ _ _ _ _ _ _ _ S _ _ _ _ U W _ _ _ _ _ _ _ _ eV hU hW
    let eVk : (U × W) ≃ₗ[k] V := toKLin eV
    let eHom : ∀ i, (S i →ₗ[R] V) ≃ₗ[k] (S i →ₗ[R] U) × (S i →ₗ[R] W) := fun i =>
      { toFun := fun f =>
          (LinearMap.fst R U W ∘ₗ eV.symm.toLinearMap ∘ₗ f,
           LinearMap.snd R U W ∘ₗ eV.symm.toLinearMap ∘ₗ f)
        invFun := fun fg => eV.toLinearMap ∘ₗ LinearMap.prod fg.1 fg.2
        left_inv := fun f => by ext x; simp
        right_inv := fun fg => by ext x <;> simp
        map_add' := fun f g => by apply Prod.ext <;> ext x <;> simp
        map_smul' := fun c f => by
          apply Prod.ext <;> ext x
          · change (eV.symm (c • f x)).1 = c • (eV.symm (f x)).1
            rw [← algebraMap_smul R c (f x), map_smul, Prod.smul_fst, algebraMap_smul]
          · change (eV.symm (c • f x)).2 = c • (eV.symm (f x)).2
            rw [← algebraMap_smul R c (f x), map_smul, Prod.smul_snd, algebraMap_smul] }
    let eDom : (∀ i, TensorProduct k (S i) (S i →ₗ[R] V)) ≃ₗ[k]
        (∀ i, TensorProduct k (S i) (S i →ₗ[R] U)) ×
        (∀ i, TensorProduct k (S i) (S i →ₗ[R] W)) :=
      (LinearEquiv.piCongrRight fun i =>
        (LinearEquiv.lTensor (S i) (eHom i)).trans
          (TensorProduct.prodRight k k (S i) (S i →ₗ[R] U) (S i →ₗ[R] W))).trans
        { toFun := fun p => (fun i => (p i).1, fun i => (p i).2)
          invFun := fun pq i => (pq.1 i, pq.2 i)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    let evProd : ((∀ i, TensorProduct k (S i) (S i →ₗ[R] U)) ×
        (∀ i, TensorProduct k (S i) (S i →ₗ[R] W))) →ₗ[k] (U × W) :=
      LinearMap.prodMap (mkEval (k := k) (R := R) (V := U) (I := I) S)
                        (mkEval (k := k) (R := R) (V := W) (I := I) S)
    have hComm : mkEval (k := k) (R := R) (V := V) (I := I) S =
        eVk.toLinearMap ∘ₗ evProd ∘ₗ eDom.toLinearMap := by
      have heval_coord : ∀ i (t : TensorProduct k (S i) (S i →ₗ[R] V)),
          mkEval (k := k) (R := R) (V := V) (I := I) S (Pi.single i t) =
            eVk (evProd (eDom (Pi.single i t))) := by
        intro i t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x f =>
          rw [mkEval_single]
          have hDom : eDom (Pi.single i (TensorProduct.tmul k x f)) =
              (Pi.single i (TensorProduct.tmul k x (eHom i f).1),
               Pi.single i (TensorProduct.tmul k x (eHom i f).2)) := by
            ext j <;> by_cases hj : j = i
            · subst hj; simp [eDom, Pi.single_eq_same]
            · simp [eDom, Pi.single_eq_of_ne hj]
            · subst hj; simp [eDom, Pi.single_eq_same]
            · simp [eDom, Pi.single_eq_of_ne hj]
          rw [hDom]
          simp only [evProd, LinearMap.prodMap_apply, mkEval_single]
          change f x = eV ((eV.symm (f x)).1, (eV.symm (f x)).2)
          simp
        | add x y hx hy =>
          simp only [Pi.single_add, map_add, hx, hy]
      refine LinearMap.ext fun p => ?_
      have hp : p = ∑ i : I, Pi.single i (p i) := by
        funext j
        simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · simp [Pi.single_eq_same]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      conv_lhs => rw [hp]
      conv_rhs => rw [hp]
      simp only [LinearMap.comp_apply, map_sum, heval_coord]
      rfl
    rw [hComm]
    exact eVk.bijective.comp ((hU.prodMap hW).comp eDom.bijective)
  intro k R V I _ _ _ _ _ _ _ _ _ _ S _ _ _ _ _ hdist hend hsurj
  suffices hmain : ∀ (n : ℕ) (W : Type) [AddCommGroup W] [Module k W] [Module R W]
      [IsScalarTower k R W] [FiniteDimensional k W] [IsSemisimpleModule R W],
      Module.finrank k W = n →
      (∀ U : Submodule R W, IsSimpleModule R U → ∃ i, Nonempty (S i ≃ₗ[R] U)) →
      Function.Bijective (mkEval (k := k) (R := R) (V := W) (I := I) S) by
    refine ⟨LinearEquiv.ofBijective _ (hmain (Module.finrank k V) V rfl hsurj), ?_⟩
    intro i x f
    exact mkEval_single S i x f
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ _ _ _ hn hsurjW
    by_cases hsub : Subsingleton W
    · constructor
      · intro p q _
        funext i
        haveI : Subsingleton (S i →ₗ[R] W) := ⟨fun f g => by ext x; exact Subsingleton.elim _ _⟩
        haveI : Subsingleton (TensorProduct k (S i) (S i →ₗ[R] W)) := tensorSub_of_sub
        exact Subsingleton.elim _ _
      · intro y
        exact ⟨0, Subsingleton.elim _ _⟩
    · haveI : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hsimp : IsSimpleModule R W
      · exact bijective_of_simple S hdist hend hsurjW
      · have hne : ∃ U : Submodule R W, U ≠ ⊥ ∧ U ≠ ⊤ := by
          by_contra hall
          push Not at hall
          exact hsimp { toIsSimpleOrder :=
            { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
              eq_bot_or_eq_top := fun U => by
                by_cases hbot : U = ⊥
                · exact Or.inl hbot
                · exact Or.inr (hall U hbot) } }
        obtain ⟨U, hUbot, hUtop⟩ := hne
        obtain ⟨U', hUU'⟩ := exists_isCompl U
        letI : SMul k U :=
          ⟨fun c x => ⟨c • (x : W), by
            rw [← algebraMap_smul R c (x : W)]
            exact U.smul_mem _ x.2⟩⟩
        letI : Module k U :=
          Function.Injective.module k U.subtype.toAddMonoidHom U.subtype_injective (fun _ _ => rfl)
        letI : IsScalarTower k R U := ⟨fun c r x => Subtype.ext (smul_assoc c r (x : W))⟩
        letI : SMul k U' :=
          ⟨fun c x => ⟨c • (x : W), by
            rw [← algebraMap_smul R c (x : W)]
            exact U'.smul_mem _ x.2⟩⟩
        letI : Module k U' :=
          Function.Injective.module k U'.subtype.toAddMonoidHom U'.subtype_injective (fun _ _ => rfl)
        letI : IsScalarTower k R U' := ⟨fun c r x => Subtype.ext (smul_assoc c r (x : W))⟩
        letI : IsScalarTower k R (U × U') :=
          ⟨fun c r x => Prod.ext (smul_assoc c r x.1) (smul_assoc c r x.2)⟩
        have hU'bot : U' ≠ ⊥ := by
          intro h; apply hUtop
          have := hUU'.sup_eq_top
          rwa [h, sup_bot_eq] at this
        let eWk : (U × U') ≃ₗ[k] W := toKLin (Submodule.prodEquivOfIsCompl U U' hUU')
        haveI : FiniteDimensional k U := FiniteDimensional.of_injective
          (eWk.toLinearMap.comp (LinearMap.inl k U U'))
          (eWk.injective.comp (fun _ _ h => congr_arg Prod.fst h))
        haveI : FiniteDimensional k U' := FiniteDimensional.of_injective
          (eWk.toLinearMap.comp (LinearMap.inr k U U'))
          (eWk.injective.comp (fun _ _ h => congr_arg Prod.snd h))
        have hfin_sum : Module.finrank k U + Module.finrank k U' = n := by
          rw [← hn, ← eWk.finrank_eq, Module.finrank_prod]
        have hfinU_pos : 0 < Module.finrank k U := by
          apply Module.finrank_pos_iff.mpr
          obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUbot
          exact ⟨⟨0, ⟨x, hxU⟩, fun h => hx0 (congr_arg Subtype.val h).symm⟩⟩
        have hfinU'_pos : 0 < Module.finrank k U' := by
          apply Module.finrank_pos_iff.mpr
          obtain ⟨x, hxU', hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'bot
          exact ⟨⟨0, ⟨x, hxU'⟩, fun h => hx0 (congr_arg Subtype.val h).symm⟩⟩
        have hsurjU : ∀ T : Submodule R U, IsSimpleModule R T → ∃ i, Nonempty (S i ≃ₗ[R] T) :=
          fun T hT => by
            let T' : Submodule R W := T.map U.subtype
            let eT : T ≃ₗ[R] T' :=
              LinearEquiv.ofInjective (U.subtype.comp T.subtype)
                (U.subtype_injective.comp T.subtype_injective)
                |>.trans (LinearEquiv.ofEq _ _ (by ext x; simp [T']))
            haveI : IsSimpleModule R T' := IsSimpleModule.congr eT.symm
            obtain ⟨i, ⟨φ⟩⟩ := hsurjW T' inferInstance
            exact ⟨i, ⟨φ.trans eT.symm⟩⟩
        have hsurjU' : ∀ T : Submodule R U', IsSimpleModule R T → ∃ i, Nonempty (S i ≃ₗ[R] T) :=
          fun T hT => by
            let T' : Submodule R W := T.map U'.subtype
            let eT : T ≃ₗ[R] T' :=
              LinearEquiv.ofInjective (U'.subtype.comp T.subtype)
                (U'.subtype_injective.comp T.subtype_injective)
                |>.trans (LinearEquiv.ofEq _ _ (by ext x; simp [T']))
            haveI : IsSimpleModule R T' := IsSimpleModule.congr eT.symm
            obtain ⟨i, ⟨φ⟩⟩ := hsurjW T' inferInstance
            exact ⟨i, ⟨φ.trans eT.symm⟩⟩
        exact bijective_of_prod S U U' (Submodule.prodEquivOfIsCompl U U' hUU')
          (ih (Module.finrank k U) (by omega) U rfl hsurjU)
          (ih (Module.finrank k U') (by omega) U' rfl hsurjU')
