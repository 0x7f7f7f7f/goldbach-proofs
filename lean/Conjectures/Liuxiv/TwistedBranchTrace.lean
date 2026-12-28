import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Liuxiv.TwistedBranchTrace : (∀ (K G V : Type) [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] (n : ℕ),
  let I := Fin n
  ∀ (E : I → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, FiniteDimensional K (E i)]
    (ρ : Representation K G V) (σ : ∀ i, Representation K G (E i))
    (θ : MulAut G) (B : V ≃ₗ[K] V) (S : Finset I)
    (D : ∀ i : S, E i.val ≃ₗ[K] E i.val),
    (∀ i, (σ i).IsIrreducible) →
    (∀ i j, i ≠ j → IsEmpty ((σ i).Equiv (σ j))) →
    (⨆ i, ⨆ u : (σ i).IntertwiningMap ρ, LinearMap.range u.toLinearMap) = ⊤ →
    (∀ g v, B (ρ g v) = ρ (θ g) (B v)) →
    (∀ (i : S) g x, D i (σ i.val g x) = σ i.val (θ g) (D i x)) →
    (∀ i, i ∉ S → ¬ ∃ d : E i ≃ₗ[K] E i, ∀ g x, d (σ i g x) = σ i (θ g) (d x)) →
    let M := fun i : S => (σ i.val).IntertwiningMap ρ
    ∃ T : ∀ i : S, Module.End K (M i),
      (∀ (i : S) (u : M i) x, T i u x = B (u ((D i).symm x))) ∧
      ∀ g, LinearMap.trace K V ((ρ g).comp B.toLinearMap) =
        ∑ i : S, LinearMap.trace K (M i) (T i) *
          LinearMap.trace K (E i.val) ((σ i.val g).comp (D i).toLinearMap)) := by
  intro K G V _ _ _ _ _ _ n I E _ _ _ ρ σ θ B S D hir hne hspan hB hD hmov M
  classical
  letI : ∀ i, (σ i).IsIrreducible := hir
  have hdecomp (P : ρ.IntertwiningMap ρ → Prop) (h0 : P 0)
      (hs : ∀ i (u : (σ i).IntertwiningMap ρ) (p : ρ.IntertwiningMap (σ i))
        (a : ρ.IntertwiningMap ρ), P a → P (a + u.comp p)) : P 1 := by
    have hsem : IsSemisimpleModule (MonoidAlgebra K G) ρ.asModule := by
      apply sSup_simples_eq_top_iff_isSemisimpleModule.mp
      let Z := sSup {m : Submodule (MonoidAlgebra K G) ρ.asModule | IsSimpleModule (MonoidAlgebra K G) m}
      have hz : (⊤ : Submodule K V) ≤ (Z.restrictScalars K).comap ρ.asModuleEquiv.symm.toLinearMap := by
        rw [← hspan]
        refine iSup_le fun i => iSup_le fun u => ?_
        rintro _ ⟨x,rfl⟩
        rcases Representation.IsIrreducible.injective_or_eq_zero u with hu|rfl
        · let f := Representation.IntertwiningMap.equivLinearMapAsModule (σ i) ρ u
          have hle : LinearMap.range f ≤ Z :=
            le_sSup (s := {m : Submodule (MonoidAlgebra K G) ρ.asModule | IsSimpleModule (MonoidAlgebra K G) m})
              (show IsSimpleModule (MonoidAlgebra K G) (LinearMap.range f) from
                IsSimpleModule.congr (LinearEquiv.ofInjective f hu).symm)
          exact hle (show ρ.asModuleEquiv.symm (u x) ∈ LinearMap.range f from ⟨(σ i).asModuleEquiv.symm x,rfl⟩)
        · simp
      exact top_unique fun x _ => hz (show ρ.asModuleEquiv x ∈ (⊤ : Submodule K V) from Submodule.mem_top)
    have hstep (a : ρ.IntertwiningMap ρ) : P a := by
      induction a using (InvImage.wf (fun a : ρ.IntertwiningMap ρ => LinearMap.ker a.toLinearMap) wellFounded_gt).induction with
      | h a ih =>
        by_cases ha : a = 0
        · rwa [ha]
        have hn : ∃ (i : I) (v : (σ i).IntertwiningMap ρ), a.comp v ≠ 0 := by
          by_contra! hn
          apply ha
          apply Representation.IntertwiningMap.ext
          apply LinearMap.ker_eq_top.mp
          apply top_unique
          rw [← hspan]
          refine iSup_le fun i => iSup_le fun v => ?_
          rintro _ ⟨x,rfl⟩
          change (a.comp v) x = 0
          rw [hn]
          rfl
        obtain ⟨i,v,hv⟩ := hn
        let u := a.comp v
        have hu := (Representation.IsIrreducible.injective_or_eq_zero u).resolve_right hv
        let f := Representation.IntertwiningMap.equivLinearMapAsModule (σ i) ρ u
        obtain ⟨q,hq⟩ := exists_isCompl (LinearMap.range f)
        let p := (Representation.IntertwiningMap.equivLinearMapAsModule ρ (σ i)).symm
          (LinearMap.linearProjOfIsCompl q f hu hq)
        have hp (x : E i) : p (u x) = x := by
          exact LinearMap.linearProjOfIsCompl_apply_left q f hu hq ((σ i).asModuleEquiv.symm x)
        let b := a - u.comp (p.comp a)
        have hlt : LinearMap.ker a.toLinearMap < LinearMap.ker b.toLinearMap := by
          refine lt_of_le_not_ge ?_ ?_
          · intro x hx
            change a x = 0 at hx
            change a x - u (p (a x)) = 0
            rw [hx, map_zero, map_zero, sub_zero]
          · intro hle
            apply hv
            apply Representation.IntertwiningMap.ext
            ext x
            change a (v x) = 0
            refine hle (show v x ∈ LinearMap.ker b.toLinearMap from ?_)
            change u x - u (p (u x)) = 0
            rw [hp, sub_self]
        simpa only [b, sub_add_cancel] using hs i u (p.comp a) b (ih b hlt)
    exact hstep 1
  let T : ∀ i : S, Module.End K (M i) := fun i =>
    { toFun := fun u =>
        { toLinearMap := B.toLinearMap.comp (u.toLinearMap.comp (D i).symm.toLinearMap)
          isIntertwining' := by
            intro g
            ext x
            obtain ⟨y,rfl⟩ := (D i).surjective x
            change B (u ((D i).symm (σ i.val g (D i y)))) = ρ g (B (u ((D i).symm (D i y))))
            have hh := hD i (θ.symm g) y
            rw [MulEquiv.apply_symm_apply] at hh
            rw [← hh, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, u.isIntertwining, hB, MulEquiv.apply_symm_apply] }
      map_add' := by
        intro u v
        apply Representation.IntertwiningMap.ext
        ext x
        exact B.map_add (u ((D i).symm x)) (v ((D i).symm x))
      map_smul' := by
        intro c u
        apply Representation.IntertwiningMap.ext
        ext x
        exact B.map_smul c (u ((D i).symm x)) }
  refine ⟨T, fun i u x => rfl, ?_⟩
  intro g
  let J := fun (i : S) => Representation.IntertwiningMap.llcomp (σ i.val) ρ ρ
  let A := (ρ g).comp B.toLinearMap
  let C := fun i : S => (σ i.val g).comp (D i).toLinearMap
  let P := fun a : ρ.IntertwiningMap ρ => LinearMap.trace K V (A.comp a.toLinearMap) =
    ∑ i : S, LinearMap.trace K (M i) ((T i).comp (J i a)) * LinearMap.trace K (E i.val) (C i)
  have ha (j : I) (u : (σ j).IntertwiningMap ρ) (p : ρ.IntertwiningMap (σ j)) : P (u.comp p) := by
    have hoff (i : S) (hij : i.val ≠ j) : J i (u.comp p) = 0 := by
      letI := hne i.val j hij
      apply LinearMap.ext
      intro x
      have hz : p.comp x = 0 := Subsingleton.elim _ _
      change u.comp (p.comp x) = 0
      rw [hz]
      ext y
      exact map_zero u
    unfold P
    rw [show A.comp (u.comp p).toLinearMap = (A.comp u.toLinearMap).comp p.toLinearMap from rfl,
      LinearMap.trace_comp_comm']
    by_cases hj : j ∈ S
    · let i : S := ⟨j,hj⟩
      rw [Finset.sum_eq_single i]
      · let e := LinearEquiv.ofBijective (Algebra.linearMap K ((σ j).IntertwiningMap (σ j)))
          Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        let l : M i →ₗ[K] K := e.symm.toLinearMap.comp
          (Representation.IntertwiningMap.llcomp (σ j) ρ (σ j) p)
        have hl (x : M i) (y : E j) : p (x y) = l x • y := by
          have he : e (l x) = p.comp x := e.apply_symm_apply _
          exact congrArg (fun z : (σ j).IntertwiningMap (σ j) => z y) he.symm
        have ht : (T i).comp (J i (u.comp p)) = l.smulRight (T i u) := by
          apply LinearMap.ext
          intro x
          apply Representation.IntertwiningMap.ext
          ext y
          change B (u (p (x ((D i).symm y)))) = l x • B (u ((D i).symm y))
          rw [hl, map_smul, map_smul]
        have he : p.toLinearMap.comp (A.comp u.toLinearMap) = l (T i u) • C i := by
          ext x
          change p (ρ g (B (u x))) = l (T i u) • σ j g (D i x)
          rw [p.isIntertwining, ← map_smul, ← hl]
          change σ j g (p (B (u x))) = σ j g (p (B (u ((D i).symm (D i x)))))
          rw [LinearEquiv.symm_apply_apply]
        rw [ht, LinearMap.trace_smulRight, he, map_smul, smul_eq_mul]
      · intro l _ hli
        rw [hoff l (fun h => hli (Subtype.ext h)), LinearMap.comp_zero, map_zero, zero_mul]
      · simp
    · rw [Finset.sum_eq_zero (fun i _ => by
        rw [hoff i (by rintro rfl; exact hj i.property), LinearMap.comp_zero, map_zero, zero_mul])]
      let d := p.toLinearMap.comp (B.toLinearMap.comp u.toLinearMap)
      have hd (h : G) (x : E j) : d (σ j h x) = σ j (θ h) (d x) := by
        change p (B (u (σ j h x))) = σ j (θ h) (p (B (u x)))
        rw [u.isIntertwining, hB, p.isIntertwining]
      let N : Subrepresentation (σ j) :=
        ⟨LinearMap.ker d, by
          intro h x hx
          change d x = 0 at hx
          change d (σ j h x) = 0
          rw [hd, hx, map_zero]⟩
      rcases eq_bot_or_eq_top N with hbot | htop
      · have hin : Function.Injective d := LinearMap.ker_eq_bot.mp
          (congrArg (fun U => U.toSubmodule) hbot)
        exact False.elim (hmov j hj ⟨LinearEquiv.ofBijective d
          ⟨hin, LinearMap.injective_iff_surjective.mp hin⟩, hd⟩)
      · have hz : d = 0 := LinearMap.ker_eq_top.mp (congrArg (fun U => U.toSubmodule) htop)
        have hzero : p.toLinearMap.comp (A.comp u.toLinearMap) = 0 := by
          ext x
          change p (ρ g (B (u x))) = 0
          rw [p.isIntertwining]
          change σ j g (d x) = 0
          rw [hz, LinearMap.zero_apply, map_zero]
        rw [hzero, map_zero]
  have hh : P 1 := by
    refine hdecomp P ?_ ?_
    · simp [P]
    · intro j u p a h
      unfold P at h ⊢
      simp only [Representation.IntertwiningMap.add_toLinearMap, LinearMap.comp_add, map_add, add_mul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) h (ha j u p)
  exact hh


