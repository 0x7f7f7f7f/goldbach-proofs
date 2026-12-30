import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.V217Part6FilteredSectionDetection : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [Algebra ℂ R] (M : Type) [AddCommGroup M] [Module R M]
      (F : ℕ → Submodule R M) (D : Set (R →ₐ[ℂ] ℂ)),
      (∀ r : R, (∀ χ ∈ D, χ r = 0) → r = 0) →
      (∀ n, Module.Flat R (M ⧸ F n)) →
      F 0 = ⊥ → Monotone F → (⨆ n, F n) = ⊤ →
      (∀ n, Module.Projective R (F (n+1) ⧸ (F n).comap (F (n+1)).subtype)) →
      (∀ v : M, (∀ χ ∈ D, v ∈ RingHom.ker χ.toRingHom • (⊤ : Submodule R M)) → v = 0) ∧
      (∀ T : Module.End R M, (∀ χ ∈ D, ∀ v,
        T v ∈ RingHom.ker χ.toRingHom • (⊤ : Submodule R M)) → T = 0)) := by
  classical
  intro R _ _ M _ _ F D hd _ h0 hm htop hp
  have ext (n : ℕ) (l : F n →ₗ[R] R) :
      ∃ u : F (n+1) →ₗ[R] R, ∀ x : F n, ∀ y : F (n+1), y.val = x.val → u y = l x := by
    let P := (F n).comap (F (n+1)).subtype
    have pr : Module.Projective R (F (n+1) ⧸ P) := hp n
    obtain ⟨s,hs⟩ := Module.projective_lifting_property P.mkQ LinearMap.id P.mkQ_surjective
    let g := LinearMap.id - s.comp P.mkQ
    have hg (y : F (n+1)) : (g y).val ∈ F n := by
      change g y ∈ P
      rw [← Submodule.Quotient.mk_eq_zero P,← Submodule.mkQ_apply]
      simp only [g,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub]
      rw [show P.mkQ (s (P.mkQ y)) = P.mkQ y from DFunLike.congr_fun hs _,sub_self]
    refine ⟨l.comp (((F (n+1)).subtype.comp g).codRestrict (F n) hg),?_⟩
    intro x y h
    have hy : P.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero P).mpr
      (show y.val ∈ F n by rw [h]; exact x.property)
    apply congrArg l
    apply Subtype.ext
    change (g y).val = x.val
    simp [g,hy,h]
  have vanish (n : ℕ) (x : F n)
      (hx : ∀ χ ∈ D, x.val ∈ RingHom.ker χ.toRingHom • (⊤ : Submodule R M))
      (l : F n →ₗ[R] R) : l x = 0 := by
    apply hd
    intro χ hχ
    let I := RingHom.ker χ.toRingHom
    have hi : x.val ∈ I • (⊤ : Submodule R M) := hx χ hχ
    rw [← htop,Submodule.smul_iSup,Submodule.mem_iSup_of_directed _
      (show Monotone (fun t => I • F t) from fun a b hab => Submodule.smul_mono le_rfl (hm hab)).directed_le] at hi
    obtain ⟨m,hm'⟩ := hi
    have ex (k : ℕ) (hk : n ≤ k) : ∃ u : F k →ₗ[R] R, ∀ y : F k, y.val = x.val → u y = l x := by
      induction k,hk using Nat.le_induction with
      | base => exact ⟨l,fun y h => congrArg l (Subtype.ext h)⟩
      | succ k hk ih =>
        obtain ⟨u,hu⟩ := ih
        obtain ⟨v,hv⟩ := ext k u
        let z : F k := ⟨x,hm hk x.property⟩
        exact ⟨v,fun y h => (hv z y h).trans (hu z rfl)⟩
    obtain ⟨u,hu⟩ := ex (max n m) (le_max_left _ _)
    have hmem : x.val ∈ I • F (max n m) := Submodule.smul_mono le_rfl (hm (le_max_right n m)) hm'
    have hmap : x.val ∈ Submodule.map (F (max n m)).subtype
        (I • (⊤ : Submodule R (F (max n m)))) := by
      rwa [Submodule.map_smul'',Submodule.map_top,Submodule.range_subtype]
    obtain ⟨y,hy,ey⟩ := hmap
    rw [← hu y ey]
    have hi' : u y ∈ I := by
      refine Submodule.smul_induction_on (p := fun t => u t ∈ I) hy ?_ ?_
      · intro c hc v _; rw [map_smul,smul_eq_mul]; exact I.mul_mem_right _ hc
      · intro a b ha hb; rw [map_add]; exact I.add_mem ha hb
    exact hi'
  have det (v : M) (hv : ∀ χ ∈ D, v ∈ RingHom.ker χ.toRingHom • (⊤ : Submodule R M)) : v = 0 := by
    have ht : v ∈ ⨆ n, F n := by rw [htop]; trivial
    obtain ⟨n,hn⟩ := (Submodule.mem_iSup_of_directed _ hm.directed_le).mp ht
    induction n with
    | zero => simpa [h0] using hn
    | succ n ih =>
      apply ih
      let P := (F n).comap (F (n+1)).subtype
      let x : F (n+1) := ⟨v,hn⟩
      change x ∈ P
      rw [← Submodule.Quotient.mk_eq_zero]
      by_contra h
      have pr : Module.Projective R (F (n+1) ⧸ P) := hp n
      obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero R h
      exact hl (vanish _ x hv (l.comp P.mkQ))
  exact ⟨det,fun T h => LinearMap.ext fun v => det (T v) (fun χ hχ => h χ hχ v)⟩
