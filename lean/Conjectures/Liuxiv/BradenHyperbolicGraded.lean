import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso
open CategoryTheory CategoryTheory.ShortComplex

private theorem quasiCrit {k : Type} [Field k] {S T : ShortComplex (ModuleCat.{0} k)}
    (f : S ⟶ T)
    (hi : ∀ (x : S.X₂), S.g.hom x = 0 → ∀ y : T.X₁, T.f.hom y = f.τ₂.hom x →
      ∃ z, S.f.hom z = x)
    (hs : ∀ y : T.X₂, T.g.hom y = 0 → ∃ x : S.X₂, S.g.hom x = 0 ∧
      ∃ z, T.f.hom z = f.τ₂.hom x - y) :
    ShortComplex.QuasiIso f := by
  have hcyc (U : ShortComplex (ModuleCat.{0} k)) (x : U.cycles) :
      U.g.hom (U.iCycles.hom x) = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom U.iCycles_g) x
  have hpi (x : S.cycles) :
      T.homologyι.hom ((homologyMap f).hom (S.homologyπ.hom x)) =
        T.pOpcycles.hom (f.τ₂.hom (S.iCycles.hom x)) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (π_homologyMap_ι f)) x
  have hcomp (U : ShortComplex (ModuleCat.{0} k)) (x : U.cycles) :
      U.homologyι.hom (U.homologyπ.hom x) = U.pOpcycles.hom (U.iCycles.hom x) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom U.homology_π_ι) x
  rw [ShortComplex.quasiIso_iff]
  have hinj : Mono (homologyMap f) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    change Function.Injective (homologyMap f).hom
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance a
    change (homologyMap f).hom (S.homologyπ.hom x) = 0 at ha
    have e := hpi x
    rw [ha, map_zero] at e
    obtain ⟨y,hy⟩ := (T.moduleCat_pOpcycles_eq_zero_iff _).mp e.symm
    apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
    change S.homologyι.hom (S.homologyπ.hom x) = S.homologyι.hom 0
    rw [map_zero, hcomp]
    exact (S.moduleCat_pOpcycles_eq_zero_iff _).mpr (hi _ (hcyc S x) y hy)
  have hepi : Epi (homologyMap f) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro a
    obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective T.homologyπ).mp inferInstance a
    obtain ⟨x,hx,z,hz⟩ := hs _ (hcyc T y)
    let x' : S.cycles := S.moduleCatCyclesIso.inv.hom ⟨x,hx⟩
    have he : S.iCycles.hom x' = x :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso_inv_iCycles) ⟨x,hx⟩
    refine ⟨S.homologyπ.hom x', ?_⟩
    apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
    change T.homologyι.hom ((homologyMap f).hom (S.homologyπ.hom x')) =
      T.homologyι.hom (T.homologyπ.hom y)
    rw [hpi, hcomp, he, ← sub_eq_zero, ← map_sub]
    exact (T.moduleCat_pOpcycles_eq_zero_iff _).mpr ⟨z,hz⟩
  exact isIso_of_mono_of_epi _

set_option maxHeartbeats 1500000 in
theorem Conjectures.Liuxiv.BradenHyperbolicGraded : (∀ (k : Type) [Field k] (A Z B : CochainComplex (ModuleCat.{0} k) ℤ)
    (p : Quiver.Hom A Z) (j : Quiver.Hom Z B) (n : ℕ),
    (∀ i, Function.Surjective (p.f i).hom ∧ Function.Injective (j.f i).hom) →
    let retracts := fun (C : CochainComplex (ModuleCat.{0} k) ℤ)
        (lo hi : ∀ i, Submodule k (C.X i)) =>
      ∃ (W : ℕ → ∀ i, Submodule k (C.X i))
        (s : ∀ i, C.X i →ₗ[k] C.X (i-1)),
        (∀ i, W 0 i = lo i ∧ W n i = hi i) ∧
        (∀ t i, W t i ≤ W (t+1) i) ∧
        (∀ t i l x, x ∈ W t i → (C.d i l).hom x ∈ W t l) ∧
        (∀ t i x, x ∈ W t i → s i x ∈ W t (i-1)) ∧
        (∀ t i x, x ∈ W (t+1) i → (C.d i (i+1)).hom x ∈ W t (i+1) →
          x - (C.d (i-1) i).hom (s i x) ∈ W t i)
    retracts A (fun _ => ⊥) (fun i => LinearMap.ker (p.f i).hom) →
    retracts B (fun i => LinearMap.range (j.f i).hom) (fun _ => ⊤) →
    QuasiIso (CategoryTheory.CategoryStruct.comp p j)) := by
  intro k _ A Z B p j n hp retracts hA hB
  have dd (C : CochainComplex (ModuleCat.{0} k) ℤ) (i j l : ℤ) (x : C.X i) :
      (C.d j l).hom ((C.d i j).hom x) = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (C.d_comp_d i j l)) x
  have cm {C D : CochainComplex (ModuleCat.{0} k) ℤ} (f : Quiver.Hom C D) (i j : ℤ) (x : C.X i) :
      (D.d i j).hom ((f.f i).hom x) = (f.f j).hom ((C.d i j).hom x) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.comm i j)) x
  have red (C : CochainComplex (ModuleCat.{0} k) ℤ) (lo hi : ∀ i, Submodule k (C.X i))
      (h : retracts C lo hi) (i j l : ℤ) (h1 : j - 1 = i) (h2 : j + 1 = l)
      (x : C.X j) (hx : x ∈ hi j) (hd : (C.d j l).hom x ∈ lo l) :
      ∃ z ∈ hi i, x - (C.d i j).hom z ∈ lo j := by
    subst i l
    obtain ⟨W,s,hw,hinc,_,hst,hs⟩ := h
    have hm (i : ℤ) : Monotone (fun t => W t i) := monotone_nat_of_le_succ fun t => hinc t i
    rw [← (hw j).2] at hx
    rw [← (hw (j+1)).1] at hd
    rw [← (hw (j-1)).2, ← (hw j).1]
    suffices ∀ t, t ≤ n → ∀ y : C.X j, y ∈ W t j → (C.d j (j+1)).hom y ∈ W 0 (j+1) →
        ∃ z ∈ W n (j-1), y - (C.d (j-1) j).hom z ∈ W 0 j from this n le_rfl x hx hd
    intro t
    induction t with
    | zero => intro _ y hy _; exact ⟨0, Submodule.zero_mem _, by simpa⟩
    | succ t ih =>
      intro ht y hy hy'
      obtain ⟨z,hz,he⟩ := ih (by omega) _ (hs t j y hy (hm _ (Nat.zero_le _) hy'))
        (by rw [map_sub, dd, sub_zero]; exact hy')
      exact ⟨s j y + z, Submodule.add_mem _ (hm _ ht (hst _ _ _ hy)) hz,
        by rw [map_add, ← sub_sub]; exact he⟩
  constructor
  intro i
  rw [quasiIsoAt_iff' _ (i-1) i (i+1) (by simp) (by simp)]
  apply quasiCrit
  · intro x hx y hy
    change A.X i at x
    change B.X (i-1) at y
    change (A.d i (i+1)).hom x = 0 at hx
    change (B.d (i-1) i).hom y = (j.f i).hom ((p.f i).hom x) at hy
    obtain ⟨w,_,u,hu⟩ := red B _ _ hB (i-2) (i-1) i (by omega) (by omega) y
      (Submodule.mem_top) ⟨_,hy.symm⟩
    obtain ⟨v,hv⟩ := (hp _).1 u
    have hpd : (p.f i).hom ((A.d (i-1) i).hom v) = (p.f i).hom x := by
      apply (hp i).2
      rw [← cm, hv, ← cm, hu, map_sub, dd, sub_zero, hy]
    obtain ⟨z,_,hz⟩ := red A _ _ hA (i-1) i (i+1) rfl rfl (x - (A.d (i-1) i).hom v)
      (by rw [LinearMap.mem_ker, map_sub, hpd, sub_self])
      (by rw [map_sub, dd, hx, sub_zero]; exact Submodule.zero_mem _)
    rw [Submodule.mem_bot, sub_eq_zero] at hz
    exact ⟨z + v, by change (A.d (i-1) i).hom _ = x; rw [map_add, ← hz, sub_add_cancel]⟩
  · intro y hy
    change B.X i at y
    change (B.d i (i+1)).hom y = 0 at hy
    obtain ⟨w,_,u,hu⟩ := red B _ _ hB (i-1) i (i+1) rfl rfl y Submodule.mem_top
      (by rw [hy]; exact Submodule.zero_mem _)
    obtain ⟨v,hv⟩ := (hp _).1 u
    have hpd : (p.f (i+1)).hom ((A.d i (i+1)).hom v) = 0 := by
      apply (hp _).2
      rw [← cm, hv, ← cm, hu, map_sub, dd, hy, sub_zero, map_zero]
    obtain ⟨z,hz,he⟩ := red A _ _ hA i (i+1) (i+2) (by omega) (by omega)
      ((A.d i (i+1)).hom v) hpd (by rw [dd]; exact Submodule.zero_mem _)
    rw [Submodule.mem_bot] at he
    rw [LinearMap.mem_ker] at hz
    refine ⟨v-z, ?_, -w, ?_⟩
    · change (A.d i (i+1)).hom _ = 0
      rw [map_sub, he]
    · change (B.d (i-1) i).hom (-w) = (j.f i).hom ((p.f i).hom (v-z)) - y
      rw [map_neg, map_sub, hz, sub_zero, hv, hu, sub_right_comm, sub_self, zero_sub]
