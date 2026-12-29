import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Int.Interval
open CategoryTheory HomologicalComplex

open CategoryTheory CochainComplex CochainComplex.HomComplex CochainComplex.mappingCocone in
private theorem coconeData (k : Type) [Field k] (X U : CochainComplex (ModuleCat.{0} k) ℤ)
    (r : Quiver.Hom X U) :
    let F := CochainComplex.mappingCocone r
    let p := CochainComplex.mappingCocone.fst r
    let t := fun i j (e : i + 1 = j) => ((CochainComplex.mappingCocone.inr r).1.v i j e).hom
    ∀ i j l : ℤ, ∀ (e : i + 1 = j) (e' : j + 1 = l),
      Function.Surjective (p.f j).hom ∧ Function.Injective (t i j e) ∧
      Function.Exact (t i j e) (p.f j).hom ∧
      (∀ y, (F.d j l).hom (t i j e y) = - t j l e' ((U.d i j).hom y)) ∧
      (∀ x : X.X j, (X.d j l).hom x = 0 → ∃ z : F.X j, (p.f j).hom z = x ∧
        (F.d j l).hom z = - t j l e' ((r.f j).hom x)) := by
  intro F p t i j l e e'
  have eh : j + -1 = i := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨((mappingCocone.inl r).v j j (add_zero j)).hom x,
      ConcreteCategory.congr_hom (inl_v_fst_f r j) x⟩
  · have left : Function.LeftInverse ((mappingCocone.snd r).v j i eh).hom (t i j e) :=
      fun x => ConcreteCategory.congr_hom (inr_v_snd_v r i j e) x
    exact left.injective
  · intro x
    constructor
    · intro hx
      refine ⟨((mappingCocone.snd r).v j i eh).hom x, ?_⟩
      have h : ((mappingCocone.inl r).v j j (add_zero j)).hom ((p.f j).hom x) +
          t i j e (((mappingCocone.snd r).v j i eh).hom x) = x :=
        ConcreteCategory.congr_hom (id_X r j i eh) x
      rwa [hx, map_zero, zero_add] at h
    · rintro ⟨y, rfl⟩
      exact ConcreteCategory.congr_hom (inr_v_fst_f r i j e) y
  · intro y
    have h := δ_v 1 2 rfl (mappingCocone.inr r).1 i l (by omega) j j (by omega) e
    rw [Cocycle.δ_eq_zero, Cochain.zero_v, Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul] at h
    exact ConcreteCategory.congr_hom (eq_neg_of_add_eq_zero_left h.symm) y
  · intro x hx
    let a := Cochain.ofHom (𝟙 X)
    let c := liftCochain r a (0 : Cochain X U (-1)) (by decide)
    refine ⟨(c.v j j (add_zero j)).hom x, ?_, ?_⟩
    · have h : c.v j j (add_zero j) ≫ (p.f j) = 𝟙 _ := by
        simp [c, a, p]
      exact ConcreteCategory.congr_hom h x
    · have h := δ_zero_cochain_v c j l e'
      have hδ : δ 0 1 c = -((Cochain.ofHom r).comp (mappingCocone.inr r).1 (zero_add 1)) := by
        unfold c a
        rw [δ_liftCochain r _ _ _ 1 rfl]
        simp
      rw [hδ, Cochain.neg_v, Cochain.comp_v _ _ _ j j l (add_zero _) e', Cochain.ofHom_v] at h
      have hh : - t j l e' ((r.f j).hom x) =
          (F.d j l).hom ((c.v j j (add_zero _)).hom x) -
            (c.v l l (add_zero _)).hom ((X.d j l).hom x) :=
        ConcreteCategory.congr_hom h x
      rw [hx, map_zero, sub_zero] at hh
      exact hh.symm

private theorem eulerCC : (∀ (k : Type) [Field k] (X U : CochainComplex (ModuleCat.{0} k) ℤ)
    (r : Quiver.Hom X U) (a b : ℤ), a ≤ b →
    (∀ i, FiniteDimensional k (X.X i) ∧ FiniteDimensional k (U.X i)) →
    (∀ i, i < a ∨ b < i → Subsingleton (X.X i) ∧ Subsingleton (U.X i)) →
    let F := CochainComplex.mappingCocone r
    let p := CochainComplex.mappingCocone.fst r
    let χ := fun C : CochainComplex (ModuleCat.{0} k) ℤ =>
      ∑ i ∈ Finset.Icc a (b+1), (if Even i then (1 : ℤ) else -1) *
        (Module.finrank k (C.homology i) : ℤ)
    (∃ δ : ∀ i : ℤ, (U.homology i) →ₗ[k] (F.homology (i+1)), ∀ i,
      (∃ h : (U.cycles i) →ₗ[k] (F.cycles (i+1)), ∀ x,
        (F.iCycles (i+1)).hom (h x) =
          ((CochainComplex.mappingCocone.inr r).1.v i (i+1) rfl).hom ((U.iCycles i).hom x) ∧
        δ i ((U.homologyπ i).hom x) = (F.homologyπ (i+1)).hom (h x)) ∧
      Function.Exact (HomologicalComplex.homologyMap p i).hom
        (HomologicalComplex.homologyMap r i).hom ∧
      Function.Exact (HomologicalComplex.homologyMap r i).hom (δ i) ∧
      Function.Exact (δ i) (HomologicalComplex.homologyMap p (i+1)).hom) →
    χ X = χ U + χ F) := by
  intro k _ X U r a b _ hfin hsub F p χ hδ
  obtain ⟨δ, hδ⟩ := hδ
  have hfd (C : CochainComplex (ModuleCat.{0} k) ℤ) (i : ℤ)
      (h : FiniteDimensional k (C.X i)) : FiniteDimensional k (C.homology i) := by
    have : FiniteDimensional k (C.cycles i) := FiniteDimensional.of_injective
      (C.iCycles i).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
    exact FiniteDimensional.of_surjective (C.homologyπ i).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let S := fun i : ℤ => (if Even i then (1 : ℤ) else -1) *
    (Module.finrank k (LinearMap.range (δ i)) : ℤ)
  have hs (i : ℤ) (hi : i < a ∨ b < i) : S i = 0 := by
    have : Subsingleton (U.X i) := (hsub i hi).2
    have : Subsingleton (U.cycles i) :=
      ((ModuleCat.mono_iff_injective (U.iCycles i)).mp inferInstance).subsingleton
    have : Subsingleton (U.homology i) :=
      ((ModuleCat.epi_iff_surjective (U.homologyπ i)).mp inferInstance).subsingleton
    have h0 : δ i = 0 := by
      ext x
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    unfold S
    rw [h0, LinearMap.range_zero, finrank_bot, Nat.cast_zero, mul_zero]
  have hsum : (∑ i ∈ Finset.Icc a (b+1), S (i-1)) = ∑ i ∈ Finset.Icc a (b+1), S i := by
    calc
      _ = ∑ i ∈ Finset.Icc (a+1) (b+1), S (i-1) := by
        symm
        apply Finset.sum_subset
        · intro i hi
          simp only [Finset.mem_Icc] at hi ⊢
          omega
        · intro i hi hni
          simp only [Finset.mem_Icc] at hi hni
          exact hs _ (by omega)
      _ = ∑ i ∈ Finset.Icc a b, S i := by
        refine Finset.sum_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_Icc] at hi ⊢
          omega
        · intro i hi
          simp only [Finset.mem_Icc] at hi ⊢
          omega
        · intro i _
          omega
        · intro i _
          omega
        · intro i _
          rfl
      _ = _ := by
        apply Finset.sum_subset
        · intro i hi
          simp only [Finset.mem_Icc] at hi ⊢
          omega
        · intro i hi hni
          simp only [Finset.mem_Icc] at hi hni
          exact hs _ (by omega)
  unfold χ
  rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (sub_eq_zero.mpr hsum)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i-1, by omega⟩
  have := hfd X (j+1) (hfin _).1
  have := hfd U (j+1) (hfin _).2
  have := hfd U j (hfin _).2
  let P := (HomologicalComplex.homologyMap p (j+1)).hom
  let R := (HomologicalComplex.homologyMap r (j+1)).hom
  have hP : LinearMap.ker P = LinearMap.range (δ j) := (hδ j).2.2.2.linearMap_ker_eq
  have hR : LinearMap.ker R = LinearMap.range P := (hδ (j+1)).2.1.linearMap_ker_eq
  have hδ' : LinearMap.ker (δ (j+1)) = LinearMap.range R := (hδ (j+1)).2.2.1.linearMap_ker_eq
  have : FiniteDimensional k (LinearMap.ker P) := by rw [hP]; infer_instance
  have : FiniteDimensional k (F.homology (j+1)) := by
    let W := Submodule.comap P ⊤
    apply FiniteDimensional.of_surjective W.subtype
    exact fun x => ⟨⟨x, Submodule.mem_top⟩, rfl⟩
  have hx := R.finrank_range_add_finrank_ker
  have hu := (δ (j+1)).finrank_range_add_finrank_ker
  have hf := P.finrank_range_add_finrank_ker
  rw [hR] at hx
  rw [hδ'] at hu
  rw [hP] at hf
  have hf' : Module.finrank k P.range + Module.finrank k (δ j).range =
      Module.finrank k (F.homology (j+1)) := hf
  simp only [S, add_sub_cancel_right, Int.even_add_one]
  by_cases hj : Even j <;> simp [hj] <;> omega

private theorem classData (k : Type) [Field k] (C : CochainComplex (ModuleCat.{0} k) ℤ) (i : ℤ) :
    ∃ s : C.X i →ₗ[k] C.cycles i, (∀ x, s ((C.iCycles i).hom x) = x) ∧
      ∀ x, (C.d i (i+1)).hom x = 0 → (C.iCycles i).hom (s x) = x := by
  have hi : Function.Injective (C.iCycles i).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  obtain ⟨s,hs⟩ := (C.iCycles i).hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he (x : C.cycles i) : s ((C.iCycles i).hom x) = x := DFunLike.congr_fun hs x
  refine ⟨s,he,fun x hx => ?_⟩
  have h : ∃ y, (C.iCycles i).hom y = x := by
    let S := C.sc i
    have h0 : S.g.hom x = 0 := by
      change (C.d i ((ComplexShape.up ℤ).next i)).hom x = 0
      rw [show (ComplexShape.up ℤ).next i = i+1 by simp]
      exact hx
    exact ⟨S.moduleCatCyclesIso.inv.hom ⟨x,h0⟩,
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso_inv_iCycles) ⟨x,h0⟩⟩
  obtain ⟨y,rfl⟩ := h
  rw [he]

private theorem classZero (k : Type) [Field k] (C : CochainComplex (ModuleCat.{0} k) ℤ)
    (i j : ℤ) (h : i+1 = j) (z : C.cycles j) :
    (C.homologyπ j).hom z = 0 ↔ ∃ u, (C.d i j).hom u = (C.iCycles j).hom z := by
  have hi : Function.Injective (C.homologyι j).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have he : (C.homologyι j).hom ((C.homologyπ j).hom z) =
      (C.pOpcycles j).hom ((C.iCycles j).hom z) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (C.homology_π_ι j)) z
  rw [← hi.eq_iff, he, map_zero]
  have e : i = (ComplexShape.up ℤ).prev j := by simp; omega
  subst i
  exact (C.sc j).moduleCat_pOpcycles_eq_zero_iff ((C.iCycles j).hom z)

set_option maxHeartbeats 2000000 in
theorem Conjectures.Liuxiv.ExcisionEulerAdditivity : (∀ (k : Type) [Field k] (X U : CochainComplex (ModuleCat.{0} k) ℤ)
    (r : Quiver.Hom X U) (a b : ℤ), a ≤ b →
    (∀ i, FiniteDimensional k (X.X i) ∧ FiniteDimensional k (U.X i)) →
    (∀ i, i < a ∨ b < i → Subsingleton (X.X i) ∧ Subsingleton (U.X i)) →
    let F := CochainComplex.mappingCocone r
    let p := CochainComplex.mappingCocone.fst r
    let χ := fun C : CochainComplex (ModuleCat.{0} k) ℤ =>
      ∑ i ∈ Finset.Icc a (b+1), (if Even i then (1 : ℤ) else -1) *
        (Module.finrank k (C.homology i) : ℤ)
    (∃ δ : ∀ i : ℤ, (U.homology i) →ₗ[k] (F.homology (i+1)), ∀ i,
      (∃ h : (U.cycles i) →ₗ[k] (F.cycles (i+1)), ∀ x,
        (F.iCycles (i+1)).hom (h x) =
          ((CochainComplex.mappingCocone.inr r).1.v i (i+1) rfl).hom ((U.iCycles i).hom x) ∧
        δ i ((U.homologyπ i).hom x) = (F.homologyπ (i+1)).hom (h x)) ∧
      Function.Exact (HomologicalComplex.homologyMap p i).hom
        (HomologicalComplex.homologyMap r i).hom ∧
      Function.Exact (HomologicalComplex.homologyMap r i).hom (δ i) ∧
      Function.Exact (δ i) (HomologicalComplex.homologyMap p (i+1)).hom) ∧
    χ X = χ U + χ F) := by

  intro k _ X U r a b hab hfin hsub F p χ
  let t := fun i j (e : i + 1 = j) => ((CochainComplex.mappingCocone.inr r).1.v i j e).hom
  have hc := coconeData k X U r
  change ∀ i j l : ℤ, ∀ (e : i + 1 = j) (e' : j + 1 = l),
    Function.Surjective (p.f j).hom ∧ Function.Injective (t i j e) ∧
    Function.Exact (t i j e) (p.f j).hom ∧
    (∀ y, (F.d j l).hom (t i j e y) = - t j l e' ((U.d i j).hom y)) ∧
    (∀ x : X.X j, (X.d j l).hom x = 0 → ∃ z : F.X j, (p.f j).hom z = x ∧
      (F.d j l).hom z = - t j l e' ((r.f j).hom x)) at hc
  choose s sl sr using classData k
  let q := fun (C : CochainComplex (ModuleCat.{0} k) ℤ) (i : ℤ) =>
    (C.homologyπ i).hom.comp (s C i)
  have qπ (C : CochainComplex (ModuleCat.{0} k) ℤ) (i : ℤ) (x : C.cycles i) :
      q C i ((C.iCycles i).hom x) = (C.homologyπ i).hom x := by
    simp only [q, LinearMap.comp_apply, sl]
  have qc (C : CochainComplex (ModuleCat.{0} k) ℤ) (i : ℤ) (x : C.cycles i) :
      (C.d i (i+1)).hom ((C.iCycles i).hom x) = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (C.iCycles_d i (i+1))) x
  have qs (C : CochainComplex (ModuleCat.{0} k) ℤ) (i : ℤ) (y : C.homology i) :
      ∃ x, (C.d i (i+1)).hom x = 0 ∧ q C i x = y := by
    obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ i)).mp inferInstance y
    exact ⟨_,qc C i x,qπ C i x⟩
  have qz (C : CochainComplex (ModuleCat.{0} k) ℤ) (i j : ℤ) (e : i+1 = j)
      (x : C.X j) (hx : (C.d j (j+1)).hom x = 0) :
      q C j x = 0 ↔ ∃ u, (C.d i j).hom u = x := by
    have h := classZero k C i j e (s C j x)
    rw [sr C j x hx] at h
    exact h
  have dd (C : CochainComplex (ModuleCat.{0} k) ℤ) (i j l : ℤ) (x : C.X i) :
      (C.d j l).hom ((C.d i j).hom x) = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (C.d_comp_d i j l)) x
  have cm {C D : CochainComplex (ModuleCat.{0} k) ℤ} (f : Quiver.Hom C D) (i j : ℤ) (x : C.X i) :
      (D.d i j).hom ((f.f i).hom x) = (f.f j).hom ((C.d i j).hom x) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.comm i j)) x
  have qm {C D : CochainComplex (ModuleCat.{0} k) ℤ} (f : Quiver.Hom C D) (i : ℤ)
      (x : C.X i) (hx : (C.d i (i+1)).hom x = 0) :
      (homologyMap f i).hom (q C i x) = q D i ((f.f i).hom x) := by
    let z := s C i x
    have he : (D.iCycles i).hom ((cyclesMap f i).hom z) = (f.f i).hom ((C.iCycles i).hom z) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (cyclesMap_i f i)) z
    rw [show (C.iCycles i).hom z = x from sr C i x hx] at he
    rw [← he, qπ]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (homologyπ_naturality f i)) z
  have conn (i : ℤ) : ∃ δ : U.homology i →ₗ[k] F.homology (i+1),
      ∀ x, (U.d i (i+1)).hom x = 0 → δ (q U i x) = q F (i+1) (t i (i+1) rfl x) := by
    let g := ((q F (i+1)).comp (t i (i+1) rfl)).comp (U.iCycles i).hom
    have hk : LinearMap.ker (U.homologyπ i).hom ≤ LinearMap.ker g := by
      intro x hx
      obtain ⟨u,hu⟩ := (classZero k U (i-1) i (by omega) x).mp hx
      have h := (hc (i-1) i (i+1) (by omega) rfl).2.2.2.1 u
      rw [hu] at h
      have e : (F.d i (i+1)).hom (-(t (i-1) i (by omega) u)) =
          t i (i+1) rfl ((U.iCycles i).hom x) := by rw [map_neg, h, neg_neg]
      change q F (i+1) (t i (i+1) rfl ((U.iCycles i).hom x)) = 0
      rw [← e]
      exact (qz F i (i+1) rfl _ (dd _ _ _ _ _)).mpr ⟨_,rfl⟩
    have hs : Function.Surjective (U.homologyπ i).hom :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
    refine ⟨LinearMap.liftOfSurjective hs ⟨g,hk⟩, fun x hx => ?_⟩
    unfold q
    rw [LinearMap.comp_apply, LinearMap.equivOfSurjective_apply]
    simp only [g,q,LinearMap.comp_apply,sr U i x hx]
  choose δ hδ using conn

  refine (fun h => And.intro h (eulerCC k X U r a b hab hfin hsub h)) ?_
  refine ⟨δ, fun i => ?_⟩
  obtain ⟨sur,_,hex,hd,hl⟩ := hc (i-1) i (i+1) (by omega) rfl
  obtain ⟨_,hin,hker,hdt,_⟩ := hc i (i+1) (i+1+1) rfl rfl
  have ht (y : U.X i) : (p.f (i+1)).hom (t i (i+1) rfl y) = 0 :=
    (hker _).mpr ⟨y,rfl⟩
  have htcy (y : U.X i) (hy : (U.d i (i+1)).hom y = 0) :
      (F.d (i+1) (i+1+1)).hom (t i (i+1) rfl y) = 0 := by
    rw [hdt,hy,map_zero,neg_zero]
  have hr (x : X.X i) (hx : (X.d i (i+1)).hom x = 0) :
      (U.d i (i+1)).hom ((r.f i).hom x) = 0 := by rw [cm,hx,map_zero]
  have rel (z : F.X i) (y : U.X i) (hz : (F.d i (i+1)).hom z = t i (i+1) rfl y)
      (hy : (U.d i (i+1)).hom y = 0) :
      (X.d i (i+1)).hom ((p.f i).hom z) = 0 ∧
      q U i (y + (r.f i).hom ((p.f i).hom z)) = 0 := by
    have h : (X.d i (i+1)).hom ((p.f i).hom z) = 0 := by rw [cm,hz,ht]
    refine ⟨h,(qz U (i-1) i (by omega) _ (by rw [map_add,hy,hr _ h,add_zero])).mpr ?_⟩
    obtain ⟨w,hw,hdw⟩ := hl _ h
    obtain ⟨v,hv⟩ := (hex (z-w)).mp (by rw [map_sub,hw,sub_self])
    refine ⟨-v, hin ?_⟩
    have he := congrArg (F.d i (i+1)).hom hv
    rw [hd,map_sub,hz,hdw,sub_neg_eq_add] at he
    rw [map_neg,map_neg,map_add,he]
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨(s F (i+1)).comp ((t i (i+1) rfl).comp (U.iCycles i).hom), fun x => ?_⟩
    constructor
    · exact sr F _ _ (htcy _ (qc U i x))
    · rw [← qπ, hδ i _ (qc U i x)]
      rfl
  · intro a'
    constructor
    · obtain ⟨x,hx,rfl⟩ := qs X i a'
      rw [qm r i x hx]
      intro hz
      obtain ⟨v,hv⟩ := (qz U (i-1) i (by omega) _ (hr x hx)).mp hz
      obtain ⟨z,hz,hdz⟩ := hl x hx
      let w := z - t (i-1) i (by omega) v
      have hw : (F.d i (i+1)).hom w = 0 := by
        unfold w
        rw [map_sub,hdz,hd,hv,sub_self]
      refine ⟨q F i w, ?_⟩
      rw [qm p i w hw]
      have hv' := (hex _).mpr ⟨v,rfl⟩
      unfold w
      rw [map_sub,hz,hv',sub_zero]
    · rintro ⟨b',rfl⟩
      obtain ⟨z,hz,rfl⟩ := qs F i b'
      obtain ⟨hx,he⟩ := rel z 0 (by rw [map_zero,hz]) (map_zero _)
      rw [qm p i z hz, qm r i _ hx]
      rwa [zero_add] at he
  · intro a'
    constructor
    · obtain ⟨y,hy,rfl⟩ := qs U i a'
      rw [hδ i y hy]
      intro h
      obtain ⟨z,hz⟩ := (qz F i (i+1) rfl _ (htcy y hy)).mp h
      obtain ⟨hx,he⟩ := rel z y hz hy
      refine ⟨-q X i ((p.f i).hom z), ?_⟩
      rw [map_neg, qm r i _ hx]
      rw [map_add] at he
      exact (eq_neg_of_add_eq_zero_left he).symm
    · rintro ⟨b',rfl⟩
      obtain ⟨x,hx,rfl⟩ := qs X i b'
      obtain ⟨z,_,hz⟩ := hl x hx
      rw [qm r i x hx, hδ i _ (hr x hx)]
      exact (qz F i (i+1) rfl _ (htcy _ (hr x hx))).mpr ⟨-z,by rw [map_neg,hz,neg_neg]⟩
  · intro a'
    constructor
    · obtain ⟨z,hz,rfl⟩ := qs F (i+1) a'
      have hx : (X.d (i+1) (i+1+1)).hom ((p.f (i+1)).hom z) = 0 := by rw [cm,hz,map_zero]
      rw [qm p _ z hz]
      intro h
      obtain ⟨x,hx'⟩ := (qz X i (i+1) rfl _ hx).mp h
      obtain ⟨w,hw⟩ := sur x
      obtain ⟨v,hv⟩ := (hker (z - (F.d i (i+1)).hom w)).mp
        (by rw [map_sub,← cm,hw,hx',sub_self])
      have hc' : (U.d i (i+1)).hom v = 0 := by
        apply (hc (i+1) (i+1+1) (i+1+1+1) rfl rfl).2.1
        have he := hdt v
        rw [hv,map_sub,hz,dd,sub_zero] at he
        rw [map_zero,← neg_eq_zero]
        exact he.symm
      refine ⟨q U i v, ?_⟩
      rw [hδ i v hc',hv,map_sub,(qz F i (i+1) rfl _ (dd _ _ _ _ w)).mpr ⟨w,rfl⟩,sub_zero]
    · rintro ⟨b',rfl⟩
      obtain ⟨y,hy,rfl⟩ := qs U i b'
      rw [hδ i y hy,qm p _ _ (htcy y hy),ht,map_zero]
