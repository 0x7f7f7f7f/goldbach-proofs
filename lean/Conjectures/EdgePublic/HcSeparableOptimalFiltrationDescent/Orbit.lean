import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.Indep
import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.Seppoint

namespace OptDesc

private theorem compatiblePoint {L K A B C : Type} [Field L] [IsSepClosed L] [Field K]
    [Algebra L K] [CommRing A] [CommRing B] [CommRing C] [Algebra L A] [Algebra L B]
    [Algebra L C] [Algebra B A] [IsScalarTower L B A] [Algebra B C] [IsScalarTower L B C]
    [Algebra.Smooth B A] [Algebra.Smooth L C]
    (a : A →ₐ[L] K) (c : C →ₐ[L] K)
    (ha : ∀ b : B, a (algebraMap B A b) = c (algebraMap B C b)) :
    Algebra.Smooth L (TensorProduct B A C) ∧
    ∃ g : A →ₐ[L] L, ∃ y : C →ₐ[L] L, ∀ b : B, g (algebraMap B A b) = y (algebraMap B C b) := by
  let T := TensorProduct B A C
  have hrev : Algebra.Smooth L (TensorProduct B C A) :=
    Algebra.Smooth.comp L C _
  have hT : Algebra.Smooth L T :=
    Algebra.Smooth.of_equiv ((Algebra.TensorProduct.comm B C A).restrictScalars L)
  refine ⟨hT, ?_⟩
  let e := a.comp (IsScalarTower.toAlgHom L B A)
  let : Algebra B K := e.toAlgebra
  have : IsScalarTower L B K := IsScalarTower.of_algHom e
  let a' : A →ₐ[B] K := { a.toRingHom with commutes' := fun _ => rfl }
  let c' : C →ₐ[B] K := { c.toRingHom with commutes' := fun b => (ha b).symm }
  let t : T →ₐ[B] K := Algebra.TensorProduct.lift a' c' (fun _ _ => Commute.all _ _)
  obtain ⟨z, _⟩ := points (1 : T) ⟨t.restrictScalars L, by simp⟩
  let i : A →ₐ[L] T := Algebra.TensorProduct.includeLeft
  let j : C →ₐ[B] T := Algebra.TensorProduct.includeRight
  refine ⟨z.comp i, z.comp (j.restrictScalars L), fun b => ?_⟩
  exact congrArg z (Algebra.TensorProduct.tmul_one_eq_one_tmul b)

theorem orbit : let Mat:=fun (n:ℕ) (R:Type) => Matrix (Fin n) (Fin n) R
(∀ (L K A P:Type) [Field L] [IsSepClosed L] [Field K] [Algebra L K]
 [IsAlgClosed K] [CommRing A] [Algebra L A] [CommRing P] [Algebra K P]
 [Algebra L P] [IsScalarTower L K P]
 [Algebra.Smooth K P] [Algebra.FiniteType K P]
 (n r:ℕ) (ad:(Mat n A)ˣ) (E:Fin n → L)
 (v:Matrix (Fin n) (Fin r) L) (τ:A →ₐ[L] P)
 (f:Fin r → P) (p₀:P →ₐ[K] K),
 let orb:=fun i => ∑ j,(↑ad⁻¹:Mat n A) i j*algebraMap L A (E j)
 let α:MvPolynomial (Fin n) L →ₐ[L] A:=MvPolynomial.aeval orb
 let lin:MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin r) L:=
   MvPolynomial.aeval (fun i:Fin n => ∑ j:Fin r,(MvPolynomial.C (v i j):MvPolynomial (Fin r) L)*MvPolynomial.X j)
 let I:=RingHom.ker α.toRingHom
 let B:=(MvPolynomial (Fin n) L) ⧸ I
 ∀ [Algebra B A] [IsScalarTower L B A],
 (∀ p:MvPolynomial (Fin n) L,algebraMap B A (Ideal.Quotient.mk I p)=α p) →
 Algebra.Smooth B A →
 (∀ i,τ (orb i)=∑ j,algebraMap L P (v i j)*f j) →
 (letI : Algebra P K:=p₀.toAlgebra
  letI : IsScalarTower K P K:=IsScalarTower.of_algebraMap_eq (fun x => (p₀.commutes x).symm)
  ∀ y:Fin r → K,∃ D:Derivation K P K,∀ j,D (f j)=y j) →
 ∀ h:MvPolynomial (Fin n) L,p₀ (τ (α h))≠0 →
 (∀ p∈I,lin p=0) ∧
 ∀ (C:Type) [CommRing C] [Algebra (MvPolynomial (Fin r) L) C]
 [IsLocalization.Away (lin h) C] [Algebra L C]
 [IsScalarTower L (MvPolynomial (Fin r) L) C],
 ∃ φ:B →ₐ[L] C,
 (∀ p:MvPolynomial (Fin n) L,φ (Ideal.Quotient.mk I p)=algebraMap _ C (lin p)) ∧
 (letI : Algebra B C:=φ.toAlgebra
  letI : IsScalarTower L B C:=IsScalarTower.of_algHom φ
  let R:=TensorProduct B A C
  Algebra.Smooth L R ∧
  (∀ u:R,(∃ ξ:R →ₐ[L] K,ξ u≠0) → ∃ x:R →ₐ[L] L,x u≠0)) ∧
 ∃ (g:A →ₐ[L] L) (x:Fin r → L),
   (∀ i,g (orb i)=∑ j,v i j*x j) ∧ MvPolynomial.eval x (lin h)≠0) := by
  intro Mat L K A P _ _ _ _ _ _ _ _ _ _ _ _ _ n r ad E v τ f p₀ orb α lin I B _ _ hα hs hτ hd h hh
  let ev := MvPolynomial.aeval (R := L) f
  have hinj : Function.Injective ev := by
    let m : MvPolynomial (Fin r) L →ₐ[L] MvPolynomial (Fin r) K :=
      MvPolynomial.mapAlgHom (Algebra.ofId L K)
    have hm : Function.Injective m :=
      MvPolynomial.map_injective (algebraMap L K) (algebraMap L K).injective
    have he : ev = ((MvPolynomial.aeval (R := K) f).restrictScalars L).comp m := by
      ext j
      simp [ev, m]
    rw [he]
    exact (indep K P r f p₀ hd).comp hm
  have hlin : τ.comp α = ev.comp lin := by
    ext i
    simp [α, lin, ev, hτ]
  have hkill (p) (hp : p ∈ I) : lin p = 0 := by
    have hz : α p = 0 := hp
    apply hinj
    rw [← AlgHom.comp_apply, ← hlin, AlgHom.comp_apply, hz, map_zero, map_zero]
  refine ⟨hkill, ?_⟩
  intro C _ _ _ _ _
  let D := MvPolynomial (Fin r) L
  let m := IsScalarTower.toAlgHom L D C
  let φ : B →ₐ[L] C := Ideal.Quotient.liftₐ I (m.comp lin) (by
    intro p hp
    rw [AlgHom.comp_apply, hkill p hp, map_zero])
  have hφ (p) : φ (Ideal.Quotient.mk I p) = algebraMap D C (lin p) := rfl
  refine ⟨φ, hφ, ?_⟩
  let : Algebra B C := φ.toAlgebra
  have : IsScalarTower L B C := IsScalarTower.of_algHom φ
  have : Algebra.Smooth D C := Algebra.Smooth.of_isLocalization_Away (lin h)
  have : Algebra.Smooth L C := Algebra.Smooth.comp L D C
  let a := (p₀.restrictScalars L).comp τ
  let e := (p₀.restrictScalars L).comp ev
  have hrel (p) : a (α p) = e (lin p) := congrArg p₀ (DFunLike.congr_fun hlin p)
  have hu : IsUnit (e (lin h)) := isUnit_iff_ne_zero.mpr (by rw [← hrel]; exact hh)
  let c : C →ₐ[L] K := IsLocalization.Away.liftAlgHom (lin h) (f := e) hu
  have ha (b : B) : a (algebraMap B A b) = c (algebraMap B C b) := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) b
    change a (algebraMap B A (Ideal.Quotient.mk I p)) = c (φ (Ideal.Quotient.mk I p))
    rw [hα, hφ, hrel]
    exact (IsLocalization.Away.lift_eq (S := C) (lin h) (g := e.toRingHom) hu (lin p)).symm
  obtain ⟨hsT, g, y, hy⟩ := compatiblePoint a c ha
  refine ⟨⟨hsT, fun u hx => points u hx⟩, g, ?_⟩
  let t := y.comp m
  let x : Fin r → L := fun j => t (MvPolynomial.X j)
  have htx : t = MvPolynomial.aeval x := MvPolynomial.aeval_unique t
  refine ⟨x, fun i => ?_, ?_⟩
  · have hi := hy (Ideal.Quotient.mk I (MvPolynomial.X i))
    rw [hα] at hi
    change g (α (MvPolynomial.X i)) = y (φ (Ideal.Quotient.mk I (MvPolynomial.X i))) at hi
    rw [hφ] at hi
    change g (α (MvPolynomial.X i)) = t (lin (MvPolynomial.X i)) at hi
    simpa [α, lin, htx, D, MvPolynomial.aeval_X, MvPolynomial.aeval_C] using hi
  · rw [← MvPolynomial.aeval_eq_eval, ← htx]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := C) (lin h)).map y).ne_zero

end OptDesc
