import Conjectures.GeneralizedRamanujan.SmoothJetOrbit

/- EDGE volume II, Appendix A, lines 152 and 202. Square-zero lifts of finite jet frames. -/
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

variable [Fintype k] (k) (I : Ideal R)

theorem frob_kills (h : I ^ 2 = ⊥) {x : R} (hx : x ∈ I) :
    FiniteField.frobeniusAlgHom k R x = 0 := by
  change x ^ Fintype.card k = 0
  have hs : 2 ≤ Fintype.card k := Fintype.one_lt_card
  have ht := Ideal.pow_le_pow_right (I := I) hs (Ideal.pow_mem_pow hx (Fintype.card k))
  rwa [h,Ideal.mem_bot] at ht

def frobLift (h : I ^ 2 = ⊥) : (R ⧸ I) →ₐ[k] R :=
  Ideal.Quotient.liftₐ I (FiniteField.frobeniusAlgHom k R) (fun _ => frob_kills k I h)

variable (H)
theorem tau_lift (h : I ^ 2 = ⊥) (x : Loop k R H) :
    changeBase (frobLift k I h) H (changeBase (Ideal.Quotient.mkₐ k I) H x) = τ k R H x := by
  rw [change_comp]
  rfl

theorem terminal_lift (h : I ^ 2 = ⊥) {d : ℕ} (A : FramedChain (τ k R H) d) :
    A.frame (Fin.last d) =
      changeBase (frobLift k I h) H ((A.baseChange (Ideal.Quotient.mkₐ k I)).frame 0) := by
  rw [A.quasi.2]
  exact (tau_lift (k := k) (I := I) (H := H) h (A.frame 0)).symm


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

variable (k) (I : Ideal R)

theorem disc_square (h : I ^ 2 = ⊥) :
    (RingHom.ker (discMap (Ideal.Quotient.mkₐ k I))) ^ 2 = ⊥ := by
  have hc (x : R⟦X⟧) (hx : x ∈ RingHom.ker (discMap (Ideal.Quotient.mkₐ k I)))
      (n : ℕ) : coeff n x ∈ I := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    have t : PowerSeries.map (Ideal.Quotient.mk I) x = 0 := hx
    rw [← coeff_map,t,map_zero]
  rw [pow_two,eq_bot_iff,Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  ext n
  rw [coeff_mul,map_zero]
  apply Finset.sum_eq_zero
  intro p _
  have t := Ideal.mul_mem_mul (hc x hx p.1) (hc y hy p.2)
  rwa [← pow_two,h,Ideal.mem_bot] at t

variable (H) [Algebra.FormallySmooth k⟦X⟧ H]
theorem positive_lift (h : I ^ 2 = ⊥) :
    Function.Surjective (positiveBase (H := H) (Ideal.Quotient.mkₐ k I)) := by
  let g := discMap (Ideal.Quotient.mkₐ k I)
  have hg : Function.Surjective g :=
    PowerSeries.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hn : IsNilpotent (RingHom.ker g) := ⟨2,disc_square k I h⟩
  intro z
  refine ⟨WithConv.toConv (Algebra.FormallySmooth.liftOfSurjective z.ofConv g hg hn),?_⟩
  apply WithConv.ext
  apply AlgHom.ext
  exact Algebra.FormallySmooth.liftOfSurjective_apply z.ofConv g hg hn

theorem jet_square_lift (h : I ^ 2 = ⊥) {m : ℕ} (hm : 0 < m) :
    Function.Surjective (jetPointBase (H := H) (Ideal.Quotient.mkₐ k I) m) := by
  intro z
  obtain ⟨u,rfl⟩ := jet_surjective hm z
  obtain ⟨v,rfl⟩ := positive_lift (k := k) (H := H) (I := I) h u
  exact ⟨jetReduction k H R m v,jetPointBase_reduce _ m v⟩


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

variable (k H) (I : Ideal R)

abbrev jetSpecialization (m : ℕ) :=
  jetPointBase (H := H) (Ideal.Quotient.mkₐ k I) m

variable {k H I} {m : ℕ}

abbrev frameFiber (z : JetPoint k H (R ⧸ I) m) :=
  {x : JetPoint k H R m // jetSpecialization k H I m x = z}

namespace frameFiber
variable {z : JetPoint k H (R ⧸ I) m}

instance : MulAction (jetSpecialization k H I m).ker (frameFiber (I := I) z) where
  smul u x := ⟨u.val * x.val, by rw [map_mul,MonoidHom.mem_ker.mp u.property,one_mul,x.property]⟩
  one_smul x := Subtype.ext (one_mul x.val)
  mul_smul u v x := Subtype.ext (mul_assoc u.val v.val x.val)

def difference (x y : frameFiber (I := I) z) : (jetSpecialization k H I m).ker :=
  ⟨y.val * x.val⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,y.property,x.property,mul_inv_cancel]⟩

theorem simply_transitive (x y : frameFiber (I := I) z) :
    ∃! u : (jetSpecialization k H I m).ker, u • x = y := by
  refine ⟨difference x y,Subtype.ext (inv_mul_cancel_right y.val x.val),?_⟩
  intro v hv
  apply Subtype.ext
  have e : v.val * x.val = y.val := congrArg Subtype.val hv
  change v.val = y.val * x.val⁻¹
  rw [← e,mul_inv_cancel_right]

theorem torsor [Algebra.FormallySmooth k⟦X⟧ H] (h : I ^ 2 = ⊥) (hm : 0 < m)
    (a : JetPoint k H (R ⧸ I) m) :
    Nonempty (frameFiber (I := I) a) ∧ ∀ x y : frameFiber (I := I) a,
      ∃! u : (jetSpecialization k H I m).ker, u • x = y := by
  obtain ⟨v,hv⟩ := jet_square_lift (k := k) (I := I) (H := H) h hm a
  exact ⟨⟨⟨v,hv⟩⟩,simply_transitive⟩


end frameFiber
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

variable (k) (I : Ideal R) (m : ℕ)

abbrev jetKernel := RingHom.ker (jetMap (Ideal.Quotient.mkₐ k I) m)

theorem jet_kernel_coeff (a : R⟦X⟧) :
    Ideal.Quotient.mk (jetIdeal R m) a ∈ jetKernel k I m ↔
      ∀ j : ℕ, j < m → coeff j a ∈ I := by
  change Ideal.Quotient.mk (jetIdeal (R ⧸ I) m) (PowerSeries.map (Ideal.Quotient.mk I) a) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,jetIdeal,Ideal.mem_span_singleton,X_pow_dvd_iff]
  simp only [coeff_map,Ideal.Quotient.eq_zero_iff_mem]

theorem jet_kernel_square (h : I ^ 2 = ⊥) : (jetKernel k I m) ^ 2 = ⊥ := by
  rw [pow_two,eq_bot_iff,Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [jet_kernel_coeff] at hx hy
  rw [Ideal.mem_bot,← map_mul,Ideal.Quotient.eq_zero_iff_mem,jetIdeal,
    Ideal.mem_span_singleton,X_pow_dvd_iff]
  intro j hj
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have ht : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have t := Ideal.mul_mem_mul (hx p.1 (by omega)) (hy p.2 (by omega))
  rwa [← pow_two,h,Ideal.mem_bot] at t


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open WithConv
variable {O A B C : Type} [CommRing O] [CommRing A] [CommRing B] [CommRing C]
  [HopfAlgebra O A] [Algebra O B] [Algebra O C]

theorem comp_ker_eq (g : B →ₐ[O] C) (x y : A →ₐ[O] B) :
    (Ideal.Quotient.mkₐ O (RingHom.ker g)).comp x =
    (Ideal.Quotient.mkₐ O (RingHom.ker g)).comp y ↔ g.comp x = g.comp y := by
  have h (a : A) : Ideal.Quotient.mk (RingHom.ker g) (x a) =
      Ideal.Quotient.mk (RingHom.ker g) (y a) ↔ g (x a) = g (y a) := by
    rw [Ideal.Quotient.eq,RingHom.mem_ker,map_sub,sub_eq_zero]
  constructor
  · intro t
    exact AlgHom.ext fun a => (h a).mp (DFunLike.congr_fun t a)
  · intro t
    exact AlgHom.ext fun a => (h a).mpr (DFunLike.congr_fun t a)

def kernelLifts (g : B →ₐ[O] C) :
    ↥(extend A g).ker ≃ {f : A →ₐ[O] B //
      (Ideal.Quotient.mkₐ O (RingHom.ker g)).comp f =
      (Ideal.Quotient.mkₐ O (RingHom.ker g)).comp (1 : Points O A B).ofConv} where
  toFun u := ⟨u.val.ofConv,by
    rw [comp_ker_eq]
    exact congrArg WithConv.ofConv ((MonoidHom.mem_ker.mp u.property).trans (map_one (extend A g)).symm)⟩
  invFun v := ⟨toConv v.val,by
    rw [MonoidHom.mem_ker,← map_one (extend A g)]
    exact WithConv.ext ((comp_ker_eq _ _ _).mp v.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def tangentEquiv (g : B →ₐ[O] C) (h : (RingHom.ker g)^2 = ⊥) :
    letI := (1 : Points O A B).ofConv.toRingHom.toAlgebra
    ↥(extend A g).ker ≃ Derivation O A (RingHom.ker g) := by
  letI := (1 : Points O A B).ofConv.toRingHom.toAlgebra
  exact (kernelLifts g).trans (derivationToSquareZeroEquivLift (R := O) (A := A) _ h).symm


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

variable (k H) (I : Ideal R) (m : ℕ)

abbrev JetTangent :=
  letI := (1 : JetPoint k H R m).ofConv.toRingHom.toAlgebra
  Derivation k⟦X⟧ H (jetKernel k I m)

variable {k H I m}

def frameFiber.coord (h : I ^ 2 = ⊥) {a : JetPoint k H (R ⧸ I) m}
    (x : frameFiber (I := I) a) : frameFiber (I := I) a ≃ JetTangent k H I m :=
  let e : frameFiber (I := I) a ≃ ↥(jetSpecialization k H I m).ker :=
    { toFun := difference x
      invFun := fun u => u • x
      left_inv := fun y => Subtype.ext (inv_mul_cancel_right y.val x.val)
      right_inv := fun u => Subtype.ext (mul_inv_cancel_right u.val x.val) }
  e.trans (tangentEquiv (A := H) _ (jet_kernel_square k I m h))

theorem frameFiber.coordinates [Algebra.FormallySmooth k⟦X⟧ H]
    (h : I ^ 2 = ⊥) (hm : 0 < m) (a : JetPoint k H (R ⧸ I) m) :
    Nonempty (frameFiber (I := I) a ≃ JetTangent k H I m) := by
  obtain ⟨x⟩ := (torsor (I := I) h hm a).1
  exact ⟨coord h x⟩


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]


variable (R) (m : ℕ)

def jetSeries (a : Fin m → R) : R⟦X⟧ :=
  PowerSeries.mk (fun i => if hi : i < m then a ⟨i,hi⟩ else 0)

theorem jetSeries_coeff (a : Fin m → R) (j : Fin m) : coeff j.val (jetSeries R m a) = a j := by
  simp [jetSeries,j.isLt]

def jetFrom : (Fin m → R) →ₗ[R] JetRing R m where
  toFun a := Ideal.Quotient.mk (jetIdeal R m) (jetSeries R m a)
  map_add' a b := by
    rw [← map_add]
    congr 1
    ext i
    by_cases hi : i < m <;> simp [jetSeries,hi]
  map_smul' c a := by
    change Ideal.Quotient.mkₐ R (jetIdeal R m) (jetSeries R m (c • a)) =
      c • Ideal.Quotient.mkₐ R (jetIdeal R m) (jetSeries R m a)
    rw [← map_smul]
    congr 1
    ext i
    by_cases hi : i < m <;> simp [jetSeries,hi]

theorem jetFrom_bijective : Function.Bijective (jetFrom R m) := by
  constructor
  · intro a b h
    have t := (Ideal.Quotient.eq (I := jetIdeal R m)).mp
      (show Ideal.Quotient.mk _ (jetSeries R m a) = Ideal.Quotient.mk _ (jetSeries R m b) from h)
    rw [jetIdeal,Ideal.mem_span_singleton,X_pow_dvd_iff] at t
    funext i
    have s := t i.val i.isLt
    rwa [map_sub,jetSeries_coeff,jetSeries_coeff,sub_eq_zero] at s
  · intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨fun j => coeff j.val a,?_⟩
    apply (Ideal.Quotient.eq (I := jetIdeal R m)).mpr
    rw [jetIdeal,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro i hi
    simp [jetSeries,hi]

def jetCoefficients : JetRing R m ≃ₗ[R] (Fin m → R) :=
  (LinearEquiv.ofBijective (jetFrom R m) (jetFrom_bijective R m)).symm


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

variable (k) (I : Ideal R) (m : ℕ)

theorem jetCoefficients_mk (a : R⟦X⟧) :
    jetCoefficients R m (Ideal.Quotient.mk (jetIdeal R m) a) =
      fun j => coeff j.val a := by
  apply (jetCoefficients R m).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  symm
  apply (Ideal.Quotient.eq (I := jetIdeal R m)).mpr
  rw [jetIdeal,Ideal.mem_span_singleton,X_pow_dvd_iff]
  intro i hi
  simp [jetSeries,hi]

theorem jetCoefficients_mem (x : JetRing R m) :
    x ∈ jetKernel k I m ↔ ∀ j, jetCoefficients R m x j ∈ I := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [jetCoefficients_mk,jet_kernel_coeff]
  exact ⟨fun h j => h _ j.isLt,fun h j hj => h ⟨j,hj⟩⟩

def kernelCoefficients : ↥(jetKernel k I m) ≃ₗ[R] (Fin m → ↥I) where
  toFun x j := ⟨jetCoefficients R m x.val j,(jetCoefficients_mem k I m _).mp x.property j⟩
  invFun a := ⟨(jetCoefficients R m).symm (fun j => (a j).val),by
    rw [jetCoefficients_mem,LinearEquiv.apply_symm_apply]
    exact fun j => (a j).property⟩
  left_inv x := Subtype.ext ((jetCoefficients R m).symm_apply_apply x.val)
  right_inv a := funext fun j => Subtype.ext
    (congrFun ((jetCoefficients R m).apply_symm_apply (fun j => (a j).val)) j)
  map_add' x y := by
    funext j
    apply Subtype.ext
    exact congrFun (map_add (jetCoefficients R m) x.val y.val) j
  map_smul' c x := by
    funext j
    apply Subtype.ext
    exact congrFun (map_smul (jetCoefficients R m) c x.val) j


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]


open scoped TensorProduct
variable (k H R) (m : ℕ)

abbrev jetCotangent :=
  letI := (1 : JetPoint k H R m).ofConv.toRingHom.toAlgebra
  JetRing R m ⊗[H] KaehlerDifferential k⟦X⟧ H

variable {k H R m} {l : ℕ} (I : Ideal R)

def tangentCoordinates
    (b : Module.Basis (Fin l) (JetRing R m) (jetCotangent k H R m)) :
    JetTangent k H I m ≃ (Fin l → Fin m → ↥I) := by
  letI := (1 : JetPoint k H R m).ofConv.toRingHom.toAlgebra
  let e : JetTangent k H I m ≃ (KaehlerDifferential k⟦X⟧ H →ₗ[H] ↥(jetKernel k I m)) :=
    (KaehlerDifferential.linearMapEquivDerivation k⟦X⟧ H).symm.toEquiv
  let f : (KaehlerDifferential k⟦X⟧ H →ₗ[H] ↥(jetKernel k I m)) ≃
      (jetCotangent k H R m →ₗ[JetRing R m] ↥(jetKernel k I m)) :=
    (LinearMap.liftBaseChangeEquiv (JetRing R m)).toEquiv
  exact ((e.trans f).trans (b.constr (JetRing R m)).symm.toEquiv).trans
    (Equiv.arrowCongr (Equiv.refl _) (kernelCoefficients k I m).toEquiv)

theorem frame_coordinates [Algebra.FormallySmooth k⟦X⟧ H]
    (h : I ^ 2 = ⊥) (hm : 0 < m) (a : JetPoint k H (R ⧸ I) m)
    (b : Module.Basis (Fin l) (JetRing R m) (jetCotangent k H R m)) :
    Nonempty (frameFiber (I := I) a ≃ (Fin l → Fin m → ↥I)) := by
  obtain ⟨e⟩ := frameFiber.coordinates (I := I) h hm a
  exact ⟨e.trans (tangentCoordinates I b)⟩


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

open scoped TensorProduct
variable (k H)

abbrev identityCotangent :=
  letI := (Bialgebra.counitAlgHom k⟦X⟧ H).toRingHom.toAlgebra
  k⟦X⟧ ⊗[H] KaehlerDifferential k⟦X⟧ H

theorem identity_basis [Algebra.Smooth k⟦X⟧ H] :
    ∃ l : ℕ, Nonempty (Module.Basis (Fin l) k⟦X⟧ (identityCotangent k H)) := by
  let _ := (Bialgebra.counitAlgHom k⟦X⟧ H).toRingHom.toAlgebra
  let hfin : Module.Finite k⟦X⟧ (identityCotangent k H) := inferInstance
  let hflat : Module.Flat k⟦X⟧ (identityCotangent k H) := inferInstance
  let hfree : Module.Free k⟦X⟧ (identityCotangent k H) := Module.free_of_flat_of_isLocalRing
  exact ⟨_,⟨Module.finBasis k⟦X⟧ (identityCotangent k H)⟩⟩



def jetBasis (R : Type) [CommRing R] [Algebra k R] (m : ℕ) {l : ℕ}
    (b : Module.Basis (Fin l) k⟦X⟧ (identityCotangent k H)) :
    Module.Basis (Fin l) (JetRing R m) (jetCotangent k H R m) := by
  letI := (Bialgebra.counitAlgHom k⟦X⟧ H).toRingHom.toAlgebra
  letI := (1 : JetPoint k H R m).ofConv.toRingHom.toAlgebra
  let _ : IsScalarTower H k⟦X⟧ (JetRing R m) := IsScalarTower.of_algebraMap_eq (R := H) (S := k⟦X⟧) (A := JetRing R m) fun _ => rfl
  exact (b.baseChange (JetRing R m)).map
    (TensorProduct.AlgebraTensorModule.cancelBaseChange H k⟦X⟧ (JetRing R m)
      (JetRing R m) (KaehlerDifferential k⟦X⟧ H))


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

variable (k H) [Algebra.Smooth k⟦X⟧ H]

theorem uniform_frame_coordinates :
    ∃ l : ℕ, Nonempty (Module.Basis (Fin l) k⟦X⟧ (identityCotangent k H)) ∧
    ∀ (R : Type) [CommRing R] [Algebra k R] (I : Ideal R), I ^ 2 = ⊥ →
      ∀ m : ℕ, 0 < m → ∀ a : JetPoint k H (R ⧸ I) m,
        Nonempty (frameFiber (I := I) a ≃ (Fin l → Fin m → ↥I)) := by
  obtain ⟨l,⟨b⟩⟩ := identity_basis k H
  refine ⟨l,⟨b⟩,?_⟩
  intro R _ _ I h m hm a
  exact frame_coordinates I h hm a (jetBasis k H R m b)


end
end ResearchSupport.Defs.Ramanujan.C3.Disc

open ResearchSupport.Defs.Ramanujan.C3.Disc

theorem Conjectures.GeneralizedRamanujan.JetFrameCoordinates :
  (by
  classical
  exact ∀ (k H : Type) [Field k] [Fintype k] [CommRing H] [HopfAlgebra (PowerSeries k) H] [Algebra.Smooth (PowerSeries k) H], let V := (letI := (Bialgebra.counitAlgHom (PowerSeries k) H).toRingHom.toAlgebra; TensorProduct H (PowerSeries k) (KaehlerDifferential (PowerSeries k) H)); ∃ l : ℕ, Nonempty (Module.Basis (Fin l) (PowerSeries k) V) ∧ ∀ (R : Type) [CommRing R] [Algebra k R] (I : Ideal R), I ^ 2 = ⊥ → ∀ m : ℕ, 0 < m → ∀ a : ResearchSupport.Defs.Ramanujan.C3.Disc.JetPoint k H (R ⧸ I) m, Nonempty ({x : ResearchSupport.Defs.Ramanujan.C3.Disc.JetPoint k H R m // ResearchSupport.Defs.Ramanujan.C3.Disc.jetPointBase (Ideal.Quotient.mkₐ k I) m x = a} ≃ (Fin l → Fin m → ↥I))) := by
  classical
  intro k H _ _ _ _ _
  exact uniform_frame_coordinates k H
