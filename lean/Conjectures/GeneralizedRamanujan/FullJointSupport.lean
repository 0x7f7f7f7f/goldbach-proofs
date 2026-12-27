import Conjectures.GeneralizedRamanujan.GlobalLabelCharacter

/- EDGE volume II, Appendix A, line 452. Full joint spectrum before Galois realization. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {Γ U : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup U] [Module ℂ U]
  {G J : Subgroup Aˣ} {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (T : ExcursionWord Γ G J → Module.End ℂ U)

def operatorTest (h : J ≤ G) {n : ℕ} (g : Fin n → Γ) (f : invariantTuples G J n) :
    wordAlgebra T := wordGenerator T (wordOfTest h f g)

structure OperatorRelations (h : J ≤ G) (ι : PadicAlgCl ℓ ≃+* ℂ) : Prop where
  representative : ∀ i : ExcursionWord Γ G J, operatorTest T h i.legs i.asTest = wordGenerator T i
  constants : ∀ {n} (x : Fin n → Γ) (z : ℂ), operatorTest T h x (algebraMap ℂ _ z) =
    algebraMap ℂ _ z
  additive : ∀ {n} (x : Fin n → Γ) f g,
    operatorTest T h x (f+g) = operatorTest T h x f + operatorTest T h x g
  multiplicative : ∀ {n} (x : Fin n → Γ) f g,
    operatorTest T h x (f*g) = operatorTest T h x f * operatorTest T h x g
  substitution : ∀ {n m} (s : Fin m → LegExpr n) (x : Fin n → Γ) f,
    operatorTest T h x (LegExpr.pull G J s f) = operatorTest T h (LegExpr.applyTo s x) f
  continuous : ∀ {n} (f : invariantTuples G J n) (l : Module.Dual ℂ (wordAlgebra T)),
    Continuous fun x => ι.symm (l (operatorTest T h x f))

variable {T} {h : J ≤ G}

def OperatorRelations.evaluate (r : OperatorRelations T h ι) {n : ℕ} (x : Fin n → Γ) :
    invariantTuples G J n →ₐ[ℂ] wordAlgebra T where
  toFun := operatorTest T h x
  map_zero' := by simpa using r.constants x 0
  map_one' := by simpa using r.constants x 1
  map_add' := r.additive x
  map_mul' := r.multiplicative x
  commutes' := r.constants x

def OperatorRelations.values (r : OperatorRelations T h ι) (χ : wordAlgebra T →ₐ[ℂ] ℂ) :
    ExcursionValues G J Γ ℓ ι where
  value _ x := χ.comp (r.evaluate x)
  substitution s x f := congrArg χ (r.substitution s x f)
  continuous _ f := r.continuous f χ.toLinearMap

theorem OperatorRelations.read (r : OperatorRelations T h ι) (χ : wordAlgebra T →ₐ[ℂ] ℂ)
    (i : ExcursionWord Γ G J) :
    (r.values χ).readWord i = χ (wordGenerator T i) := congrArg χ (r.representative i)


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {Γ U : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup U] [Module ℂ U]
  {G J : Subgroup Aˣ} {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (T : ExcursionWord Γ G J → Module.End ℂ U)

variable {T} {h : J ≤ G}

theorem OperatorRelations.values_injective (r : OperatorRelations T h ι) :
    Function.Injective r.values := by
  intro χ ψ e
  apply word_character_unique T
  intro i
  rw [← r.read,← r.read,e]

theorem OperatorRelations.joint_projection [Module.Finite ℂ U] (r : OperatorRelations T h ι)
    (hc : ∀ i j, Commute (T i) (T j))
    (c : ExcursionWord Γ G J → ℂ) (P : Module.End ℂ U) (hp : JointProjection T c P)
    (x : U) (hx : P x ≠ 0) :
    ∃! χ : wordAlgebra T →ₐ[ℂ] ℂ, (r.values χ).readWord = c := by
  obtain ⟨χ,hχ,hu⟩ := joint_character T c hc _ (hp.1 x) hx
  refine ⟨χ,funext fun i => (r.read χ i).trans (hχ i),?_⟩
  intro ψ hψ
  exact hu ψ fun i => (r.read ψ i).symm.trans (congrFun hψ i)

theorem OperatorRelations.occurrence [Module.Finite ℂ U] (r : OperatorRelations T h ι)
    (hc : ∀ i j, Commute (T i) (T j))
    {M : Type} [AddCommGroup M] [Module ℂ M] (j : M →ₗ[ℂ] U) (σ : Γ →* G) :
    OccursOnFullSum T j σ ↔ Function.Injective j ∧
      ∃ χ : wordAlgebra T →ₐ[ℂ] ℂ, (r.values χ).readWord = jointValue σ ∧
        ∃ P, JointProjection T (r.values χ).readWord P ∧ ∃ x, P (j x) ≠ 0 := by
  constructor
  · rintro ⟨_,hj,P,hp,x,hx⟩
    obtain ⟨χ,hχ,_⟩ := r.joint_projection hc _ P hp (j x) hx
    exact ⟨hj,χ,hχ,P,by rw [hχ]; exact hp,x,hx⟩
  · rintro ⟨hj,χ,hχ,P,hp,x,hx⟩
    rw [hχ] at hp
    exact ⟨jointSpan T hc,hj,P,hp,x,hx⟩


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {Γ U : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup U] [Module ℂ U]
  {G J : Subgroup Aˣ} {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (T : ExcursionWord Γ G J → Module.End ℂ U)

variable {T} {h : J ≤ G}

theorem OperatorRelations.commute (r : OperatorRelations T h ι)
    (i j : ExcursionWord Γ G J) : Commute (T i) (T j) := by
  let x := Fin.append i.legs j.legs
  let l : Fin i.arity → LegExpr (i.arity + j.arity) :=
    fun a => .slot (Fin.castAdd j.arity a)
  let b : Fin j.arity → LegExpr (i.arity + j.arity) :=
    fun a => .slot (Fin.natAdd i.arity a)
  have hl : LegExpr.applyTo l x = i.legs := by
    funext a
    exact Fin.append_left _ _ _
  have hb : LegExpr.applyTo b x = j.legs := by
    funext a
    exact Fin.append_right _ _ _
  have e := congrArg (operatorTest T h x)
    (mul_comm (LegExpr.pull G J l i.asTest) (LegExpr.pull G J b j.asTest))
  rw [r.multiplicative,r.multiplicative,r.substitution,r.substitution,hl,hb,
    r.representative,r.representative] at e
  exact congrArg Subtype.val e


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  {B : DualFrame (absoluteGaloisGroup F) V}

variable {U M : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup M] [Module ℂ M]
    (T : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ U)
    (j : M →ₗ[ℂ] U) (s : GlobalLabel F ℓ ι B)

variable [Module.Finite ℂ V]
theorem label_occurrence (r : OperatorRelations T B.sub ι) :
    CompatibleAtLevel T j s ↔ Function.Injective j ∧
      ∃ χ : wordAlgebra T →ₐ[ℂ] ℂ, r.values χ = s.values ∧
        ∃ P, JointProjection T (r.values χ).readWord P ∧ ∃ x, P (j x) ≠ 0 := by
  rw [CompatibleAtLevel,r.occurrence r.commute]
  constructor
  · rintro ⟨hj,χ,hχ,hp⟩
    exact ⟨hj,χ,ExcursionValues.read_injective B.sub hχ,hp⟩
  · rintro ⟨hj,χ,hχ,hp⟩
    exact ⟨hj,χ,congrArg ExcursionValues.readWord hχ,hp⟩


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)


variable (c : ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ)

def InBundleSpectrum (K : BundleLevel G.group.adelic) : Prop :=
  ∃ P, JointProjection (T K) c P ∧ ∃ x,
    P (embedCusp k I J Λ K.group hr hc hu hz K.op x) ≠ 0

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) {K : Subgroup G.group.adelic}
  [IsTopologicalGroup G.group.adelic]


variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker) (ho : IsOpen (K : Set G.group.adelic))

variable {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (T : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ (CuspidalBundle k I J Λ K))
  (c : ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ)

theorem spectral_copy
    (hk : IsCompact (K : Set G.group.adelic)) (hπ : SmoothAdmissibleUnitary π) (hs : SpannedByJoint T)
    (P : Module.End ℂ (CuspidalBundle k I J Λ K)) (hp : JointProjection T c P)
    (hx : ∃ x, P (embedCusp k I J Λ K hr hc hu hz ho x) ≠ 0)
    (hecke : ∀ (d : ℕ) (t : Fin d → G.group.adelic) (_ : StableCosets t K),
      ∃ S : Module.End ℂ (CuspidalBundle k I J Λ K), (∀ i, Commute S (T i)) ∧
        ∀ x i g, (S x i).val g = ∑ j, (x i).val (g*t j)) :
    Function.Injective (P.comp (embedCusp k I J Λ K hr hc hu hz ho)) := by
  apply (Conjectures.GeneralizedRamanujan.ProjectedHeckeCopy _ _ _ _ _ _ ho hk hπ _ T c P hs hp hx ?_).1
  intro d t ht
  obtain ⟨S,hS,he⟩ := hecke d t ht
  refine ⟨S,hS,fun x => ?_⟩
  funext i
  apply Subtype.ext
  funext g
  rw [he]
  exact embedCusp_hecke k I J Λ K hr hc hu hz ho ht x i g


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)


variable (c : ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ)
  (hf : BundleFinite k I J Λ) (hπ : SmoothAdmissibleUnitary π)
  (comm : ∀ K i j, Commute (T K i) (T K j))
  (compat : BundleCompatible k I J Λ T) (hecke : BundleHecke k I J Λ T)
  (K L : BundleLevel G.group.adelic)

include hf comm compat in
theorem spectrum_finer (h : L.group ≤ K.group)
    (ho : InBundleSpectrum k I J Λ hr hc hu hz T c K) :
    InBundleSpectrum k I J Λ hr hc hu hz T c L := by
  let _ := hf K
  let _ := hf L
  obtain ⟨P,hp,x,hx⟩ := ho
  obtain ⟨Q,hq,_⟩ := jointProject (T L) (comm L) c
  refine ⟨Q,hq,refineFixed h π x,?_⟩
  rw [← refine_neutral k I J Λ h K.compact L.op hr hc hu hz K.op x,
    transport_project _ (compat K L h) (jointSpan (T K) (comm K)) hp hq]
  intro z
  exact hx (refine_injective k I J Λ h K.compact L.op (z.trans (map_zero _).symm))


include hf hπ comm hecke in
theorem spectrum_injective
    (ho : InBundleSpectrum k I J Λ hr hc hu hz T c L) :
    ∃ Q, JointProjection (T L) c Q ∧
      Function.Injective (Q.comp (embedCusp k I J Λ L.group hr hc hu hz L.op)) := by
  let _ := hf L
  obtain ⟨Q,hq,hy⟩ := ho
  exact ⟨Q,hq,spectral_copy k I J Λ hr hc hu hz L.op (T L) c L.compact hπ
    (jointSpan _ (comm L)) Q hq hy (hecke L)⟩

theorem project_nonzero {A D M : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup M] [Module ℂ M]
    (f : A →ₗ[ℂ] D) (j : M →ₗ[ℂ] D) (P : Module.End ℂ A) (Q : Module.End ℂ D)
    (inj : Function.Injective (Q.comp j)) (x : A) (y : M) (hy : y ≠ 0)
    (h : f x = j y) (eq : Q (f x) = f (P x)) : P x ≠ 0 := by
  intro z
  apply hy
  apply inj
  rw [map_zero,LinearMap.comp_apply,← h,eq,z,map_zero]

include hf hπ comm compat hecke in
theorem spectrum_coarser (h : L.group ≤ K.group)
    (ho : InBundleSpectrum k I J Λ hr hc hu hz T c L)
    (x : fixedSpace π K.group) (hx : x ≠ 0)
    (P : Module.End ℂ (CuspidalBundle k I J Λ K.group)) (hp : JointProjection (T K) c P) :
    P (embedCusp k I J Λ K.group hr hc hu hz K.op x) ≠ 0 := by
  let _ := hf K
  obtain ⟨Q,hq,inj⟩ := spectrum_injective k I J Λ hr hc hu hz T c hf hπ comm hecke L ho
  have hy : refineFixed h π x ≠ 0 :=
    fun he => hx (Subtype.ext (congrArg (fun y : fixedSpace π L.group => y.val) he))
  exact project_nonzero (refineBundle k I J Λ h K.compact L.op) _ P Q inj _
    (refineFixed h π x) hy (refine_neutral k I J Λ h K.compact L.op hr hc hu hz K.op x)
    (transport_project _ (compat K L h) (jointSpan (T K) (comm K)) hp hq _)



end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)


variable (c : ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ)
  (hf : BundleFinite k I J Λ) (hπ : SmoothAdmissibleUnitary π)
  (comm : ∀ K i j, Commute (T K i) (T K j))
  (compat : BundleCompatible k I J Λ T) (hecke : BundleHecke k I J Λ T)
  (K L : BundleLevel G.group.adelic)

def OccurringValues (E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι) : Prop :=
  ∃ D, InBundleSpectrum k I J Λ hr hc hu hz T E.readWord D

include hf hπ comm compat hecke in
theorem spectrum_test (x : fixedSpace π K.group) (hx : x ≠ 0)
    (P : Module.End ℂ (CuspidalBundle k I J Λ K.group)) (hp : JointProjection (T K) c P) :
    (∃ D, InBundleSpectrum k I J Λ hr hc hu hz T c D) ↔
      P (embedCusp k I J Λ K.group hr hc hu hz K.op x) ≠ 0 := by
  constructor
  · rintro ⟨D,hd⟩
    let R := D.common K
    have a := spectrum_finer k I J Λ hr hc hu hz T c hf comm compat D R inf_le_left hd
    exact spectrum_coarser k I J Λ hr hc hu hz T c hf hπ comm compat hecke K R
      inf_le_right a x hx P hp
  · exact fun h => ⟨K,P,hp,x,h⟩

include hf hπ comm compat hecke in
theorem finite_occurring (x : fixedSpace π K.group) (hx : x ≠ 0)
    (ι : PadicAlgCl ℓ ≃+* ℂ) :
    Set.Finite {E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι |
      OccurringValues k I J Λ hr hc hu hz T E} := by
  let _ := hf K
  choose P hP using fun v => (jointProject (T K) (comm K) v).exists
  apply ((finite_spectrum (T K) P hP (jointSpan _ (comm K))
      (embedCusp k I J Λ K.group hr hc hu hz K.op x)).preimage
      (ExcursionValues.read_injective B.sub).injOn).subset
  intro E ho
  exact (spectrum_test k I J Λ hr hc hu hz T E.readWord hf hπ comm compat hecke K x hx
    _ (hP _)).mp ho


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)


variable (hf : BundleFinite k I J Λ)
    (r : ∀ D, OperatorRelations (T D) B.sub ι)
    (hπ : SmoothAdmissibleUnitary π) (hg : GloballyGeneric G k π e)

include hf r hπ hg in
theorem generic_occurring (K : BundleLevel G.group.adelic) :
    ∃ E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι,
      OccurringValues k I J Λ hr hc hu hz T E := by
  obtain ⟨D,x,N,a,χ,_,_,_,_,f,c,P,_,hp,hy⟩ :=
    generic_component k I J Λ K hr hc hu hz T hf (fun L => (r L).commute) hπ hg
  let _ := hf D
  let y := embedCusp k I J Λ D.group hr hc hu hz D.op x
  have hn : P y ≠ 0 := fun h => hy.1 (show f (P y) = 0 by rw [h,map_zero])
  obtain ⟨φ,hφ,_⟩ := (r D).joint_projection (r D).commute c P hp y hn
  exact ⟨(r D).values φ,D,P,by rw [hφ]; exact hp,x,hn⟩

include hf r hπ hg in
theorem generic_finite_nonempty (K : BundleLevel G.group.adelic)
    (compat : BundleCompatible k I J Λ T) (hecke : BundleHecke k I J Λ T) :
    let S := {E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι |
      OccurringValues k I J Λ hr hc hu hz T E}
    S.Finite ∧ S.Nonempty := by
  have hn := generic_occurring k I J Λ hr hc hu hz T hf r hπ hg K
  refine ⟨?_,hn⟩
  obtain ⟨E,D,P,_,x,hx⟩ := hn
  have hx' : x ≠ 0 := fun h => hx (by rw [h,map_zero,map_zero])
  exact finite_occurring k I J Λ hr hc hu hz T hf hπ (fun L => (r L).commute) compat hecke D x hx' ι


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)


theorem label_values_appear (hf : BundleFinite k I J Λ)
    (comm : ∀ K i j, Commute (T K i) (T K j))
    (hi : SmoothIrreducible π) (hne : e ≠ 0) (s : GlobalLabel F ℓ ι B) :
    AppearsSomewhere k I J Λ hr hc hu hz T s ↔
      OccurringValues k I J Λ hr hc hu hz T s.values := by
  constructor
  · rintro ⟨D,_,_,_,_,P,hp,x,hx⟩
    exact ⟨D,P,hp,x,hx⟩
  · rintro ⟨D,P,hp,x,hx⟩
    let _ := hf D
    exact ⟨D,D.compact,hf D,jointSpan _ (comm D),
      embedCusp_injective k I J Λ D.group hr hc hu hz D.op hi hne,P,hp,x,hx⟩


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)


variable (c : ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ)
  (hf : BundleFinite k I J Λ) (hπ : SmoothAdmissibleUnitary π)
  (comm : ∀ K i j, Commute (T K i) (T K j))
  (compat : BundleCompatible k I J Λ T) (hecke : BundleHecke k I J Λ T)
  (K L : BundleLevel G.group.adelic)

def fullJointSupport : Set (ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ) :=
  {v | ∃ D, InBundleSpectrum k I J Λ hr hc hu hz T v D}

include hf hπ comm compat hecke in
theorem full_support_finite (hg : GloballyGeneric G k π e) :
    ∀ K : BundleLevel G.group.adelic,
    let S := fullJointSupport k I J Λ hr hc hu hz T
    S.Finite ∧ S.Nonempty ∧ ∃ D : BundleLevel G.group.adelic,
      D.group ≤ K.group ∧ ∃ x : fixedSpace π D.group, x ≠ 0 := by
  intro H
  obtain ⟨D,x,N,a,χ,hd,_,_,_,f,v,P,_,hp,hy⟩ :=
    generic_component k I J Λ H hr hc hu hz T hf comm hπ hg
  have hn : P (embedCusp k I J Λ D.group hr hc hu hz D.op x) ≠ 0 := by
    intro h
    exact hy.1 (by rw [h,map_zero])
  have hx : x ≠ 0 := fun h => hn (by rw [h,map_zero,map_zero])
  refine ⟨?_,⟨v,D,P,hp,x,hn⟩,D,hd,x,hx⟩
  let _ := hf D
  choose Q hQ using fun u => (jointProject (T D) (comm D) u).exists
  apply (finite_spectrum (T D) Q hQ (jointSpan _ (comm D))
      (embedCusp k I J Λ D.group hr hc hu hz D.op x)).subset
  intro u hu'
  exact (spectrum_test k I J Λ hr hc hu hz T u hf hπ comm compat hecke D x hx
    _ (hQ _)).mp hu'


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)


variable (c : ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ)
  (hf : BundleFinite k I J Λ) (hπ : SmoothAdmissibleUnitary π)
  (comm : ∀ K i j, Commute (T K i) (T K j))
  (compat : BundleCompatible k I J Λ T) (hecke : BundleHecke k I J Λ T)
  (K L : BundleLevel G.group.adelic)

def DetectsJointSupport (S : Set (ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ)) : Prop :=
  ∀ (D : BundleLevel G.group.adelic) (x : fixedSpace π D.group), x ≠ 0 →
    ∀ v (P : Module.End ℂ (CuspidalBundle k I J Λ D.group)), JointProjection (T D) v P →
      (v ∈ S ↔ P (embedCusp k I J Λ D.group hr hc hu hz D.op x) ≠ 0)

include hf hπ comm compat hecke in
theorem unique_support (hg : GloballyGeneric G k π e) (H : BundleLevel G.group.adelic) :
    ∃! S : Set (ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ),
      S.Finite ∧ S.Nonempty ∧ DetectsJointSupport k I J Λ hr hc hu hz T S := by
  obtain ⟨hfin,hn,D,_,x,hx⟩ := full_support_finite k I J Λ hr hc hu hz T hf hπ comm compat hecke hg H
  have test : DetectsJointSupport k I J Λ hr hc hu hz T (fullJointSupport k I J Λ hr hc hu hz T) :=
    fun A y hy v P hp => spectrum_test k I J Λ hr hc hu hz T v hf hπ comm compat hecke A y hy P hp
  refine ⟨_,⟨hfin,hn,test⟩,?_⟩
  rintro S ⟨_,_,hs⟩
  ext v
  let _ := hf D
  obtain ⟨P,hp,_⟩ := jointProject (T D) (comm D) v
  exact (hs D x hx v P hp).trans (test D x hx v P hp).symm


end
end ResearchSupport.Defs.Ramanujan.C3

open ResearchSupport.Defs.Ramanujan.C3

theorem Conjectures.GeneralizedRamanujan.FullJointSupport :
  (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F] (n m : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) [IsTopologicalGroup G.group.adelic] (I : ResearchSupport.Defs.Ramanujan.C3.PureInnerIndex G.group) (J : ∀ i : I.I, i ≠ I.neutral → ResearchSupport.Defs.Ramanujan.C3.InnerPresentation (I.rep i)) (Λ : ResearchSupport.Defs.Ramanujan.C3.CenterLattice G.group k) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V) (e : V →ₗ[ℂ] ℂ) (hr : ResearchSupport.Defs.Ramanujan.C3.GroupModel.RationalEval k π e) (hc : ResearchSupport.Defs.Ramanujan.C3.CompactModuloCenter G k π e) (hu : ResearchSupport.Defs.Ramanujan.C3.Cuspidal G k π e) (hz : Λ.subgroup ≤ π.ker), ResearchSupport.Defs.Ramanujan.C3.GroupModel.SmoothAdmissibleUnitary π → ResearchSupport.Defs.Ramanujan.C3.GloballyGeneric G k π e → ∀ (_K : ResearchSupport.Defs.Ramanujan.C3.BundleLevel G.group.adelic) (T : ResearchSupport.Defs.Ramanujan.C3.BundleOperators k I J Λ B), ResearchSupport.Defs.Ramanujan.C3.BundleFinite k I J Λ → (∀ D i j, Commute (T D i) (T D j)) → ResearchSupport.Defs.Ramanujan.C3.BundleCompatible k I J Λ T → ResearchSupport.Defs.Ramanujan.C3.BundleHecke k I J Λ T → ∃! S : Set (ResearchSupport.Defs.Ramanujan.C3.ExcursionWord (Field.absoluteGaloisGroup F) B.G B.J → ℂ), S.Finite ∧ S.Nonempty ∧ ∀ (D : ResearchSupport.Defs.Ramanujan.C3.BundleLevel G.group.adelic) (x : ResearchSupport.Defs.Ramanujan.C3.GroupModel.fixedSpace π D.group), x ≠ 0 → ∀ (v : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord (Field.absoluteGaloisGroup F) B.G B.J → ℂ) (P : Module.End ℂ (ResearchSupport.Defs.Ramanujan.C3.CuspidalBundle k I J Λ D.group)), ResearchSupport.Defs.Ramanujan.C3.JointProjection (T D) v P → (v ∈ S ↔ P (ResearchSupport.Defs.Ramanujan.C3.embedCusp k I J Λ D.group hr hc hu hz D.op x) ≠ 0)) := by
  classical
  intro k F _ _ _ _ _ n m G _ I J Λ B V _ _ π e hr hc hu hz hπ hg K T hf comm compat hecke
  exact unique_support k I J Λ hr hc hu hz T hf hπ comm compat hecke hg K
