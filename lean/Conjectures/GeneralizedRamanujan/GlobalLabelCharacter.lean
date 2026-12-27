import Conjectures.GeneralizedRamanujan.GenericBundlePeriod

/- EDGE volume II, Appendix A, line 452. Characters and continuous joint values. -/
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

  (hf : BundleFinite k I J Λ) (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0)
  (comm : ∀ K i j, Commute (T K i) (T K j))
  (compat : BundleCompatible k I J Λ T) (hecke : BundleHecke k I J Λ T)
  (K : BundleLevel G.group.adelic) (x : fixedSpace π K.group) (hx : x ≠ 0)

include hf hπ hne comm compat hecke hx in
theorem finite_joint_values (ι : PadicAlgCl ℓ ≃+* ℂ) :
    Set.Finite {c : ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ |
      ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz T s ∧ jointValue s.σ = c} := by
  let _ := hf K
  choose P hP using fun c => (jointProject (T K) (comm K) c).exists
  apply (finite_spectrum (T K) P hP (jointSpan _ (comm K))
      (embedCusp k I J Λ K.group hr hc hu hz K.op x)).subset
  rintro _ ⟨s,hs,rfl⟩
  exact (appearance_fixed_test k I J Λ hr hc hu hz T s hf hπ hne comm compat hecke K x hx
    _ (hP _)).mp hs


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

  (hf : BundleFinite k I J Λ) (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0)
  (comm : ∀ K i j, Commute (T K i) (T K j))
  (compat : BundleCompatible k I J Λ T) (hecke : BundleHecke k I J Λ T)
  (K : BundleLevel G.group.adelic) (x : fixedSpace π K.group) (hx : x ≠ 0)

theorem finite_separators {W : Type} (A : Set (W → ℂ)) (ha : A.Finite) :
    ∃ S : Finset W, ∀ b ∈ A, ∀ c ∈ A, (∀ i ∈ S, b i = c i) → b = c := by
  classical
  choose f hf using fun c => distinguish_joint ha.toFinset c
  refine ⟨ha.toFinset.biUnion f,?_⟩
  intro b hb c hc he
  by_contra h
  apply hf c b (ha.mem_toFinset.mpr hb) h
  exact funext fun i => he i.val (Finset.mem_biUnion.mpr ⟨c,ha.mem_toFinset.mpr hc,i.property⟩)

include hf hπ hne comm compat hecke hx in
theorem label_separators (ι : PadicAlgCl ℓ ≃+* ℂ) :
    ∃ S : Finset (ExcursionWord (absoluteGaloisGroup F) B.G B.J),
    ∀ a b : GlobalLabel F ℓ ι B,
    AppearsSomewhere k I J Λ hr hc hu hz T a →
    AppearsSomewhere k I J Λ hr hc hu hz T b →
    (∀ i ∈ S, jointValue a.σ i = jointValue b.σ i) →
    jointValue (J := B.J) a.σ = jointValue b.σ := by
  obtain ⟨S,hS⟩ := finite_separators _
    (finite_joint_values k I J Λ hr hc hu hz T hf hπ hne comm compat hecke K x hx ι)
  exact ⟨S,fun a b ha hb => hS _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩⟩


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {U W : Type} [AddCommGroup U] [Module ℂ U]
    (T : W → Module.End ℂ U) (c : W → ℂ)

def InJoint (L : Submodule ℂ U) : Prop :=
  (∃ x ∈ L, x ≠ (0 : U)) ∧ (∀ x ∈ L, JointVector T c x) ∧
    ∀ i, ∀ x ∈ L, T i x ∈ L

theorem joint_restrict (hc : ∀ i j, Commute (T i) (T j)) (L : Submodule ℂ U)
    (hL : InJoint T c L) (i : W) :
    InJoint T c (L ⊓ (T i).eigenspace (c i)) := by
  obtain ⟨⟨x,hx,hne⟩,hj,ht⟩ := hL
  refine ⟨?_,fun y hy => hj y hy.1,?_⟩
  · obtain ⟨n,hn⟩ := hj x hx i
    let A := T i - c i • (1 : Module.End ℂ U)
    have kill (m : ℕ) (y : U) (hy : y ∈ L) (hz : y ≠ 0) (h : (A^m) y = 0) :
        ∃ z ∈ L ⊓ (T i).eigenspace (c i), z ≠ (0 : U) := by
      induction m generalizing y with
      | zero => exact (hz (by simpa using h)).elim
      | succ m ih =>
        by_cases he : A y = 0
        · refine ⟨y,⟨hy,Module.End.mem_eigenspace_iff.mpr ?_⟩,hz⟩
          exact sub_eq_zero.mp he
        · refine ih (A y) (L.sub_mem (ht i y hy) (L.smul_mem _ hy)) he ?_
          rwa [pow_succ,mul_apply_eq_comp] at h
    exact kill n x hx hne hn
  · intro j y hy
    refine ⟨ht j y hy.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [show T i (T j y) = T j (T i y) from DFunLike.congr_fun (hc i j).eq y,
      Module.End.mem_eigenspace_iff.mp hy.2,map_smul]


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {U W : Type} [AddCommGroup U] [Module ℂ U]
    (T : W → Module.End ℂ U) (c : W → ℂ)

theorem common_eigenvector [Module.Finite ℂ U] (hc : ∀ i j, Commute (T i) (T j))
    (x : U) (hx : JointVector T c x) (hne : x ≠ 0) :
    ∃ y : U, y ≠ 0 ∧ ∀ i, T i y = c i • y := by
  classical
  have start : InJoint T c (jointSpace T c) := by
    refine ⟨⟨x,(memJoint T c x).mpr hx,hne⟩,fun y => (memJoint T c y).mp,?_⟩
    intro i y hy
    rw [jointSpace,Submodule.mem_iInf] at hy ⊢
    exact fun j => Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i) _ (hy j)
  have ex : ∃ n : ℕ, ∃ L : Submodule ℂ U, InJoint T c L ∧ Module.finrank ℂ L = n :=
    ⟨_,_,start,rfl⟩
  obtain ⟨L,hl,hmin⟩ := Nat.find_spec ex
  obtain ⟨y,hy,h0⟩ := hl.1
  refine ⟨y,h0,fun i => Module.End.mem_eigenspace_iff.mp ?_⟩
  have he : L ⊓ (T i).eigenspace (c i) = L :=
    Submodule.eq_of_le_of_finrank_le inf_le_left
      (hmin.le.trans (Nat.find_min' ex ⟨_,joint_restrict T c hc L hl i,rfl⟩))
  exact (inf_eq_left.mp he) hy


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {U W : Type} [AddCommGroup U] [Module ℂ U]
    (T : W → Module.End ℂ U) (c : W → ℂ)

abbrev wordAlgebra := Algebra.adjoin ℂ (Set.range T)

def wordGenerator (i : W) : wordAlgebra T :=
  ⟨T i,Algebra.subset_adjoin (Set.mem_range_self i)⟩

theorem acts_scalar (x : U) (hx : ∀ i, T i x = c i • x) (a : wordAlgebra T) :
    ∃ z : ℂ, a.val x = z • x := by
  obtain ⟨a,ha⟩ := a
  change ∃ z : ℂ, a x = z • x
  induction ha using Algebra.adjoin_induction with
  | mem a h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨_,hx i⟩
  | algebraMap z => exact ⟨z,rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,by rw [LinearMap.add_apply,hu,hv,add_smul]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨v*u,by rw [mul_apply_eq_comp,hv,map_smul,hu,mul_smul]⟩

theorem scalar_character (x : U) (hn : x ≠ 0) (hx : ∀ i, T i x = c i • x) :
    ∃ χ : wordAlgebra T →ₐ[ℂ] ℂ, ∀ i, χ (wordGenerator T i) = c i := by
  choose f hf using acts_scalar T c x hx
  have inj {a b : ℂ} (h : a • x = b • x) : a = b := smul_left_injective ℂ hn h
  let χ : wordAlgebra T →ₐ[ℂ] ℂ :=
    { toFun := f
      map_one' := inj (by rw [← hf,one_smul]; rfl)
      map_zero' := inj (by rw [← hf,zero_smul]; rfl)
      map_mul' := by
        intro a b
        apply inj
        rw [← hf,Subalgebra.coe_mul,mul_apply_eq_comp,hf b,map_smul,hf a,mul_comm,mul_smul]
      map_add' := by
        intro a b
        apply inj
        rw [← hf,Subalgebra.coe_add,LinearMap.add_apply,hf a,hf b,add_smul]
      commutes' := fun z => inj (by rw [← hf]; rfl) }
  exact ⟨χ,fun i => inj ((hf (wordGenerator T i)).symm.trans (hx i))⟩


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {U W : Type} [AddCommGroup U] [Module ℂ U]
    (T : W → Module.End ℂ U) (c : W → ℂ)

theorem word_character_unique {χ ψ : wordAlgebra T →ₐ[ℂ] ℂ}
    (h : ∀ i, χ (wordGenerator T i) = ψ (wordGenerator T i)) : χ = ψ := by
  apply AlgHom.ext
  rintro ⟨a,ha⟩
  induction ha using Algebra.adjoin_induction with
  | mem a hv =>
    obtain ⟨i,rfl⟩ := hv
    exact h i
  | algebraMap z => exact (χ.commutes z).trans (ψ.commutes z).symm
  | add a b ha hb ia ib =>
    change χ (⟨a,ha⟩ + ⟨b,hb⟩) = ψ (⟨a,ha⟩ + ⟨b,hb⟩)
    rw [map_add,map_add,ia,ib]
  | mul a b ha hb ia ib =>
    change χ (⟨a,ha⟩ * ⟨b,hb⟩) = ψ (⟨a,ha⟩ * ⟨b,hb⟩)
    rw [map_mul,map_mul,ia,ib]

theorem joint_character [Module.Finite ℂ U] (hc : ∀ i j, Commute (T i) (T j))
    (x : U) (hx : JointVector T c x) (hne : x ≠ 0) :
    ∃! χ : wordAlgebra T →ₐ[ℂ] ℂ, ∀ i, χ (wordGenerator T i) = c i := by
  obtain ⟨y,hy,ht⟩ := common_eigenvector T c hc x hx hne
  obtain ⟨χ,hχ⟩ := scalar_character T c y hy ht
  exact ⟨χ,hχ,fun ψ hψ => word_character_unique T fun i => (hψ i).trans (hχ i).symm⟩


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  (K : BundleLevel G.group.adelic) {U : GroupModel F n}
  (h : U.geom ≤ G.group.geom) (ψ : U.adelic →* ℂˣ)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
    (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
    (hz : Λ.subgroup ≤ π.ker)

variable {m : ℕ} {B : MatrixFrame F m} (T : BundleOperators k I J Λ B)

theorem character_projection {A W : Type} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
    (S : W → Module.End ℂ A) (hc' : ∀ i j, Commute (S i) (S j))
    (c : W → ℂ) (P : Module.End ℂ A) (hp : JointProjection S c P)
    (f : A →ₗ[ℂ] ℂ) (x : A) (hx : f (P x) ≠ 0) :
    ∃ χ : wordAlgebra S →ₐ[ℂ] ℂ, JointProjection S (fun i => χ (wordGenerator S i)) P := by
  have hz : P x ≠ 0 := fun h => hx (by rw [h,map_zero])
  obtain ⟨χ,hχ,_⟩ := joint_character S c hc' _ (hp.1 x) hz
  exact ⟨χ,by rw [funext hχ]; exact hp⟩

def HasWordCharacter {A W : Type} [AddCommGroup A] [Module ℂ A]
    (S : W → Module.End ℂ A) (P : Module.End ℂ A) : Prop :=
  ∃ χ : wordAlgebra S →ₐ[ℂ] ℂ, JointProjection S (fun i => χ (wordGenerator S i)) P

theorem period_character (hf : BundleFinite k I J Λ) (comm : ∀ i j, Commute (T K i) (T K j))
    (x : fixedSpace π K.group) (hper : PeriodComponent k I J Λ K h ψ hr hc hu hz T x) :
    ∃ (P : Module.End ℂ (CuspidalBundle k I J Λ K.group))
      (f : CuspidalBundle k I J Λ K.group →ₗ[ℂ] ℂ),
      IntegralOnNeutral k I J Λ K h ψ f ∧
      HasWordCharacter (T K) P ∧
      f (P (embedCusp k I J Λ K.group hr hc hu hz K.op x)) ≠ 0 := by
  let _ := hf K
  obtain ⟨f,c,P,hf',hp,hy,_⟩ := hper
  exact ⟨P,f,hf',character_projection _ comm c P hp f _ hy,hy⟩


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  {B : DualFrame (absoluteGaloisGroup F) V}

theorem end_sum_basis {d : ℕ} (b : Module.Basis (Fin d) ℂ V) (T : Module.End ℂ V) :
    (∑ i, (b.coord i).smulRight (T (b i))) = T := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smulRight_apply,Module.Basis.coord_apply,← map_smul,← map_sum,b.sum_repr]

theorem GlobalLabel.test_continuous [Module.Finite ℂ V] (s : GlobalLabel F ℓ ι B)
    (f : Module.End ℂ V →ₗ[ℂ] ℂ) :
    Continuous fun a => ι.symm (f (s.σ a).val.val) := by
  let b := Module.finBasis ℂ V
  have he (a : absoluteGaloisGroup F) :
      ι.symm (f (s.σ a).val.val) =
      ∑ i, ι.symm ((f.comp ((b.coord i).smulRightₗ)) ((s.σ a).val.val (b i))) := by
    conv_lhs => rw [← end_sum_basis b (s.σ a).val.val,map_sum,map_sum]
    rfl
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => s.continuous (b i) _


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  {B : DualFrame (absoluteGaloisGroup F) V}

theorem padic_polynomial {X Y : Type} [TopologicalSpace X] (f : X → Y → ℂ)
    (hf : ∀ y, Continuous fun a => ι.symm (f a y)) (p : MvPolynomial Y ℂ) :
    Continuous fun a => ι.symm (MvPolynomial.eval (f a) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (hf i)

theorem GlobalLabel.tuple_continuous [Module.Finite ℂ V] (s : GlobalLabel F ℓ ι B)
    {n : ℕ} (p : TuplePolynomial (Module.End ℂ V) n) :
    Continuous fun a : Fin n → absoluteGaloisGroup F =>
      ι.symm (tupleEval p (fun i => (s.σ (a i)).val)) := by
  unfold tupleEval
  apply padic_polynomial
  rintro ⟨i,b,f⟩
  cases b
  · have h := (s.test_continuous f).comp (continuous_apply (A := fun _ : Fin n =>
      absoluteGaloisGroup F) i).inv
    simpa only [Function.comp_def,Pi.inv_apply,map_inv,Subgroup.coe_inv,Bool.false_eq_true,↓reduceIte] using h
  · exact (s.test_continuous f).comp (continuous_apply i)


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n m : ℕ}

def tupleFunction (G : Subgroup Aˣ) (p : TuplePolynomial A n) (x : Fin n → G) : ℂ :=
  tupleEval p (fun i => (x i).val)

def regularTuples (G : Subgroup Aˣ) (n : ℕ) : Subalgebra ℂ ((Fin n → G) → ℂ) :=
  { add_mem' := by
      rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
      exact ⟨p+q,funext fun _ => map_add _ _ _⟩
    carrier := Set.range (tupleFunction (n := n) G)
    algebraMap_mem' z := ⟨C z,by funext x; exact eval_C _⟩
    mul_mem' := by
      rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
      exact ⟨p*q,funext fun _ => map_mul _ _ _⟩ }

def invariantTuples (G J : Subgroup Aˣ) (n : ℕ) : Subalgebra ℂ ((Fin n → G) → ℂ) :=
  { add_mem' := by
      rintro f g ⟨hf,h⟩ ⟨hg,k⟩
      exact ⟨add_mem hf hg,fun a b ha hb x => congrArg₂ (· + ·) (h a b ha hb x) (k a b ha hb x)⟩
    carrier := {f | f ∈ regularTuples G n ∧ ∀ a b : G, a.val ∈ J → b.val ∈ J →
      ∀ x : Fin n → G, f (fun i => a * x i * b) = f x}
    algebraMap_mem' z := ⟨(regularTuples G n).algebraMap_mem z,fun _ _ _ _ _ => rfl⟩
    mul_mem' := by
      rintro f g ⟨hf,h⟩ ⟨hg,k⟩
      exact ⟨mul_mem hf hg,fun a b ha hb x => congrArg₂ (· * ·) (h a b ha hb x) (k a b ha hb x)⟩ }

def tupleCharacter (J : Subgroup Aˣ) (x : Fin n → G) :
    invariantTuples G J n →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : Fin n → G => ℂ) x).comp (invariantTuples G J n).val


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n m : ℕ}

variable {Γ : Type}

def ExcursionWord.asTest (i : ExcursionWord Γ G J) :
    invariantTuples G J i.arity :=
  ⟨tupleFunction G i.test,⟨i.test,rfl⟩,fun a b ha hb x =>
    i.invariant a.val ha b.val hb (fun k => (x k).val) (fun k => (x k).property)⟩

def wordOfTest (h : J ≤ G) (f : invariantTuples G J n) (g : Fin n → Γ) :
    ExcursionWord Γ G J where
  arity := n
  legs := g
  test := f.property.1.choose
  invariant := by
    intro a ha b hb x hx
    let y : Fin n → G := fun i => ⟨x i,hx i⟩
    have he := f.property.2 ⟨a,h ha⟩ ⟨b,h hb⟩ ha hb y
    rw [← f.property.1.choose_spec] at he
    exact he

theorem wordOfTest_value [Group Γ] (σ : Γ →* G) (h : J ≤ G)
    (f : invariantTuples G J n) (g : Fin n → Γ) :
    jointValue σ (wordOfTest h f g) = tupleCharacter J (σ ∘ g) f :=
  congrFun f.property.1.choose_spec (σ ∘ g)

theorem asTest_value [Group Γ] (σ : Γ →* G) (i : ExcursionWord Γ G J) :
    tupleCharacter J (σ ∘ i.legs) i.asTest = jointValue σ i := rfl


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n m : ℕ}

def RegularElement (x : (Fin n → G) → A) : Prop :=
  ∀ l : A →ₗ[ℂ] ℂ, (fun t => l (x t)) ∈ regularTuples G n

theorem RegularElement.mul [Module.Finite ℂ A] {x y : (Fin n → G) → A}
    (hx : RegularElement x) (hy : RegularElement y) :
    RegularElement (fun t => x t * y t) := by
  intro l
  let b := Module.finBasis ℂ A
  let r := fun i => l.comp (LinearMap.mul ℂ A (b i))
  have he : (fun t => l (x t * y t)) =
      ∑ i, (fun t => b.coord i (x t)) * (fun t => r i (y t)) := by
    funext t
    conv_lhs => rw [← b.sum_repr (x t)]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,
      Finset.sum_apply,Pi.mul_apply,r,LinearMap.comp_apply,Module.Basis.coord_apply]
    rfl
  rw [he]
  exact (regularTuples G n).sum_mem fun i _ => mul_mem (hx _) (hy _)

def RegularSlot (x : (Fin n → G) → G) : Prop :=
  RegularElement (fun t => (x t).val.val) ∧ RegularElement (fun t => ((x t).val⁻¹).val)

theorem RegularSlot.coord (i : Fin n) : RegularSlot (fun t : Fin n → G => t i) := by
  constructor
  · intro l
    exact ⟨X (i,true,l),funext fun t => by simp [tupleFunction,tupleEval]⟩
  · intro l
    exact ⟨X (i,false,l),funext fun t => by simp [tupleFunction,tupleEval]⟩

theorem RegularSlot.mul [Module.Finite ℂ A] {x y : (Fin n → G) → G}
    (hx : RegularSlot x) (hy : RegularSlot y) : RegularSlot (fun t => x t * y t) := by
  refine ⟨hx.1.mul hy.1,?_⟩
  simp only [Subgroup.coe_mul,mul_inv_rev,Units.val_mul]
  exact hy.2.mul hx.2

theorem RegularSlot.inv {x : (Fin n → G) → G} (hx : RegularSlot x) :
    RegularSlot (fun t => (x t)⁻¹) := by
  refine ⟨hx.2,?_⟩
  simp only [Subgroup.coe_inv,inv_inv]
  exact hx.1


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n m : ℕ}

theorem regular_substitute {s : (Fin n → G) → Fin m → G} (hs : ∀ i, RegularSlot (fun t => s t i))
    (p : TuplePolynomial A m) : (tupleFunction G p ∘ s) ∈ regularTuples G n := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    have e : tupleFunction G (n := m) (C z) ∘ s = algebraMap ℂ _ z :=
      funext fun _ => eval_C _
    rw [e]
    exact (regularTuples G n).algebraMap_mem z
  | add p q hp hq =>
    have e : tupleFunction G (p+q) ∘ s = tupleFunction G p ∘ s + tupleFunction G q ∘ s :=
      funext fun _ => map_add _ _ _
    rw [e]
    exact add_mem hp hq
  | mul_X p b hp =>
    have e : tupleFunction G (p * X b) ∘ s = (tupleFunction G p ∘ s) * (tupleFunction G (X b) ∘ s) :=
      funext fun _ => map_mul _ _ _
    rw [e]
    apply mul_mem hp
    rcases b with ⟨i,b,l⟩
    cases b
    · simpa [Function.comp_def,tupleFunction,tupleEval] using (hs i).2 l
    · simpa [Function.comp_def,tupleFunction,tupleEval] using (hs i).1 l

def tuplePull (J : Subgroup Aˣ) (s : (Fin n → G) → Fin m → G)
    (hs : ∀ i, RegularSlot (fun t => s t i))
    (he : ∀ a b : G, ∀ t, s (fun i => a * t i * b) = fun j => a * s t j * b) :
    invariantTuples G J m →ₐ[ℂ] invariantTuples G J n where
  toFun f := ⟨f.val ∘ s,by
    refine ⟨?_,?_⟩
    · rw [← f.property.1.choose_spec]
      exact regular_substitute hs _
    · intro a b ha hb t
      rw [Function.comp_apply,he]
      exact f.property.2 a b ha hb (s t)⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n m : ℕ}

inductive LegExpr (n : ℕ) where
  | slot : Fin n → LegExpr n
  | triple : LegExpr n → LegExpr n → LegExpr n → LegExpr n

namespace LegExpr
variable {Γ Δ : Type} [Group Γ] [Group Δ]

def read (x : Fin n → Γ) : LegExpr n → Γ
  | slot i => x i
  | triple u v w => read x u * (read x v)⁻¹ * read x w

theorem natural (σ : Γ →* Δ) (x : Fin n → Γ) (u : LegExpr n) :
    σ (read x u) = read (σ ∘ x) u := by
  induction u with
  | slot i => rfl
  | triple u v w hu hv hw => rw [read,read,map_mul,map_mul,map_inv,hu,hv,hw]

theorem translate (a b : Γ) (x : Fin n → Γ) (u : LegExpr n) :
    read (fun i => a * x i * b) u = a * read x u * b := by
  induction u with
  | slot i => rfl
  | triple u v w hu hv hw =>
    rw [read,read,hu,hv,hw]
    group

theorem regular [Module.Finite ℂ A] (u : LegExpr n) : RegularSlot (fun x : Fin n → G => read x u) := by
  induction u with
  | slot i => exact RegularSlot.coord i
  | triple u v w hu hv hw => exact (hu.mul hv.inv).mul hw

def applyTo (u : Fin m → LegExpr n) (x : Fin n → Γ) (j : Fin m) := read x (u j)

def pull [Module.Finite ℂ A] (G J : Subgroup Aˣ) (u : Fin m → LegExpr n) :
    invariantTuples G J m →ₐ[ℂ] invariantTuples G J n :=
  tuplePull J (applyTo u) (fun i => regular (u i)) (fun a b x => funext fun j => translate a b x (u j))

theorem pull_eval [Module.Finite ℂ A] (σ : Γ →* G) (u : Fin m → LegExpr n)
    (x : Fin n → Γ) (f : invariantTuples G J m) :
    tupleCharacter J (σ ∘ x) (pull G J u f) = tupleCharacter J (σ ∘ applyTo u x) f := by
  change f.val (applyTo u (σ ∘ x)) = f.val (σ ∘ applyTo u x)
  exact congrArg f.val (funext fun j => (natural σ x (u j)).symm)


end LegExpr
end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n m : ℕ}

variable (G J) (Γ : Type) [Group Γ] [TopologicalSpace Γ]
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)

structure ExcursionValues [Module.Finite ℂ A] where
  value : ∀ n, (Fin n → Γ) → (invariantTuples G J n →ₐ[ℂ] ℂ)
  substitution : ∀ {n m} (u : Fin m → LegExpr n) (x : Fin n → Γ) (f : invariantTuples G J m),
    value n x (LegExpr.pull G J u f) = value m (LegExpr.applyTo u x) f
  continuous : ∀ n (f : invariantTuples G J n), Continuous fun x => ι.symm (value n x f)

variable {G J Γ ℓ ι} [Module.Finite ℂ A]
def ExcursionValues.readWord (E : ExcursionValues G J Γ ℓ ι) (i : ExcursionWord Γ G J) :=
  E.value i.arity i.legs i.asTest

omit [Group Γ] [TopologicalSpace Γ] [Module.Finite ℂ A] in
theorem test_roundtrip (h : J ≤ G) (x : Fin n → Γ) (f : invariantTuples G J n) :
    (wordOfTest h f x).asTest.val = f.val := f.property.1.choose_spec

theorem ExcursionValues.read_injective (h : J ≤ G) :
    Function.Injective (ExcursionValues.readWord (G := G) (J := J) (Γ := Γ) (ℓ := ℓ) (ι := ι)) := by
  intro E D e
  have he : E.value = D.value := by
    funext j x
    apply AlgHom.ext
    intro f
    have t := congrFun e (wordOfTest h f x)
    change E.value j x (wordOfTest h f x).asTest = D.value j x (wordOfTest h f x).asTest at t
    have hf : ((wordOfTest h f x).asTest : invariantTuples G J j) = f := Subtype.ext f.property.1.choose_spec
    rw [hf] at t
    exact t
  cases E
  cases D
  congr


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  {B : DualFrame (absoluteGaloisGroup F) V}

variable [Module.Finite ℂ V]
namespace GlobalLabel

def values (s : GlobalLabel F ℓ ι B) :
    ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι where
  value _ x := tupleCharacter B.J (s.σ ∘ x)
  substitution u x f := LegExpr.pull_eval s.σ u x f
  continuous n f := by
    change Continuous fun x : Fin n → absoluteGaloisGroup F => ι.symm (f.val (s.σ ∘ x))
    rw [← f.property.1.choose_spec]
    exact s.tuple_continuous _

theorem values_read (s : GlobalLabel F ℓ ι B) :
    s.values.readWord = jointValue (J := B.J) s.σ := rfl

theorem values_iff (s t : GlobalLabel F ℓ ι B) :
    s.values = t.values ↔ jointValue (J := B.J) s.σ = jointValue t.σ :=
  ⟨fun h => congrArg ExcursionValues.readWord h,fun h => ExcursionValues.read_injective B.sub h⟩

theorem values_unique (s : GlobalLabel F ℓ ι B) :
    ∃! E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι,
      E.readWord = jointValue s.σ :=
  ⟨s.values,rfl,fun _ h => ExcursionValues.read_injective B.sub h⟩


end GlobalLabel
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

theorem compatible_character (hc : ∀ i j, Commute (T i) (T j))
    (ho : CompatibleAtLevel T j s) :
    ∃! χ : wordAlgebra T →ₐ[ℂ] ℂ, ∀ i, χ (wordGenerator T i) = jointValue s.σ i := by
  obtain ⟨_,_,P,hp,x,hx⟩ := ho
  exact joint_character T _ hc _ (hp.1 (j x)) hx

theorem compatible_values [Module.Finite ℂ V] (hc : ∀ i j, Commute (T i) (T j))
    (ho : CompatibleAtLevel T j s) :
    ∃! χ : wordAlgebra T →ₐ[ℂ] ℂ, ∀ i, χ (wordGenerator T i) = s.values.readWord i :=
  compatible_character T j s hc ho

theorem compatible_continuous [Module.Finite ℂ V] (hc : ∀ i j, Commute (T i) (T j))
    (ho : CompatibleAtLevel T j s) :
    ∃! χ : wordAlgebra T →ₐ[ℂ] ℂ, (∀ i, χ (wordGenerator T i) = jointValue s.σ i) ∧
      ∀ i : ExcursionWord (absoluteGaloisGroup F) B.G B.J,
        Continuous fun a : Fin i.arity → absoluteGaloisGroup F =>
          ι.symm (χ (wordGenerator T { i with legs := a })) := by
  obtain ⟨χ,hχ,hu⟩ := compatible_character T j s hc ho
  refine ⟨χ,⟨hχ,?_⟩,fun ψ h => hu ψ h.1⟩
  intro i
  simp_rw [hχ]
  exact s.tuple_continuous i.test


end
end ResearchSupport.Defs.Ramanujan.C3

open ResearchSupport.Defs.Ramanujan.C3

theorem Conjectures.GeneralizedRamanujan.GlobalLabelCharacter :
  (by
  classical
  exact ∀ (F V U M : Type) [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U] [AddCommGroup M] [Module ℂ M] (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame (Field.absoluteGaloisGroup F) V) (s : ResearchSupport.Defs.Ramanujan.C3.GlobalLabel F ℓ ι B) (T : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord (Field.absoluteGaloisGroup F) B.G B.J → Module.End ℂ U) (j : M →ₗ[ℂ] U), (∀ i k, Commute (T i) (T k)) → ResearchSupport.Defs.Ramanujan.C3.CompatibleAtLevel T j s → let S := Algebra.adjoin ℂ (Set.range T); let g : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord (Field.absoluteGaloisGroup F) B.G B.J → S := fun i => ⟨T i, Algebra.subset_adjoin (Set.mem_range_self i)⟩; ∃! χ : S →ₐ[ℂ] ℂ, (∀ i, χ (g i) = ResearchSupport.Defs.Ramanujan.C3.jointValue s.σ i) ∧ ∀ i : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord (Field.absoluteGaloisGroup F) B.G B.J, Continuous fun a : Fin i.arity → Field.absoluteGaloisGroup F => ι.symm (χ (g { i with legs := a }))) := by
  classical
  intro F V U M _ _ _ _ _ _ _ _ _ ℓ _ ι B s T j hc ho
  exact compatible_continuous T j s hc ho
