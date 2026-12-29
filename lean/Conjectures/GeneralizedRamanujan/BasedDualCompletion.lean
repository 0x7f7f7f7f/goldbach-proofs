import Conjectures.GeneralizedRamanujan.BasedDualCompletion.Trace
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  (B : DualFrame W V)

theorem closed_extension : RelativelyClosed B.G := by
  classical
  intro u hu
  by_contra hn
  let _ := B.groupDelta
  have := B.finiteDelta
  let I := B.proj.range
  have : Finite I := Finite.of_injective (fun a : I => a.val) Subtype.val_injective
  let _ := Fintype.ofFinite I
  choose r hr using fun a : I => show ∃ b : B.G, B.proj b = a.val from a.property
  have exists_test (a : I) : ∃ p : MatrixTest V, Vanishes B.J p ∧
      test p ((r a).val⁻¹ * u).val ≠ 0 := by
    by_contra! h
    have he := B.sub (B.closed _ h)
    exact hn (by simpa using B.G.mul_mem (r a).property he)
  choose f hf ef using exists_test
  let g (a : I) : MatrixTest V :=
    MvPolynomial.rename (fun l : End ℂ V →ₗ[ℂ] ℂ =>
      l.comp (LinearMap.mulLeft ℂ ((r a).val⁻¹).val)) (f a)
  have eval (a : I) (v : (End ℂ V)ˣ) :
      test (g a) v.val = test (f a) ((r a).val⁻¹ * v).val := by
    unfold test g
    rw [MvPolynomial.eval_rename]
    rfl
  have hprod (v : (End ℂ V)ˣ) : test (∏ a, g a) v.val = ∏ a, test (g a) v.val :=
    map_prod _ _ _
  have vanish : Vanishes B.G (∏ a, g a) := by
    intro v hv
    let b : B.G := ⟨v,hv⟩
    let a : I := B.proj.rangeRestrict b
    rw [hprod]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    rw [eval]
    apply hf
    exact (B.kernel ((r a)⁻¹ * b)).mp (by rw [map_mul,map_inv,hr];exact inv_mul_cancel _)
  have h := hu _ vanish
  rw [hprod] at h
  exact Finset.prod_ne_zero_iff.mpr (fun a _ => (eval a u).symm ▸ ef a) h

theorem finite_sl_trivial {H : Type} [Group H] [Finite H] (φ : SL →* H) (s : SL) :
    φ s = 1 := by
  apply Matrix.SL2.transvection_induction (fun a => φ a = 1) _ _ s
  · intro i j h c
    let t : ℂ → SL := Matrix.SpecialLinearGroup.transvection h
    have hp (x : ℂ) (n : ℕ) : t x ^ n = t (n*x) := by
      induction n with
      | zero =>
        rw [pow_zero]
        apply Subtype.ext
        simp [t]
      | succ n ih =>
        rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul]
        apply Subtype.ext
        exact Matrix.transvection_mul_transvection_same i j h _ _
    have hn : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have e := pow_card_eq_one' (x := φ (t (c / Nat.card H)))
    rw [← map_pow,hp,mul_div_cancel₀ _ hn] at e
    exact e
  · intro a b ha hb
    rw [map_mul,ha,hb,one_mul]

theorem in_neutral (φ : W × SL →* B.G) (s : SL) : (φ (1,s)).val ∈ B.J := by
  let _ := B.groupDelta
  have := B.finiteDelta
  exact (B.kernel _).mp (finite_sl_trivial (B.proj.comp (φ.comp (MonoidHom.inr W SL))) s)
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {B : DualFrame W V} {D : WeilFrame W}

theorem completion_of_derived (P : LocalWD D B)
    (hk : LieAlgebra.IsKilling ℂ (derivedLie B.J)) (hn : P.N ∈ derivedSpace B.J) :
    ∃ ψ, Completes P ψ := by
  let S := derivedLie B.J
  let : LieAlgebra.IsKilling ℂ S := hk
  let : LieAlgebra.IsKilling ℂ (⊤ : LieSubalgebra ℂ S) :=
    LieAlgebra.isKilling_of_equiv (LieSubalgebra.topEquiv (R := ℂ) (L := S)).symm
  have hsT (x : S) : Tangent B.G x.val :=
    fun p h => derivedTangent B.J x.val x.property p (fun u hu => h u (B.sub hu))
  have hcS : ∀ u ∈ B.G, ∀ x ∈ S, conjMap u x ∈ S :=
    fun u hu x hx => derivedConjugation B.J u (B.normal u hu) x hx
  have hi (i : D.degree.ker) : conjMap (P.r i.val).val P.N = P.N := by
    rw [P.covariance,show D.half i.val = 1 from halfNorm_inertia _ _ _ i]
    simp
  have : Finite (inertiaImage P.r D.degree.ker) := P.inertiaFinite
  obtain ⟨n,ψ,hn',hz,hr,_,he,hp⟩ :=
    matrixLift V B.G (closed_extension B) S hsT hcS ⊤ W D.degree.ker D.frob
      (inertiaGenerates _ _ D.degree_frob) P.r D.half (halfNorm_inertia _ _ _)
      (halfNorm_contracts _ _ _ _ D.degree_frob)
      (Conjectures.GeneralizedRamanujan.SemisimpleConjugation V _ P.frobeniusSemisimple)
      ⟨1,one_ne_zero,fun _ => LieSubalgebra.mem_top _⟩ ⟨P.N,hn⟩ (P.covariance _) hi
  exact ⟨ψ,⟨hr,n,hn',hz,he⟩,in_neutral B ψ,hp⟩
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module Integration
open scoped Matrix.Norms.Operator
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {G : QuasiSplitModel F n}

abbrev taut (B : MatrixFrame F m) : inside B.G B.J →* End ℂ (Fin m → ℂ) :=
  (Units.coeHom _).comp (B.G.subtype.comp (inside B.G B.J).subtype)

theorem taut_rational : RationalSingle (taut B) := by
  intro x l
  let f : End ℂ (Fin m → ℂ) →ₗ[ℂ] ℂ := l.comp (show End ℂ (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) from { toFun := fun A => A x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
  let p : TuplePolynomial (End ℂ (Fin m → ℂ)) 1 := MvPolynomial.X (0,true,f)
  refine ⟨⟨tupleFunction B.G p,⟨p,rfl⟩⟩,fun a => ?_⟩
  exact MvPolynomial.eval_X _

theorem taut_diff : SingleDiff (taut B) Matrix.toLinAlgEquiv'.toLinearMap := by
  intro u hu _ _ Y hd l
  let f := (l.comp (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).toLinearMap).toContinuousLinearMap
  exact f.hasFDerivAt.comp_hasDerivAt 0 hd

theorem based_faithful (D : BasedDual G B r) : TangentTraceFaithful B.J := by
  intro X hx he
  obtain ⟨Y,rfl⟩ := (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).surjective X
  exact (taut_diff (B := B)).trace_faithful D.target taut_rational D.red
    ⟨tangent_to_lie hx,fun Z hz => he _ (lie_tangent hz)⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {J : Subgroup (End ℂ V)ˣ}

omit [FiniteDimensional ℂ V] in
theorem in_derived {X Y : End ℂ V} (hx : Tangent J X) (hy : Tangent J Y) :
    X*Y-Y*X ∈ derivedSpace J :=
  Submodule.subset_span ⟨X,Y,hx,hy,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem tangent_center (ht : TangentTraceFaithful J) {Z : End ℂ V} (hz : Tangent J Z)
    (he : ∀ Y ∈ derivedSpace J, trace ℂ V (Z * Y) = 0) {X : End ℂ V}
    (hx : Tangent J X) : Commute Z X := by
  apply sub_eq_zero.mp
  apply ht _ (derivedTangent _ _ (in_derived hz hx))
  intro Y hy
  have h := he _ (in_derived hx hy)
  rw [mul_sub,map_sub] at h
  rw [sub_mul,map_sub,mul_assoc X,trace_mul_comm ℂ X]
  simpa only [mul_assoc] using h

theorem nilpotent_in_derived (ht : TangentTraceFaithful J) {N : End ℂ V}
    (hn : Tangent J N) (he : IsNilpotent N) : N ∈ derivedSpace J := by
  let L := derivedSpace J
  apply (Submodule.Quotient.mk_eq_zero L).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  obtain ⟨Z,hz,h⟩ := ht.represents (l.comp L.mkQ)
  have hc : ∀ Y ∈ derivedSpace J, trace ℂ V (Z * Y) = 0 := by
    intro Y hy
    rw [← h Y (derivedTangent J Y hy),comp_apply,show L.mkQ Y = 0 from
      (Submodule.Quotient.mk_eq_zero L).mpr hy,map_zero]
  have hzn := (tangent_center ht hz hc hn).isNilpotent_mul_left he
  change (l.comp L.mkQ) N = 0
  rw [h N hn]
  exact isNilpotent_iff_eq_zero.mp (isNilpotent_trace_of_isNilpotent hzn)
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {J : Subgroup (End ℂ V)ˣ}

omit [FiniteDimensional ℂ V] in
theorem trace_restriction (L : Submodule ℂ V) (h : ∀ X, Tangent J X → ∀ x ∈ L, X x ∈ L)
    (Z : End ℂ V) (hz : Z ∈ derivedSpace J) (p : V →ₗ[ℂ] L)
    (hp : ∀ x : L, p x.val = x) : trace ℂ L (p.comp (Z.comp L.subtype)) = 0 := by
  let f : End ℂ V →ₗ[ℂ] End ℂ L :=
    { toFun := fun X => p.comp (X.comp L.subtype)
      map_add' := by intro X Y;ext x;simp
      map_smul' := by intro c X;ext x;simp }
  have mul (X Y : End ℂ V) (hy : Tangent J Y) : f (X*Y) = f X * f Y := by
    apply LinearMap.ext
    intro x
    change p (X (Y x.val)) = p (X (p (Y x.val)).val)
    rw [show p (Y x.val) = ⟨Y x.val,h Y hy _ x.property⟩ from hp ⟨_,h Y hy _ x.property⟩]
  suffices hh : derivedSpace J ≤ ker ((trace ℂ L).comp f) from hh hz
  apply Submodule.span_le.mpr
  rintro _ ⟨X,Y,hx,hy,rfl⟩
  change trace ℂ L (f (X*Y-Y*X)) = 0
  rw [map_sub,mul _ _ hy,mul _ _ hx,map_sub,trace_mul_comm,sub_self]

theorem central_eigen_zero {Z : End ℂ V} (hz : Z ∈ derivedSpace J)
    (hc : ∀ X, Tangent J X → Commute Z X) (z : ℂ) (h : Z.HasEigenvalue z) : z = 0 := by
  let L := Z.eigenspace z
  obtain ⟨M,e⟩ := exists_isCompl L
  let p := L.projectionOnto M e
  have hp (x : L) : p x.val = x := Submodule.projectionOnto_apply_left e x
  have he (X : End ℂ V) (hx : Tangent J X) (x : V) (hxl : x ∈ L) : X x ∈ L := by
    apply End.mem_eigenspace_iff.mpr
    rw [← mul_apply_eq_comp,(hc X hx).eq,mul_apply_eq_comp,End.mem_eigenspace_iff.mp hxl,map_smul]
  have eq : p.comp (Z.comp L.subtype) = z • (1 : End ℂ L) := by
    apply LinearMap.ext
    intro x
    change p (Z x.val) = z • x
    rw [End.mem_eigenspace_iff.mp x.property,map_smul,hp]
  have ht := trace_restriction L he Z hz p hp
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr h
  rw [eq,map_smul,trace_one,smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast (finrank_pos (R := ℂ) (M := L)).ne')

theorem center_zero (ht : TangentTraceFaithful J) {Z : End ℂ V} (hz : Z ∈ derivedSpace J)
    (hc : ∀ X, Tangent J X → Commute Z X) : Z = 0 := by
  have hn : IsNilpotent Z := by
    refine ⟨finrank ℂ V,?_⟩
    suffices h : (⊤ : Submodule ℂ V) ≤ ker (Z ^ finrank ℂ V) from
      LinearMap.ext fun x => h Submodule.mem_top
    rw [← Z.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro z
    rw [Z.maxGenEigenspace_eq_genEigenspace_finrank]
    by_cases he : Z.HasGenEigenvalue z (finrank ℂ V)
    · rw [central_eigen_zero hz hc z (End.hasEigenvalue_of_hasGenEigenvalue he)]
      simp [End.genEigenspace_nat]
    have e : Z.genEigenspace z (finrank ℂ V) = ⊥ := not_ne_iff.mp he
    rw [e];exact bot_le
  apply ht Z (derivedTangent J Z hz)
  intro X hx
  exact isNilpotent_iff_eq_zero.mp
    (isNilpotent_trace_of_isNilpotent ((hc X hx).isNilpotent_mul_right hn))
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {J : Subgroup (End ℂ V)ˣ}

theorem split_tangent (ht : TangentTraceFaithful J) (X : End ℂ V) (hx : Tangent J X) :
    ∃ Y ∈ derivedSpace J, ∀ Z, Tangent J Z → Commute (X-Y) Z := by
  let L := derivedSpace J
  let f : L →ₗ[ℂ] Module.Dual ℂ L :=
    { toFun := fun Y => (trace ℂ V).comp ((mulLeft ℂ Y.val).comp L.subtype)
      map_add' := by intro Y Z;ext W;simp [add_mul]
      map_smul' := by intro c Y;ext Z;simp }
  have hi : Function.Injective f := by
    rw [← ker_eq_bot,eq_bot_iff]
    intro Y hy
    change f Y = 0 at hy
    change Y = 0
    apply Subtype.ext
    exact center_zero ht Y.property (fun _ hz =>
      tangent_center ht (derivedTangent _ _ Y.property)
        (fun W hw => DFunLike.congr_fun hy (⟨W,hw⟩ : L)) hz)
  have hs := (injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℂ L = finrank ℂ (Module.Dual ℂ L) by simp)).mp hi
  obtain ⟨Y,hy⟩ := hs ((trace ℂ V).comp ((mulLeft ℂ X).comp L.subtype))
  obtain ⟨K,hK⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J
  refine ⟨Y.val,Y.property,fun _ hz => tangent_center ht ((hK _).mp
    (K.sub_mem ((hK _).mpr hx) ((hK _).mpr (derivedTangent J _ Y.property)))) ?_ hz⟩
  intro W hw
  rw [sub_mul,map_sub,sub_eq_zero]
  exact (DFunLike.congr_fun hy (⟨W,hw⟩ : L)).symm

theorem derived_center_zero (ht : TangentTraceFaithful J) {Z : End ℂ V}
    (hz : Z ∈ derivedSpace J) (hc : ∀ Y ∈ derivedSpace J, Commute Z Y) : Z = 0 := by
  apply center_zero ht hz
  intro X hx
  obtain ⟨Y,hy,he⟩ := split_tangent ht X hx
  simpa using ((he Z (derivedTangent _ _ hz)).symm.add_right (hc Y hy))
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
open Module Integration
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
variable {F : Type} [Field F] {m n r : ℕ} (B : MatrixFrame F m)
  {G : QuasiSplitModel F n}

def derivedAction : inside B.G B.J →* End ℂ (derivedLie B.J) where
  toFun a := (inducedAdjoint (derivedLie B.J) B.G
    (fun u hu => derivedConjugation B.J u (B.normal u hu)) a.val).toLinearEquiv.toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change conjMap 1 x.val = x.val
    simp [conj_apply]
  map_mul' a b := LinearMap.ext fun x => (adjMultiplication (derivedLie B.J) B.G (fun u hu => derivedConjugation B.J u (B.normal u hu)) a.val b.val x).symm

theorem conjugation_read (X : End ℂ (Fin m → ℂ)) (l : Dual ℂ (End ℂ (Fin m → ℂ))) :
    ∃ f : regularTuples B.G 1, ∀ a : B.G, f.val (fun _ => a) = l (conjMap a.val X) := by
  let b := finBasis ℂ (End ℂ (Fin m → ℂ))
  let p : TuplePolynomial (End ℂ (Fin m → ℂ)) 1 := ∑ i,
    MvPolynomial.X (0,true,b.coord i) *
    MvPolynomial.X (0,false,l.comp (LinearMap.mulLeft ℂ (b i * X)))
  refine ⟨⟨tupleFunction B.G p,⟨p,rfl⟩⟩,fun a => ?_⟩
  change tupleEval p (fun _ => a.val) = _
  simp only [p,tupleEval,map_sum,map_mul,MvPolynomial.eval_X,ite_true,Bool.false_eq_true,
    ite_false,LinearMap.comp_apply,LinearMap.mulLeft_apply,conj_apply]
  refine Eq.trans ?_ (congrArg (fun u => l (u * X * (a.val⁻¹).val)) (b.sum_repr a.val.val))
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  rfl

theorem derived_rational : RationalSingle (derivedAction B) := by
  intro x l
  let L := derivedSpace B.J
  obtain ⟨M,e⟩ := exists_isCompl L
  let p := L.projectionOnto M e
  obtain ⟨f,hf⟩ := conjugation_read B x.val (l.comp p)
  refine ⟨f,fun a => (hf a.val).trans ?_⟩
  exact congrArg l (Submodule.projectionOnto_apply_left e (derivedAction B a x))
end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
open Module Integration PolynomialFlow
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
  {G : QuasiSplitModel F n}
  {d : Square m →ₗ[ℂ] End ℂ (derivedLie B.J)}
  (hd : SingleDiff (derivedAction B) d)

include hd in
theorem derived_diff {Y : Square m} (hy : Y ∈ lieSpace (neutral B))
    (x : derivedLie B.J) :
    (d Y x).val = lin Y * x.val - x.val * lin Y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub]
  let f : End ℂ (derivedLie B.J) →ₗ[ℂ] ℂ :=
    { toFun := fun A => l (A x).val
      map_add' := fun _ _ => map_add l _ _
      map_smul' := fun _ _ => map_smul l _ _ }
  have he (z : ℂ) : f (derivedAction B (expInside hy z)) =
      l (conjMap (exponentialUnit (lin Y) z) x.val) := by
    change l (conjMap (asGL m (expMatrix Y z)) x.val) = _
    rw [expMatrix,MulEquiv.apply_symm_apply]
  have e := hd.exp hy f
  simp_rw [he] at e
  exact sub_eq_zero.mpr (e.unique (conjugation_velocity (lin Y) x.val l))

include hd in
theorem derived_diff_ad (Y : Square m) (hy : Y ∈ lieSpace (neutral B))
    (Z : derivedLie B.J) (hc : ∀ X, Tangent B.J X → Commute (lin Y - Z.val) X) :
    d Y = LieAlgebra.ad ℂ (derivedLie B.J) Z := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [derived_diff hd hy x]
  change _ = Z.val * x.val - x.val * Z.val
  have h := (hc x.val (derivedTangent _ _ x.property)).eq
  rw [sub_mul,mul_sub] at h
  rw [← sub_eq_zero,show lin Y * x.val - x.val * lin Y - (Z.val * x.val - x.val * Z.val) =
    (lin Y * x.val - Z.val * x.val) - (x.val * lin Y - x.val * Z.val) by abel,h,sub_self]
end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
open Module Integration LieAlgebra
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
  {G : QuasiSplitModel F n}

theorem based_killing (D : BasedDual G B r) : LieAlgebra.IsKilling ℂ (derivedLie B.J) := by
  have ht := based_faithful D
  obtain ⟨d,hd⟩ := single_derivative (derived_rational B)
  constructor
  apply bot_unique
  intro Z hz
  have he := (LieIdeal.mem_killingCompl ℂ (derivedLie B.J) ⊤).mp hz
  obtain ⟨X,hx⟩ := (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).surjective Z.val
  change lin X = Z.val at hx
  have hX : X ∈ lieSpace (neutral B) := tangent_to_lie (hx.symm ▸ derivedTangent B.J Z.val Z.property)
  have ha : d X = LieAlgebra.ad ℂ (derivedLie B.J) Z :=
    derived_diff_ad hd X hX Z (by intro x _;rw [hx,sub_self];exact Commute.zero_left _)
  have dz : d X = 0 := by
    apply hd.trace_faithful D.target (derived_rational B) D.red
    refine ⟨hX,?_⟩
    intro Y hy
    obtain ⟨U,hu,hc⟩ := split_tangent ht _ (lie_tangent hy)
    let W : derivedLie B.J := ⟨U,hu⟩
    rw [ha,derived_diff_ad hd Y hy W hc]
    rw [LinearMap.trace_mul_comm]
    exact he W (LieSubmodule.mem_top W)
  change Z = 0
  apply Subtype.ext
  apply derived_center_zero ht Z.property
  intro Y hy
  have h := DFunLike.congr_fun dz (⟨Y,hy⟩ : derivedLie B.J)
  rw [ha] at h
  exact sub_eq_zero.mp (congrArg (fun y : derivedLie B.J => y.val) h)
end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {G : QuasiSplitModel F n} (D : BasedDual G B r)
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))

include D

theorem based_completion : ∃ ψ, Completes P ψ :=
  completion_of_derived P (Reynolds.based_killing D)
    (nilpotent_in_derived (Reynolds.based_faithful D) P.tangent P.nilpotent)
end ResearchSupport.Defs.Ramanujan.C3

theorem Conjectures.GeneralizedRamanujan.BasedDualCompletion : (by
  classical
  exact ∀ (F : Type) [Field F] (n m r : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m)
    (_D : ResearchSupport.Defs.Ramanujan.C3.BasedDual G B r) (v : ResearchSupport.Defs.Ramanujan.C3.Place F) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v)
    (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)), ∃ ψ, ResearchSupport.Defs.Ramanujan.C3.Completes P ψ) := by
  intro F _ n m r G B D v p P
  exact ResearchSupport.Defs.Ramanujan.C3.based_completion D p P
