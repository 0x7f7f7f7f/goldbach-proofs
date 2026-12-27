import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Adeles

/-! Matrix presentations of quasi-split connected reductive groups, IV C3.
Both the matrix and its inverse are coordinates. Geometric reducedness
is imposed by descent of the full vanishing ideal over the algebraic
closure, not by testing equations only on the ground-field points. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
abbrev MatGroup (n : ℕ) (F : Type) [Field F] := Matrix.GeneralLinearGroup (Fin n) F
abbrev MatrixSlot (n : ℕ) := Bool × Fin n × Fin n
abbrev Reg (n : ℕ) (F : Type) [Field F] := MvPolynomial (MatrixSlot n) F

variable {F K L : Type} [Field F] [Field K] [Field L] {n : ℕ}

def entriesInv (x : MatGroup n K) (i : MatrixSlot n) : K :=
  if i.1 then x.val i.2.1 i.2.2 else (x⁻¹).val i.2.1 i.2.2

def ZClosed (H : Subgroup (MatGroup n K)) : Prop :=
  ∀ x : MatGroup n K, (∀ p : Reg n K, (∀ h ∈ H, eval (entriesInv h) p = 0) →
    eval (entriesInv x) p = 0) → x ∈ H

def ZIrreducible (H : Subgroup (MatGroup n K)) : Prop :=
  ∀ p q : Reg n K, (∃ h ∈ H, eval (entriesInv h) p ≠ 0) →
    (∃ h ∈ H, eval (entriesInv h) q ≠ 0) →
    ∃ h ∈ H, eval (entriesInv h) p ≠ 0 ∧ eval (entriesInv h) q ≠ 0

def NormalIn (U H : Subgroup (MatGroup n K)) : Prop :=
  U ≤ H ∧ ∀ g ∈ H, ∀ x ∈ U, g*x*g⁻¹ ∈ U

def AllUnipotent (U : Subgroup (MatGroup n K)) : Prop :=
  ∀ x ∈ U, IsNilpotent (x.val - 1)

def GeomReductive (H : Subgroup (MatGroup n K)) : Prop :=
  ZClosed H ∧ ZIrreducible H ∧ ∀ U, ZClosed U → ZIrreducible U →
    NormalIn U H → AllUnipotent U → U = ⊥

def IsBorelOf (B H : Subgroup (MatGroup n K)) : Prop :=
  B ≤ H ∧ ZClosed B ∧ ZIrreducible B ∧ Group.IsSolvable B ∧
    ∀ C : Subgroup (MatGroup n K), B ≤ C → C ≤ H → ZClosed C → ZIrreducible C →
      Group.IsSolvable C → C = B

def IsUnipotentRadicalOf (U H : Subgroup (MatGroup n K)) : Prop :=
  ZClosed U ∧ ZIrreducible U ∧ NormalIn U H ∧ AllUnipotent U ∧
    ∀ R, ZClosed R → ZIrreducible R → NormalIn R H → AllUnipotent R → R ≤ U

structure GroupModel (F : Type) [Field F] (n : ℕ) where
  equations : Set (Reg n F)
  points : ∀ (K : Type) [Field K] [Algebra F K], Subgroup (MatGroup n K)
  cut : ∀ (K : Type) [Field K] [Algebra F K] (x : MatGroup n K),
    x ∈ points K ↔ ∀ p ∈ equations, eval₂ (algebraMap F K) (entriesInv x) p = 0
  geometricIdeal : ∀ p : Reg n (AlgebraicClosure F),
    (∀ x ∈ points (AlgebraicClosure F), eval (entriesInv x) p = 0) →
    p ∈ Ideal.span (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) '' equations)

abbrev GroupModel.geom (H : GroupModel F n) := H.points (AlgebraicClosure F)

structure QuasiSplitModel (F : Type) [Field F] (n : ℕ) where
  group : GroupModel F n
  borel : GroupModel F n
  reductive : GeomReductive group.geom
  definedBorel : IsBorelOf borel.geom group.geom

def IsProperParabolic (G : QuasiSplitModel F n) (P : GroupModel F n) : Prop :=
  P.geom < G.group.geom ∧ ∃ B, IsBorelOf B G.group.geom ∧ B ≤ P.geom

variable [Algebra F K] [Algebra F L]

theorem modelBaseChange (H : GroupModel F n) (f : K →ₐ[F] L) (x : MatGroup n K) :
    Matrix.GeneralLinearGroup.map f.toRingHom x ∈ H.points L ↔ x ∈ H.points K := by
  rw [H.cut,H.cut]
  have eq : entriesInv (Matrix.GeneralLinearGroup.map f.toRingHom x) =
      f.toRingHom ∘ entriesInv x := by
    funext i
    unfold entriesInv
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  rw [eq]
  have he : f.toRingHom.comp (algebraMap F K) = algebraMap F L :=
    RingHom.ext fun a => f.commutes a
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  rw [← he,← eval₂_comp_left]
  exact map_eq_zero_iff _ f.injective

theorem modelClosed (H : GroupModel F n) : ZClosed (H.points K) := by
  intro x hx
  rw [H.cut]
  intro p hp
  rw [eval₂_eq_eval_map]
  apply hx
  intro y hy
  rw [← eval₂_eq_eval_map]
  exact (H.cut K y).mp hy p hp

theorem geometricInclusion (H G : GroupModel F n) (h : H.geom ≤ G.geom) :
    H.points K ≤ G.points K := by
  let L := AlgebraicClosure K
  let f : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  let i : K →ₐ[F] L := IsScalarTower.toAlgHom F K L
  intro x hx
  rw [← modelBaseChange G i x]
  let y := Matrix.GeneralLinearGroup.map i.toRingHom x
  have hy : y ∈ H.points L := (modelBaseChange H i x).mpr hx
  let ev := eval₂Hom f.toRingHom (entriesInv y)
  have he (p : Reg n F) : ev (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p) =
      eval₂ (algebraMap F L) (entriesInv y) p := by
    unfold ev
    rw [eval₂Hom_map_hom,show f.toRingHom.comp (algebraMap F (AlgebraicClosure F)) =
      algebraMap F L from RingHom.ext fun a => f.commutes a]
    rfl
  have hi : Ideal.span (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) '' H.equations)
      ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,he]
    exact (H.cut L y).mp hy p hp
  change y ∈ G.points L
  rw [G.cut]
  intro p hp
  rw [← he,← RingHom.mem_ker]
  apply hi
  apply H.geometricIdeal
  intro a ha
  rw [← eval₂_eq_eval_map]
  exact (G.cut _ a).mp (h ha) p hp

end
end ResearchSupport.Defs.Ramanujan.C3



namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Filter
open scoped RestrictedProduct
variable {F K : Type} [Field F] [Field K] {n : ℕ}

def integralGL (v : ValuationSubring K) (n : ℕ) : Subgroup (MatGroup n K) where
  carrier := {x | (∀ i j, x.val i j ∈ v) ∧ (∀ i j, (x⁻¹).val i j ∈ v)}
  one_mem' := by
    have ho : ∀ i j, (1 : Matrix (Fin n) (Fin n) K) i j ∈ v := by
      intro i j
      rw [Matrix.one_apply]
      split <;> simp
    exact ⟨ho,by rw [inv_one]; exact ho⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨fun i j => ?_,fun i j => ?_⟩
    · rw [Units.val_mul,Matrix.mul_apply]
      exact v.sum_mem fun k _ => mul_mem (hx.1 i k) (hy.1 k j)
    · rw [mul_inv_rev,Units.val_mul,Matrix.mul_apply]
      exact v.sum_mem fun k _ => mul_mem (hy.2 i k) (hx.2 k j)
  inv_mem' := by
    intro x hx
    exact ⟨hx.2,by rw [inv_inv];exact hx.1⟩

namespace GroupModel
variable (H : GroupModel F n)

def localPoints (v : Ramanujan.Place F) : Subgroup (MatGroup n (LocalField v)) :=
  letI : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  H.points (LocalField v)

def level (v : Ramanujan.Place F) : Subgroup (H.localPoints v) :=
  (integralGL (LocalIntegers v) n).comap (H.localPoints v).subtype

abbrev adelic := AdelicGroup H.level

def atLocal (v : Ramanujan.Place F) : H.points F →* H.localPoints v := by
  letI : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  let i : F →ₐ[F] LocalField v := Algebra.ofId F (LocalField v)
  exact ((Matrix.GeneralLinearGroup.map i.toRingHom).comp (H.points F).subtype).codRestrict
    (H.localPoints v) (fun x => (modelBaseChange H i x.val).mpr x.property)

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
include k in
theorem integralAtAlmostAll (x : H.points F) :
    ∀ᶠ v in cofinite, H.atLocal v x ∈ H.level v := by
  have he (y : MatGroup n F) :
      ∀ᶠ v : Ramanujan.Place F in cofinite, ∀ i j, embedLocal v (y.val i j) ∈ LocalIntegers v := by
    simp only [Filter.eventually_all]
    exact fun i j => integralAlmostEverywhere k _
  filter_upwards [he x.val,he (x.val⁻¹)] with v hv hi
  exact ⟨hv,hi⟩

def diagonal : H.points F →* H.adelic where
  toFun x := ⟨fun v => H.atLocal v x,H.integralAtAlmostAll k x⟩
  map_one' := by apply RestrictedProduct.ext; intro v; exact (H.atLocal v).map_one
  map_mul' x y := by apply RestrictedProduct.ext; intro v; exact (H.atLocal v).map_mul x y

end GroupModel
end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3.GroupModel
open Filter
noncomputable section
variable {F : Type} [Field F] {n : ℕ} {H G : GroupModel F n} (h : H.geom ≤ G.geom)

include h in
theorem localInclusion (v : Ramanujan.Place F) : H.localPoints v ≤ G.localPoints v := by
  letI : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  exact geometricInclusion H G h

def localMap (h : H.geom ≤ G.geom) (v : Ramanujan.Place F) :
    H.localPoints v →* G.localPoints v := Subgroup.inclusion (localInclusion h v)

def adelicMap (h : H.geom ≤ G.geom) : H.adelic →* G.adelic where
  toFun x := ⟨fun v => localMap h v (x v),by
    filter_upwards [x.property] with v hv
    exact hv⟩
  map_one' := by apply RestrictedProduct.ext; intro v; exact (localMap h v).map_one
  map_mul' x y := by apply RestrictedProduct.ext; intro v; exact (localMap h v).map_mul _ _

theorem adelicMap_injective (h : H.geom ≤ G.geom) : Function.Injective (adelicMap h) := by
  intro x y he
  apply RestrictedProduct.ext
  intro v
  exact Subtype.ext (congrArg (fun z : G.adelic => (z v).val) he)

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem adelicMap_diagonal (h : H.geom ≤ G.geom) (x : H.points F) :
    adelicMap h (H.diagonal k x) = G.diagonal k (Subgroup.inclusion (geometricInclusion H G h) x) := by
  apply RestrictedProduct.ext
  intro v
  rfl

theorem preimage_diagonal (h : H.geom ≤ G.geom) (v : Ramanujan.Place F) :
    (G.diagonal k).range.comap (adelicMap h) = (H.diagonal k).range := by
  ext x
  constructor
  · rintro ⟨y,hy⟩
    letI : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    let i : F →ₐ[F] LocalField v := Algebra.ofId F (LocalField v)
    have hxy : Matrix.GeneralLinearGroup.map i.toRingHom y.val = (x v).val :=
      congrArg (fun z : G.adelic => (z v).val) hy
    have hm : y.val ∈ H.points F := (modelBaseChange H i y.val).mp
      (hxy.symm ▸ (x v).property)
    refine ⟨⟨y.val,hm⟩,adelicMap_injective h ?_⟩
    rw [adelicMap_diagonal]
    exact hy
  · rintro ⟨y,rfl⟩
    exact ⟨_,(adelicMap_diagonal k h y).symm⟩

end
end ResearchSupport.Defs.Ramanujan.C3.GroupModel


namespace ResearchSupport.Defs.Ramanujan.C3.GroupModel
open MeasureTheory
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (G : GroupModel F n)
variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def fixedSpace {A : Type} [Group A] (π : A →* Module.End ℂ V) (K : Subgroup A) :
    Submodule ℂ V :=
  { add_mem' hx hy a ha := by rw [map_add,hx a ha,hy a ha]
    carrier := {x | ∀ a ∈ K, π a x = x}
    zero_mem' a _ := map_zero _
    smul_mem' r _ hx a ha := by rw [map_smul,hx a ha] }

def SmoothAdmissibleUnitary {A : Type} [Group A] [TopologicalSpace A]
    (π : A →* Module.End ℂ V) : Prop :=
  SmoothIrreducible π ∧ (∀ x, SmoothVector π x) ∧ IsUnitaryAction π ∧ HasUnitaryCenter π ∧
    ∀ K : Subgroup A, IsOpen (K : Set A) → IsCompact (K : Set A) →
      FiniteDimensional ℂ (fixedSpace π K)

abbrev cosets := G.adelic ⧸ (G.diagonal k).range

def InvariantProbability (μ : @Measure (G.cosets k) (borel _)) : Prop :=
  letI : MeasurableSpace (G.cosets k) := borel _
  IsProbabilityMeasure μ ∧ SMulInvariantMeasure G.adelic (G.cosets k) μ

variable {G} (π : G.adelic →* Module.End ℂ V) (e : V →ₗ[ℂ] ℂ)

def RationalEval : Prop := ∀ g ∈ (G.diagonal k).range, ∀ x, e (π g x) = e x

def periodValue {U : GroupModel F n} (h : U.geom ≤ G.geom) (ψ : U.adelic →* ℂˣ)
    (x : V) (u : U.adelic) : ℂ := (ψ u : ℂ) * e (π (adelicMap h u)⁻¹ x)

def HasPeriod {U : GroupModel F n} (h : U.geom ≤ G.geom) (ψ : U.adelic →* ℂˣ)
    (L : V → ℂ) : Prop :=
  letI : MeasurableSpace (U.cosets k) := borel _
  (U.diagonal k).range ≤ ψ.ker ∧
    ∃ μ : Measure (U.cosets k), U.InvariantProbability k μ ∧ ∀ x,
      Integrable (fun q => periodValue π e h ψ x q.out) μ ∧
      (∫ q, periodValue π e h ψ x q.out ∂μ) = L x

theorem period_lift (he : RationalEval k π e) {U : GroupModel F n} (h : U.geom ≤ G.geom)
    (ψ : U.adelic →* ℂˣ) (hp : (U.diagonal k).range ≤ ψ.ker) (x : V) (u : U.adelic) :
    periodValue π e h ψ x (u : U.cosets k).out = periodValue π e h ψ x u := by
  have heq : (u : U.cosets k) = ↑((u : U.cosets k).out) := (Quotient.out_eq _).symm
  obtain ⟨y,hy⟩ := QuotientGroup.eq.mp heq
  have ha : (u : U.cosets k).out = u * U.diagonal k y := by rw [hy,mul_inv_cancel_left]
  have hb : ψ (U.diagonal k y) = 1 := hp ⟨y,rfl⟩
  have hc : adelicMap h (U.diagonal k y) ∈ (G.diagonal k).range :=
    ⟨_,(adelicMap_diagonal k h y).symm⟩
  unfold periodValue
  rw [ha,map_mul,hb,mul_one,map_mul,mul_inv_rev,map_mul,mul_apply_eq_comp,
    he _ ((G.diagonal k).range.inv_mem hc)]

end
end ResearchSupport.Defs.Ramanujan.C3.GroupModel


namespace ResearchSupport.Defs.Ramanujan.C3
open MeasureTheory GroupModel
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (G : QuasiSplitModel F n)
variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def AlgebraicDerived (D U : GroupModel F n) : Prop :=
  D.geom ≤ U.geom ∧ ∀ H : Subgroup (MatGroup n (AlgebraicClosure F)), ZClosed H →
    (D.geom ≤ H ↔ ∀ x ∈ U.geom, ∀ y ∈ U.geom, x*y*x⁻¹*y⁻¹ ∈ H)

/-- Test the simple-root orbits separately, including at the bad places. -/
def RegularCharacter (U : GroupModel F n) (ψ : U.adelic →* ℂˣ) : Prop := by
  classical
  exact Continuous ψ ∧ (∀ u, ‖(ψ u : ℂ)‖ = 1) ∧
    (∃ (D : GroupModel F n) (hd : AlgebraicDerived D U), ∀ d, ψ (adelicMap hd.1 d) = 1) ∧
    ∀ P, IsProperParabolic G P → G.borel.geom ≤ P.geom →
      ∃ (R : GroupModel F n) (h : R.geom ≤ U.geom), IsUnipotentRadicalOf R.geom P.geom ∧
        ∀ v : Ramanujan.Place F, ∃ r, ψ (adelicMap h (atPlace R.level v r)) ≠ 1

variable (π : G.group.adelic →* Module.End ℂ V) (e : V →ₗ[ℂ] ℂ)

def Cuspidal : Prop :=
  ∀ P, IsProperParabolic G P →
    ∃ (U : GroupModel F n) (h : U.geom ≤ G.group.geom),
      IsUnipotentRadicalOf U.geom P.geom ∧ HasPeriod k π e h 1 0

def GloballyGeneric : Prop :=
  ∃ (U : GroupModel F n) (h : U.geom ≤ G.group.geom) (ψ : U.adelic →* ℂˣ) (L : V → ℂ),
    IsUnipotentRadicalOf U.geom G.borel.geom ∧ RegularCharacter G U ψ ∧
      HasPeriod k π e h ψ L ∧ L ≠ 0

def CompactModuloCenter : Prop :=
  ∀ x, ∃ C : Set G.group.adelic, IsCompact C ∧ ∀ g, e (π g x) ≠ 0 →
    ∃ (γ : G.group.points F) (z : Subgroup.center G.group.adelic) (c : G.group.adelic),
      c ∈ C ∧ g = G.group.diagonal k γ * z.val * c

def GenericUnitaryCusp : Prop :=
  SmoothAdmissibleUnitary π ∧ ∃ e : V →ₗ[ℂ] ℂ, e ≠ 0 ∧ RationalEval k π e ∧
    CompactModuloCenter G k π e ∧ Cuspidal G k π e ∧ GloballyGeneric G k π e

variable (v : Ramanujan.Place F) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (τ : G.group.localPoints v →* Module.End ℂ W)

def LocalFactor : Prop := by
  classical
  exact SmoothAdmissibleUnitary τ ∧ OccursAt G.group.level v π τ

def TemperedAt : Prop :=
  let A := G.group.localPoints v
  letI : MeasurableSpace (A ⧸ Subgroup.center A) := borel _
  ∃ μ : Measure (A ⧸ Subgroup.center A), Measure.IsHaarMeasure μ ∧ CoefficientBound τ μ

end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)

structure RationalCharacter where
  p : Reg n F
  χ : ∀ (K : Type) [Field K] [Algebra F K], H.points K →* Kˣ
  value : ∀ (K : Type) [Field K] [Algebra F K] (x : H.points K),
    (χ K x : K) = eval₂ (algebraMap F K) (entriesInv x.val) p

structure NormalizedOrders (F : Type) [Field F] where
  ord : ∀ v : Ramanujan.Place F, (LocalField v)ˣ →* Multiplicative ℤ
  onto : ∀ v, Function.Surjective (ord v)
  integral : ∀ v x, 0 ≤ (ord v x).toAdd ↔ x.val ∈ LocalIntegers v

variable {H}
def RationalCharacter.component (c : RationalCharacter H) (v : Ramanujan.Place F) :
    H.localPoints v →* (LocalField v)ˣ :=
  letI : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  c.χ (LocalField v)

def orderAt (o : NormalizedOrders F) (c : RationalCharacter H) (g : H.adelic)
    (v : Ramanujan.Place F) : ℤ :=
  (o.ord v (c.component v (g v))).toAdd

def placeDegree (k : Type) [Field k] [Finite k] (v : Ramanujan.Place F) : ℕ :=
  Nat.log (Nat.card k) (Nat.card (IsLocalRing.ResidueField v.val))

def characterDegree (k : Type) [Field k] [Finite k]
    (o : NormalizedOrders F) (c : RationalCharacter H) (g : H.adelic) : ℤ :=
  ∑ᶠ v, (placeDegree k v : ℤ) * orderAt o c g v

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

def UnitaryDegreeCharacter (η : H.adelic →* ℂˣ) : Prop :=
  (H.diagonal k).range ≤ η.ker ∧ IsOpen (η.ker : Set H.adelic) ∧
  ∃ (o : NormalizedOrders F) (d : ℕ) (c : Fin d → RationalCharacter H) (z : Fin d → ℂˣ),
    (∀ i, ‖(z i : ℂ)‖ = 1) ∧
    (∀ i g, (Function.support (orderAt o (c i) g)).Finite) ∧
    ∀ g, η g = ∏ i, z i ^ characterDegree k o (c i) g

variable {A V : Type} [Group A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def twistAction (π : A →* Module.End ℂ V) (η : A →* ℂˣ) : A →* Module.End ℂ V where
  toFun g := (η g : ℂ) • π g
  map_one' := by simp
  map_mul' g h := by ext x; simp [mul_apply_eq_comp,mul_smul]; exact smul_comm _ _ _

def FiniteCenterAction (π : A →* Module.End ℂ V) : Prop :=
  Set.Finite (Set.range fun z : Subgroup.center A => π z.val)

def CenterNormalization (π : H.adelic →* Module.End ℂ V) (η : H.adelic →* ℂˣ) : Prop :=
  UnitaryDegreeCharacter k η ∧ FiniteCenterAction (twistAction π η)

theorem twist_cancel (π : A →* Module.End ℂ V) (η θ : A →* ℂˣ)
    (h : ∀ g, θ g = (η g)⁻¹) : twistAction (twistAction π η) θ = π := by
  apply MonoidHom.ext
  intro g
  change (θ g : ℂ) • (η g : ℂ) • π g = _
  rw [h,← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
abbrev Weight (r : ℕ) := Fin r → ℤ
abbrev SplitPoints (r : ℕ) (K : Type) [Field K] := Fin r → Kˣ
variable {r n : ℕ} {K : Type} [Field K]
def pairing (a b : Weight r) : ℤ := ∑ i, a i * b i
def wtEval (a : Weight r) (t : SplitPoints r K) : Kˣ := ∏ i, t i ^ a i
def coEval (b : Weight r) (z : Kˣ) : SplitPoints r K := fun i => z ^ b i
theorem eval_pair (a b : Weight r) (z : Kˣ) :
    wtEval a (coEval b z) = z ^ pairing a b := by
  simp only [wtEval,coEval,pairing,← zpow_mul,mul_comm (b _)]
  generalize (Finset.univ : Finset (Fin r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]
theorem pairing_comm (a b : Weight r) : pairing a b = pairing b a := by
  simp only [pairing,mul_comm]
def LaurentCoord (f : SplitPoints r K → K) : Prop :=
  ∃ (s : Finset (Weight r)) (c : Weight r → K),
    ∀ t, f t = ∑ a ∈ s, c a * (wtEval a t : K)

abbrev GLPoints (n : ℕ) (K : Type) [Field K] := Matrix.GeneralLinearGroup (Fin n) K
structure TorusChart (r : ℕ) (H : Subgroup (GLPoints n K)) where
  t : SplitPoints r K →* GLPoints n K
  inside : t.range ≤ H
  injective : Function.Injective t
  regular : ∀ i j, LaurentCoord fun x => (t x).val i j
  inverse : ∀ i, ∃ p : MvPolynomial (Bool × Fin n × Fin n) K, ∀ x,
    MvPolynomial.eval (fun b => if b.1 then (t x).val b.2.1 b.2.2
      else ((t x)⁻¹).val b.2.1 b.2.2) p = (x i : K)
  maximal : ∀ g ∈ H, (∀ x, g * t x = t x * g) → g ∈ t.range

variable {H : Subgroup (GLPoints n K)} (T : TorusChart r H)
def RootMap (B : Subgroup (GLPoints n K)) (a : Weight r) (u : K → GLPoints n K) : Prop :=
  a ≠ 0 ∧ u 0 = 1 ∧ (∀ x y, u (x+y) = u x * u y) ∧ (∀ x, u x ∈ B) ∧
  (∀ i j, ∃ p : Polynomial K, ∀ x, (u x).val i j = p.eval x) ∧
  (∃ p : MvPolynomial (Fin n × Fin n) K, ∀ x,
    MvPolynomial.eval (fun b => (u x).val b.1 b.2) p = x) ∧
  ∀ t x, T.t t * u x * (T.t t)⁻¹ = u ((wtEval a t : K) * x)

def Positive (B : Subgroup (GLPoints n K)) (a : Weight r) : Prop :=
  ∃ u, RootMap T B a u

def SimpleWeight (B : Subgroup (GLPoints n K)) (a : Weight r) : Prop :=
  Positive T B a ∧ ¬ ∃ b c, Positive T B b ∧ Positive T B c ∧ b+c = a

def CorootOf (a b : Weight r) : Prop :=
  pairing a b = 2 ∧ ∃ g ∈ H, ∀ t, g * T.t t * g⁻¹ =
    T.t (t * coEval b (wtEval a t)⁻¹)
end
end ResearchSupport.Defs.Ramanujan.C3


/-! Normalized smooth induction by right translation, EDGE II V1.
The modulus is measured on the unipotent radical by forward conjugation.
No topology on the vector space of the inducing representation is used. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MeasureTheory
variable {A : Type} [Group A] [TopologicalSpace A]

structure LeviDecomposition (A : Type) [Group A] [TopologicalSpace A] where
  P : Subgroup A
  L : Subgroup A
  U : Subgroup A
  le : L ≤ P
  proj : P →* L
  retract : ∀ l : L, proj (Subgroup.inclusion le l) = l
  radical : proj.ker.map P.subtype = U
  continuous : Continuous proj
  closed : IsClosed (P : Set A)
  compact : IsCompact (Set.univ : Set (A ⧸ P))

namespace LeviDecomposition
variable (D : LeviDecomposition A)

def HalfModulus (δ : D.P →* ℂˣ) : Prop :=
  letI : MeasurableSpace D.U := borel _
  (∀ p, 0 < (δ p : ℂ).re ∧ (δ p : ℂ).im = 0) ∧
  ∃ μ : Measure D.U, Measure.IsHaarMeasure μ ∧ ∀ (p : D.P) (S : Set D.U), MeasurableSet S →
    μ {u | ∃ x ∈ S, u.val = p.val * x.val * p.val⁻¹} =
      ENNReal.ofReal ((δ p : ℂ).re ^ 2) * μ S

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : D.L →* Module.End ℂ V) (δ : D.P →* ℂˣ)

def inductionSpace : Submodule ℂ (A → V) :=
  { add_mem' := by
      rintro f g ⟨hf,K,hK,fK⟩ ⟨hg,J,hJ,gJ⟩
      refine ⟨fun p a => ?_, K ⊓ J, hK.inter hJ, ?_⟩
      · simp only [Pi.add_apply,hf,hg,map_add,smul_add]
      · intro k hk a
        simp only [Pi.add_apply,fK k hk.1,gJ k hk.2]
    carrier := {f | (∀ p : D.P, ∀ g, f (p.val * g) = (δ p : ℂ) • σ (D.proj p) (f g)) ∧
      ∃ K : Subgroup A, IsOpen (K : Set A) ∧ ∀ k ∈ K, ∀ g, f (g*k) = f g}
    zero_mem' := by
      refine ⟨by simp,⊤,isOpen_univ,by simp⟩
    smul_mem' := by
      rintro r f ⟨hf,K,hK,fK⟩
      refine ⟨fun p a => ?_,K,hK,?_⟩
      · simp only [Pi.smul_apply,hf,map_smul]
        exact smul_comm _ _ _
      · intro k hk a
        simp only [Pi.smul_apply,fK k hk] }

variable [IsTopologicalGroup A]
def translate (a : A) : Module.End ℂ (D.inductionSpace σ δ) where
  toFun f := ⟨fun g => f.val (g*a), by
    obtain ⟨hf,K,hK,fK⟩ := f.property
    refine ⟨fun p g => ?_,K.comap (MulAut.conj a⁻¹).toMonoidHom,?_,?_⟩
    · simpa only [mul_assoc] using hf p (g*a)
    · exact hK.preimage (show Continuous (fun x => a⁻¹*x*(a⁻¹)⁻¹) by fun_prop)
    · intro k hk g
      have hh := fK (a⁻¹*k*(a⁻¹)⁻¹) hk (g*a)
      simpa [mul_assoc] using hh⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def normalizedInduction : A →* Module.End ℂ (D.inductionSpace σ δ) where
  toFun := D.translate σ δ
  map_one' := by
    ext f g
    change f.val (g*1) = f.val g
    rw [mul_one]
  map_mul' a b := by
    ext f g
    change f.val (g*(a*b)) = f.val ((g*a)*b)
    rw [mul_assoc]

end LeviDecomposition
end
end ResearchSupport.Defs.Ramanujan.C3



namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MeasureTheory GroupModel
variable {A : Type} [Group A] [TopologicalSpace A]
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def SquareIntegrableModCenter (π : A →* Module.End ℂ W) : Prop :=
  letI : MeasurableSpace (A ⧸ Subgroup.center A) := borel _
  SmoothAdmissibleUnitary π ∧ ∃ μ : Measure (A ⧸ Subgroup.center A), Measure.IsHaarMeasure μ ∧
    ∀ x y, ∃ c, Descends π x y c ∧ MemLp c 2 μ

def TemperedUnitary (π : A →* Module.End ℂ W) : Prop :=
  letI : MeasurableSpace (A ⧸ Subgroup.center A) := borel _
  SmoothAdmissibleUnitary π ∧ ∃ μ : Measure (A ⧸ Subgroup.center A), Measure.IsHaarMeasure μ ∧
    CoefficientBound π μ

variable [IsTopologicalGroup A] (D : LeviDecomposition A)
  (π : A →* Module.End ℂ V) (σ : D.L →* Module.End ℂ W)

def UnitaryConstituent : Prop :=
  SmoothAdmissibleUnitary π ∧ SquareIntegrableModCenter σ ∧
    ∃ δ, D.HalfModulus δ ∧
      ∃ j : V →ₗ[ℂ] D.inductionSpace σ δ, Function.Injective j ∧
        ∀ a x, j (π a x) = D.normalizedInduction σ δ a (j x)

def QuotientOfTwistedInduction (χ : D.L →* ℂˣ) : Prop :=
  SmoothIrreducible π ∧ (∀ x, SmoothVector π x) ∧ TemperedUnitary σ ∧
    ∃ δ, D.HalfModulus δ ∧
      ∃ q : D.inductionSpace (twistAction σ χ) δ →ₗ[ℂ] V, Function.Surjective q ∧
        ∀ a f, q (D.normalizedInduction (twistAction σ χ) δ a f) = π a (q f)

theorem constituent_evaluation (h : UnitaryConstituent D π σ) :
    ∃ δ, D.HalfModulus δ ∧ ∃ T : V →ₗ[ℂ] W, T ≠ 0 ∧
      ∀ p : D.P, ∀ x, T (π p.val x) = (δ p : ℂ) • σ (D.proj p) (T x) := by
  obtain ⟨hu,_,δ,hδ,j,hj,he⟩ := h
  let T : V →ₗ[ℂ] W :=
    { toFun := fun x => (j x).val 1
      map_add' := by intro x y; rw [map_add]; rfl
      map_smul' := by intro a x; rw [map_smul]; rfl }
  have eval (x : V) (a : A) : T (π a x) = (j x).val a := by
    change (j (π a x)).val 1 = _
    rw [he]
    change (j x).val (1*a) = _
    rw [one_mul]
  refine ⟨δ,hδ,T,?_,?_⟩
  · intro hT
    let := hu.1.1
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    apply hx
    apply hj
    rw [map_zero]
    apply Subtype.ext
    funext g
    change (j x).val g = 0
    rw [← eval,hT]
    rfl
  · intro p x
    rw [eval]
    simpa only [mul_one,T,LinearMap.coe_mk,AddHom.coe_mk] using (j x).property.1 p 1

end
end ResearchSupport.Defs.Ramanujan.C3



namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {K : Type} [Field K] [TopologicalSpace K] {n : ℕ}
  {A : Subgroup (MatGroup n K)}

structure StandardLevi (A : Subgroup (MatGroup n K)) (r : ℕ) where
  G : QuasiSplitModel K n
  realization : G.group.points K = A
  P : GroupModel K n
  L : GroupModel K n
  U : GroupModel K n
  standard : G.borel.geom ≤ P.geom
  inGroup : P.geom ≤ G.group.geom
  radical : IsUnipotentRadicalOf U.geom P.geom
  reductive : GeomReductive L.geom
  inParabolic : L.geom ≤ P.geom
  intersects : L.geom ⊓ U.geom = ⊥
  factors : ∀ p ∈ P.geom, ∃ l ∈ L.geom, ∃ u ∈ U.geom, p = l*u
  torus : TorusChart r G.group.geom
  based : torus.t.range ≤ G.borel.geom
  contained : torus.t.range ≤ L.geom
  analytic : LeviDecomposition A
  parabolicPoints : analytic.P.map A.subtype = P.points K
  leviPoints : analytic.L.map A.subtype = L.points K
  unipotentPoints : analytic.U.map A.subtype = U.points K

variable {r : ℕ} (S : StandardLevi A r)

def StandardLevi.toLevi : S.analytic.L →* S.L.points K :=
  (A.subtype.comp S.analytic.L.subtype).codRestrict _ (fun l => by
    rw [← S.leviPoints]
    exact ⟨l.val,l.property,rfl⟩)

theorem StandardLevi.toLevi_bijective : Function.Bijective S.toLevi := by
  constructor
  · intro l m h
    exact Subtype.ext (Subtype.ext (congrArg (fun y : S.L.points K => y.val) h))
  · rintro ⟨x,hx⟩
    rw [← S.leviPoints] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    exact ⟨⟨l,hl⟩,rfl⟩

/-- Exponents are real linear combinations of rational characters of the
local Levi. Positivity is strict only on omitted simple coroots. -/
structure RealExponent where
  count : ℕ
  char : Fin count → RationalCharacter S.L
  power : Fin count → ℝ
  weight : Fin count → Weight r
  restrict : ∀ i t, (char i).χ (AlgebraicClosure K)
    ⟨S.torus.t t,S.contained ⟨t,rfl⟩⟩ = wtEval (weight i) t

variable {S} (E : RealExponent S)

def RealExponent.dominant : Prop :=
  ∀ a b, SimpleWeight S.torus S.G.borel.geom a → CorootOf S.torus a b →
    ¬ Positive S.torus S.L.geom a →
      0 < ∑ i, E.power i * (pairing (E.weight i) b : ℝ)

def RealExponent.represents (q : ℕ) (ord : Kˣ →* Multiplicative ℤ)
    (χ : S.analytic.L →* ℂˣ) : Prop :=
  ∀ l, (χ l : ℂ) = ((∏ i, (q : ℝ) ^ (-E.power i *
    (ord ((E.char i).χ K (S.toLevi l))).toAdd)) : ℝ)

section
variable {F : Type} [Field F] {v : Ramanujan.Place F}
  {H : Subgroup (MatGroup n (LocalField v))}
  [IsTopologicalGroup H] {R : StandardLevi H r}
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def LanglandsQuotientAt (o : NormalizedOrders F) (e : RealExponent R)
    (π : H →* Module.End ℂ V) (σ : R.analytic.L →* Module.End ℂ W) : Prop :=
  e.dominant ∧ ∃ χ,
    e.represents (Nat.card (IsLocalRing.ResidueField v.val)) (o.ord v) χ ∧
    QuotientOfTwistedInduction R.analytic π σ χ

end
end
end ResearchSupport.Defs.Ramanujan.C3
