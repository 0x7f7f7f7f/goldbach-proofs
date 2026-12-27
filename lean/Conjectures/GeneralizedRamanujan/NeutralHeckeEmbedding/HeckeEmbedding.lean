import Conjectures.GeneralizedRamanujan.LeviParameterTransport.LocalInductionSteps
import Conjectures.GeneralizedRamanujan.AdelicGroupTopology

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field
variable {F : Type} [Field F] {n : ℕ}

def SepEntries (x : MatGroup n (AlgebraicClosure F)) : Prop :=
  ∀ i j, IsSeparable F (x.val i j)

def galMatrix (g : absoluteGaloisGroup F) :=
  Matrix.GeneralLinearGroup.map (n := Fin n) g.toRingEquiv.toRingHom

structure InnerCocycle (H : GroupModel F n) where
  z : absoluteGaloisGroup F → MatGroup n (AlgebraicClosure F)
  inside : ∀ g, z g ∈ H.geom
  separable : ∀ g, SepEntries (z g)
  smooth : IsLocallyConstant z
  cocycle : ∀ g h, z (g*h) = z g * galMatrix g (z h)

variable {H : GroupModel F n}

def Cohomologous (a b : InnerCocycle H) : Prop :=
  ∃ x ∈ H.geom, SepEntries x ∧ ∀ g, b.z g = x⁻¹ * a.z g * galMatrix g x

def InnerCocycle.trivial (H : GroupModel F n) : InnerCocycle H where
  z := fun _ => 1
  inside _ := one_mem _
  separable _ := by
    intro i j
    rw [Units.val_one,Matrix.one_apply]
    split
    · simpa using isSeparable_algebraMap (K := AlgebraicClosure F) (1 : F)
    · simpa using isSeparable_algebraMap (K := AlgebraicClosure F) (0 : F)
  smooth := IsLocallyConstant.const 1
  cocycle _ _ := by simp

def SplitAt (a : InnerCocycle H) (v : Ramanujan.Place F) : Prop :=
  let K := LocalField v
  letI : Algebra F K := (embedLocal v).toAlgebra
  let L := AlgebraicClosure K
  ∃ i : AlgebraicClosure F →ₐ[F] L, ∃ x ∈ H.points L, SepEntries (F := K) x ∧
    ∀ (s : absoluteGaloisGroup K) (g : absoluteGaloisGroup F),
      (∀ y, s.toRingEquiv (i y) = i (g.toRingEquiv y)) →
      Matrix.GeneralLinearGroup.map i.toRingHom (a.z g) = x⁻¹ * galMatrix s x

structure PureInnerIndex (H : GroupModel F n) where
  I : Type
  [finite : Finite I]
  neutral : I
  rep : I → InnerCocycle H
  base : rep neutral = InnerCocycle.trivial H
  locallyTrivial : ∀ i v, SplitAt (rep i) v
  exhaust : ∀ a : InnerCocycle H, (∀ v, SplitAt a v) → ∃ i, Cohomologous (rep i) a
  separated : ∀ i j, Cohomologous (rep i) (rep j) → i = j

end
end ResearchSupport.Defs.Ramanujan.C3



namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n} (I : PureInnerIndex H)
  (X : I.I → Submodule ℂ (H.adelic → ℂ))

/-- The finite direct sum in local trivializations of the inner forms.
The component spaces and their geometric operators are supplied separately. -/
abbrev InnerSum := ∀ i, X i

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : H.adelic →* Module.End ℂ V) (e : V →ₗ[ℂ] ℂ) (K : Subgroup H.adelic)

def evaluationMap : fixedSpace π K →ₗ[ℂ] (H.adelic → ℂ) where
  toFun x g := e (π g x.val)
  map_add' := by intro x y; funext g; simp
  map_smul' := by intro a x; funext g; simp

variable (h : ∀ x, evaluationMap π e K x ∈ X I.neutral)
include h in
def zeroExtension : fixedSpace π K →ₗ[ℂ] InnerSum I X := by
  classical
  exact (LinearMap.single ℂ (fun i => ↥(X i)) I.neutral).comp
    ((evaluationMap π e K).codRestrict (X I.neutral) h)

theorem atNeutral (x : fixedSpace π K) :
    (zeroExtension I X π e K h x I.neutral).val = evaluationMap π e K x := by
  classical
  simp [zeroExtension]

theorem offNeutral (x : fixedSpace π K) (i : I.I) (hi : i ≠ I.neutral) :
    zeroExtension I X π e K h x i = 0 := by
  classical
  simp [zeroExtension,hi]

theorem zeroExtension_injective (hi : SmoothIrreducible π) (hne : e ≠ 0) :
    Function.Injective (zeroExtension I X π e K h) := by
  let T : V →ₗ[ℂ] (H.adelic → ℂ) :=
    { toFun := fun x g => e (π g x)
      map_add' := by intro x y; funext g; simp
      map_smul' := by intro a x; funext g; simp }
  have hk : LinearMap.ker T = ⊥ := by
    apply (hi.2 (LinearMap.ker T) ?_).resolve_right
    · intro ht
      apply hne
      ext x
      have hx : T x = 0 := LinearMap.mem_ker.mp (by rw [ht]; exact Submodule.mem_top)
      simpa [T] using congrFun hx 1
    · intro a x hx
      apply LinearMap.mem_ker.mpr
      funext g
      simpa [T,mul_apply_eq_comp] using congrFun (LinearMap.mem_ker.mp hx) (g*a)
  intro x y he
  apply Subtype.ext
  apply (LinearMap.ker_eq_bot.mp hk)
  change evaluationMap π e K x = evaluationMap π e K y
  rw [← atNeutral I X π e K h, ← atNeutral I X π e K h, he]

end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  (Γ Ξ K : Subgroup A)

def PeriodicLevel (f : A → ℂ) : Prop :=
  (∀ a ∈ Γ, ∀ b ∈ Ξ, ∀ g, ∀ u ∈ K, f (a * b * g * u) = f g) ∧
  ∃ s : Set A, s.Finite ∧ ∀ g, f g ≠ 0 →
    ∃ a ∈ Γ, ∃ b ∈ Ξ, ∃ t ∈ s, ∃ u ∈ K, g = a * b * t * u

theorem finiteCosetCover (hK : IsOpen (K : Set A)) {C : Set A} (hc : IsCompact C) :
    ∃ s : Set A, s.Finite ∧ ∀ c ∈ C, ∃ t ∈ s, ∃ u ∈ K, c = t * u := by
  let U : A → Set A := fun a => {x | a⁻¹ * x ∈ K}
  have ho : ∀ a, IsOpen (U a) := fun a => hK.preimage (continuous_const.mul continuous_id)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho (by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,by simp [U]⟩)
  refine ⟨s,s.finite_toSet,fun c h => ?_⟩
  obtain ⟨t,ht,hu⟩ := Set.mem_iUnion₂.mp (hs h)
  exact ⟨t,ht,t⁻¹*c,hu,(mul_inv_cancel_left t c).symm⟩

variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

structure CenterLattice where
  subgroup : Subgroup H.adelic
  central : subgroup ≤ Subgroup.center H.adelic
  discrete : DiscreteTopology subgroup
  torsionFree : ∀ a : subgroup, ∀ m : ℕ, 0 < m → a ^ m = 1 → a = 1
  separated : subgroup ⊓ (H.diagonal k).range = ⊥
  cocompact : ∃ C : Set H.adelic, IsCompact C ∧ ∀ z : Subgroup.center H.adelic,
    ∃ a ∈ (H.diagonal k).range, ∃ b ∈ subgroup, ∃ c ∈ C, z.val = a * b * c

open scoped Pointwise
variable {G : QuasiSplitModel F n} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {K₀ : Subgroup G.group.adelic}

theorem evaluation_with_cover [IsTopologicalGroup G.group.adelic] (Z : Subgroup G.group.adelic)
    (cover : ∃ C : Set G.group.adelic, IsCompact C ∧ ∀ z : Subgroup.center G.group.adelic,
       ∃ a ∈ (G.group.diagonal k).range, ∃ b ∈ Z, ∃ c ∈ C, z.val = a * b * c)
    (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e)
    (hz : Z ≤ π.ker) (ho : IsOpen (K₀ : Set G.group.adelic))
    (x : fixedSpace π K₀) :
    PeriodicLevel (G.group.diagonal k).range Z K₀ (evaluationMap π e K₀ x) := by
  constructor
  · intro a ha b hb g u hu
    change e (π (a * b * g * u) x.val) = e (π g x.val)
    have hbu : π b = 1 := hz hb
    rw [map_mul,mul_apply_eq_comp,x.property u hu,map_mul,mul_apply_eq_comp,
        map_mul,mul_apply_eq_comp,hr a ha,hbu]
    rfl
  obtain ⟨C,hC,hzC⟩ := cover
  obtain ⟨D,hD,hd⟩ := hc x.val
  obtain ⟨s,hs,hh⟩ := finiteCosetCover K₀ ho (hC.mul hD)
  refine ⟨s,hs,fun g hg => ?_⟩
  obtain ⟨γ,z,d,hd',rfl⟩ := hd g hg
  obtain ⟨a,ha,b,hb,c,hc',he⟩ := hzC z
  obtain ⟨t,ht,u,hu,htu⟩ := hh (c*d) ⟨c,hc',d,hd',rfl⟩
  refine ⟨_,Subgroup.mul_mem _ (show G.group.diagonal k γ ∈ (G.group.diagonal k).range from ⟨γ,rfl⟩) ha,
    b,hb,t,ht,u,hu,?_⟩
  rw [he]
  simp only [mul_assoc,htu]

theorem evaluation_periodic [IsTopologicalGroup G.group.adelic] (Λ : CenterLattice G.group k)
    (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e)
    (hz : Λ.subgroup ≤ π.ker) (ho : IsOpen (K₀ : Set G.group.adelic))
    (x : fixedSpace π K₀) :
    PeriodicLevel (G.group.diagonal k).range Λ.subgroup K₀ (evaluationMap π e K₀ x) :=
  evaluation_with_cover k Λ.subgroup Λ.cocompact hr hc hz ho x

end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel MeasureTheory Field
variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n}

/-- A matrix descent of the inner form. At a place the splitting is
x_v = b_v i_v(u) in H, so it trivializes the same cocycle as u. -/
structure InnerPresentation (a : InnerCocycle H) where
  model : GroupModel F n
  u : MatGroup n (AlgebraicClosure F)
  separable : SepEntries (F := F) u
  splits : ∀ g, u⁻¹ * galMatrix g u = a.z g
  descent : ∀ y, y ∈ model.geom ↔ u⁻¹ * y * u ∈ H.geom
  b : ∀ v : Ramanujan.Place F, MatGroup n (LocalField v)
  chart : ∀ v : Ramanujan.Place F,
    let K := LocalField v
    letI : Algebra F K := (embedLocal v).toAlgebra
    ∃ i : AlgebraicClosure F →ₐ[F] AlgebraicClosure K,
      Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) (b v) *
        Matrix.GeneralLinearGroup.map i.toRingHom u ∈ H.points (AlgebraicClosure K)
  transfer : model.adelic ≃ₜ* H.adelic
  coordinates : ∀ x v, (transfer x v).val = b v * (x v).val * (b v)⁻¹

def InnerPresentation.identity (H : GroupModel F n) :
    InnerPresentation (InnerCocycle.trivial H) where
  model := H
  u := 1
  separable := (InnerCocycle.trivial H).separable 1
  splits _ := by simp [InnerCocycle.trivial]
  descent _ := by simp
  b _ := 1
  chart v := by
    let K := LocalField v
    let _ : Algebra F K := (embedLocal v).toAlgebra
    exact ⟨IsAlgClosed.lift, by simp⟩
  transfer := ContinuousMulEquiv.refl _
  coordinates _ _ := by simp

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {a : InnerCocycle H} (P : InnerPresentation a)

def InnerPresentation.rational : Subgroup H.adelic :=
  (P.model.diagonal k).range.map P.transfer.toMulEquiv.toMonoidHom

theorem identity_rational :
    (InnerPresentation.identity H).rational k = (H.diagonal k).range := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · exact fun h => ⟨x,h,rfl⟩

end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {a : InnerCocycle H} (P : InnerPresentation a) (Λ : CenterLattice H k)
  (K : Subgroup H.adelic)

/-- Every rational proper parabolic of the inner form contributes a
constant term. The inverse converts right cosets into left periods. -/
def InnerCuspidal (f : H.adelic → ℂ) : Prop :=
  ∀ R : GroupModel F n, R.geom < P.model.geom →
    (∃ B, IsBorelOf B P.model.geom ∧ B ≤ R.geom) →
    ∃ (U : GroupModel F n) (h : U.geom ≤ P.model.geom),
      IsUnipotentRadicalOf U.geom R.geom ∧
        letI : MeasurableSpace (U.cosets k) := borel _
        ∃ μ : Measure (U.cosets k), U.InvariantProbability k μ ∧ ∀ g : H.adelic,
          let t := fun q : U.cosets k => f ((P.transfer (adelicMap h q.out))⁻¹ * g)
          Integrable t μ ∧ (∫ q, t q ∂μ) = 0

def innerCuspSpace : Submodule ℂ (H.adelic → ℂ) :=
  Submodule.span ℂ {f | PeriodicLevel (P.rational k) Λ.subgroup K f ∧ InnerCuspidal k P f}

variable {G : QuasiSplitModel F n} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {K₀ : Subgroup G.group.adelic}

theorem cusp_on_neutral (hc : Cuspidal G k π e) (x : fixedSpace π K₀) :
    InnerCuspidal k (InnerPresentation.identity G.group) (evaluationMap π e K₀ x) := by
  intro R hR hB
  obtain ⟨U,h,hU,_,μ,hμ,hp⟩ := hc R ⟨hR,hB⟩
  refine ⟨U,h,hU,μ,hμ,fun g => ?_⟩
  change Integrable (fun q : U.cosets k => e (π ((adelicMap h q.out)⁻¹ * g) x.val)) μ ∧
    (∫ q : U.cosets k, e (π ((adelicMap h q.out)⁻¹ * g) x.val) ∂μ) = 0
  simpa only [periodValue, MonoidHom.one_apply,Units.val_one, one_mul, Pi.zero_apply,
    map_mul,mul_apply_eq_comp] using hp (π g x.val)

theorem at_neutral_mem [IsTopologicalGroup G.group.adelic] (L : CenterLattice G.group k)
    (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
    (hz : L.subgroup ≤ π.ker) (ho : IsOpen (K₀ : Set G.group.adelic))
    (x : fixedSpace π K₀) :
    evaluationMap π e K₀ x ∈ innerCuspSpace k (InnerPresentation.identity G.group) L K₀ := by
  apply Submodule.subset_span
  refine ⟨?_,cusp_on_neutral k hu x⟩
  rw [identity_rational]
  exact evaluation_periodic k L hr hc hz ho x

end
end ResearchSupport.Defs.Ramanujan.C3



namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n m : ℕ} {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (I : PureInnerIndex G.group) (X : I.I → Submodule ℂ (G.group.adelic → ℂ))
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G.group.adelic →* Module.End ℂ V) (e : V →ₗ[ℂ] ℂ) (K : Subgroup G.group.adelic)
  (h : ∀ x, evaluationMap π e K x ∈ X I.neutral)
  (T : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ (InnerSum I X))
  (s : GlobalLabel F ℓ ι B)

/-- Algebraic test at a fixed level. The geometric realization of X and T
must still be checked before applying this test to the global correspondence. -/
def NeutralOccurrence : Prop :=
  IsOpen (K : Set G.group.adelic) ∧ IsCompact (K : Set G.group.adelic) ∧
  FiniteDimensional ℂ (InnerSum I X) ∧ CompatibleAtLevel T (zeroExtension I X π e K h) s

theorem neutralWitness (ho : NeutralOccurrence I X π e K h T s) :
    ∃ (P : Module.End ℂ (InnerSum I X)) (x : fixedSpace π K),
      JointProjection T (jointValue s.σ) P ∧ P (zeroExtension I X π e K h x) ≠ 0 ∧
      x ≠ 0 ∧ ∀ i, i ≠ I.neutral → zeroExtension I X π e K h x i = 0 := by
  obtain ⟨_,_,_,_,_,P,hp,x,hx⟩ := ho
  refine ⟨P,x,hp,hx,?_,offNeutral I X π e K h x⟩
  rintro rfl
  simp at hx

end
end ResearchSupport.Defs.Ramanujan.C3



namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n m : ℕ} {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) (K : Subgroup G.group.adelic)

def cuspidalComponents (i : I.I) : Submodule ℂ (G.group.adelic → ℂ) := by
  classical
  exact if h : i = I.neutral then innerCuspSpace k (InnerPresentation.identity G.group) Λ K
    else innerCuspSpace k (J i h) Λ K

abbrev CuspidalBundle := InnerSum I (cuspidalComponents k I J Λ K)

variable [IsTopologicalGroup G.group.adelic]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker) (ho : IsOpen (K : Set G.group.adelic))

include hr hc hu hz ho in
theorem neutral_mem_components (x : fixedSpace π K) :
    evaluationMap π e K x ∈ cuspidalComponents k I J Λ K I.neutral := by
  classical
  simp only [cuspidalComponents]
  exact at_neutral_mem k Λ hr hc hu hz ho x

def embedCusp (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e)
    (hu : Cuspidal G k π e) (hz : Λ.subgroup ≤ π.ker) (ho : IsOpen (K : Set G.group.adelic)) :
    fixedSpace π K →ₗ[ℂ] CuspidalBundle k I J Λ K :=
  zeroExtension I _ π e K (neutral_mem_components k I J Λ K hr hc hu hz ho)

theorem embedCusp_injective (hi : SmoothIrreducible π) (hne : e ≠ 0) :
    Function.Injective (embedCusp k I J Λ K hr hc hu hz ho) :=
  zeroExtension_injective I _ π e K _ hi hne

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (T : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ (CuspidalBundle k I J Λ K))
  (s : GlobalLabel F ℓ ι B)

/-- Zero-leg space and neutral projection test. The action T must
separately be identified with the geometric excursion action. -/
def AppearsOnBundle (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e)
    (hu : Cuspidal G k π e) (hz : Λ.subgroup ≤ π.ker) (ho : IsOpen (K : Set G.group.adelic)) : Prop :=
  IsCompact (K : Set G.group.adelic) ∧ FiniteDimensional ℂ (CuspidalBundle k I J Λ K) ∧
    CompatibleAtLevel T (embedCusp k I J Λ K hr hc hu hz ho) s

theorem bundle_witness (h : AppearsOnBundle k I J Λ K T s hr hc hu hz ho) :
    ∃ (P : Module.End ℂ (CuspidalBundle k I J Λ K)) (x : fixedSpace π K),
      JointProjection T (jointValue s.σ) P ∧ P (embedCusp k I J Λ K hr hc hu hz ho x) ≠ 0 ∧
      x ≠ 0 ∧ ∀ i, i ≠ I.neutral → embedCusp k I J Λ K hr hc hu hz ho x i = 0 :=
  neutralWitness I _ π e K _ T s ⟨ho,h.1,h.2⟩

end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {A : Type} [Group A] {K : Subgroup A}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : A →* Module.End ℂ V)

/-- A finite family of right cosets with multiplicity stable under K on
the left. Includes the right coset decomposition of each compact double coset. -/
def StableCosets {d : ℕ} (a : Fin d → A) (K : Subgroup A) : Prop :=
  ∀ k ∈ K, ∃ p : Equiv.Perm (Fin d), ∀ i, ∃ u ∈ K, k * a i = a (p i) * u

variable {d : ℕ} {a : Fin d → A}

theorem stable_fixed (h : StableCosets a K) (x : fixedSpace π K) :
    (∑ i, π (a i) x.val) ∈ fixedSpace π K := by
  intro k hk
  obtain ⟨p,hp⟩ := h k hk
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp p (fun i => π (a i) x.val))
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨u,hu,he⟩ := hp i
  rw [← mul_apply_eq_comp,← map_mul,he,map_mul,mul_apply_eq_comp,x.property u hu]

def heckeFixed (h : StableCosets a K) : Module.End ℂ (fixedSpace π K) where
  toFun x := ⟨_,stable_fixed π h x⟩
  map_add' x y := by apply Subtype.ext; simp [map_add,Finset.sum_add_distrib]
  map_smul' c x := by apply Subtype.ext; simp [Finset.smul_sum]

variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) (U : Subgroup G.group.adelic) [IsTopologicalGroup G.group.adelic]
  {ρ : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k ρ e) (hc : CompactModuloCenter G k ρ e) (hu : Cuspidal G k ρ e)
  (hz : Λ.subgroup ≤ ρ.ker) (ho : IsOpen (U : Set G.group.adelic))

theorem embedCusp_hecke {t : Fin d → G.group.adelic} (h : StableCosets t U)
    (x : fixedSpace ρ U) (i : I.I) (g : G.group.adelic) :
    (embedCusp k I J Λ U hr hc hu hz ho (heckeFixed ρ h x) i).val g =
      ∑ j, (embedCusp k I J Λ U hr hc hu hz ho x i).val (g * t j) := by
  unfold embedCusp
  by_cases hi : i = I.neutral
  · subst i
    simp only [atNeutral]
    change e (ρ g (∑ j, ρ (t j) x.val)) = ∑ j, e (ρ (g * t j) x.val)
    simp only [map_sum,map_mul,mul_apply_eq_comp]
  · simp [offNeutral I _ ρ e U _ _ i hi]

end
end ResearchSupport.Defs.Ramanujan.C3
