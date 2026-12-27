import Conjectures.GeneralizedRamanujan.ProjectedHeckeCopy

/- EDGE volume II, V1, line 50. Full bundle projection at compact open levels. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field

theorem refine_period {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {Γ Ξ K L : Subgroup A} (h : L ≤ K) (hk : IsCompact (K : Set A)) (hl : IsOpen (L : Set A))
    {f : A → ℂ} (hf : PeriodicLevel Γ Ξ K f) : PeriodicLevel Γ Ξ L f := by
  obtain ⟨inv,s,hs,cover'⟩ := hf
  obtain ⟨t,ht,ht'⟩ := finiteCosetCover L hl hk
  refine ⟨fun a ha b hb g u hu => inv a ha b hb g u (h hu),
    Set.image2 (· * ·) s t,hs.image2 _ ht,?_⟩
  intro g hg
  obtain ⟨a,ha,b,hb,r,hr,u,hu,rfl⟩ := cover' g hg
  obtain ⟨v,hv,w,hw,rfl⟩ := ht' u hu
  exact ⟨a,ha,b,hb,r*v,⟨r,hr,v,hv,rfl⟩,w,hw,by simp only [mul_assoc]⟩

variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) {K L : Subgroup G.group.adelic}
  [IsTopologicalGroup G.group.adelic]
  (h : L ≤ K) (hk : IsCompact (K : Set G.group.adelic)) (hl : IsOpen (L : Set G.group.adelic))

include h hk hl in
theorem component_le (i : I.I) :
    cuspidalComponents k I J Λ K i ≤ cuspidalComponents k I J Λ L i := by
  classical
  unfold cuspidalComponents
  split
  all_goals
    apply Submodule.span_mono
    rintro f ⟨hf,hc⟩
    exact ⟨refine_period h hk hl hf,hc⟩

def refineBundle (h : L ≤ K) (hk : IsCompact (K : Set G.group.adelic))
    (hl : IsOpen (L : Set G.group.adelic)) :
    CuspidalBundle k I J Λ K →ₗ[ℂ] CuspidalBundle k I J Λ L where
  toFun f i := ⟨(f i).val,component_le k I J Λ h hk hl i (f i).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem refine_injective : Function.Injective (refineBundle k I J Λ h hk hl) := by
  intro f g e
  funext i
  have hi := congrArg (fun z => z.val) (congrFun e i)
  exact Subtype.ext hi

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker) (ho : IsOpen (K : Set G.group.adelic))

def refineFixed (h : L ≤ K) (π : G.group.adelic →* Module.End ℂ V) :
    fixedSpace π K →ₗ[ℂ] fixedSpace π L :=
  Submodule.inclusion (fun _ hx a ha => hx a (h ha))

theorem refine_neutral (x : fixedSpace π K) :
    refineBundle k I J Λ h hk hl (embedCusp k I J Λ K hr hc hu hz ho x) =
      embedCusp k I J Λ L hr hc hu hz hl (refineFixed h π x) := by
  funext i
  apply Subtype.ext
  change (embedCusp k I J Λ K hr hc hu hz ho x i).val = _
  unfold embedCusp
  by_cases hi : i = I.neutral
  · subst i
    rw [atNeutral,atNeutral]
    rfl
  · rw [offNeutral _ _ _ _ _ _ _ _ hi,offNeutral _ _ _ _ _ _ _ _ hi]
    rfl


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {I U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {T : I → Module.End ℂ U} {S : I → Module.End ℂ V} (f : U →ₗ[ℂ] V)
  (hf : ∀ i x, f (T i x) = S i (f x))
include hf

theorem transport_joint {c : I → ℂ} {x : U} (hx : JointVector T c x) :
    JointVector S c (f x) := by
  intro i
  obtain ⟨n,hn⟩ := hx i
  have e (m : ℕ) : ((S i - c i • 1)^m) (f x) = f (((T i - c i • 1)^m) x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,map_smul,hf]
  exact ⟨n,by rw [e,hn,map_zero]⟩

theorem transport_project (hs : SpannedByJoint T) {c : I → ℂ}
    {P : Module.End ℂ U} {Q : Module.End ℂ V}
    (hp : JointProjection T c P) (hq : JointProjection S c Q) (x : U) :
    Q (f x) = f (P x) := by
  have hx : x ∈ Submodule.span ℂ {v | ∃ b, JointVector T b v} :=
    hs.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ U))
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b,hb⟩ := hv
    have ht := transport_joint f hf hb
    by_cases e : b = c
    · subst b
      rw [hp.2.1 _ hb,hq.2.1 _ ht]
    · rw [hp.2.2 b e _ hb,hq.2.2 b e _ ht,map_zero]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul a x _ hx => simp only [map_smul,hx]


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) {K L : Subgroup G.group.adelic}
  [IsTopologicalGroup G.group.adelic]
  (h : L ≤ K) (hk : IsCompact (K : Set G.group.adelic)) (hl : IsOpen (L : Set G.group.adelic))


variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker) (ho : IsOpen (K : Set G.group.adelic))

variable {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (T : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ (CuspidalBundle k I J Λ K))
  (S : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ (CuspidalBundle k I J Λ L))
  (s : GlobalLabel F ℓ ι B)

theorem appearance_finer
    (hL : IsCompact (L : Set G.group.adelic))
    (hf : FiniteDimensional ℂ (CuspidalBundle k I J Λ L))
    (hi : SmoothIrreducible π) (hne : e ≠ 0)
    (comm : ∀ i j, Commute (S i) (S j))
    (compat : ∀ i x, refineBundle k I J Λ h hk hl (T i x) =
      S i (refineBundle k I J Λ h hk hl x))
    (occ : AppearsOnBundle k I J Λ K T s hr hc hu hz ho) :
    AppearsOnBundle k I J Λ L S s hr hc hu hz hl := by
  let _ := hf
  obtain ⟨_,_,span',_,P,hP,x,hx⟩ := occ
  obtain ⟨Q,hQ,_⟩ := jointProject S comm (jointValue s.σ)
  refine ⟨hL,hf,jointSpan S comm,embedCusp_injective k I J Λ L hr hc hu hz hl hi hne,
    Q,hQ,refineFixed h π x,?_⟩
  rw [← refine_neutral k I J Λ h hk hl hr hc hu hz ho x,
    transport_project _ compat span' hP hQ]
  intro zero
  exact hx (refine_injective k I J Λ h hk hl (zero.trans (map_zero _).symm))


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
  (s : GlobalLabel F ℓ ι B)


theorem projected_neutral_copy
    (hπ : SmoothAdmissibleUnitary π)
    (occ : AppearsOnBundle k I J Λ K T s hr hc hu hz ho)
    (hecke : ∀ (d : ℕ) (t : Fin d → G.group.adelic) (_ : StableCosets t K),
      ∃ S : Module.End ℂ (CuspidalBundle k I J Λ K), (∀ i, Commute S (T i)) ∧
        ∀ x i g, (S x i).val g = ∑ j, (x i).val (g*t j)) :
    ∃ P, JointProjection T (jointValue s.σ) P ∧
      Function.Injective (P.comp (embedCusp k I J Λ K hr hc hu hz ho)) ∧
      ∃ x, P (embedCusp k I J Λ K hr hc hu hz ho x) ≠ 0 := by
  obtain ⟨hk,_,hs,_,P,hP,hx⟩ := occ
  refine ⟨P,hP,?_,hx⟩
  apply (Conjectures.GeneralizedRamanujan.ProjectedHeckeCopy _ _ _ _ _ _ ho hk hπ _ T _ P hs hP hx ?_).1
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
  (Λ : CenterLattice G.group k) {K L : Subgroup G.group.adelic}
  [IsTopologicalGroup G.group.adelic]
  (h : L ≤ K) (hk : IsCompact (K : Set G.group.adelic)) (hl : IsOpen (L : Set G.group.adelic))


variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker) (ho : IsOpen (K : Set G.group.adelic))

variable {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (T : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ (CuspidalBundle k I J Λ K))
  (S : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ (CuspidalBundle k I J Λ L))
  (s : GlobalLabel F ℓ ι B)


theorem appearance_coarser
    (hf : FiniteDimensional ℂ (CuspidalBundle k I J Λ K))
    (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0)
    (x : fixedSpace π K) (hx : x ≠ 0)
    (comm : ∀ i j, Commute (T i) (T j))
    (compat : ∀ i y, refineBundle k I J Λ h hk hl (T i y) =
      S i (refineBundle k I J Λ h hk hl y))
    (hecke : ∀ (d : ℕ) (t : Fin d → G.group.adelic) (_ : StableCosets t L),
      ∃ D : Module.End ℂ (CuspidalBundle k I J Λ L), (∀ i, Commute D (S i)) ∧
        ∀ y i g, (D y i).val g = ∑ j, (y i).val (g*t j))
    (occ : AppearsOnBundle k I J Λ L S s hr hc hu hz hl) :
    AppearsOnBundle k I J Λ K T s hr hc hu hz ho := by
  let _ := hf
  obtain ⟨Q,hQ,inj,_⟩ := projected_neutral_copy k I J Λ hr hc hu hz hl S s hπ occ hecke
  obtain ⟨P,hP,_⟩ := jointProject T comm (jointValue s.σ)
  have hs := jointSpan T comm
  refine ⟨hk,hf,hs,embedCusp_injective k I J Λ K hr hc hu hz ho hπ.1 hne,
    P,hP,x,?_⟩
  intro z
  have hy : refineFixed h π x = 0 := by
    apply inj
    rw [map_zero,LinearMap.comp_apply,← refine_neutral k I J Λ h hk hl hr hc hu hz ho x,
      transport_project _ compat hs hP hQ,z,map_zero]
  have hv := congrArg (fun y : fixedSpace π L => y.val) hy
  exact hx (Subtype.ext hv)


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

structure BundleLevel (A : Type) [Group A] [TopologicalSpace A] where
  group : Subgroup A
  op : IsOpen (group : Set A)
  compact : IsCompact (group : Set A)

def BundleLevel.common {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (K L : BundleLevel A) : BundleLevel A where
  group := K.group ⊓ L.group
  op := K.op.inter L.op
  compact := K.compact.inter_right (L.group.isClosed_of_isOpen L.op)

abbrev BundleOperators (B : MatrixFrame F m) :=
  ∀ K : BundleLevel G.group.adelic,
    ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ (CuspidalBundle k I J Λ K.group)

variable (T : BundleOperators k I J Λ B)

def BundleFinite : Prop :=
  ∀ K : BundleLevel G.group.adelic, FiniteDimensional ℂ (CuspidalBundle k I J Λ K.group)

def BundleCompatible : Prop :=
  ∀ (K L : BundleLevel G.group.adelic) (h : L.group ≤ K.group) i y,
    refineBundle k I J Λ h K.compact L.op (T K i y) =
      T L i (refineBundle k I J Λ h K.compact L.op y)

def BundleHecke : Prop :=
  ∀ (K : BundleLevel G.group.adelic) (d : ℕ) (t : Fin d → G.group.adelic) (_ : StableCosets t K.group),
    ∃ D : Module.End ℂ (CuspidalBundle k I J Λ K.group), (∀ i, Commute D (T K i)) ∧
      ∀ y i g, (D y i).val g = ∑ j, (y i).val (g*t j)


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
  (T : BundleOperators k I J Λ B) (s : GlobalLabel F ℓ ι B)

def AppearsAt (K : BundleLevel G.group.adelic) : Prop :=
  AppearsOnBundle k I J Λ K.group (T K) s hr hc hu hz K.op

def AppearsSomewhere : Prop :=
  ∃ K : BundleLevel G.group.adelic, AppearsAt k I J Λ hr hc hu hz T s K

theorem appearance_across_levels
    (hf : BundleFinite k I J Λ) (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0)
    (comm : ∀ K i j, Commute (T K i) (T K j))
    (compat : BundleCompatible k I J Λ T) (hecke : BundleHecke k I J Λ T)
    (K L : BundleLevel G.group.adelic) (x : fixedSpace π L.group) (hx : x ≠ 0)
    (occ : AppearsAt k I J Λ hr hc hu hz T s K) :
    AppearsAt k I J Λ hr hc hu hz T s L := by
  let D := K.common L
  have hK : D.group ≤ K.group := inf_le_left
  have hL : D.group ≤ L.group := inf_le_right
  have a := appearance_finer k I J Λ hK K.compact D.op hr hc hu hz K.op (T K) (T D) s
    D.compact (hf D) hπ.1 hne (comm D) (compat K D hK) occ
  exact appearance_coarser k I J Λ hL L.compact D.op hr hc hu hz L.op (T L) (T D) s
    (hf L) hπ hne x hx (comm L) (compat L D hL) (hecke D) a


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
  (T : BundleOperators k I J Λ B) (s : GlobalLabel F ℓ ι B)

theorem appearance_fixed_test
    (hf : BundleFinite k I J Λ) (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0)
    (comm : ∀ K i j, Commute (T K i) (T K j))
    (compat : BundleCompatible k I J Λ T) (hecke : BundleHecke k I J Λ T)
    (K : BundleLevel G.group.adelic) (x : fixedSpace π K.group) (hx : x ≠ 0)
    (P : Module.End ℂ (CuspidalBundle k I J Λ K.group))
    (hp : JointProjection (T K) (jointValue s.σ) P) :
    AppearsSomewhere k I J Λ hr hc hu hz T s ↔
      P (embedCusp k I J Λ K.group hr hc hu hz K.op x) ≠ 0 := by
  constructor
  · rintro ⟨L,hL⟩
    have ho := appearance_across_levels k I J Λ hr hc hu hz T s hf hπ hne comm compat hecke L K x hx hL
    obtain ⟨Q,hQ,hj,_⟩ := projected_neutral_copy k I J Λ hr hc hu hz K.op (T K) s hπ ho (hecke K)
    let _ := hf K
    rw [projectionUnique (jointSpan (T K) (comm K)) hp hQ]
    intro hzero
    apply hx
    apply hj
    rw [map_zero,LinearMap.comp_apply,hzero]
  · intro h
    let _ := hf K
    exact ⟨K,K.compact,hf K,jointSpan (T K) (comm K),
      embedCusp_injective k I J Λ K.group hr hc hu hz K.op hπ.1 hne,P,hp,x,h⟩


end
end ResearchSupport.Defs.Ramanujan.C3

open ResearchSupport.Defs.Ramanujan.C3

theorem Conjectures.GeneralizedRamanujan.BundleLevelTest :
  (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F] (n m ℓ : ℕ) [Fact ℓ.Prime] (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) [IsTopologicalGroup G.group.adelic] (I : ResearchSupport.Defs.Ramanujan.C3.PureInnerIndex G.group) (J : ∀ i : I.I, i ≠ I.neutral → ResearchSupport.Defs.Ramanujan.C3.InnerPresentation (I.rep i)) (Λ : ResearchSupport.Defs.Ramanujan.C3.CenterLattice G.group k) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (ι : PadicAlgCl ℓ ≃+* ℂ) (s : ResearchSupport.Defs.Ramanujan.C3.GlobalLabel F ℓ ι B) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V) (e : V →ₗ[ℂ] ℂ) (hr : ResearchSupport.Defs.Ramanujan.C3.GroupModel.RationalEval k π e) (hc : ResearchSupport.Defs.Ramanujan.C3.CompactModuloCenter G k π e) (hu : ResearchSupport.Defs.Ramanujan.C3.Cuspidal G k π e) (hz : Λ.subgroup ≤ π.ker), ResearchSupport.Defs.Ramanujan.C3.GroupModel.SmoothAdmissibleUnitary π → e ≠ 0 → let U := ResearchSupport.Defs.Ramanujan.C3.CuspidalBundle k I J Λ; ∀ T : ∀ K : Subgroup G.group.adelic, ResearchSupport.Defs.Ramanujan.C3.ExcursionWord (Field.absoluteGaloisGroup F) B.G B.J → Module.End ℂ (U K), (∀ K : Subgroup G.group.adelic, IsOpen (K : Set G.group.adelic) → IsCompact (K : Set G.group.adelic) → FiniteDimensional ℂ (U K) ∧ (∀ i j, Commute (T K i) (T K j)) ∧ ∀ (d : ℕ) (t : Fin d → G.group.adelic), ResearchSupport.Defs.Ramanujan.C3.StableCosets t K → ∃ D : Module.End ℂ (U K), (∀ i, Commute D (T K i)) ∧ ∀ y i g, (D y i).val g = ∑ j, (y i).val (g*t j)) → (∀ K L : Subgroup G.group.adelic, IsOpen (K : Set G.group.adelic) → IsCompact (K : Set G.group.adelic) → IsOpen (L : Set G.group.adelic) → IsCompact (L : Set G.group.adelic) → L ≤ K → ∀ (x : U K) (y : U L), (∀ i, (x i).val = (y i).val) → ∀ w i, (T K w x i).val = (T L w y i).val) → ∀ (K : Subgroup G.group.adelic) (ho : IsOpen (K : Set G.group.adelic)), IsCompact (K : Set G.group.adelic) → ∀ (x : ResearchSupport.Defs.Ramanujan.C3.GroupModel.fixedSpace π K), x ≠ 0 → ∀ P : Module.End ℂ (U K), ResearchSupport.Defs.Ramanujan.C3.JointProjection (T K) (ResearchSupport.Defs.Ramanujan.C3.jointValue s.σ) P → ((∃ (L : Subgroup G.group.adelic) (hl : IsOpen (L : Set G.group.adelic)), ResearchSupport.Defs.Ramanujan.C3.AppearsOnBundle k I J Λ L (T L) s hr hc hu hz hl) ↔ P (ResearchSupport.Defs.Ramanujan.C3.embedCusp k I J Λ K hr hc hu hz ho x) ≠ 0)) := by
  classical
  intro k F _ _ _ _ _ n m ℓ _ G _ I J Λ B ι s V _ _ π e hr hc hu hz hπ hne U T laws comp K ho hk x hx P hp
  let T' : BundleOperators k I J Λ B := fun L => T L.group
  have hf : BundleFinite k I J Λ := fun L => (laws L.group L.op L.compact).1
  have comm : ∀ L i j, Commute (T' L i) (T' L j) :=
    fun L => (laws L.group L.op L.compact).2.1
  have hecke : BundleHecke k I J Λ T' := fun L => (laws L.group L.op L.compact).2.2
  have compat : BundleCompatible k I J Λ T' := by
    intro D L h w y
    funext i
    apply Subtype.ext
    exact comp D.group L.group D.op D.compact L.op L.compact h y
      (refineBundle k I J Λ h D.compact L.op y) (fun _ => rfl) w i
  rw [← appearance_fixed_test k I J Λ hr hc hu hz T' s hf hπ hne comm compat hecke
    ⟨K,ho,hk⟩ x hx P hp]
  constructor
  · rintro ⟨L,hl,hL⟩
    exact ⟨⟨L,hl,hL.1⟩,hL⟩
  · rintro ⟨L,hL⟩
    exact ⟨L.group,L.op,hL⟩
