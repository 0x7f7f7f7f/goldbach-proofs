import Mathlib
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Diagonal
import Conjectures.GeneralizedRamanujan.CuspidalLocalFactor
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open Module
variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
    [DecidableEq ι] (v : ι)
    {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : AdelicGroup K →* End ℂ U} {τ : G v →* End ℂ V}

omit [DecidableEq ι] in
theorem translate_span (hi : SmoothIrreducible π) {T : V →ₗ[ℂ] U} (hne : T ≠ 0) :
    Submodule.span ℂ {u | ∃ a x, π a (T x) = u} = ⊤ := by
  let S := Submodule.span ℂ {u | ∃ a x, π a (T x) = u}
  have hs (a : AdelicGroup K) (x : U) (hx : x ∈ S) : π a x ∈ S := by
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero];exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add];exact S.add_mem hx hy
    | smul c x _ h => rw [map_smul];exact S.smul_mem _ h
    | mem x hx =>
      obtain ⟨b,y,rfl⟩ := hx
      exact Submodule.subset_span ⟨a*b,y,by rw [map_mul,mul_apply_eq_comp]⟩
  rcases hi.2 S hs with h|h
  · exfalso
    apply hne
    apply LinearMap.ext
    intro x
    have hx : T x ∈ S := Submodule.subset_span ⟨1,x,by simp⟩
    rw [h] at hx
    exact hx
  · exact h


end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem shift_integral {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {H : Subgroup A} (μ : @Measure (A ⧸ H) (borel _))
    (hi : letI : MeasurableSpace (A ⧸ H) := borel _; SMulInvariantMeasure A (A ⧸ H) μ)
    (f g : A ⧸ H → ℂ) (u : A) (c : ℂ) (he : ∀ a : A, f ↑(u*a) = c * g ↑a) :
    letI : MeasurableSpace (A ⧸ H) := borel _
    (∫ q, f q ∂μ) = c * ∫ q, g q ∂μ := by
  let : MeasurableSpace (A ⧸ H) := borel _
  let : BorelSpace (A ⧸ H) := ⟨rfl⟩
  let : SMulInvariantMeasure A (A ⧸ H) μ := hi
  rw [← integral_smul_eq_self (g := u) f,← integral_const_mul]
  congr 1
  funext q
  obtain ⟨m,rfl⟩ := QuotientGroup.mk_surjective q
  rw [MulAction.Quotient.smul_mk,smul_eq_mul]
  exact he m
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem linear_period {L : V → ℂ} (hp : HasPeriod k π e h ψ L) :
    ∃ l : V →ₗ[ℂ] ℂ, ∀ x, l x = L x := by
  let : MeasurableSpace (U.cosets k) := borel _
  obtain ⟨_,μ,_,hi⟩ := hp
  refine ⟨{ toFun := L, map_add' := ?_, map_smul' := ?_ },fun _ => rfl⟩
  · intro x y
    rw [← (hi (x+y)).2,← (hi x).2,← (hi y).2,← integral_add (hi x).1 (hi y).1]
    congr 1
    funext q
    simp only [periodValue,map_add,mul_add]
  · intro c x
    change L (c • x) = c • L x
    rw [← (hi (c • x)).2,← (hi x).2,← integral_smul]
    congr 1
    funext q
    simp only [periodValue,map_smul,smul_eq_mul]
    exact mul_left_comm _ _ _

theorem translate_eval {A : Type} [Group A] (ρ : A →* End ℂ V) (s t : A) (v : V) :
    ρ (s * t)⁻¹ (ρ s v) = ρ t⁻¹ v := by
  rw [mul_inv_rev,← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right]

theorem shift_period (he : RationalEval k π e) (hψ : (U.diagonal k).range ≤ ψ.ker)
    (u : U.adelic) (x : V) (m : U.adelic) :
    periodValue π e h ψ (π (adelicMap h u) x) (↑(u*m) : U.cosets k).out =
      (ψ u : ℂ) * periodValue π e h ψ x (↑m : U.cosets k).out := by
  rw [period_lift k π e he h ψ hψ,period_lift k π e he h ψ hψ]
  unfold periodValue
  rw [map_mul ψ,Units.val_mul,map_mul (adelicMap h),translate_eval π]
  exact mul_assoc _ _ _

theorem period_equivariant {L : V → ℂ} (he : RationalEval k π e)
    (hp : HasPeriod k π e h ψ L) (u : U.adelic) (x : V) :
    L (π (adelicMap h u) x) = (ψ u : ℂ) * L x := by
  let : MeasurableSpace (U.cosets k) := borel _
  obtain ⟨hψ,μ,hμ,hi⟩ := hp
  rw [← (hi (π _ x)).2,← (hi x).2]
  let : Fact (∀ v, IsOpen (U.level v : Set (U.localPoints v))) :=
    ⟨fun v => (level_compact_open k U v).2⟩
  exact shift_integral (H := (U.diagonal k).range) μ hμ.2
    (fun q => periodValue π e h ψ (π (adelicMap h u) x) q.out)
    (fun q => periodValue π e h ψ x q.out) u (ψ u : ℂ) (shift_period he hψ u x)
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem nonzero_restriction {ι : Type} {A : ι → Type} [∀ i, Group (A i)]
    (K : ∀ i, Subgroup (A i)) [DecidableEq ι] (v : ι)
    {ρ : AdelicGroup K →* End ℂ V} {τ : A v →* End ℂ W}
    (hi : SmoothIrreducible ρ) (ho : OccursAt K v ρ τ) (L : V →ₗ[ℂ] ℂ) (hn : L ≠ 0) :
    ∃ T : W →ₗ[ℂ] V, L.comp T ≠ 0 ∧ ∀ g x, T (τ g x) = ρ (atPlace K v g) (T x) := by
  obtain ⟨T,hT,e⟩ := ho
  have hex : ∃ a x, L (ρ a (T x)) ≠ 0 := by
    by_contra! h0
    apply hn
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← translate_span K hi hT,Submodule.span_le]
    rintro _ ⟨a,x,rfl⟩
    exact h0 a x
  obtain ⟨a,x,hx⟩ := hex
  obtain ⟨b,hb,hc⟩ := splitAway K v a
  refine ⟨(ρ b).comp T,?_,?_⟩
  · intro h0
    have h := DFunLike.congr_fun h0 (τ (a v) x)
    change L (ρ b (T (τ (a v) x))) = 0 at h
    rw [e,← mul_apply_eq_comp,← map_mul,← hb] at h
    exact hx h
  · intro g y
    rw [LinearMap.comp_apply,e,← mul_apply_eq_comp,← map_mul,hc,map_mul,mul_apply_eq_comp]
    rfl
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable (v : Ramanujan.Place F)

theorem single_inclusion (h : U.geom ≤ G.geom) (u : U.localPoints v) :
    adelicMap h (atPlace U.level v u) = atPlace G.level v (localMap h v u) := by
  apply RestrictedProduct.ext
  intro w
  change localMap h w (RestrictedProduct.mulSingle U.level v u w) =
    RestrictedProduct.mulSingle G.level v (localMap h v u) w
  by_cases hw : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same,RestrictedProduct.mulSingle_eq_same]
  rw [RestrictedProduct.mulSingle_eq_of_ne U.level u hw,
    RestrictedProduct.mulSingle_eq_of_ne G.level _ hw,map_one]

def component (ψ : U.adelic →* ℂˣ) : U.localPoints v →* ℂˣ :=
  ψ.comp (atPlace U.level v)

theorem component_inclusion {D : GroupModel F n} (j : D.geom ≤ U.geom)
    (d : D.localPoints v) :
    component v ψ (localMap j v d) = ψ (adelicMap j (atPlace D.level v d)) := by
  rw [single_inclusion]
  rfl

def CharacterTests (Q : QuasiSplitModel F n) (χ : U.localPoints v →* ℂˣ) : Prop :=
  Continuous χ ∧ (∀ u, ‖(χ u : ℂ)‖ = 1) ∧
  (∃ (D : GroupModel F n) (hd : AlgebraicDerived D U), ∀ d, χ (localMap hd.1 v d) = 1) ∧
  ∀ P, IsProperParabolic Q P → Q.borel.geom ≤ P.geom →
    ∃ (R : GroupModel F n) (j : R.geom ≤ U.geom), IsUnipotentRadicalOf R.geom P.geom ∧
      ∃ r, χ (localMap j v r) ≠ 1

theorem component_tests {Q : QuasiSplitModel F n} (hp : RegularCharacter Q U ψ) :
    CharacterTests v Q (component v ψ) := by
  obtain ⟨hc,hu,⟨D,hd,ed⟩,hr⟩ := hp
  refine ⟨hc.comp (LocalExtraction.continuous_atPlace U.level v),fun u => hu _,⟨D,hd,?_⟩,?_⟩
  · intro d
    rw [component_inclusion,ed]
  intro P hP hb
  obtain ⟨R,j,hR,e⟩ := hr P hP hb
  obtain ⟨r,er⟩ := e v
  exact ⟨R,j,hR,r,by rwa [component_inclusion]⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {v : Ramanujan.Place F} {τ : G.localPoints v →* End ℂ W}

def Functional (τ : G.localPoints v →* End ℂ W) (h : U.geom ≤ G.geom)
    (χ : U.localPoints v →* ℂˣ) : Prop :=
  ∃ l : W →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ u x, l (τ (localMap h v u) x) = (χ u : ℂ) * l x

theorem restrict_period {L : V → ℂ} (he : RationalEval k π e)
    (hp : HasPeriod k π e h ψ L) (hn : L ≠ 0)
    (hi : SmoothIrreducible π) (ho : OccursAt G.level v π τ) :
    Functional τ h (component v ψ) := by
  obtain ⟨l,hl⟩ := linear_period hp
  have ne : l ≠ 0 := by
    intro h0
    apply hn
    funext x
    rw [← hl,h0]
    rfl
  obtain ⟨T,hT,ht⟩ := nonzero_restriction G.level v hi ho l ne
  refine ⟨l.comp T,hT,?_⟩
  intro u x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,ht,← single_inclusion,hl,hl]
  exact period_equivariant he hp _ _

variable {Q : QuasiSplitModel F n} {ρ : Q.group.adelic →* End ℂ V}

def LocalWitness (Q : QuasiSplitModel F n) (v : Ramanujan.Place F)
    (τ : Q.group.localPoints v →* End ℂ W) : Prop :=
  ∃ (U : GroupModel F n) (h : U.geom ≤ Q.group.geom) (χ : U.localPoints v →* ℂˣ),
    IsUnipotentRadicalOf U.geom Q.borel.geom ∧ CharacterTests v Q χ ∧ Functional τ h χ

theorem local_witness (hg : GenericUnitaryCusp Q k ρ)
    {σ : Q.group.localPoints v →* End ℂ W} (ho : LocalFactor Q ρ v σ) :
    LocalWitness Q v σ := by
  obtain ⟨hi,e,_,he,_,_,U,h,ψ,L,hu,hr,hp,hn⟩ := hg
  exact ⟨U,h,component v ψ,hu,component_tests v hr,restrict_period he hp hn hi.1 ho.2⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker


namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

theorem derived_inclusion (hD : AlgebraicDerived D U) (hR : AlgebraicDerived R U) :
    D.geom ≤ R.geom := by
  have hc : ZClosed R.geom := modelClosed R
  exact (hD.2 _ hc).mpr ((hR.2 _ hc).mp le_rfl)

theorem radical_inclusion (hD : IsUnipotentRadicalOf D.geom P.geom)
    (hR : IsUnipotentRadicalOf R.geom P.geom) : D.geom ≤ R.geom :=
  hR.2.2.2.2 D.geom hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1

theorem map_inclusion (hD : D.geom ≤ U.geom) (hR : R.geom ≤ U.geom)
    (j : D.geom ≤ R.geom) (x : D.adelic) :
    adelicMap hR (adelicMap j x) = adelicMap hD x := by
  apply RestrictedProduct.ext
  intro v
  exact Subtype.ext rfl

theorem trivial_derived (hr : RegularCharacter Q U ψ) (hD : AlgebraicDerived D U)
    (d : D.adelic) : ψ (adelicMap hD.1 d) = 1 := by
  obtain ⟨R,hR,he⟩ := hr.2.2.1
  rw [← map_inclusion hD.1 hR.1 (derived_inclusion hD hR),he]

theorem detects_radical (hr : RegularCharacter Q U ψ) (hp : IsProperParabolic Q P)
    (hb : Q.borel.geom ≤ P.geom) (j : R.geom ≤ U.geom)
    (hR : IsUnipotentRadicalOf R.geom P.geom) (v : Ramanujan.Place F) :
    ∃ x : R.localPoints v, component v ψ (localMap j v x) ≠ 1 := by
  obtain ⟨A,hA,hu,e⟩ := hr.2.2.2 P hp hb
  obtain ⟨r,er⟩ := e v
  refine ⟨localMap (radical_inclusion hu hR) v r,?_⟩
  rw [component_inclusion,← single_inclusion,map_inclusion hA j]
  exact er
def ModDerived (hD : AlgebraicDerived D U) (x y : U.adelic) : Prop :=
  ∃ d : D.adelic, x = y * adelicMap hD.1 d

theorem read_mod (hr : RegularCharacter Q U ψ) {hD : AlgebraicDerived D U}
    {x y : U.adelic} (he : ModDerived hD x y) : ψ x = ψ y := by
  obtain ⟨d,rfl⟩ := he
  rw [map_mul,trivial_derived hr hD,mul_one]
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

def Supported (hD : AlgebraicDerived D U) (v : Ramanujan.Place F) (u : U.adelic) : Prop :=
  ∀ i, i ≠ v → ∃ d : D.localPoints i, localMap hD.1 i d = u i

theorem single_mod {hD : AlgebraicDerived D U} {v : Ramanujan.Place F}
    {u : U.adelic} (hs : Supported hD v u) :
    ModDerived hD u (atPlace U.level v (u v)) := by
  have ex (i : Ramanujan.Place F) : ∃ d : D.localPoints i,
      localMap hD.1 i d = ((atPlace U.level v (u v))⁻¹ * u) i := by
    change ∃ d, localMap hD.1 i d = (RestrictedProduct.mulSingle U.level v (u v) i)⁻¹ * u i
    by_cases h : i = v
    · subst i
      exact ⟨1,by rw [map_one,RestrictedProduct.mulSingle_eq_same,inv_mul_cancel]⟩
    rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h,inv_one,one_mul]
    exact hs i h
  choose d hd using ex
  have hint : ∀ᶠ i in Filter.cofinite, d i ∈ D.level i := by
    filter_upwards [((atPlace U.level v (u v))⁻¹ * u).property] with i hi
    exact (show localMap hD.1 i (d i) ∈ U.level i from (hd i).symm ▸ (show ((atPlace U.level v (u v))⁻¹ * u) i ∈ U.level i from hi))
  let y : D.adelic := ⟨d,hint⟩
  have ey : adelicMap hD.1 y = (atPlace U.level v (u v))⁻¹ * u := by
    apply RestrictedProduct.ext
    exact hd
  exact ⟨y,by rw [ey,mul_inv_cancel_left]⟩

theorem supported_eval (hr : RegularCharacter Q U ψ) {hD : AlgebraicDerived D U}
    {v : Ramanujan.Place F} {u : U.adelic} (hs : Supported hD v u) :
    ψ u = component v ψ (u v) := read_mod hr (single_mod hs)
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

variable {E : Type} [Field E] [Algebra (RatFunc k) E] [FunctionField k E]

def directions (hD : AlgebraicDerived D U) (v : Ramanujan.Place F)
    (lift : Adeles E → U.adelic) : Set (U.localPoints v) :=
  {y | (∃ d, y = localMap hD.1 v d) ∨ ∃ x, Supported hD v (lift x) ∧ y = lift x v}

theorem directions_trivial (hr : RegularCharacter Q U ψ)
    (hD : AlgebraicDerived D U) (v : Ramanujan.Place F) (lift : Adeles E → U.adelic)
    (ht : ∀ x, ψ (lift x) = 1) :
    closure (Subgroup.closure (directions hD v lift) : Set (U.localPoints v)) ⊆
      (component v ψ).ker := by
  have hc : IsClosed ((component v ψ).ker : Set (U.localPoints v)) :=
    isClosed_eq (component_tests v hr).1 continuous_const
  apply closure_minimal _ hc
  change Subgroup.closure _ ≤ _
  rw [Subgroup.closure_le]
  rintro y (⟨d,rfl⟩|⟨x,hx,rfl⟩)
  · exact (component_inclusion v (ψ := ψ) hD.1 d).trans (trivial_derived hr hD _)
  · exact (supported_eval hr hx).symm.trans (ht x)
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

variable {E : Type} [Field E] [Algebra (RatFunc k) E] [FunctionField k E]

structure OrbitChart (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (U : GroupModel F n) (E : Type) [Field E]
    [Algebra (RatFunc k) E] [FunctionField k E] where
  parabolic : GroupModel F n
  proper : IsProperParabolic Q parabolic
  standard : Q.borel.geom ≤ parabolic.geom
  radical : GroupModel F n
  unipotent : IsUnipotentRadicalOf radical.geom parabolic.geom
  inside : radical.geom ≤ U.geom
  derived : GroupModel F n
  comm : AlgebraicDerived derived U
  lift : Adeles E → U.adelic
  continuous : Continuous lift
  add : ∀ x y, ModDerived comm (lift (x+y)) (lift x * lift y)
  rational : ∀ x, ∃ u : U.points F, ModDerived comm (lift (globalDiagonal k x)) (U.diagonal k u)
  cover : ∃ v : Ramanujan.Place F, ∀ r : radical.localPoints v,
    localMap inside v r ∈ closure (Subgroup.closure (directions comm v lift) : Set (U.localPoints v))

namespace OrbitChart
variable (A : OrbitChart k Q U E)

theorem nontrivial (hr : RegularCharacter Q U ψ) :
    ∃ x, ψ (A.lift x) ≠ 1 := by
  obtain ⟨v,hv⟩ := A.cover
  obtain ⟨r,e⟩ := detects_radical hr A.proper A.standard A.inside A.unipotent v
  by_contra! h0
  exact e (directions_trivial hr A.comm v A.lift h0 (hv r))

theorem every_place (hr : RegularCharacter Q U ψ)
    (hd : (U.diagonal k).range ≤ ψ.ker) (w : Ramanujan.Place E) :
    ∃ x, ψ (A.lift (singleLocal w x)) ≠ 1 := by
  refine globalCharacterEverywhere w k (fun x => ψ (A.lift x)) (hr.1.comp A.continuous)
    (fun x y => (read_mod hr (A.add x y)).trans (map_mul ψ _ _)) ?_ (A.nontrivial hr)
  intro x
  obtain ⟨u,hu⟩ := A.rational x
  exact (read_mod hr hu).trans (hd ⟨u,rfl⟩)
end OrbitChart
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

variable {E : Type} [Field E] [Algebra (RatFunc k) E] [FunctionField k E]

variable {v : Ramanujan.Place F} {w : Ramanujan.Place E}

structure Coordinate (A : OrbitChart k Q U E) (v : Ramanujan.Place F)
    (w : Ramanujan.Place E) (u : LocalField w → U.localPoints v) : Prop where
  supported : ∀ t, Supported A.comm v (A.lift (singleLocal w t))
  represents : ∀ t, ∃ d : A.derived.localPoints v,
    A.lift (singleLocal w t) v = u t * localMap A.comm.1 v d

theorem read_coordinate (hr : RegularCharacter Q U ψ)
    {A : OrbitChart k Q U E} {u : LocalField w → U.localPoints v} (hu : Coordinate A v w u)
    (t : LocalField w) : component v ψ (u t) = ψ (A.lift (singleLocal w t)) := by
  obtain ⟨d,hd⟩ := hu.represents t
  rw [supported_eval hr (hu.supported t),hd,map_mul,component_inclusion,
    trivial_derived hr A.comm,mul_one]

def TestsAllOrbits (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (v : Ramanujan.Place F) (χ : U.localPoints v →* ℂˣ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra (RatFunc k) E] [FunctionField k E]
    (A : OrbitChart k Q U E) (w : Ramanujan.Place E) (u : LocalField w → U.localPoints v),
    Coordinate A v w u → (∀ x y, χ (u (x + y)) = χ (u x) * χ (u y)) ∧ ∃ t, χ (u t) ≠ 1

theorem test_all (hr : RegularCharacter Q U ψ) (hd : (U.diagonal k).range ≤ ψ.ker)
    (v : Ramanujan.Place F) : TestsAllOrbits k Q v (component v ψ) := by
  intro E _ _ _ A w u hu
  constructor
  · intro x y
    simp only [read_coordinate hr hu,map_add]
    exact (read_mod hr (A.add _ _)).trans (map_mul ψ _ _)
  obtain ⟨t,ht⟩ := A.every_place hr hd w
  exact ⟨t,by rwa [read_coordinate hr hu]⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

variable {E : Type} [Field E] [Algebra (RatFunc k) E] [FunctionField k E]

variable (A : OrbitChart k Q U E)

def RespectsPlaces (below : Ramanujan.Place E → Ramanujan.Place F) : Prop :=
  ∀ (i : Ramanujan.Place F) (x y : Adeles E), (∀ w, below w = i → x w = y w) →
    ∃ d : A.derived.localPoints i, A.lift x i = A.lift y i * localMap A.comm.1 i d

theorem lift_zero (i : Ramanujan.Place F) :
    ∃ d : A.derived.localPoints i, A.lift 0 i = localMap A.comm.1 i d := by
  obtain ⟨d,hd⟩ := A.add 0 0
  rw [zero_add,mul_assoc] at hd
  have he : A.lift 0 * adelicMap A.comm.1 d = 1 :=
    mul_left_cancel (hd.symm.trans (mul_one _).symm)
  have e := eq_inv_of_mul_eq_one_left he
  rw [← map_inv] at e
  exact ⟨(d⁻¹) i,congrArg (fun x : U.adelic => x i) e⟩

theorem fiber_coordinate {below : Ramanujan.Place E → Ramanujan.Place F}
    (hl : RespectsPlaces A below) (w : Ramanujan.Place E) :
    Coordinate A (below w) w (fun t => A.lift (singleLocal w t) (below w)) := by
  constructor
  · intro t i hi
    obtain ⟨d,hd⟩ := hl i (singleLocal w t) 0 (by
      intro j hj
      exact singleLocal_other w t (by rintro rfl; exact hi hj.symm))
    obtain ⟨z,hz⟩ := lift_zero A i
    exact ⟨z*d,by rw [map_mul,hd,hz]⟩
  · intro t
    exact ⟨1,by rw [map_one,mul_one]⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

variable {ρ : Q.group.adelic →* End ℂ V}

def FiberTests (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (ψ : U.adelic →* ℂˣ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra (RatFunc k) E] [FunctionField k E]
    (A : OrbitChart k Q U E) (below : Ramanujan.Place E → Ramanujan.Place F),
    RespectsPlaces A below → ∀ w, ∃ t,
      component (below w) ψ (A.lift (singleLocal w t) (below w)) ≠ 1

theorem fiber_tests (hr : RegularCharacter Q U ψ) (hd : (U.diagonal k).range ≤ ψ.ker) :
    FiberTests k Q ψ := by
  intro E _ _ _ A below hl w
  exact (test_all hr hd (below w) E A w _ (fiber_coordinate A hl w)).2

def Simultaneous (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (ρ : Q.group.adelic →* End ℂ V) : Prop :=
  ∃ (U : GroupModel F n) (j : U.geom ≤ Q.group.geom) (ψ : U.adelic →* ℂˣ)
    (l : V →ₗ[ℂ] ℂ), IsUnipotentRadicalOf U.geom Q.borel.geom ∧ RegularCharacter Q U ψ ∧
    (U.diagonal k).range ≤ ψ.ker ∧ l ≠ 0 ∧
    (∀ u x, l (ρ (adelicMap j u) x) = (ψ u : ℂ) * l x) ∧
    FiberTests k Q ψ ∧ ∀ v : Ramanujan.Place F, CharacterTests v Q (component v ψ) ∧
      TestsAllOrbits k Q v (component v ψ) ∧
      ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
        (τ : Q.group.localPoints v →* End ℂ X), LocalFactor Q ρ v τ →
        ∃ T : X →ₗ[ℂ] V, l.comp T ≠ 0 ∧
          (∀ g x, T (τ g x) = ρ (atPlace Q.group.level v g) (T x)) ∧
          ∀ u x, l (T (τ (localMap j v u) x)) = (component v ψ u : ℂ) * l (T x)

theorem simultaneous (h0 : GenericUnitaryCusp Q k ρ) : Simultaneous k Q ρ := by
  obtain ⟨hi,e,_,he,_,_,U,j,ψ,L,hu,hr,hp,hn⟩ := h0
  obtain ⟨l,hl⟩ := linear_period hp
  have ne : l ≠ 0 := by
    intro h
    apply hn
    funext x
    rw [← hl,h]
    rfl
  have eq (u : U.adelic) (x : V) : l (ρ (adelicMap j u) x) = (ψ u : ℂ) * l x := by
    rw [hl,hl,period_equivariant he hp]
  refine ⟨U,j,ψ,l,hu,hr,hp.1,ne,eq,fiber_tests hr hp.1,fun v =>
    ⟨component_tests v hr,test_all hr hp.1 v,?_⟩⟩
  intro X _ _ τ ht
  obtain ⟨T,hT,et⟩ := nonzero_restriction Q.group.level v hi.1 ht.2 l ne
  refine ⟨T,hT,et,?_⟩
  intro u x
  rw [et,← single_inclusion,eq]
  rfl
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker


namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
variable {F : Type} [Field F] (v : Ramanujan.Place F)
lemma embed_dense : DenseRange (embedLocal v) := by
  intro x
  have he : Set.range (embedLocal v) = Set.range
      (UniformSpace.Completion.coe' : WithVal v.val.valuation → LocalField v) := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨(WithVal.equiv v.val.valuation).symm a,rfl⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,rfl⟩ := (WithVal.equiv v.val.valuation).symm.surjective a
      exact ⟨b,rfl⟩
  rw [he]
  exact UniformSpace.Completion.denseRange_coe x

end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

theorem over_cofinite {I J : Type} (b : I → J) {p : I → Prop} (h : ∀ᶠ i in cofinite, p i) :
    ∀ᶠ j in cofinite, ∀ i, b i = j → p i := by
  rw [eventually_cofinite] at h ⊢
  apply (h.image b).subset
  intro j hj
  by_contra he
  exact hj (fun i e => by by_contra hi; exact he ⟨i,hi,e⟩)

abbrev Fiber (below : Ramanujan.Place E → Ramanujan.Place F) (v : Ramanujan.Place F) :=
  {w : Ramanujan.Place E // below w = v}

abbrev Block (below : Ramanujan.Place E → Ramanujan.Place F) (v : Ramanujan.Place F) :=
  ∀ w : Fiber below v, LocalField w.val

def block (below : Ramanujan.Place E → Ramanujan.Place F)
    (v : Ramanujan.Place F) (x : Adeles E) : Block below v := fun w => x w.val

theorem continuous_block (v : Ramanujan.Place F) : Continuous (block below v) :=
  continuous_pi fun w => RestrictedProduct.continuous_eval w.val

structure BlockMap (below : Ramanujan.Place E → Ramanujan.Place F) (U : GroupModel F n) where
  atV : ∀ v, Block below v → U.localPoints v
  continuous : ∀ v, Continuous (atV v)
  integral : ∀ᶠ v in cofinite, ∀ x : Block below v, (∀ w, x w ∈ LocalIntegers w.val) → atV v x ∈ U.level v

namespace BlockMap
variable (A : BlockMap below U)

def assemble (x : Adeles E) : U.adelic :=
  ⟨fun v => A.atV v (block below v x),by
    filter_upwards [A.integral,over_cofinite below x.property] with v hv hx
    exact hv _ (fun w => hx _ w.property)⟩

end BlockMap
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

namespace BlockMap
variable (A : BlockMap below U)

theorem continuous_assemble : Continuous A.assemble := by
  let L (w : Ramanujan.Place E) := (LocalIntegers w : Set (LocalField w))
  let M (v : Ramanujan.Place F) := (U.level v : Set (U.localPoints v))
  rw [RestrictedProduct.continuous_dom]
  intro S hS
  let T := {v : Ramanujan.Place F |
    (∀ x : Block below v, (∀ w, x w ∈ LocalIntegers w.val) → A.atV v x ∈ U.level v) ∧
    ∀ w, below w = v → w ∈ S}
  have ht : cofinite ≤ 𝓟 T := by
    rw [le_principal_iff] at hS ⊢
    exact A.integral.and (over_cofinite below hS)
  let j := RestrictedProduct.inclusion LocalField L hS
  let e (x : RestrictedProduct LocalField L (𝓟 S)) :
      RestrictedProduct (fun v => U.localPoints v) M (𝓟 T) :=
    ⟨(A.assemble (j x)).val,by
      rw [eventually_principal]
      intro v hv
      exact hv.1 (block below v (j x)) (fun w =>
        eventually_principal.mp x.2 _ (hv.2 _ w.property))⟩
  change Continuous (RestrictedProduct.inclusion (fun v => U.localPoints v) M ht ∘ e)
  apply (RestrictedProduct.continuous_inclusion ht).comp
  rw [RestrictedProduct.continuous_rng_of_principal]
  apply continuous_pi
  intro v
  change Continuous (fun x => A.atV v (block below v (j x)))
  exact (A.continuous v).comp ((continuous_block v).comp
    (RestrictedProduct.continuous_inclusion hS))

end BlockMap
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

theorem patch_derived (hd : AlgebraicDerived D U) (x y : U.adelic)
    (he : ∀ v, ∃ d, x v = y v * localMap hd.1 v d) : ModDerived hd x y := by
  choose d h using he
  have eq (v) : localMap hd.1 v (d v) = (y⁻¹ * x) v := by
    change _ = (y v)⁻¹ * x v
    rw [h,inv_mul_cancel_left]
  have hi : ∀ᶠ v in cofinite, d v ∈ D.level v := by
    filter_upwards [(y⁻¹ * x).property] with v hv
    exact (show localMap hd.1 v (d v) ∈ U.level v from
      (eq v).symm ▸ (show (y⁻¹ * x) v ∈ U.level v from hv))
  refine ⟨⟨d,hi⟩,?_⟩
  apply RestrictedProduct.ext
  exact h

theorem extend_block {v : Ramanujan.Place F} (hf : Finite (Fiber below v)) (x : Block below v) :
    ∃ y : Adeles E, block below v y = x ∧ ∀ i, i ≠ v → block below i y = 0 := by
  let y (w : Ramanujan.Place E) := if h : below w = v then x ⟨w,h⟩ else (0 : LocalField w)
  have hfin : {w | below w = v}.Finite := Set.finite_coe_iff.mp hf
  have hi : ∀ᶠ w in cofinite, y w ∈ LocalIntegers w := by
    filter_upwards [hfin.compl_mem_cofinite] with w hw
    rw [show y w = 0 from dite_eq_right hw]
    exact zero_mem _
  refine ⟨⟨y,hi⟩,?_,?_⟩
  · funext w
    change y w.val = x w
    simp [y,w.property]
  intro i e
  funext w
  exact dite_eq_right (fun h => e (w.property.symm.trans h))
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

structure OrbitBlocks (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    [Algebra (RatFunc k) E] [FunctionField k E] (Q : QuasiSplitModel F n)
    (U : GroupModel F n) (below : Ramanujan.Place E → Ramanujan.Place F)
    extends BlockMap below U where
  parabolic : GroupModel F n
  proper : IsProperParabolic Q parabolic
  standard : Q.borel.geom ≤ parabolic.geom
  radical : GroupModel F n
  unipotent : IsUnipotentRadicalOf radical.geom parabolic.geom
  inside : radical.geom ≤ U.geom
  derived : GroupModel F n
  comm : AlgebraicDerived derived U
  addition : ∀ v x y, ∃ d, atV v (x+y) = atV v x * atV v y * localMap comm.1 v d
  diagonal : ∀ a : E, ∃ u : U.points F, ∀ v, ∃ d,
    atV v (fun w => embedLocal w.val a) = U.atLocal v u * localMap comm.1 v d
  spans : ∃ v, Finite (Fiber below v) ∧ ∀ r : radical.localPoints v, ∃ d,
    localMap inside v r * (localMap comm.1 v d)⁻¹ ∈ closure (Set.range (atV v))

theorem span_translate {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {S : Set G} {M : Subgroup G} (a x : G) (e : x * a⁻¹ ∈ closure S)
    (h : ∀ y ∈ S, y * a ∈ M) : x ∈ closure (M : Set G) := by
  have eq : (x * a⁻¹) * a = x := inv_mul_cancel_right _ _
  rw [← eq]
  exact map_mem_closure (f := fun y => y * a) (continuous_id.mul continuous_const) e (fun _ hy => h _ hy)

namespace OrbitBlocks
variable (A : OrbitBlocks k Q U below)

theorem zero_value (v : Ramanujan.Place F) : ∃ d, localMap A.comm.1 v d = A.atV v 0 := by
  obtain ⟨d,hd⟩ := A.addition v 0 0
  rw [zero_add,mul_assoc] at hd
  have h : A.atV v 0 * localMap A.comm.1 v d = 1 :=
    mul_left_cancel (hd.symm.trans (mul_one _).symm)
  exact ⟨d⁻¹,by rw [map_inv,← eq_inv_of_mul_eq_one_left h]⟩

theorem local_span : ∃ v, ∀ r : A.radical.localPoints v,
    localMap A.inside v r ∈ closure (Subgroup.closure
      (directions A.comm v A.toBlockMap.assemble) : Set (U.localPoints v)) := by
  obtain ⟨v,hf,hs⟩ := A.spans
  refine ⟨v,fun r => ?_⟩
  obtain ⟨d,e⟩ := hs r
  refine span_translate (localMap A.comm.1 v d) _ e ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,ho⟩ := extend_block hf x
  have h : Supported A.comm v (A.toBlockMap.assemble y) := by
    intro i hi
    change ∃ z, localMap _ i z = A.atV i (block below i y)
    rw [ho i hi]
    exact A.zero_value i
  apply Subgroup.mul_mem
  · exact Subgroup.subset_closure (Or.inr ⟨y,h,congrArg (A.atV v) hy.symm⟩)
  · exact Subgroup.subset_closure (Or.inl ⟨d,rfl⟩)
end OrbitBlocks
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

namespace OrbitBlocks
variable (A : OrbitBlocks k Q U below)

def chart : OrbitChart k Q U E where
  parabolic := A.parabolic
  proper := A.proper
  standard := A.standard
  radical := A.radical
  unipotent := A.unipotent
  inside := A.inside
  derived := A.derived
  comm := A.comm
  lift := A.toBlockMap.assemble
  continuous := A.toBlockMap.continuous_assemble
  add := fun x y => patch_derived _ _ _ fun v => A.addition v (block below v x) (block below v y)
  rational := by
    intro a
    obtain ⟨u,h⟩ := A.diagonal a
    exact ⟨u,patch_derived _ _ _ h⟩
  cover := A.local_span

theorem respects : RespectsPlaces A.chart below := by
  intro i x y he
  have eq : block below i x = block below i y := funext fun w => he _ w.property
  refine ⟨1,?_⟩
  rw [map_one,mul_one]
  exact congrArg (A.atV i) eq

def axis (w : Ramanujan.Place E) (t : LocalField w) :=
  A.atV (below w) (Pi.single (⟨w,rfl⟩ : Fiber below (below w)) t)

theorem axis_eq (w : Ramanujan.Place E) (t : LocalField w) :
    A.axis w t = A.chart.lift (singleLocal w t) (below w) := by
  apply congrArg (A.atV (below w))
  funext j
  by_cases h : j = (⟨w,rfl⟩ : Fiber below (below w))
  · subst j
    rw [Pi.single_eq_same]
    exact (singleLocal_at w t).symm
  rw [Pi.single_eq_of_ne h]
  exact (singleLocal_other w t (fun e => h (Subtype.ext e))).symm

theorem axis_coordinate (w : Ramanujan.Place E) : Coordinate A.chart (below w) w (A.axis w) := by
  rw [show A.axis w = _ from funext (A.axis_eq w)]
  exact fiber_coordinate A.chart A.respects w
end OrbitBlocks
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

def diagonalVector (v : Ramanujan.Place F) (x : Fin d → F) : Fin d → LocalField v :=
  fun i => embedLocal v (x i)

theorem dense_vector (v : Ramanujan.Place F) : DenseRange (diagonalVector (d := d) v) :=
  DenseRange.piMap (X := fun _ : Fin d => F) (Y := fun _ => LocalField v)
    (f := fun _ => ⇑(embedLocal v)) (fun _ => embed_dense v)

theorem continuous_value (v : Ramanujan.Place F) (p : MvPolynomial (Fin d) F) :
    Continuous (fun x => eval₂ (embedLocal v) x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval₂_mul,eval₂_X]; exact hp.mul (continuous_apply i)

include k in
theorem integral_value (p : MvPolynomial (Fin d) F) :
    ∀ᶠ v : Ramanujan.Place F in cofinite, ∀ x : Fin d → LocalField v,
      (∀ i, x i ∈ LocalIntegers v) → eval₂ (embedLocal v) x p ∈ LocalIntegers v := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    filter_upwards [integralAlmostEverywhere k c] with v hv x _
    rwa [eval₂_C]
  | add p q hp hq =>
    filter_upwards [hp,hq] with v hv hu x hx
    rw [eval₂_add]
    exact add_mem (hv x hx) (hu x hx)
  | mul_X p i hp =>
    filter_upwards [hp] with v hv x hx
    rw [eval₂_mul,eval₂_X]
    exact mul_mem (hv x hx) (hx i)

structure PolySection (U : GroupModel F n) (d : ℕ) where
  point : (Fin d → F) → U.points F
  poly : MatrixSlot n → MvPolynomial (Fin d) F
  spec : ∀ x i, entriesInv (point x).val i = eval x (poly i)
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

namespace PolySection
variable (s : PolySection U d) (v : Ramanujan.Place F)

def mat (b : Bool) (x : Fin d → LocalField v) : Matrix (Fin n) (Fin n) (LocalField v) :=
  Matrix.of fun i j => eval₂ (embedLocal v) x (s.poly (b,i,j))

theorem continuous_mat (b : Bool) : Continuous (s.mat v b) :=
  continuous_matrix fun i j => continuous_value v (s.poly (b,i,j))

theorem entry_diagonal (x : Fin d → F) (i : MatrixSlot n) :
    eval₂ (embedLocal v) (diagonalVector v x) (s.poly i) =
    embedLocal v (entriesInv (s.point x).val i) := by
  rw [s.spec]
  change _ = embedLocal v (eval₂ (RingHom.id F) x (s.poly i))
  rw [eval₂_comp_left,RingHom.comp_id]
  rfl

theorem mat_true (x : Fin d → F) :
    s.mat v true (diagonalVector v x) = (U.atLocal v (s.point x)).val.val := by
  ext i j
  exact s.entry_diagonal v x (true,i,j)

theorem mat_false (x : Fin d → F) :
    s.mat v false (diagonalVector v x) = ((U.atLocal v (s.point x)).val⁻¹).val := by
  rw [← Subgroup.coe_inv,← map_inv]
  ext i j
  exact s.entry_diagonal v x (false,i,j)

theorem both (x : Fin d → LocalField v) :
    s.mat v true x * s.mat v false x = 1 ∧ s.mat v false x * s.mat v true x = 1 := by
  refine (dense_vector v).induction_on (p := fun y =>
    s.mat v true y * s.mat v false y = 1 ∧ s.mat v false y * s.mat v true y = 1) x ?_ ?_
  · exact (isClosed_eq ((s.continuous_mat v true).mul (s.continuous_mat v false))
      continuous_const).inter (isClosed_eq
        ((s.continuous_mat v false).mul (s.continuous_mat v true)) continuous_const)
  intro y
  rw [s.mat_true,s.mat_false]
  exact ⟨Units.val_inv _,Units.inv_val _⟩
end PolySection
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

namespace PolySection
variable (s : PolySection U d) (v : Ramanujan.Place F)

def groupValue (x : Fin d → LocalField v) : MatGroup n (LocalField v) :=
  ⟨s.mat v true x,s.mat v false x,(s.both v x).1,(s.both v x).2⟩

theorem groupValue_continuous : Continuous (s.groupValue v) :=
  Units.continuous_iff.mpr ⟨s.continuous_mat v true,s.continuous_mat v false⟩

theorem groupValue_diagonal (x : Fin d → F) :
    s.groupValue v (diagonalVector v x) = (U.atLocal v (s.point x)).val :=
  Units.ext (s.mat_true v x)

theorem member (x : Fin d → LocalField v) : s.groupValue v x ∈ U.localPoints v := by
  refine (dense_vector v).induction_on (p := fun y => s.groupValue v y ∈ U.localPoints v)
    x ((closed_localPoints U v).preimage (s.groupValue_continuous v)) ?_
  intro y
  rw [s.groupValue_diagonal]
  exact Subtype.property _

def realize (x : Fin d → LocalField v) : U.localPoints v :=
  ⟨s.groupValue v x,s.member v x⟩

theorem realize_continuous : Continuous (s.realize v) :=
  (s.groupValue_continuous v).subtype_mk _

theorem realize_diagonal (x : Fin d → F) :
    s.realize v (diagonalVector v x) = U.atLocal v (s.point x) :=
  Subtype.ext (s.groupValue_diagonal v x)

include k in
theorem realize_integral :
    ∀ᶠ i : Ramanujan.Place F in cofinite, ∀ x : Fin d → LocalField i,
      (∀ j, x j ∈ LocalIntegers i) → s.realize i x ∈ U.level i := by
  have h : ∀ᶠ i : Ramanujan.Place F in cofinite, ∀ j : MatrixSlot n, ∀ x : Fin d → LocalField i,
      (∀ l, x l ∈ LocalIntegers i) → eval₂ (embedLocal i) x (s.poly j) ∈ LocalIntegers i :=
    Filter.eventually_all.mpr (fun j => integral_value (k := k) (s.poly j))
  filter_upwards [h] with i hi x hx
  exact ⟨fun l m => hi (true,l,m) x hx,fun l m => hi (false,l,m) x hx⟩
end PolySection
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

namespace PolySection
variable (s : PolySection U d) (v : Ramanujan.Place F)

def AdditiveMod (D : GroupModel F n) : Prop :=
  ∀ x y, ((s.point x).val * (s.point y).val)⁻¹ * (s.point (x+y)).val ∈ D.points F

def defect (xy : (Fin d → LocalField v) × (Fin d → LocalField v)) :=
  (s.groupValue v xy.1 * s.groupValue v xy.2)⁻¹ * s.groupValue v (xy.1+xy.2)

theorem defect_continuous : Continuous (s.defect v) :=
  (((s.groupValue_continuous v).comp continuous_fst).mul
    ((s.groupValue_continuous v).comp continuous_snd)).inv.mul
      ((s.groupValue_continuous v).comp (continuous_fst.add continuous_snd))

theorem defect_diagonal (h : s.AdditiveMod D) (x y : Fin d → F) :
    s.defect v (diagonalVector v x,diagonalVector v y) ∈ D.localPoints v := by
  have e : diagonalVector v x + diagonalVector v y = diagonalVector v (x+y) :=
    funext fun i => (map_add (embedLocal v) (x i) (y i)).symm
  simp only [defect,e,s.groupValue_diagonal]
  rw [← Subgroup.coe_mul,← Subgroup.coe_inv,← Subgroup.coe_mul,
    ← map_mul,← map_inv,← map_mul]
  exact (D.atLocal v ⟨_,h x y⟩).property

theorem defect_mem (h : s.AdditiveMod D) (x y : Fin d → LocalField v) :
    s.defect v (x,y) ∈ D.localPoints v := by
  refine ((dense_vector v).prodMap (dense_vector v)).induction_on
    (p := fun z => s.defect v z ∈ D.localPoints v) (x,y)
    ((closed_localPoints D v).preimage (s.defect_continuous v)) ?_
  exact fun z => s.defect_diagonal v h z.1 z.2

theorem realize_add (h : s.AdditiveMod D) (hd : D.geom ≤ U.geom) (x y : Fin d → LocalField v) :
    ∃ z, s.realize v (x+y) = s.realize v x * s.realize v y * localMap hd v z := by
  let z : D.localPoints v := ⟨_,s.defect_mem v h x y⟩
  have e : localMap hd v z = (s.realize v x * s.realize v y)⁻¹ * s.realize v (x+y) := rfl
  exact ⟨z,by rw [e,mul_inv_cancel_left]⟩
end PolySection
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

structure Coordinates (below : Ramanujan.Place E → Ramanujan.Place F) (d : ℕ) where
  base : E → Fin d → F
  read : ∀ v, Block below v →+ (Fin d → LocalField v)
  continuous : ∀ v, Continuous (read v)
  diagonal : ∀ a v, read v (fun w => embedLocal w.val a) = diagonalVector v (base a)
  integral : ∀ᶠ v in cofinite, ∀ x : Block below v, (∀ w, x w ∈ LocalIntegers w.val) →
    ∀ i, read v x i ∈ LocalIntegers v

variable (s : PolySection U d) (c : Coordinates below d)

variable (k) in
def polynomialBlocks : BlockMap below U where
  atV v x := s.realize v (c.read v x)
  continuous v := (s.realize_continuous v).comp (c.continuous v)
  integral := by
    filter_upwards [s.realize_integral (k := k),c.integral] with v hv hc x hx
    exact hv _ (hc x hx)

structure RadicalData (Q : QuasiSplitModel F n) (U : GroupModel F n) where
  parabolic : GroupModel F n
  proper : IsProperParabolic Q parabolic
  standard : Q.borel.geom ≤ parabolic.geom
  radical : GroupModel F n
  unipotent : IsUnipotentRadicalOf radical.geom parabolic.geom
  inside : radical.geom ≤ U.geom
  derived : GroupModel F n
  comm : AlgebraicDerived derived U

def CoversAt (A : RadicalData Q U) (v : Ramanujan.Place F) : Prop :=
  ∀ r : A.radical.localPoints v, ∃ x : Fin d → LocalField v,
    (s.groupValue v x)⁻¹ * r.val ∈ A.derived.localPoints v

def polynomialOrbit (A : RadicalData Q U) (ha : s.AdditiveMod A.derived)
    (v : Ramanujan.Place F) (hf : Finite (Fiber below v)) (hs : Function.Surjective c.base)
    (hc : CoversAt s A v) : OrbitBlocks k Q U below where
  toBlockMap := polynomialBlocks (k := k) s c
  parabolic := A.parabolic
  proper := A.proper
  standard := A.standard
  radical := A.radical
  unipotent := A.unipotent
  inside := A.inside
  derived := A.derived
  comm := A.comm
  addition := by
    intro i x y
    change ∃ z, s.realize i (c.read i (x+y)) = _
    rw [map_add]
    exact s.realize_add i ha A.comm.1 _ _
  diagonal := by
    intro a
    refine ⟨s.point (c.base a),fun i => ⟨1,?_⟩⟩
    change s.realize i (c.read i _) = _
    rw [c.diagonal,s.realize_diagonal,map_one,mul_one]
  spans := by
    refine ⟨v,hf,fun r => ?_⟩
    obtain ⟨x,hx⟩ := hc r
    let z : A.derived.localPoints v := ⟨_,hx⟩
    have eq : localMap A.comm.1 v z =
        (s.realize v x)⁻¹ * localMap A.inside v r := rfl
    refine ⟨z,?_⟩
    rw [eq,mul_inv_rev,inv_inv,mul_inv_cancel_left]
    refine map_mem_closure (f := s.realize v) (s.realize_continuous v) (dense_vector v x) ?_
    rintro _ ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := hs b
    exact ⟨fun w => embedLocal w.val a,congrArg (s.realize v) (c.diagonal a v)⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

def AxisTests (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (U : GroupModel F n) (ψ : U.adelic →* ℂˣ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra (RatFunc k) E] [FunctionField k E]
    (b : Ramanujan.Place E → Ramanujan.Place F) (d : ℕ) (c : Coordinates b d)
    (s : PolySection U d) (A : RadicalData Q U), s.AdditiveMod A.derived →
    Function.Surjective c.base → (∃ v, Finite (Fiber b v) ∧ CoversAt s A v) →
    ∀ w, let χ := fun t : LocalField w =>
      component (b w) ψ (s.realize (b w) (c.read (b w) (Pi.single (⟨w,rfl⟩ : Fiber b (b w)) t)))
    (∀ x y, χ (x+y) = χ x * χ y) ∧ ∃ t, χ t ≠ 1

theorem axes {ψ : U.adelic →* ℂˣ} (hr : RegularCharacter Q U ψ)
    (hd : (U.diagonal k).range ≤ ψ.ker) : AxisTests k Q U ψ := by
  intro E _ _ _ b d c s A ha hs hc w
  obtain ⟨v,hf,hv⟩ := hc
  let L := polynomialOrbit (k := k) s c A ha v hf hs hv
  exact test_all hr hd (b w) E L.chart w (L.axis w) (L.axis_coordinate w)

def splitCoordinates (F : Type) [Field F] :
    Coordinates (id : Ramanujan.Place F → Ramanujan.Place F) 1 where
  base a _ := a
  read v :=
    { toFun := fun x _ => x ⟨v,rfl⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  continuous v := continuous_pi fun _ => continuous_apply (⟨v,rfl⟩ : Fiber id v)
  diagonal _ _ := rfl
  integral := Eventually.of_forall fun v _ h _ => h ⟨v,rfl⟩

theorem split_test {ψ : U.adelic →* ℂˣ} (ha : AxisTests k Q U ψ)
    (s : PolySection U 1) (A : RadicalData Q U) (hs : s.AdditiveMod A.derived)
    {v : Ramanujan.Place F} (hv : CoversAt s A v) (w : Ramanujan.Place F) :
    ∃ t : LocalField w, component w ψ (s.realize w (fun _ => t)) ≠ 1 := by
  have hb : Function.Surjective (splitCoordinates F).base := by
    intro x
    exact ⟨x 0,funext fun i => congrArg x (Subsingleton.elim 0 i)⟩
  have hf : Finite (Fiber id v) :=
    Finite.of_injective (fun _ => ()) (fun i j _ => Subtype.ext (i.property.trans j.property.symm))
  obtain ⟨t,ht⟩ := (ha F id 1 (splitCoordinates F) s A hs hb ⟨v,hf,hv⟩ w).2
  refine ⟨t,?_⟩
  have e : (splitCoordinates F).read w (Pi.single (⟨w,rfl⟩ : Fiber id w) t) =
      fun _ => t := funext fun _ => Pi.single_eq_same _ _
  dsimp only [id] at ht
  rw [e] at ht
  exact ht
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

variable {ρ : Q.group.adelic →* End ℂ V}

def SimultaneousAxes (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (ρ : Q.group.adelic →* End ℂ V) : Prop :=
  ∃ (U : GroupModel F n) (j : U.geom ≤ Q.group.geom) (ψ : U.adelic →* ℂˣ)
    (l : V →ₗ[ℂ] ℂ), IsUnipotentRadicalOf U.geom Q.borel.geom ∧ RegularCharacter Q U ψ ∧
    (U.diagonal k).range ≤ ψ.ker ∧ l ≠ 0 ∧
    (∀ u x, l (ρ (adelicMap j u) x) = (ψ u : ℂ) * l x) ∧
    FiberTests k Q ψ ∧ AxisTests k Q U ψ ∧ ∀ v : Ramanujan.Place F, CharacterTests v Q (component v ψ) ∧
      TestsAllOrbits k Q v (component v ψ) ∧
      ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
        (τ : Q.group.localPoints v →* End ℂ X), LocalFactor Q ρ v τ →
        ∃ T : X →ₗ[ℂ] V, l.comp T ≠ 0 ∧
          (∀ g x, T (τ g x) = ρ (atPlace Q.group.level v g) (T x)) ∧
          ∀ u x, l (T (τ (localMap j v u) x)) = (component v ψ u : ℂ) * l (T x)


theorem simultaneous_axes (h : Simultaneous k Q ρ) : SimultaneousAxes k Q ρ := by
  obtain ⟨U,j,ψ,l,hu,hr,hd,ne,eq,hf,hs⟩ := h
  exact ⟨U,j,ψ,l,hu,hr,hd,ne,eq,hf,axes hr hd,hs⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker


namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
variable {F : Type} [Field F] (v : Ramanujan.Place F)
lemma embed_integral (x : F) : embedLocal v x ∈ LocalIntegers v ↔ x ∈ v.val := by
  change Valued.v (UniformSpace.Completion.coe' ((WithVal.equiv v.val.valuation).symm x)) ≤ 1 ↔ _
  rw [Valued.valuedCompletion_apply]
  exact v.val.valuation_le_one_iff x

end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem proper_under (w : Ramanujan.Place E) :
    w.val.comap (algebraMap F E) ≠ ⊤ := by
  intro h
  let i := (algebraMap F E).codRestrict w.val.toSubring
    (fun x => ValuationSubring.mem_comap.mp (h.symm ▸ ValuationSubring.mem_top x))
  let : Algebra F w.val := i.toAlgebra
  let : IsScalarTower F w.val E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let := w.property
  apply properDVR w.val
  apply top_unique
  intro x _
  exact (Subring.isIntegrallyClosed_iff (S := w.val)).mp inferInstance
    ((IsIntegral.of_finite F x).tower_top (A := w.val))

variable [Algebra.IsSeparable F E]

theorem fiber_integral (v : Ramanujan.Place F) (x : E)
    (h : ∀ w : Ramanujan.Place E, w.val.comap (algebraMap F E) = v.val → x ∈ w.val) :
    Algebra.trace F E x ∈ v.val := by
  let := v.property
  let : Algebra v.val E := ((algebraMap F E).comp (algebraMap v.val F)).toAlgebra
  let : IsScalarTower v.val F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let A := integralClosure v.val E
  let : IsDedekindDomain A := integralClosure.isDedekindDomain v.val F E
  let : IsFractionRing A E := IsIntegralClosure.isFractionRing_of_finite_extension v.val F E A
  have hi : IsIntegral v.val x := by
    change x ∈ A
    obtain ⟨y,hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := A) E x (fun P => by
      let w : Ramanujan.Place E := ⟨(P.valuation E).valuationSubring,inferInstance⟩
      change x ∈ w.val
      apply h w
      apply Eq.symm
      apply ValuationSubring.eq_of_le_of_ne_top _ _ (proper_under w)
      intro z hz
      let a : A := ⟨algebraMap F E z,isIntegral_algebraMap (x := (⟨z,hz⟩ : v.val))⟩
      exact P.valuation_le_one a)
    exact (show y.val = x from hy) ▸ y.property
  exact (Subring.isIntegrallyClosed_iff (S := v.val)).mp inferInstance (Algebra.isIntegral_trace hi)
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem extend_additive {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [UniformSpace Y] [UniformSpace Z] [IsUniformAddGroup Y] [IsUniformAddGroup Z]
    [CompleteSpace Z] [T2Space Z] (i : X →+ Y) (hd : DenseRange i) (f : X →+ Z)
    (hf : Tendsto f (comap i (𝓝 0)) (𝓝 0)) :
    ∃ g : Y →+ Z, Continuous g ∧ ∀ x, g (i x) = f x := by
  let : UniformSpace X := UniformSpace.comap i inferInstance
  let : IsUniformAddGroup X := IsUniformAddGroup.comap i
  have h : IsUniformInducing i := ⟨rfl⟩
  have hi := h.isDenseInducing hd
  have hc : Continuous f := by
    apply continuous_of_continuousAt_zero f
    rw [ContinuousAt,hi.isInducing.nhds_eq_comap,map_zero,map_zero]
    exact hf
  let g := hi.extend f
  have cg : Continuous g :=
    (uniformContinuous_uniformly_extend h hd (uniformContinuous_addMonoidHom_of_continuous hc)).continuous
  have ge (x : X) : g (i x) = f x := hi.extend_eq hc x
  have gz : g 0 = 0 := by simpa using ge 0
  refine ⟨⟨⟨g,gz⟩,?_⟩,cg,ge⟩
  intro x y
  refine (hd.prodMap hd).induction_on (p := fun z => g (z.1+z.2) = g z.1 + g z.2) (x,y)
    (isClosed_eq (cg.comp (continuous_fst.add continuous_snd))
      ((cg.comp continuous_fst).add (cg.comp continuous_snd))) ?_
  rintro ⟨a,b⟩
  simp only [Prod.map_apply,← map_add i,ge,map_add f]
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

open MonoidWithZeroHom.ValueGroup₀

theorem rational_ball (v : Ramanujan.Place F) {s : Set (LocalField v)} (hs : s ∈ 𝓝 0) :
    ∃ a : F, a ≠ 0 ∧ ∀ x : F, x / a ∈ v.val → embedLocal v x ∈ s := by
  let := v.property
  obtain ⟨b,hb,hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (IsDiscreteValuationRing.not_a_field v.val)
  have hu := (v.val.valuation_lt_one_iff b).mp hb
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp hs
  have ht : embedding γ.val ≠ 0 := (map_ne_zero embedding).mpr γ.ne_zero
  obtain ⟨c,hc⟩ := v.val.valuation_surjective (embedding γ.val)
  have hc0 : c ≠ 0 := by intro e; rw [e,map_zero] at hc; exact ht hc.symm
  have ha : c * b.val ≠ 0 := mul_ne_zero hc0 (fun e => hb0 (Subtype.ext e))
  refine ⟨_,ha,fun x hx => hγ ?_⟩
  rw [Set.mem_ofPred_eq,sub_zero,Valuation.restrict_lt_iff_lt_embedding,localValue,← hc]
  have he := (v.val.valuation_le_one_iff _).mpr hx
  rw [map_div₀,div_le_one₀ (lt_of_le_of_ne zero_le
    (Ne.symm (v.val.valuation.ne_zero_iff.mpr ha)))] at he
  refine he.trans_lt ?_
  rw [map_mul]
  exact mul_lt_of_lt_one_right (lt_of_le_of_ne zero_le (Ne.symm (hc.symm ▸ ht))) hu
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

def PlaceRestriction (below : Ramanujan.Place E → Ramanujan.Place F) : Prop :=
  ∀ w, w.val.comap (algebraMap F E) = (below w).val

omit [FiniteDimensional F E] in
include k in
theorem finite_block (hb : PlaceRestriction below) (v : Ramanujan.Place F) :
    Finite (Fiber below v) := by
  let := v.property
  obtain ⟨a,ha⟩ : ∃ a : F, a ∉ v.val := by
    by_contra! h
    exact properDVR v.val (top_unique (fun a _ => h a))
  have h := integralAlmostEverywhere k (algebraMap F E a)
  rw [eventually_cofinite] at h
  change Finite ↥{w | below w = v}
  apply Set.finite_coe_iff.mpr
  apply h.subset
  intro w hw e
  apply ha
  have eq : w.val.comap (algebraMap F E) = v.val := (hb w).trans (congrArg Subtype.val hw)
  rw [← eq]
  exact (embed_integral w _).mp e

def fiberEmbed (below : Ramanujan.Place E → Ramanujan.Place F) (v : Ramanujan.Place F) :
    E →+ Block below v where
  toFun x w := embedLocal w.val x
  map_add' x y := funext fun w => map_add (embedLocal w.val) x y
  map_zero' := funext fun w => map_zero (embedLocal w.val)

omit [Algebra F E] [FiniteDimensional F E] in
include k in
theorem fiber_dense (v : Ramanujan.Place F) (hf : Finite (Fiber below v))
    (hs : ∃ w, below w ≠ v) : DenseRange (fiberEmbed below v) := by
  obtain ⟨w,hw⟩ := hs
  intro x
  obtain ⟨y,rfl,_⟩ := extend_block hf x
  refine map_mem_closure (continuous_block v) (adelicStrongApproximation w k y) ?_
  rintro _ ⟨_,⟨a,rfl⟩,t,rfl⟩
  refine ⟨a,?_⟩
  funext i
  change embedLocal i.val a = embedLocal i.val a + singleLocal w t i.val
  rw [singleLocal_other w t (by intro h; exact hw (h ▸ i.property)),add_zero]
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

variable [Algebra.IsSeparable F E]

theorem place_above (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (v : Ramanujan.Place F) :
    ∃ w : Ramanujan.Place E, w.val.comap (algebraMap F E) = v.val := by
  let := v.property
  by_contra! h
  apply properDVR v.val
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := Algebra.trace_surjective F E x
  exact fiber_integral v y fun w e => (h w e).elim

include k in
theorem spare_place (hb : PlaceRestriction below) (v : Ramanujan.Place F) :
    ∃ w, below w ≠ v := by
  let := v.property
  obtain ⟨w,hw⟩ := place_above E v
  obtain ⟨b,hb',hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (IsDiscreteValuationRing.not_a_field v.val)
  have hlt := (v.val.valuation_lt_one_iff b).mp hb'
  by_contra! h
  let x := algebraMap F E b.val
  have hi (u : Ramanujan.Place E) : x ∈ u.val := by
    have e := (hb u).trans (congrArg Subtype.val (h u))
    exact ValuationSubring.mem_comap.mp (e.symm ▸ b.property)
  have hn : x ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr (fun e => hb0 (Subtype.ext e))
  apply hn
  apply diagonalSmall w k
  refine ⟨fun u => (embed_integral u x).mpr (hi u),?_⟩
  change Valued.v.restrict (embedLocal w x) < 1
  rw [Valuation.restrict_lt_one_iff,localValue]
  apply lt_of_le_of_ne ((w.val.valuation_le_one_iff _).mpr (hi w))
  intro e
  have hmem : b.val⁻¹ ∈ v.val := by
    apply (show w.val.comap (algebraMap F E) ≤ v.val from hw.le)
    rw [ValuationSubring.mem_comap,map_inv₀,← w.val.valuation_le_one_iff]
    change w.val.valuation x⁻¹ ≤ 1
    rw [map_inv₀,e,inv_one]
  have le := (v.val.valuation_le_one_iff _).mpr hmem
  rw [map_inv₀,inv_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm
    (v.val.valuation.ne_zero_iff.mpr (fun e => hb0 (Subtype.ext e)))))] at le
  exact hlt.not_ge le
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

variable [Algebra.IsSeparable F E] {v : Ramanujan.Place F}

def traceReading (v : Ramanujan.Place F) (a : E) : E →+ LocalField v :=
  (embedLocal v).toAddMonoidHom.comp ((Algebra.trace F E).toAddMonoidHom.comp
    (AddMonoidHom.mulLeft a))

omit [Algebra.IsSeparable F E] [FiniteDimensional F E] [Algebra F E] in
theorem small_products (hf : Finite (Fiber below v)) (a : E) :
    ∀ᶠ x : E in comap (fiberEmbed below v) (𝓝 0),
      ∀ w : Fiber below v, a * x ∈ w.val.val := by
  apply eventually_all.mpr
  intro w
  have ho : IsOpen (LocalIntegers w.val : Set (LocalField w.val)) :=
    Valued.isOpen_valuationSubring _
  let f (z : Block below v) := embedLocal w.val a * z w
  have hc : Continuous f := continuous_const.mul (continuous_apply w)
  have hz : f 0 ∈ LocalIntegers w.val := by
    change _ * (0 : LocalField w.val) ∈ _
    rw [mul_zero]
    exact zero_mem _
  refine mem_comap.mpr ⟨_,(ho.preimage hc).mem_nhds hz,?_⟩
  intro x hx
  change a * x ∈ w.val.val
  rw [← embed_integral,map_mul]
  exact hx

theorem trace_tendsto (hb : PlaceRestriction below) (hf : Finite (Fiber below v)) (a : E) :
    Tendsto (traceReading v a) (comap (fiberEmbed below v) (𝓝 0)) (𝓝 0) := by
  intro s hs
  obtain ⟨b,_,h⟩ := rational_ball v hs
  rw [mem_map]
  filter_upwards [small_products hf (algebraMap F E b⁻¹ * a)] with x hx
  apply h (Algebra.trace F E (a*x))
  rw [div_eq_mul_inv,mul_comm,← smul_eq_mul,← map_smul,Algebra.smul_def,← mul_assoc]
  apply fiber_integral
  intro w hw
  exact hx ⟨w,Subtype.ext ((hb w).symm.trans hw)⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

variable [Algebra.IsSeparable F E] {v : Ramanujan.Place F}

omit [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] in
theorem integral_box_open (hf : Finite (Fiber below v)) :
    IsOpen {x : Block below v | ∀ w, x w ∈ LocalIntegers w.val} := by
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro w
  exact (Valued.isOpen_valuationSubring _).preimage (continuous_apply w)

theorem trace_integral_box (hb : PlaceRestriction below)
    (hf : Finite (Fiber below v)) (hd : DenseRange (fiberEmbed below v))
    (a : E) (ha : ∀ w : Fiber below v, a ∈ w.val.val)
    (g : Block below v →+ LocalField v) (hc : Continuous g)
    (he : ∀ x, g (fiberEmbed below v x) = traceReading v a x)
    (y : Block below v) (hy : ∀ w, y w ∈ LocalIntegers w.val) : g y ∈ LocalIntegers v := by
  let S := {x : Block below v | ∀ w, x w ∈ LocalIntegers w.val}
  let T := g ⁻¹' (LocalIntegers v : Set (LocalField v))
  have hT : IsClosed T := (Valued.isClosed_valuationSubring _).preimage hc
  have hy' : y ∈ Sᶜ ∪ T := by
    refine hd.induction_on (p := fun x => x ∈ Sᶜ ∪ T) y
      ((integral_box_open hf).isClosed_compl.union hT) ?_
    intro x
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have hx : fiberEmbed below v x ∈ S := not_not.mp hn
    change g (fiberEmbed below v x) ∈ LocalIntegers v
    rw [he]
    apply (embed_integral v _).mpr
    apply fiber_integral
    intro w hw
    let i : Fiber below v := ⟨w,Subtype.ext ((hb w).symm.trans hw)⟩
    exact mul_mem (ha i) ((embed_integral w x).mp (hx i))
  exact hy'.resolve_left (fun h => h hy)
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

variable [Algebra.IsSeparable F E] {v : Ramanujan.Place F}

variable {d : ℕ}

theorem trace_duals (B : Module.Basis (Fin d) F E) : ∃ a : Fin d → E,
    ∀ i x, Algebra.trace F E (a i * x) = B.equivFun x i := by
  let T := (Algebra.traceForm F E).toDual (traceForm_nondegenerate F E)
  choose a ha using fun i => T.surjective (B.coord i)
  exact ⟨a,fun i x => DFunLike.congr_fun (ha i) x⟩

include k in
theorem all_traces (hb : PlaceRestriction below) (a : E) :
    ∃ g : ∀ v, Block below v →+ LocalField v,
      (∀ v, Continuous (g v)) ∧ (∀ v x, g v (fiberEmbed below v x) = traceReading v a x) ∧
      ∀ᶠ v in cofinite, ∀ x : Block below v, (∀ w, x w ∈ LocalIntegers w.val) →
        g v x ∈ LocalIntegers v := by
  have hf := finite_block (k := k) hb
  have hd := fun v => fiber_dense (k := k) v (hf v) (spare_place (k := k) hb v)
  choose g hc he using fun v =>
    extend_additive _ (hd v) _ (trace_tendsto hb (hf v) a)
  refine ⟨g,hc,he,?_⟩
  filter_upwards [over_cofinite below (integralAlmostEverywhere k a)] with v hv
  exact trace_integral_box hb (hf v) (hd v) a
    (fun w => (embed_integral w.val a).mp (hv _ w.property)) (g v) (hc v) (he v)

include k in
theorem trace_coordinates (hb : PlaceRestriction below) (B : Module.Basis (Fin d) F E) :
    ∃ c : Coordinates below d, c.base = B.equivFun := by
  obtain ⟨a,ha⟩ := trace_duals B
  choose g hc he hi using fun i => all_traces (k := k) hb (a i)
  refine ⟨⟨B.equivFun,fun v => AddMonoidHom.pi (fun i => g i v),
    fun v => continuous_pi (fun i => hc i v),?_,?_⟩,rfl⟩
  · intro x v
    funext i
    change g i v (fiberEmbed below v x) = embedLocal v (B.equivFun x i)
    rw [he,← ha]
    rfl
  filter_upwards [eventually_all.mpr hi] with v hv x hx i
  exact hv i x hx
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

omit [Algebra F E] [FiniteDimensional F E] in
theorem reflect_divides (w : ValuationSubring E) (f : F →+* E)
    (a b : w.comap f) (h : (⟨f a.val,a.property⟩ : w) ∣ ⟨f b.val,b.property⟩) :
    a ∣ b := by
  obtain ⟨c,hc⟩ := h
  have he : f b.val = f a.val * c.val := congrArg Subtype.val hc
  by_cases ha : a.val = 0
  · rw [ha,map_zero,zero_mul] at he
    rw [show b = 0 from Subtype.ext (f.injective (he.trans (map_zero f).symm))]
    exact dvd_zero _
  have hm : b.val / a.val ∈ w.comap f := by
    rw [ValuationSubring.mem_comap,map_div₀,he,mul_div_cancel_left₀ _ ((map_ne_zero f).mpr ha)]
    exact c.property
  exact ⟨⟨_,hm⟩,Subtype.ext (mul_div_cancel₀ _ ha).symm⟩

omit [Algebra F E] [FiniteDimensional F E] in
theorem principal_under (w : Ramanujan.Place E) (f : F →+* E) :
    IsPrincipalIdealRing (w.val.comap f) := by
  let := w.property
  constructor
  intro I
  let g : w.val.comap f →+* w.val := (f.comp (w.val.comap f).subtype).codRestrict
    w.val.toSubring (fun x => x.property)
  let S := {J : Ideal w.val | ∃ x ∈ I, J = Ideal.span {g x}}
  have wf : WellFoundedGT (Ideal w.val) := IsNoetherian.wf inferInstance
  obtain ⟨_,⟨x,hx,rfl⟩,hmax⟩ := wf.has_min S ⟨_,0,I.zero_mem,rfl⟩
  refine ⟨x,le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)⟩
  intro y hy
  apply Ideal.mem_span_singleton.mpr
  apply reflect_divides w.val f
  change g x ∣ g y
  rcases PreValuationRing.cond (g x) (g y) with ⟨c,h|h⟩
  · exact ⟨c,h.symm⟩
  · by_contra hn
    exact hmax _ ⟨y,hy,rfl⟩ (lt_of_le_not_ge
      (Ideal.span_singleton_le_span_singleton.mpr ⟨c,h.symm⟩) (mt Ideal.span_singleton_le_span_singleton.mp hn))
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem dvr_under (w : Ramanujan.Place E) :
    IsDiscreteValuationRing (w.val.comap (algebraMap F E)) := by
  let A := w.val.comap (algebraMap F E)
  let : IsPrincipalIdealRing A := principal_under w _
  constructor
  intro hz
  apply proper_under w (F := F)
  apply top_unique
  intro x _
  by_contra hx
  have hn : x ≠ 0 := by rintro rfl; exact hx A.zero_mem
  let y : A := ⟨x⁻¹,(A.mem_or_inv_mem x).resolve_left hx⟩
  have hy : y ≠ 0 := fun h => inv_ne_zero hn (congrArg Subtype.val h)
  have hu : IsUnit y := by
    by_contra hu
    have h : y ∈ IsLocalRing.maximalIdeal A := hu
    rw [hz,Ideal.mem_bot] at h
    exact hy h
  obtain ⟨z,hz'⟩ := hu.exists_right_inv
  have eq : x⁻¹ * z.val = 1 := congrArg Subtype.val hz'
  exact hx ((inv_mul_eq_one₀ hn).mp eq ▸ z.property)

def underPlace (F : Type) [Field F] [Algebra F E] [FiniteDimensional F E]
    (w : Ramanujan.Place E) : Ramanujan.Place F :=
  ⟨w.val.comap (algebraMap F E),dvr_under w⟩

theorem restriction : PlaceRestriction (underPlace F (E := E)) := fun _ => rfl
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

open scoped nonZeroDivisors
variable {w : Ramanujan.Place E} {v : Ramanujan.Place F}

theorem small_scalar (hw : w.val.comap (algebraMap F E) = v.val) (a : E) :
    ∃ c : F, c ≠ 0 ∧ algebraMap F E c * a ∈ w.val := by
  let : Algebra v.val E := ((algebraMap F E).comp (algebraMap v.val F)).toAlgebra
  let : IsScalarTower v.val F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi (b : v.val) : algebraMap v.val E b ∈ w.val :=
    ValuationSubring.mem_comap.mp (hw.ge b.property)
  let : Algebra v.val w.val :=
    ((algebraMap v.val E).codRestrict w.val.toSubring hi).toAlgebra
  let : IsScalarTower v.val w.val E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨c,hc⟩ := (IsIntegral.of_finite F a).exists_multiple_integral_of_isLocalization
    (v.val)⁰ a
  refine ⟨c.val.val,fun e => nonZeroDivisors.ne_zero c.property (Subtype.ext e),?_⟩
  exact (Subring.isIntegrallyClosed_iff (S := w.val)).mp inferInstance
    (hc.tower_top (A := w.val))

theorem completion_map (hw : w.val.comap (algebraMap F E) = v.val) :
    ∃ j : LocalField v →+ LocalField w, Continuous j ∧
      ∀ x, j (embedLocal v x) = embedLocal w (algebraMap F E x) := by
  let f := ((embedLocal w).comp (algebraMap F E)).toAddMonoidHom
  refine extend_additive (embedLocal v).toAddMonoidHom (embed_dense v) f ?_
  intro s hs
  obtain ⟨a,_,h⟩ := rational_ball w hs
  obtain ⟨c,hc,hi⟩ := small_scalar hw a⁻¹
  let j (x : LocalField v) := x / embedLocal v c
  have ho := (Valued.isOpen_valuationSubring (LocalField v)).preimage
    (show Continuous j from continuous_id.div_const _)
  have hz : j 0 ∈ LocalIntegers v := by simp [j]
  rw [mem_map]
  refine mem_comap.mpr ⟨_,ho.mem_nhds hz,?_⟩
  intro x hx
  apply h (algebraMap F E x)
  have hq : x / c ∈ v.val := (embed_integral v _).mp (by rw [map_div₀];exact hx)
  have e := mul_mem (ValuationSubring.mem_comap.mp (hw.ge hq)) hi
  rwa [map_div₀,← mul_assoc,div_mul_cancel₀ _ ((map_ne_zero _).mpr hc),← div_eq_mul_inv] at e
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

variable [Algebra.IsSeparable F E] {v : Ramanujan.Place F}

variable {d : ℕ}

omit [Algebra.IsSeparable F E] in
theorem reconstruction (hb : PlaceRestriction below) (B : Module.Basis (Fin d) F E)
    (v : Ramanujan.Place F) :
    ∃ g : (Fin d → LocalField v) → Block below v, Continuous g ∧
      ∀ x : E, g (diagonalVector v (B.equivFun x)) = fiberEmbed below v x := by
  choose j hc he using fun w : Fiber below v =>
    completion_map ((hb w.val).trans (congrArg Subtype.val w.property))
  let g (y : Fin d → LocalField v) (w : Fiber below v) :=
    ∑ i, j w (y i) * embedLocal w.val (B i)
  refine ⟨g,continuous_pi fun w => continuous_finsetSum _ fun i _ =>
    ((hc w).comp (continuous_apply i)).mul continuous_const,?_⟩
  intro x
  funext w
  change _ = embedLocal w.val x
  simp only [g,diagonalVector,he,← map_mul,← map_sum,← Algebra.smul_def,B.sum_equivFun]

include k in
theorem coordinates_equiv (hb : PlaceRestriction below) (B : Module.Basis (Fin d) F E)
    (c : Coordinates below d) (he : c.base = B.equivFun) (v : Ramanujan.Place F) :
    ∃ e : Block below v ≃ₜ+ (Fin d → LocalField v), ⇑e = c.read v := by
  obtain ⟨g,hg,hx⟩ := reconstruction hb B v
  have ha (x : E) : c.read v (fiberEmbed below v x) = diagonalVector v (B.equivFun x) := by
    rw [← he]
    exact c.diagonal x v
  have hd := fiber_dense (k := k) v (finite_block (k := k) hb v) (spare_place (k := k) hb v)
  have hl : g ∘ c.read v = id :=
    hd.equalizer (hg.comp (c.continuous v)) continuous_id (funext fun x => by
      simp only [Function.comp_apply,ha,hx,id_eq])
  have hr : c.read v ∘ g = id := by
    apply (dense_vector v).equalizer ((c.continuous v).comp hg) continuous_id
    funext x
    obtain ⟨y,rfl⟩ := B.equivFun.surjective x
    simp only [Function.comp_apply,hx,ha,id_eq]
  exact ⟨⟨⟨⟨c.read v,g,congrFun hl,congrFun hr⟩,map_add _⟩,c.continuous v,hg⟩,rfl⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

def TraceAxes (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (U : GroupModel F n) (ψ : U.adelic →* ℂˣ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra (RatFunc k) L] [FunctionField k L] (d : ℕ) (B : Module.Basis (Fin d) F L),
    let b := underPlace F (E := L)
    ∃ c : Coordinates b d, c.base = B.equivFun ∧
    (∀ v, ∃ e : Block b v ≃ₜ+ (Fin d → LocalField v), ⇑e = c.read v) ∧
    ∀ (s : PolySection U d) (A : RadicalData Q U), s.AdditiveMod A.derived →
    (∃ v, CoversAt s A v) →
    ∀ w, let χ := fun t : LocalField w =>
      component (b w) ψ (s.realize (b w) (c.read (b w) (Pi.single (⟨w,rfl⟩ : Fiber b (b w)) t)))
    (∀ x y, χ (x+y) = χ x * χ y) ∧ ∃ t, χ t ≠ 1

theorem trace_axes {ψ : U.adelic →* ℂˣ} (h : AxisTests k Q U ψ) : TraceAxes k Q U ψ := by
  intro L _ _ _ _ _ _ d B b
  have hb : PlaceRestriction b := restriction
  obtain ⟨c,he⟩ := trace_coordinates (k := k) hb B
  refine ⟨c,he,coordinates_equiv (k := k) hb B c he,?_⟩
  rintro s A ha ⟨v,hv⟩
  exact h L b d c s A ha (he.symm ▸ B.equivFun.surjective)
    ⟨v,finite_block (k := k) hb v,hv⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

variable {ρ : Q.group.adelic →* End ℂ V}

def SimultaneousTraces (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (ρ : Q.group.adelic →* End ℂ V) : Prop :=
  ∃ (U : GroupModel F n) (j : U.geom ≤ Q.group.geom) (ψ : U.adelic →* ℂˣ)
    (l : V →ₗ[ℂ] ℂ), IsUnipotentRadicalOf U.geom Q.borel.geom ∧ RegularCharacter Q U ψ ∧
    (U.diagonal k).range ≤ ψ.ker ∧ l ≠ 0 ∧
    (∀ u x, l (ρ (adelicMap j u) x) = (ψ u : ℂ) * l x) ∧
    FiberTests k Q ψ ∧ AxisTests k Q U ψ ∧ TraceAxes k Q U ψ ∧ ∀ v : Ramanujan.Place F, CharacterTests v Q (component v ψ) ∧
      TestsAllOrbits k Q v (component v ψ) ∧
      ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
        (τ : Q.group.localPoints v →* End ℂ X), LocalFactor Q ρ v τ →
        ∃ T : X →ₗ[ℂ] V, l.comp T ≠ 0 ∧
          (∀ g x, T (τ g x) = ρ (atPlace Q.group.level v g) (T x)) ∧
          ∀ u x, l (T (τ (localMap j v u) x)) = (component v ψ u : ℂ) * l (T x)



theorem simultaneous_traces (h : SimultaneousAxes k Q ρ) : SimultaneousTraces k Q ρ := by
  obtain ⟨U,j,ψ,l,hu,hr,hd,ne,eq,hf,ha,hs⟩ := h
  exact ⟨U,j,ψ,l,hu,hr,hd,ne,eq,hf,ha,trace_axes ha,hs⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker


section SourceGeometricVanish
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {F K : Type} [Field F] [Field K] {n : ℕ} [Algebra F K]

theorem geometric_vanish (H : GroupModel F n) (p : Reg n F)
    (h : ∀ x ∈ H.geom, eval₂ (algebraMap F (AlgebraicClosure F)) (entriesInv x) p = 0)
    (x : MatGroup n K) (hx : x ∈ H.points K) :
    eval₂ (algebraMap F K) (entriesInv x) p = 0 := by
  let L := AlgebraicClosure K
  let f : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  let i : K →ₐ[F] L := IsScalarTower.toAlgHom F K L
  let y := Matrix.GeneralLinearGroup.map i.toRingHom x
  have hy : y ∈ H.points L := (modelBaseChange H i x).mpr hx
  let ev := eval₂Hom f.toRingHom (entriesInv y)
  have he (q : Reg n F) : ev (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) q) =
      eval₂ (algebraMap F L) (entriesInv y) q := by
    unfold ev
    rw [eval₂Hom_map_hom,show f.toRingHom.comp (algebraMap F (AlgebraicClosure F)) =
      algebraMap F L from RingHom.ext fun a => f.commutes a]
    rfl
  have hi : Ideal.span (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) '' H.equations)
      ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,he]
    exact (H.cut L y).mp hy q hq
  have eq : entriesInv y = i.toRingHom ∘ entriesInv x := by
    funext j
    unfold entriesInv y
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  rw [← map_eq_zero_iff i.toRingHom i.injective, eval₂_comp_left,
    show i.toRingHom.comp (algebraMap F K) = algebraMap F L from
      RingHom.ext fun a => i.commutes a, ← eq, ← he, ← RingHom.mem_ker]
  apply hi
  apply H.geometricIdeal
  intro a ha
  rw [← eval₂_eq_eval_map]
  exact h a ha

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceGeometricVanish

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

theorem eval_subst {ι κ : Type} (f : F →+* E) (x : κ → E)
    (g : ι → MvPolynomial κ F) (p : MvPolynomial ι F) :
    eval₂ f x (bind₁ g p) = eval₂ f (fun i => eval₂ f x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [bind₁_C_right,eval₂_C,eval₂_C]
  | add p q hp hq => rw [map_add,eval₂_add,hp,hq,eval₂_add]
  | mul_X p i hp => rw [map_mul,bind₁_X_right,eval₂_mul,hp,eval₂_mul,eval₂_X]

def slotProduct {ι : Type} (a b : MatrixSlot n → MvPolynomial ι F)
    (t : Bool) (i j : Fin n) : MvPolynomial ι F :=
  ∑ l, a (t,i,l) * b (!t,l,j)

def slotMatrix {ι : Type} (f : F →+* E) (x : ι → E)
    (a : MatrixSlot n → MvPolynomial ι F) (t : Bool) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => eval₂ f x (a (t,i,j))

theorem eval_product {ι : Type} (f : F →+* E) (x : ι → E)
    (a b : MatrixSlot n → MvPolynomial ι F) (t : Bool) (i j : Fin n) :
    eval₂ f x (slotProduct a b t i j) =
      (slotMatrix f x a t * slotMatrix f x b (!t)) i j := by
  change eval₂Hom f x (∑ l, a (t,i,l) * b (!t,l,j)) = _
  rw [map_sum,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => map_mul (eval₂Hom f x) _ _

namespace PolySection
variable (s : PolySection U d)

theorem slot_id (x : Fin d → F) (t : Bool) :
    slotMatrix (RingHom.id F) x s.poly t * slotMatrix (RingHom.id F) x s.poly (!t) = 1 := by
  have h : slotMatrix (RingHom.id F) x s.poly true = (s.point x).val.val :=
    Matrix.ext fun i j => (s.spec x (true,i,j)).symm
  have g : slotMatrix (RingHom.id F) x s.poly false = (s.point x).val.inv :=
    Matrix.ext fun i j => (s.spec x (false,i,j)).symm
  cases t
  · rw [Bool.not_false,g,h]; exact Units.inv_val _
  · rw [Bool.not_true,h,g]; exact Units.val_inv _

theorem slot_inverse [Infinite F] (f : F →+* E) (x : Fin d → E) (t : Bool) :
    slotMatrix f x s.poly t * slotMatrix f x s.poly (!t) = 1 := by
  ext i j
  have h : slotProduct s.poly s.poly t i j = C ((1 : Matrix (Fin n) (Fin n) F) i j) := by
    apply MvPolynomial.funext
    intro y
    change eval₂ (RingHom.id F) y _ = eval₂ (RingHom.id F) y _
    rw [eval_product,s.slot_id,eval₂_C]; rfl
  rw [← eval_product,h,eval₂_C,Matrix.one_apply,Matrix.one_apply]
  split <;> simp
end PolySection
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

namespace PolySection
variable (s : PolySection U d) [Infinite F]

def extendTo (f : F →+* E) (x : Fin d → E) : MatGroup n E :=
  ⟨slotMatrix f x s.poly true, slotMatrix f x s.poly false,
    s.slot_inverse f x true,s.slot_inverse f x false⟩

theorem extend_entries (f : F →+* E) (x : Fin d → E) :
    entriesInv (s.extendTo f x) = fun i => eval₂ f x (s.poly i) := by
  funext ⟨b,i,j⟩
  cases b <;> rfl

theorem extend_eval (f : F →+* E) (x : Fin d → E) (p : Reg n F) :
    eval₂ f (entriesInv (s.extendTo f x)) p = eval₂ f x (bind₁ s.poly p) := by
  rw [s.extend_entries,eval_subst]

omit [Infinite F] in
theorem eval_point (x : Fin d → F) (p : Reg n F) :
    eval₂ (algebraMap F F) (entriesInv (s.point x).val) p = eval x (bind₁ s.poly p) := by
  change eval₂ (RingHom.id F) _ _ = eval₂ (RingHom.id F) _ _
  rw [eval_subst]
  exact congrArg (fun u => eval₂ (RingHom.id F) u p) (funext (s.spec x))

theorem extend_mem [Algebra F E] (h : ∀ x, (s.point x).val ∈ R.points F) (x : Fin d → E) :
    s.extendTo (algebraMap F E) x ∈ R.points E := by
  apply (R.cut E _).mpr
  intro p hp
  have eq : bind₁ s.poly p = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [← s.eval_point,map_zero]
    exact (R.cut F _).mp (h y) p hp
  rw [s.extend_eval,eq,eval₂_zero]

def coords (a : Fin d → Reg n F) (f : F →+* E) (r : MatGroup n E) : Fin d → E :=
  fun i => eval₂ f (entriesInv r) (a i)

theorem extend_coords (a : Fin d → Reg n F)
    (h : ∀ x, coords a (algebraMap F F) (s.point x).val = x)
    (f : F →+* E) (x : Fin d → E) : coords a f (s.extendTo f x) = x := by
  funext i
  have eq : bind₁ s.poly (a i) = X i := by
    apply MvPolynomial.funext
    intro y
    rw [← s.eval_point,eval_X]
    exact congrFun (h y) i
  unfold coords
  rw [s.extend_eval,eq,eval₂_X]
end PolySection
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

namespace PolySection
variable (s : PolySection U d) (a : Fin d → Reg n F)

def residual : MatrixSlot n → Reg n F := fun i =>
  if i.1 then slotProduct (fun l => bind₁ a (s.poly l)) X false i.2.1 i.2.2
  else slotProduct X (fun l => bind₁ a (s.poly l)) false i.2.1 i.2.2

theorem eval_residual [Infinite F] (f : F →+* E) (r : MatGroup n E) (p : Reg n F) :
    eval₂ f (entriesInv r) (bind₁ (s.residual a) p) =
    eval₂ f (entriesInv ((s.extendTo f (coords a f r))⁻¹ * r)) p := by
  rw [eval_subst]
  apply congrArg (fun u => eval₂ f u p)
  have m (t : Bool) : slotMatrix f (entriesInv r) (fun l => bind₁ a (s.poly l)) t =
      slotMatrix f (coords a f r) s.poly t :=
    Matrix.ext fun i j => eval_subst f (entriesInv r) a _
  have g : slotMatrix f (entriesInv r) X true = r.val :=
    Matrix.ext fun i j => eval₂_X _ _ (true,i,j)
  have h : slotMatrix f (entriesInv r) X false = r.inv :=
    Matrix.ext fun i j => eval₂_X _ _ (false,i,j)
  funext ⟨b,i,j⟩
  cases b
  · simp only [residual,Bool.false_eq_true,ite_false,eval_product,Bool.not_false,h,m]
    change _ = (((s.extendTo f (coords a f r))⁻¹ * r)⁻¹).val i j
    rw [mul_inv_rev,inv_inv]
    rfl
  · simp only [residual,ite_true,eval_product,Bool.not_false,g,m]
    rfl
end PolySection
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

open PolySection


structure RootProjection (s : PolySection U d) (A : RadicalData Q U) where
  read : Fin d → Reg n F
  inside : ∀ x, (s.point x).val ∈ A.radical.points F
  section_eq : ∀ x, coords read (algebraMap F F) (s.point x).val = x
  add : ∀ r ∈ A.radical.geom, ∀ t ∈ A.radical.geom,
    coords read (algebraMap F (AlgebraicClosure F)) (r*t) =
      coords read (algebraMap F (AlgebraicClosure F)) r + coords read (algebraMap F (AlgebraicClosure F)) t
  kernel : ∀ r ∈ A.radical.geom, coords read (algebraMap F (AlgebraicClosure F)) r = 0 → r ∈ A.derived.geom

namespace RootProjection
variable {s : PolySection U d} {A : RadicalData Q U} (p : RootProjection s A)

theorem same {r t : MatGroup n (AlgebraicClosure F)} (hr : r ∈ A.radical.geom) (ht : t ∈ A.radical.geom)
    (h : coords p.read (algebraMap F (AlgebraicClosure F)) r = coords p.read (algebraMap F (AlgebraicClosure F)) t) :
    r⁻¹ * t ∈ A.derived.geom := by
  have hm := A.radical.geom.mul_mem (A.radical.geom.inv_mem hr) ht
  apply p.kernel _ hm
  have e := p.add r hr _ hm
  rw [mul_inv_cancel_left,h] at e
  exact (add_left_cancel (e.symm.trans (add_zero _).symm))

theorem covers [Infinite F] [Algebra F E] (r : MatGroup n E) (hr : r ∈ A.radical.points E) :
    (s.extendTo (algebraMap F E) (coords p.read (algebraMap F E) r))⁻¹ * r ∈
      A.derived.points E := by
  apply (A.derived.cut E _).mpr
  intro q hq
  rw [← s.eval_residual]
  refine geometric_vanish A.radical _ ?_ r hr
  intro t ht
  rw [s.eval_residual]
  apply (A.derived.cut (AlgebraicClosure F) _).mp _ q hq
  exact p.same (s.extend_mem p.inside _) ht (s.extend_coords _ p.section_eq _ _)

include p in
theorem local_cover [Infinite F] (v : Ramanujan.Place F) : CoversAt s A v := by
  intro r
  let : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  exact ⟨coords p.read (algebraMap F (LocalField v)) r.val,p.covers r.val r.property⟩
end RootProjection
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

open PolySection
namespace RootProjection
variable {s : PolySection U d} {A : RadicalData Q U} (p : RootProjection s A)

theorem base_section [Algebra F E] (f : F →ₐ[F] E) (x : Fin d → F) :
    coords p.read (algebraMap F E) (Matrix.GeneralLinearGroup.map f.toRingHom (s.point x).val) =
      f ∘ x := by
  have he : entriesInv (Matrix.GeneralLinearGroup.map f.toRingHom (s.point x).val) =
      f.toRingHom ∘ entriesInv (s.point x).val := by
    funext j
    unfold entriesInv
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  funext i
  change _ = f.toRingHom (x i)
  conv_rhs => rw [← congrFun (p.section_eq x) i]
  unfold coords
  rw [he,eval₂_comp_left,show f.toRingHom.comp (algebraMap F F) = algebraMap F E from
    RingHom.ext fun c => f.commutes c]

include p in
theorem additive : s.AdditiveMod A.derived := by
  intro x y
  let f : F →ₐ[F] AlgebraicClosure F := Algebra.ofId _ _
  have h (z : Fin d → F) := (modelBaseChange A.radical f _).mpr (p.inside z)
  rw [← modelBaseChange A.derived f,map_mul,map_inv,map_mul]
  apply p.same (A.radical.geom.mul_mem (h x) (h y)) (h (x+y))
  rw [p.add _ (h x) _ (h y),p.base_section,p.base_section,p.base_section]
  exact funext fun i => (map_add f (x i) (y i)).symm
end RootProjection
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

def GeometricAxes (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (U : GroupModel F n) (ψ : U.adelic →* ℂˣ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra (RatFunc k) L] [FunctionField k L] (d : ℕ) (B : Module.Basis (Fin d) F L),
    let b := underPlace F (E := L)
    ∃ c : Coordinates b d, c.base = B.equivFun ∧
    (∀ v, ∃ e : Block b v ≃ₜ+ (Fin d → LocalField v), ⇑e = c.read v) ∧
    ∀ (s : PolySection U d) (A : RadicalData Q U), RootProjection s A →
    (∀ v, CoversAt s A v) ∧
    ∀ w, let χ := fun t : LocalField w =>
      component (b w) ψ (s.realize (b w) (c.read (b w) (Pi.single (⟨w,rfl⟩ : Fiber b (b w)) t)))
    (∀ x y, χ (x+y) = χ x * χ y) ∧ ∃ t, χ t ≠ 1

theorem geometric_axes {ψ : U.adelic →* ℂˣ} (h : TraceAxes k Q U ψ) : GeometricAxes k Q U ψ := by
  intro L _ _ _ _ _ _ d B b
  obtain ⟨c,hc,he,ht⟩ := h L d B
  refine ⟨c,hc,he,?_⟩
  intro s A p
  have : Infinite (RatFunc k) := Infinite.of_injective
    (algebraMap (Polynomial k) (RatFunc k)) (IsFractionRing.injective _ _)
  have : Infinite F := Infinite.of_injective (algebraMap (RatFunc k) F) (algebraMap (RatFunc k) F).injective
  exact ⟨p.local_cover,fun w => ht s A p.additive ⟨b w,p.local_cover _⟩ w⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

variable {ρ : Q.group.adelic →* End ℂ V}

def SimultaneousGeometry (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (ρ : Q.group.adelic →* End ℂ V) : Prop :=
  ∃ (U : GroupModel F n) (j : U.geom ≤ Q.group.geom) (ψ : U.adelic →* ℂˣ)
    (l : V →ₗ[ℂ] ℂ), IsUnipotentRadicalOf U.geom Q.borel.geom ∧ RegularCharacter Q U ψ ∧
    (U.diagonal k).range ≤ ψ.ker ∧ l ≠ 0 ∧
    (∀ u x, l (ρ (adelicMap j u) x) = (ψ u : ℂ) * l x) ∧
    FiberTests k Q ψ ∧ AxisTests k Q U ψ ∧ TraceAxes k Q U ψ ∧ GeometricAxes k Q U ψ ∧ ∀ v : Ramanujan.Place F, CharacterTests v Q (component v ψ) ∧
      TestsAllOrbits k Q v (component v ψ) ∧
      ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
        (τ : Q.group.localPoints v →* End ℂ X), LocalFactor Q ρ v τ →
        ∃ T : X →ₗ[ℂ] V, l.comp T ≠ 0 ∧
          (∀ g x, T (τ g x) = ρ (atPlace Q.group.level v g) (T x)) ∧
          ∀ u x, l (T (τ (localMap j v u) x)) = (component v ψ u : ℂ) * l (T x)



theorem simultaneous_geometry (h : SimultaneousTraces k Q ρ) : SimultaneousGeometry k Q ρ := by
  obtain ⟨U,j,ψ,l,hu,hr,hd,ne,eq,hf,ha,ht,hs⟩ := h
  exact ⟨U,j,ψ,l,hu,hr,hd,ne,eq,hf,ha,ht,geometric_axes ht,hs⟩
end
end ResearchSupport.Defs.Ramanujan.C3.Whittaker

open ResearchSupport.Defs.Ramanujan.C3 ResearchSupport.Defs.Ramanujan.C3.Whittaker
set_option maxHeartbeats 400000 in
theorem Conjectures.GeneralizedRamanujan.WhittakerTraceAxes : (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F]
    (n : ℕ) (Q : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Q.group.adelic →* Module.End ℂ V), ResearchSupport.Defs.Ramanujan.C3.GenericUnitaryCusp Q k ρ →
    ∃ (U : ResearchSupport.Defs.Ramanujan.C3.GroupModel F n) (j : U.geom ≤ Q.group.geom) (ψ : U.adelic →* ℂˣ)
      (l : V →ₗ[ℂ] ℂ), ResearchSupport.Defs.Ramanujan.C3.IsUnipotentRadicalOf U.geom Q.borel.geom ∧ ResearchSupport.Defs.Ramanujan.C3.RegularCharacter Q U ψ ∧
      (U.diagonal k).range ≤ ψ.ker ∧ l ≠ 0 ∧
      (∀ u x, l (ρ (ResearchSupport.Defs.Ramanujan.C3.GroupModel.adelicMap j u) x) = (ψ u : ℂ) * l x) ∧
      (∀ (v : ResearchSupport.Defs.Ramanujan.Place F) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
        (τ : Q.group.localPoints v →* Module.End ℂ X), ResearchSupport.Defs.Ramanujan.C3.LocalFactor Q ρ v τ →
        ∃ T : X →ₗ[ℂ] V, l.comp T ≠ 0 ∧
          (∀ g x, T (τ g x) = ρ (ResearchSupport.Defs.Ramanujan.atPlace Q.group.level v g) (T x)) ∧
          ∀ u x, l (T (τ (ResearchSupport.Defs.Ramanujan.C3.GroupModel.localMap j v u) x)) =
            (ψ (ResearchSupport.Defs.Ramanujan.atPlace U.level v u) : ℂ) * l (T x)) ∧
      ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
        [Algebra (RatFunc k) E] [FunctionField k E] (d : ℕ) (B : Module.Basis (Fin d) F E),
      ∃ b : ResearchSupport.Defs.Ramanujan.Place E → ResearchSupport.Defs.Ramanujan.Place F, (∀ w, w.val.comap (algebraMap F E) = (b w).val) ∧
      ∃ e : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, (∀ w : {w // b w = v}, ResearchSupport.Defs.Ramanujan.LocalField w.val) ≃ₜ+ (Fin d → ResearchSupport.Defs.Ramanujan.LocalField v),
      (∀ a v i, e v (fun w => ResearchSupport.Defs.Ramanujan.embedLocal w.val a) i = ResearchSupport.Defs.Ramanujan.embedLocal v (B.equivFun a i)) ∧
      ∀ (P A D : ResearchSupport.Defs.Ramanujan.C3.GroupModel F n), ResearchSupport.Defs.Ramanujan.C3.IsProperParabolic Q P → Q.borel.geom ≤ P.geom →
        ResearchSupport.Defs.Ramanujan.C3.IsUnipotentRadicalOf A.geom P.geom → A.geom ≤ U.geom → ResearchSupport.Defs.Ramanujan.C3.AlgebraicDerived D U →
      ∀ (s : (Fin d → F) → U.points F) (p : ResearchSupport.Defs.Ramanujan.C3.MatrixSlot n → MvPolynomial (Fin d) F)
        (q : Fin d → ResearchSupport.Defs.Ramanujan.C3.Reg n F),
      let read := fun (K : Type) [Field K] [Algebra F K] (r : ResearchSupport.Defs.Ramanujan.C3.MatGroup n K) (i : Fin d) =>
        MvPolynomial.eval₂ (algebraMap F K) (ResearchSupport.Defs.Ramanujan.C3.entriesInv r) (q i)
      (∀ x i, ResearchSupport.Defs.Ramanujan.C3.entriesInv (s x).val i = MvPolynomial.eval x (p i)) →
      (∀ x, (s x).val ∈ A.points F) → (∀ x, read F (s x).val = x) →
      (∀ r ∈ A.geom, ∀ t ∈ A.geom, read (AlgebraicClosure F) (r*t) =
        read (AlgebraicClosure F) r + read (AlgebraicClosure F) t) →
      (∀ r ∈ A.geom, read (AlgebraicClosure F) r = 0 → r ∈ D.geom) →
      ∃ f : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, (Fin d → ResearchSupport.Defs.Ramanujan.LocalField v) → U.localPoints v,
      (∀ v x i, ResearchSupport.Defs.Ramanujan.C3.entriesInv (f v x).val i = MvPolynomial.eval₂ (ResearchSupport.Defs.Ramanujan.embedLocal v) x (p i)) ∧
      (∀ v (r : A.localPoints v), ∃ x, (f v x).val⁻¹ * r.val ∈ D.localPoints v) ∧
      ∀ w : ResearchSupport.Defs.Ramanujan.Place E,
      let χ := fun t : ResearchSupport.Defs.Ramanujan.LocalField w => ψ (ResearchSupport.Defs.Ramanujan.atPlace U.level (b w) (f (b w) (e (b w) (Pi.single (⟨w,rfl⟩ : {z // b z = b w}) t))));
      (∀ x y, χ (x+y) = χ x * χ y) ∧ ∃ t, χ t ≠ 1) := by
  intro k F _ _ _ _ _ n Q V _ _ ρ h
  obtain ⟨U,j,ψ,l,hu,hr,hd,ne,eq,_,_,_,hg,hs⟩ :=
    simultaneous_geometry (simultaneous_traces (simultaneous_axes (simultaneous h)))
  refine ⟨U,j,ψ,l,hu,hr,hd,ne,eq,fun v => (hs v).2.2,?_⟩
  intro E _ _ _ _ _ _ d B
  let b := underPlace F (E := E)
  obtain ⟨c,hc,he,ht⟩ := hg E d B
  choose e heq using he
  refine ⟨b,restriction,e,?_,?_⟩
  · intro a v i
    have hd' := c.diagonal a v
    rw [hc] at hd'
    exact congrFun ((congrFun (heq v) _).trans hd') i
  intro P A D hp hb ha hi hd' s p q read hspec hinside hr' hadd hk
  let sec : PolySection U d := ⟨s,p,hspec⟩
  let data : RadicalData Q U := ⟨P,hp,hb,A,ha,hi,D,hd'⟩
  let proj : RootProjection sec data := ⟨q,hinside,hr',hadd,hk⟩
  obtain ⟨hcov,haxis⟩ := ht sec data proj
  refine ⟨sec.realize,?_,hcov,?_⟩
  · rintro v x ⟨t,i,j⟩
    cases t <;> rfl
  intro w
  dsimp only
  rw [heq]
  exact haxis w
