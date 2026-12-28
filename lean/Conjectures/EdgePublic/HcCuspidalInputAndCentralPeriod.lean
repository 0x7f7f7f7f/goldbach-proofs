import Mathlib

section
open Polynomial in
open scoped Classical in
private theorem hc28p0 : ((∀ (F:Type) [Field F] (r m:ℕ) (α:Fin m → F),
  let A := Matrix.diagonal (Sum.elim (fun _:Fin r => (1:F)) α)
  (A.charpoly.comp (Polynomial.X+1)).coeff r=∏ i, (1-α i) ∧
  ((A.charpoly.comp (Polynomial.X+1)).coeff r≠0 ↔ ∀ i, α i≠1))) := by
  classical
  intro F _ r m α A
  have he : (A.charpoly.comp (X+1)).coeff r = ∏ i, (1-α i) := by
    unfold A
    rw [Matrix.charpoly_diagonal, prod_comp, Fintype.prod_sum_type]
    simp [sub_comp,coeff_X_pow_mul',coeff_zero_eq_eval_zero,eval_prod]
  rw [he]
  refine ⟨rfl, ?_⟩
  rw [Finset.prod_ne_zero_iff]
  exact ⟨fun h i => (sub_ne_zero.mp (h i (Finset.mem_univ i))).symm,
    fun h i _ => sub_ne_zero.mpr (h i).symm⟩
end

section
open scoped Classical in
private theorem hc28p1 : ((∀ (F G:Type) [Field F] [Group G] (a r:ℕ) (Ξ:Subgroup G) [Ξ.Normal]
  (Ad:G →* (Matrix (Fin a) (Fin a) F)ˣ),
  (∀ ξ:Ξ, Ad ξ.val=1) → ∃ D:(G ⧸ Ξ) → F, ∀ g,
    D (QuotientGroup.mk' Ξ g)=((Ad g:Matrix (Fin a) (Fin a) F).charpoly.comp (Polynomial.X+1)).coeff r)) := by
  classical
  intro F G _ _ a r Ξ _ Ad h
  let A := QuotientGroup.lift Ξ Ad (fun g hg => h ⟨g,hg⟩)
  exact ⟨fun g => ((A g:Matrix (Fin a) (Fin a) F).charpoly.comp (Polynomial.X+1)).coeff r,fun g => rfl⟩
end

section
open scoped Classical in
private theorem hc28p2 : ((∀ (G Λ:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] (I:Subgroup G) (h:Λ → G) (size:Λ → ℝ),
  let C := fun H => ⋃ l, ⋃ (_:size l ≤ H), Set.image2 (fun a b:G => a*h l*b) (I:Set G) I
  IsOpen (I:Set G) → IsCompact (I:Set G) →
  (∀ H, Set.Finite {l | size l ≤ H}) →
  (∀ g, ∃ l, ∃ a ∈ I, ∃ b ∈ I, g=a*h l*b) →
  Monotone C ∧ (∀ H, IsCompact (C H) ∧ IsOpen (C H)) ∧
  (∀ H k, k ∈ I → ∀ g, (k*g ∈ C H ↔ g ∈ C H)) ∧ (⋃ n:ℕ, C n)=Set.univ)) := by
  classical
  intro G Λ _ _ _ _ I h size C ho hc hf he
  let B := fun l => Set.image2 (fun a b : G => a*h l*b) (I : Set G) I
  have hm (H : ℝ) (g : G) :
      g ∈ C H ↔ ∃ l, size l ≤ H ∧ ∃ a ∈ I, ∃ b ∈ I, a*h l*b=g := by
    simp [C,Set.mem_image2]
  have hmul (H : ℝ) (k : G) (hk : k ∈ I) (g : G) (hg : g ∈ C H) : k*g ∈ C H := by
    obtain ⟨l,hl,a,ha,b,hb,rfl⟩ := (hm H g).mp hg
    exact (hm _ _).mpr ⟨l,hl,k*a,I.mul_mem hk ha,b,hb,by simp [mul_assoc]⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro H H' hle g hg
    obtain ⟨l,hl,ha⟩ := (hm _ _).mp hg
    exact (hm _ _).mpr ⟨l,hl.trans hle,ha⟩
  · intro H
    constructor
    · apply (hf H).isCompact_biUnion (f := B)
      intro l _
      unfold B
      rw [← Set.image_prod]
      exact (hc.prod hc).image (by fun_prop)
    · apply isOpen_iUnion
      intro l
      apply isOpen_iUnion
      intro _
      apply isOpen_iff_forall_mem_open.mpr
      intro g hg
      obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_image2.mp hg
      refine ⟨(fun t => a*h l*t) '' (I:Set G),?_,isOpenMap_mul_left _ _ ho,⟨b,hb,rfl⟩⟩
      rintro _ ⟨t,ht,rfl⟩
      exact Set.mem_image2.mpr ⟨a,ha,t,ht,rfl⟩
  · intro H k hk g
    exact ⟨fun hg => by simpa using hmul H k⁻¹ (I.inv_mem hk) (k*g) hg, hmul H k hk g⟩
  · apply Set.eq_univ_of_forall
    intro g
    obtain ⟨l,a,ha,b,hb,hg⟩ := he g
    obtain ⟨n,hn⟩ := exists_nat_gt (size l)
    exact Set.mem_iUnion.mpr ⟨n,(hm _ _).mpr ⟨l,hn.le,a,ha,b,hb,hg.symm⟩⟩
end

section
namespace H28O
theorem locOrb {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V)
    (ho : ∀ w, IsOpen {g:G | ρ g w=w}) (v : V) :
    IsLocallyConstant (fun g:G => ρ g v) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  refine ⟨{g:G | ρ (x⁻¹*g) v = v}, (ho v).preimage (continuous_const.mul continuous_id),
    by simp, ?_⟩
  intro y hy
  change ρ (x⁻¹*y) v = v at hy
  simpa only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] using congrArg (ρ x) hy

theorem finiteOrb {G V:Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ:G →* Module.End ℂ V)
    (ho:∀ w, IsOpen {g:G | ρ g w=w}) (U : Subgroup G) (hu : IsCompact (U:Set G)) (v:V) :
    Set.Finite (Set.range (fun g:U => ρ g.val v)) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hu
  exact (locOrb (ρ.comp U.subtype) (fun w => (ho w).preimage continuous_subtype_val) v).range_finite
end H28O

namespace H28O
private theorem killDual {N V : Type} [Group N] [AddCommGroup V] [Module ℂ V]
    (ρ : N →* Module.End ℂ V) (hs : Submodule.span ℂ {w:V | ∃ g v, w=ρ g v-v}=⊤)
    (v : V) : ∃ S : Finset N, ∀ L : Module.Dual ℂ V,
      (∀ g ∈ S, ∀ w, L (ρ g w) = L w) → L v = 0 := by
  classical
  have hv : v ∈ Submodule.span ℂ {w:V | ∃ g v, w=ρ g v-v} := hs.symm ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,w,rfl⟩ := hx
    refine ⟨{g},fun L hL => ?_⟩
    rw [map_sub,hL g (Finset.mem_singleton_self _) w,sub_self]
  | zero => exact ⟨∅, fun L _ => map_zero L⟩
  | add x y _ _ hx hy =>
    obtain ⟨S,hS⟩ := hx
    obtain ⟨T,hT⟩ := hy
    refine ⟨S ∪ T, fun L hL => ?_⟩
    rw [map_add,hS L (fun g hg => hL g (Finset.mem_union_left _ hg)),
      hT L (fun g hg => hL g (Finset.mem_union_right _ hg)),zero_add]
  | smul a x _ hx =>
    obtain ⟨S,hS⟩ := hx
    refine ⟨S,fun L hL => ?_⟩
    rw [map_smul,hS L hL,smul_zero]

private theorem fixedSum {N V : Type} [Group N] [AddCommGroup V] [Module ℂ V]
    (ρ : N →* Module.End ℂ V) (v : V) (U : Subgroup N) (o : Finset V)
    (ho : ∀ w, w ∈ o ↔ ∃ g : U, ρ g.val v = w) (g : U) :
    ρ g.val (∑ w ∈ o, w) = ∑ w ∈ o, w := by
  have hm (a : U) (w : V) (hw : w ∈ o) : ρ a.val w ∈ o := by
    obtain ⟨b,rfl⟩ := (ho w).mp hw
    exact (ho _).mpr ⟨a*b,by simp⟩
  rw [map_sum]
  refine Finset.sum_bij' (fun w _ => ρ g.val w) (fun w _ => ρ (g⁻¹).val w)
    (hm g) (hm g⁻¹) ?_ ?_ (fun _ _ => rfl)
  · intro w _
    simp [← mul_apply_eq_comp, ← map_mul]
  · intro w _
    simp [← mul_apply_eq_comp, ← map_mul]

open MeasureTheory in
private theorem average {N V : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [T2Space N] [AddCommGroup V] [Module ℂ V] (ρ : N →* Module.End ℂ V)
    (ho : ∀ w, IsOpen {g : N | ρ g w=w}) (U : Subgroup N) (hu : IsCompact (U:Set N))
    (ℓ : Module.Dual ℂ V) :
    ∃ L : Module.Dual ℂ V, (∀ g : U, ∀ w, L (ρ g.val w)=L w) ∧
      ∀ w : V, (∀ g : U, ρ g.val w = w) → L w = ℓ w := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hu
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts U)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  let f := fun (w : V) (g : U) => ℓ (ρ (g.val)⁻¹ w)
  have hi (w : V) : Integrable (f w) μ := by
    have hc : Continuous (f w) :=
      (((locOrb ρ ho w).comp ℓ).comp_continuous (continuous_subtype_val.inv)).continuous
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : Module.Dual ℂ V :=
    { toFun := fun w => ∫ g, f w g ∂μ
      map_add' := by
        intro w z
        have he : f (w+z) = fun g => f w g + f z g := by ext g; simp [f]
        rw [he,integral_add (hi w) (hi z)]
      map_smul' := by
        intro a w
        have he : f (a • w) = fun g => a • f w g := by ext g; simp [f]
        rw [he,integral_smul]; rfl }
  refine ⟨L,?_,?_⟩
  · intro g w
    have he : f (ρ g.val w) = fun h => f w (g⁻¹ * h) := by
      funext h
      simp [f]
    change (∫ h, f (ρ g.val w) h ∂μ) = ∫ h, f w h ∂μ
    rw [he,integral_mul_left_eq_self]
  · intro w hw
    have he (g : U) : f w g = ℓ w := congrArg ℓ (hw g⁻¹)
    change (∫ g, f w g ∂μ) = ℓ w
    simp [he]

end H28O

open scoped Classical in
private theorem hc28p3 : ((∀ (N V:Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [T2Space N] [AddCommGroup V] [Module ℂ V] (ρ:N →* Module.End ℂ V),
  (∀ v, IsOpen {g:N | ρ g v=v}) →
  (∀ S:Finset N, ∃ U:Subgroup N, IsCompact (U:Set N) ∧ IsOpen (U:Set N) ∧ (↑S:Set N) ⊆ (U:Set N)) →
  Submodule.span ℂ {w:V | ∃ g v, w=ρ g v-v}=⊤ →
  ∀ v:V, ∃ U:Subgroup N, IsCompact (U:Set N) ∧ IsOpen (U:Set N) ∧
    ∃ o:Finset V, (∀ w, (w ∈ o ↔ ∃ g:U, ρ g.val v=w)) ∧ (∑ w ∈ o, w)=0)) := by
  classical
  intro N V _ _ _ _ _ _ ρ ho hu hs v
  obtain ⟨S,hS⟩ := H28O.killDual ρ hs v
  obtain ⟨U,hc,hopen,hsub⟩ := hu S
  let hfin := H28O.finiteOrb ρ ho U hc v
  let o := hfin.toFinset
  have he (w : V) : w ∈ o ↔ ∃ g : U, ρ g.val v=w := hfin.mem_toFinset
  refine ⟨U,hc,hopen,o,he,(Module.forall_dual_apply_eq_zero_iff ℂ _).mp ?_⟩
  intro ℓ
  obtain ⟨L,hL,hfix⟩ := H28O.average ρ ho U hc ℓ
  have hz : L v = 0 := hS L (fun g hg => hL ⟨g,hsub hg⟩)
  rw [← hfix _ (H28O.fixedSum ρ v U o he),map_sum]
  apply Finset.sum_eq_zero
  intro w hw
  obtain ⟨g,rfl⟩ := (he w).mp hw
  exact (hL g v).trans hz
end

section
open scoped Classical in
private theorem hc28p4 : ((∀ (G V:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module ℂ V]
  (ρ:G →* Module.End ℂ V) (ell:Module.Dual ℂ V) (v:V)
  (KL KR:Subgroup G) (s:ℕ) (N:Fin s → Subgroup G),
  (∀ w, IsOpen {g:G | ρ g w=w}) →
  (∀ k:KL, ∀ w, ell (ρ k.val w)=ell w) → (∀ k:KR, ρ k.val v=v) →
  (∀ j, ∀ S:Finset (N j), ∃ U:Subgroup (N j),
    IsCompact (U:Set (N j)) ∧ IsOpen (U:Set (N j)) ∧ (↑S:Set (N j)) ⊆ (U:Set (N j))) →
  (∀ j, Submodule.span ℂ {w:V | ∃ g:N j, ∃ z, w=ρ g.val z-z}=⊤) →
  (∀ U:(j:Fin s) → Subgroup (N j),
    (∀ j, IsCompact (U j:Set (N j)) ∧ IsOpen (U j:Set (N j))) →
    ∃ C:Set G, IsCompact C ∧ ∀ g ∉ C,
      ∃ j, ∃ k:KL, ∃ a:G, ∃ i:KR, g=k.val*a*i.val ∧
        ∀ u:U j, a*u.val.val*a⁻¹ ∈ KL) →
  IsLocallyConstant (fun g => ell (ρ g v)) ∧ HasCompactSupport (fun g => ell (ρ g v)))) := by
  classical
  intro G V _ _ _ _ _ _ ρ ell v KL KR s N ho hL hR hU hspan hC
  refine ⟨(H28O.locOrb ρ ho v).comp ell,?_⟩
  have h (j : Fin s) := hc28p3 (N j) V (ρ.comp (N j).subtype)
    (fun w => (ho w).preimage continuous_subtype_val) (hU j) (hspan j) v
  choose U hu using h
  obtain ⟨C,hc,hout⟩ := hC U (fun j => ⟨(hu j).1,(hu j).2.1⟩)
  apply HasCompactSupport.intro hc
  intro g hg
  obtain ⟨j,k,a,i,rfl,ha⟩ := hout g hg
  obtain ⟨o,he,hz⟩ := (hu j).2.2
  rw [map_mul,mul_apply_eq_comp,hR i,map_mul,mul_apply_eq_comp,hL k]
  have hw (w : V) (hwo : w ∈ o) : ell (ρ a w) = ell (ρ a v) := by
    obtain ⟨u,rfl⟩ := (he w).mp hwo
    change ell (ρ a (ρ u.val.val v)) = _
    have ht := hL ⟨_,ha u⟩ (ρ a v)
    change ell (ρ (a*u.val.val*a⁻¹) (ρ a v)) = _ at ht
    rw [← mul_apply_eq_comp,← map_mul, mul_assoc, inv_mul_cancel, mul_one] at ht
    rwa [← mul_apply_eq_comp,← map_mul]
  have hs : (∑ w ∈ o, ell (ρ a w)) = 0 := by
    rw [← map_sum, ← map_sum, hz, map_zero, map_zero]
  rw [Finset.sum_congr rfl hw,Finset.sum_const,nsmul_eq_mul] at hs
  have hpos : 0 < o.card := Finset.card_pos.mpr ⟨v,(he v).mpr ⟨1,by simp⟩⟩
  exact (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast hpos.ne')
end

section
section
open scoped Classical
namespace H28
def Form {G V:Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ:G →* Module.End ℂ V) (B:V → V → ℂ) : Prop :=
  (∀ u v w,B (u+v) w=B u w+B v w) ∧ (∀ t:ℂ,∀ v w,B (t • v) w=t*B v w) ∧
  (∀ u v w,B u (v+w)=B u v+B u w) ∧ (∀ t:ℂ,∀ v w,B v (t • w)=star t*B v w) ∧
  (∀ g v w,B (ρ g v) (ρ g w)=B v w)

section
variable {G V:Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ:G →* Module.End ℂ V}

private noncomputable def anti (D:V → V → ℂ) (hd:Form ρ D) (x:V) :
    V →ₛₗ[starRingEnd ℂ] ℂ where
  toFun := D x
  map_add' := hd.2.2.1 x
  map_smul' t y := hd.2.2.2.1 t x y

private lemma inPlane (W:Submodule ℂ V) [Module.Finite ℂ W] [Nontrivial W]
    (B C:V → V → ℂ) (hb:Form ρ B) (hc:Form ρ C)
    (hp:∀ v:V,v≠0 → 0<(B v v).re) :
    ∃ (t:ℂ) (x:W), x.val ≠ 0 ∧ ∀ y:W, C x.val y.val = t * B x.val y.val := by
  let n := Module.finrank ℂ W
  let b := Module.finBasis ℂ W
  let F (D:V → V → ℂ) (hd:Form ρ D) : W →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x i => D x.val (b i).val
      map_add' := fun x y => funext (fun i => hd.1 x.val y.val (b i).val)
      map_smul' := fun t x => funext (fun i => hd.2.1 t x.val (b i).val) }
  have hin : Function.Injective (F B hb) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have he : (anti B hb x.val).domRestrict W = 0 := b.ext (fun i => congrFun hx i)
    have hz : B x.val x.val = 0 := LinearMap.congr_fun he x
    apply Subtype.ext
    by_contra hv
    have := hp x.val hv
    rw [hz,Complex.zero_re] at this
    exact lt_irrefl _ this
  let e := (F B hb).linearEquivOfInjective hin (by simp [n])
  let T : Module.End ℂ W := e.symm.toLinearMap.comp (F C hc)
  obtain ⟨t,ht⟩ := T.exists_eigenvalue
  obtain ⟨x,hx⟩ := ht.exists_hasEigenvector
  have he : F C hc x = t • F B hb x := by
    have h := congrArg e hx.apply_eq_smul
    change e (e.symm (F C hc x)) = e (t • x) at h
    rw [e.apply_symm_apply,map_smul] at h
    exact h
  have h' : (anti C hc x.val).domRestrict W = t • (anti B hb x.val).domRestrict W :=
    b.ext (fun i => congrFun he i)
  exact ⟨t,x,fun h => hx.2 (Subtype.ext h),fun y => LinearMap.congr_fun h' y⟩

private lemma orbitSum (U:Subgroup G) (y:V) (L:Finset V)
    (hL:∀ z, z∈L ↔ ∃ g:U,ρ g.val y=z) (g:U) :
    ρ g.val (∑ z ∈ L,z) = ∑ z ∈ L,z := by
  rw [map_sum]
  refine Finset.sum_bij (fun z _ => ρ g.val z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨k,rfl⟩ := (hL z).mp hz
    exact (hL _).mpr ⟨g*k,by rw [Subgroup.coe_mul,map_mul,mul_apply_eq_comp]⟩
  · intro z _ w _ he
    have h := congrArg (ρ (g.val)⁻¹) he
    simpa only [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,
      one_apply_eq_self] using h
  · intro z hz
    obtain ⟨k,rfl⟩ := (hL z).mp hz
    exact ⟨ρ (g⁻¹*k).val y,(hL _).mpr ⟨g⁻¹*k,rfl⟩,by
      rw [← mul_apply_eq_comp,← map_mul,← Subgroup.coe_mul,mul_inv_cancel_left]⟩

private lemma orbitConst (U:Subgroup G) (x y:V) (L:Finset V)
    (hL:∀ z, z∈L ↔ ∃ g:U,ρ g.val y=z) (hx:∀ g:U, ρ g.val x=x)
    (D:V → V → ℂ) (hd:Form ρ D) :
    D x (∑ z ∈ L,z) = (L.card:ℂ)*D x y := by
  calc
    _ = ∑ z ∈ L, D x z := map_sum (anti D hd x) _ _
    _ = ∑ _z ∈ L,D x y := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨g,rfl⟩ := (hL z).mp hz
      simpa only [hx g] using hd.2.2.2.2 g.val x y
    _ = _ := by simp

end
theorem schur {G V:Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ:G →* Module.End ℂ V)
    (hirr:∀ W:Submodule ℂ V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W=⊥ ∨ W=⊤)
    (U:Subgroup G)
    (hfinite:Module.Finite ℂ (↥(⨅ g:U, LinearMap.ker (ρ g.val-1))))
    (ho:∀ v:V,Set.Finite (Set.range (fun g:U => ρ g.val v)))
    (hu:∃ v:V,v≠0 ∧ ∀ g:U, ρ g.val v=v)
    (B C:V → V → ℂ) (hb:Form ρ B) (hc:Form ρ C)
    (hp:∀ v:V,v≠0 → 0<(B v v).re) :
    ∃ t:ℂ,∀ v w,C v w=t*B v w := by
  classical
  let W : Submodule ℂ V := ⨅ g:U, LinearMap.ker (ρ g.val-1)
  have hw (v:V) : v∈W ↔ ∀ g:U,ρ g.val v=v := by
    simp [W,Submodule.mem_iInf,LinearMap.mem_ker,sub_eq_zero]
  obtain ⟨v,hv,hv'⟩ := hu
  have hnt : Nontrivial W := ⟨⟨⟨v,(hw v).mpr hv'⟩,0,fun h => hv (congrArg Subtype.val h)⟩⟩
  obtain ⟨t,x,hx,he⟩ := inPlane W B C hb hc hp
  have hfix := (hw x.val).mp x.property
  have hglob (y:V) : C x.val y = t * B x.val y := by
    let L := (ho y).toFinset
    have hL (z:V) : z∈L ↔ ∃ g:U,ρ g.val y=z := by
      simp [L,Set.mem_range]
    have hl : 0 < L.card := Finset.card_pos.mpr ⟨ρ (1:U).val y,(hL _).mpr ⟨1,rfl⟩⟩
    have hmem : (∑ z ∈ L,z) ∈ W := (hw _).mpr (orbitSum U y L hL)
    have h := he ⟨_,hmem⟩
    change C x.val (∑ z ∈ L,z) = t * B x.val (∑ z ∈ L,z) at h
    rw [orbitConst U _ _ _ hL hfix C hc,orbitConst U _ _ _ hL hfix B hb,
      mul_left_comm t] at h
    exact mul_left_cancel₀ (show (L.card:ℂ)≠0 by exact_mod_cast hl.ne') h
  let P : Submodule ℂ V :=
    { carrier := {z | ∀ y:V,C z y=t*B z y}, add_mem' := by
        intro z w hz hw' y
        rw [hb.1,hc.1,hz y,hw' y,mul_add]
      zero_mem' := by
        intro y
        have hb0 := hb.2.1 0 (0:V) y
        have hc0 := hc.2.1 0 (0:V) y
        simp only [zero_smul,zero_mul] at hb0 hc0
        rw [hb0,hc0,mul_zero]
      smul_mem' := by
        intro a z hz y
        rw [hb.2.1,hc.2.1,hz y,mul_left_comm] }
  have hstab (g:G) (z:V) (hz:z∈P) : ρ g z ∈ P := by
    intro y
    have hy : ρ g (ρ g⁻¹ y)=y := by rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
    have h : C z (ρ g⁻¹ y)=t*B z (ρ g⁻¹ y) := hz _
    rw [← hc.2.2.2.2 g,← hb.2.2.2.2 g,hy] at h
    exact h
  rcases hirr P hstab with hp'|hp'
  · have hx' : x.val ∈ P := hglob
    rw [hp'] at hx'
    exact (hx hx').elim
  · refine ⟨t,?_⟩
    intro z
    exact (show z ∈ P from hp' ▸ Submodule.mem_top)

end H28
end
section
open MeasureTheory
open scoped Classical
noncomputable section
namespace H28
variable {G V:Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup V] [Module ℂ V]
  (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (ρ:G →* Module.End ℂ V)
def Reg (f:V → G → ℂ) : Prop :=
  (∀ v,Continuous (f v)) ∧ (∀ v,HasCompactSupport (f v)) ∧
  (∀ u v g,f (u+v) g = f u g+f v g) ∧ (∀ t:ℂ,∀ v g,f (t • v) g = t*f v g)
def pair (f k:V → G → ℂ) (v w:V) := ∫ g, f v g*star (k w g) ∂μ
lemma gram (f k:V → G → ℂ) (hf:Reg f) (hk:Reg k) (side:Bool)
    (ht:∀ x v g,f (ρ x v) g = f v (if side then g*x else x⁻¹*g))
    (ht':∀ x v g,k (ρ x v) g = k v (if side then g*x else x⁻¹*g)) :
    Form ρ (pair μ f k) := by
  have hi (v w:V) : Integrable (fun g => f v g*star (k w g)) μ :=
    ((hf.1 v).mul (hk.1 w).star).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f':=fun g => star (k w g)) (hf.2.1 v))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u v w
    unfold pair
    simp only [hf.2.2.1,add_mul]
    exact integral_add (hi u w) (hi v w)
  · intro t v w
    unfold pair
    simp only [hf.2.2.2,mul_assoc]
    exact integral_const_mul _ _
  · intro u v w
    unfold pair
    simp only [hk.2.2.1,star_add,mul_add]
    exact integral_add (hi u v) (hi u w)
  · intro t v w
    unfold pair
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with g
    rw [hk.2.2.2,star_mul]
    ring
  · intro x v w
    unfold pair
    simp only [ht,ht']
    cases side
    · exact integral_mul_left_eq_self (fun g => f v g * star (k w g)) (x⁻¹)
    · exact integral_mul_right_eq_self (fun g => f v g * star (k w g)) x
lemma conjpair (f:V → G → ℂ) (v w:V) : pair μ f f v w=star (pair μ f f w v) := by
  unfold pair
  change _ = starRingEnd ℂ _
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards with g
  change _ = star _
  rw [star_mul,star_star]
lemma pairpos (f:V → G → ℂ) (hf:Reg f) (v:V) (g:G) (h:f v g≠0) :
    0 < (pair μ f f v v).re := by
  have ha (x:G) : f v x*star (f v x) = (↑(Complex.normSq (f v x)):ℂ) :=
    Complex.mul_conj (f v x)
  unfold pair
  simp_rw [ha]
  rw [integral_complex_ofReal,Complex.ofReal_re]
  have hh : HasCompactSupport (fun x => Complex.normSq (f v x)) := by
    apply HasCompactSupport.of_support_subset_isCompact (hf.2.1 v).isCompact
    refine Set.Subset.trans ?_ (subset_tsupport _)
    intro x hx
    exact fun he => hx (by simp [he])
  exact (Complex.continuous_normSq.comp (hf.1 v)).integral_pos_of_hasCompactSupport_nonneg_nonzero
    hh (fun x => Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h).ne'
lemma regular (ho : ∀ w, IsOpen {g:G | ρ g w=w}) (ell:Module.Dual ℂ V)
    (hc:∀ v,HasCompactSupport (fun g => ell (ρ g v))) :
    Reg (fun v g => ell (ρ g v)) := by
  refine ⟨fun v => ((H28O.locOrb ρ ho v).comp ell).continuous,hc,?_,?_⟩
  · intros;simp
  · intros;simp
lemma separate (ell:Module.Dual ℂ V) (he:ell≠0)
    (hirr:∀ W:Submodule ℂ V,(∀ g,∀ v ∈ W,ρ g v ∈ W) → W=⊥ ∨ W=⊤)
    (v:V) (hv:v≠0) : ∃ g:G,ell (ρ g v)≠0 := by
  let S := ⨅ g:G,LinearMap.ker (ell.comp (ρ g))
  have hs (v:V) : v∈S ↔ ∀ g,ell (ρ g v)=0 := by
    simp [S,Submodule.mem_iInf,LinearMap.mem_ker]
  rcases hirr S (fun g w hw => (hs _).mpr fun x => by
    rw [←mul_apply_eq_comp,←map_mul]
    exact (hs w).mp hw _) with h|h
  · by_contra! hn
    have hh := (hs v).mpr hn
    exact hv (by simpa [h] using hh)
  · apply (he ?_).elim
    ext w
    have hm : w ∈ S := by rw [h]; trivial
    simpa using (hs w).mp hm 1
end H28
end
end
section
open MeasureTheory
open scoped Classical
namespace H28
variable {G V:Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup V] [Module ℂ V]
  (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (ρ:G →* Module.End ℂ V)
lemma coeffCompact (ell:Module.Dual ℂ V)
    (hc:∀ v,HasCompactSupport (fun g => ell (ρ g v))) (v w:V) :
    HasCompactSupport (fun g => pair μ (fun a b => ell (ρ b a)) (fun a b => ell (ρ b a)) (ρ g v) w) := by
  let f := fun a b => ell (ρ b a)
  let K := fun a => tsupport (f a)
  have hs (a:V) : IsCompact (K a) := (hc a).isCompact
  have hK := ((hs w).prod (hs v)).image (show Continuous (fun z:G×G => z.1⁻¹*z.2) by fun_prop)
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  intro g hg
  by_contra hn
  have he (x:G) : f (ρ g v) x * star (f w x) = 0 := by
    by_cases hx : f w x=0
    · rw [hx,star_zero,mul_zero]
    have hv : f v (x*g)=0 := by
      by_contra h
      apply hn
      exact ⟨(x,x*g),⟨subset_tsupport (f w) hx,subset_tsupport (f v) h⟩,inv_mul_cancel_left x g⟩
    unfold f at *
    rw [←mul_apply_eq_comp,←map_mul,hv,zero_mul]
  apply hg
  change (∫ x, f (ρ g v) x * star (f w x) ∂μ) = 0
  simp_rw [he,integral_zero]
lemma coeffReg (ho:∀ w,IsOpen {g:G | ρ g w=w}) (B:V → V → ℂ)
    (hb:Form ρ B) (hc:∀ v w,HasCompactSupport (fun g => B (ρ g v) w)) (w:V) :
    Reg (fun v g => B (ρ g v) w) := by
  refine ⟨fun v => ((H28O.locOrb ρ ho v).comp (fun a => B a w)).continuous,fun v => hc v w,?_,?_⟩
  · intros;dsimp only;rw [map_add,hb.1]
  · intros;dsimp only;rw [map_smul,hb.2.1]
lemma coeffStarReg (ho:∀ w,IsOpen {g:G | ρ g w=w}) (B:V → V → ℂ)
    (hb:Form ρ B) (hc:∀ v w,HasCompactSupport (fun g => B (ρ g v) w)) (v:V) :
    Reg (fun w g => star (B (ρ g v) w)) := by
  refine ⟨fun w => ((H28O.locOrb ρ ho v).comp (fun a => star (B a w))).continuous,?_,?_,?_⟩
  · intro w
    refine HasCompactSupport.of_support_subset_isCompact (hc v w).isCompact ?_
    exact fun x hx => subset_tsupport _ (fun hh => hx (by simp [hh]))
  · intros;dsimp only;rw [hb.2.2.1,star_add]
  · intros;dsimp only;rw [hb.2.2.2.1,star_mul,star_star,mul_comm]
lemma realPair (f:V → G → ℂ) (v:V) : ((pair μ f f v v).re:ℂ)=pair μ f f v v := by
  have ha (x:G) : f v x*star (f v x) = (↑(Complex.normSq (f v x)):ℂ) :=
    Complex.mul_conj (f v x)
  unfold pair
  simp_rw [ha]
  rw [integral_complex_ofReal,Complex.ofReal_re]
end H28
end
section
open MeasureTheory
open scoped Classical
namespace H28
variable {G V:Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup V] [Module ℂ V]
  (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (ρ:G →* Module.End ℂ V)
set_option maxHeartbeats 900000 in
lemma orth (ho:∀ w, IsOpen {g:G | ρ g w=w})
    (hirr:∀ W:Submodule ℂ V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W=⊥ ∨ W=⊤)
    (U:Subgroup G) (hU : IsCompact (U:Set G))
    (hfinite:Module.Finite ℂ (↥(⨅ g:U, LinearMap.ker (ρ g.val-1))))
    (a:V) (ha:a≠0) (hu:∀ g:U,ρ g.val a=a)
    (B:V → V → ℂ) (hb:Form ρ B)
    (hconj:∀ v w,B v w=star (B w v)) (hp:∀ v:V,v≠0 → 0<(B v v).re)
    (hreal:∀ v:V,((B v v).re:ℂ)=B v v)
    (hc:∀ v w,HasCompactSupport (fun g => B (ρ g v) w)) :
    ∃ degree:ℝ, 0 < degree ∧ ∀ v w v' w',
    (∫ g, B (ρ g v) w*star (B (ρ g v') w') ∂μ)=
      ((degree⁻¹:ℝ):ℂ)*B v v'*star (B w w') := by
  have uniq (C:V → V → ℂ) (hC:Form ρ C) :=
    schur ρ hirr U hfinite (H28O.finiteOrb ρ ho U hU) ⟨a,ha,hu⟩ B C hb hC hp
  let f := fun w v g => B (ρ g v) w
  let k := fun w g => star (B (ρ g a) w)
  have hshift (w:V) (x:G) (v:V) (g:G) :
      f w (ρ x v) g = f w v (if true then g*x else x⁻¹*g) := by
    simp only [f,ite_true,←mul_apply_eq_comp,←map_mul]
  have hleft (x:G) (w:V) (g:G) :
      k (ρ x w) g = k w (if false then g*x else x⁻¹*g) := by
    change star (B (ρ g a) (ρ x w)) = star (B (ρ (x⁻¹*g) a) w)
    have h := hb.2.2.2.2 x (ρ (x⁻¹*g) a) w
    rw [←mul_apply_eq_comp,←map_mul,mul_inv_cancel_left] at h
    rw [h]
  have hr : ∀ w, Reg (f w) := coeffReg ρ ho B hb hc
  have hsr : Reg k := coeffStarReg ρ ho B hb hc a
  obtain ⟨c,hc'⟩ := uniq _ (gram μ ρ k k hsr hsr false hleft hleft)
  have hsecond (w w':V) : pair μ (f w) (f w') a a = c*B w' w := by
    rw [←hc']
    unfold pair
    apply integral_congr_ae
    filter_upwards with g
    simp only [k,f,star_star,mul_comm]
  have hba := hp a ha
  have hn : B a a ≠ 0 := fun he => by rw [he] at hba;exact lt_irrefl _ hba
  have hk : f a a 1≠0 := by simpa [f] using hn
  have hz := pairpos μ (f a) (hr a) a 1 hk
  let d := (B a a).re^2/(pair μ (f a) (f a) a a).re
  have hdp : 0 < d := by unfold d;positivity
  refine ⟨d,hdp,?_⟩
  intro v w v' w'
  have hg := gram μ ρ (f w) (f w') (hr w) (hr w') true (hshift w) (hshift w')
  obtain ⟨t,ht⟩ := uniq _ hg
  have ht' : t * B a a = c * B w' w := (ht a a).symm.trans (hsecond w w')
  have hd : ((d⁻¹:ℝ):ℂ)=c/(B a a) := by
    dsimp only [d]
    rw [inv_div]
    push_cast
    rw [hreal,realPair μ (f a) a,hsecond]
    field_simp
  change pair μ (f w) (f w') v v' = _
  rw [ht,hd,←hconj]
  field_simp
  linear_combination (B v v')*ht'
end H28
end
section
open H28 MeasureTheory
set_option maxHeartbeats 900000 in

open scoped Classical in
private theorem hc28p5 : ((∀ (G V:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup V] [Module ℂ V]
  (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (ρ:G →* Module.End ℂ V) (ell:Module.Dual ℂ V),
  ell≠0 → (∀ v, IsOpen {g:G | ρ g v=v}) →
  (∀ W:Submodule ℂ V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W=⊥ ∨ W=⊤) →
  (∀ U:Subgroup G, IsCompact (U:Set G) → IsOpen (U:Set G) →
    Module.Finite ℂ (↥(⨅ g:U, LinearMap.ker (ρ g.val-1)))) →
  (∀ v, HasCompactSupport (fun g => ell (ρ g v))) →
  let B := fun v w => ∫ g, ell (ρ g v)*star (ell (ρ g w)) ∂μ
  (∀ v, MeasureTheory.MemLp (fun g => ell (ρ g v)) 2 μ) ∧
  (∀ v w, (∀ᵐ g ∂μ, ell (ρ g v)=ell (ρ g w)) → v=w) ∧
  (∀ v w, B v w=star (B w v)) ∧
  (∀ u v w, B (u+v) w=B u w+B v w) ∧ (∀ t v w, B (t • v) w=t*B v w) ∧ (∀ v, v≠0 → 0 < (B v v).re) ∧
  (∀ g v w, B (ρ g v) (ρ g w)=B v w) ∧
  ∃ degree:ℝ, 0 < degree ∧ ∀ v w v' w',
    (∫ g, B (ρ g v) w*star (B (ρ g v') w') ∂μ)=
      ((degree⁻¹:ℝ):ℂ)*B v v'*star (B w w'))) := by
  classical
  intro G V _ _ _ _ _ _ _ _ _ μ _ _ ρ ell he ho hirr hfin hc B
  let f := fun (v:V) (g:G) => ell (ρ g v)
  have hr : Reg f := regular ρ ho ell hc
  have hs (x:G) (v:V) (g:G) : f (ρ x v) g = f v (if true then g*x else x⁻¹*g) := by
    simp only [f,ite_true,←mul_apply_eq_comp,←map_mul]
  have hb : Form ρ B := gram μ ρ f f hr hr true hs hs
  have hh : ∀ v w,B v w=star (B w v) := conjpair μ f
  have hp (v:V) (hv:v≠0) : 0 < (B v v).re := by
    obtain ⟨g,hg⟩ := separate ρ ell he hirr v hv
    exact pairpos μ f hr v g hg
  refine ⟨fun v => (hr.1 v).memLp_of_hasCompactSupport (hr.2.1 v),?_,hh,hb.1,
    hb.2.1,hp,hb.2.2.2.2,?_⟩
  · intro v w h
    have heq := (Continuous.ae_eq_iff_eq μ (hr.1 v) (hr.1 w)).mp h
    by_contra ne
    obtain ⟨g,hg⟩ := separate ρ ell he hirr (v-w) (sub_ne_zero.mpr ne)
    apply hg
    rw [map_sub,map_sub,sub_eq_zero]
    exact congrFun heq g
  · obtain ⟨a,ha⟩ : ∃ v:V,ell v≠0 := by
      by_contra! h
      exact he (LinearMap.ext fun v => h v)
    have hn : a≠0 := by intro h;rw [h,map_zero] at ha;contradiction
    let U : Subgroup G :=
      { carrier := {g | ρ g a=a}
        one_mem' := by simp
        mul_mem' := by
          intro g h hg hh
          change ρ g a=a at hg
          change ρ h a=a at hh
          change ρ (g*h) a=a
          rw [map_mul,mul_apply_eq_comp,hh,hg]
        inv_mem' := by
          intro g hg
          change ρ g a=a at hg
          change ρ g⁻¹ a=a
          calc
            _ = ρ g⁻¹ (ρ g a) := by rw [hg]
            _ = a := by rw [←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one];rfl }
    have hop : IsOpen (U:Set G) := ho a
    have hU : IsCompact (U:Set G) := by
      refine (hc a).isCompact.of_isClosed_subset (U.isClosed_of_isOpen hop) ?_
      intro g hg
      apply subset_tsupport _
      change ell (ρ g a)≠0
      rw [show ρ g a=a from hg]
      exact ha
    exact orth μ ρ ho hirr U hU (hfin U hU hop) a hn (fun g => g.property)
      B hb hh hp (realPair μ f) (coeffCompact μ ρ ell hc)
end
end

section
open MeasureTheory in
open scoped Classical in
private theorem hc28p6 : ((∀ (N V:Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [MeasurableSpace N] [BorelSpace N] [AddCommGroup V] [Module ℂ V]
  (ν:MeasureTheory.Measure N) [ν.IsMulRightInvariant]
  (ρ:N →* Module.End ℂ V) (ell:Module.Dual ℂ V) (v:V)
  (U:Subgroup N) (o:Finset V),
  (∀ w, (w ∈ o ↔ ∃ g:U, ρ g.val v=w)) → (∑ w ∈ o, w)=0 →
  MeasureTheory.Integrable (fun g => ell (ρ g v)) ν →
    (∫ g, ell (ρ g v) ∂ν)=0)) := by
  classical
  intro N V _ _ _ _ _ _ _ ν _ ρ ell v U o ho hz hi
  let f := fun (w : V) (g : N) => ell (ρ g w)
  have h (w : V) (hw : w ∈ o) : Integrable (f w) ν ∧
      (∫ g, f w g ∂ν) = ∫ g, f v g ∂ν := by
    obtain ⟨a,rfl⟩ := (ho w).mp hw
    have he : f (ρ a.val v) = fun g => f v (g*a.val) := by
      funext g
      simp [f]
    rw [he]
    exact ⟨hi.comp_mul_right _,integral_mul_right_eq_self _ _⟩
  have hsum (g : N) : (∑ w ∈ o, f w g) = 0 := by
    unfold f
    rw [← map_sum, ← map_sum, hz, map_zero, map_zero]
  have he := integral_finsetSum (μ := ν) (f := f) o (fun w hw => (h w hw).1)
  rw [Finset.sum_congr rfl (fun w hw => (h w hw).2),Finset.sum_const,nsmul_eq_mul] at he
  simp only [hsum, integral_zero] at he
  have hc : 0 < o.card := Finset.card_pos.mpr ⟨v,(ho v).mpr ⟨1,by simp⟩⟩
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hc.ne')
end

section
open scoped Classical in
private theorem hc28p7 : ((∀ (G Λ:Type) [Group G] [CommGroup Λ] [TopologicalSpace G]
  [TopologicalSpace Λ] [DiscreteTopology Λ] (δ:G →* Λ)
  (Ξ:Subgroup G) (ω:Ξ →* ℂˣ),
  Continuous δ → Function.Injective (fun x:Ξ => δ x.val) →
  ∃ χ:Λ →* ℂˣ, (∀ x:Ξ, χ (δ x.val)*ω x=1) ∧
    IsLocallyConstant (fun g => (χ (δ g):ℂ)) ∧
    ∀ K:Set G, IsCompact K → ∃ C:ℝ, 1 ≤ C ∧
      ∀ g ∈ K, ‖(χ (δ g):ℂ)‖ ≤ C ∧ ‖((χ (δ g))⁻¹:ℂ)‖ ≤ C)) := by
  classical
  intro G Λ _ _ _ _ _ δ Ξ ω hd hin
  let f : Ξ →* Λ := δ.comp Ξ.subtype
  have hf : Function.Injective f := hin
  let : CommGroup Ξ := { (inferInstance : Group Ξ) with
    mul_comm := fun x y => hf (by rw [map_mul,map_mul,mul_comm]) }
  let : DivisibleBy (Additive ℂˣ) ℕ := by
    apply divisibleByOfSMulRightSurj
    intro n hn a
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul:ℂ) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      intro h
      rw [h,zero_pow hn] at hz
      exact a.toMul.ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0),?_⟩
    change Additive.ofMul ((Units.mk0 z hz0)^n) = a
    apply Additive.toMul.injective
    exact Units.ext (by change ((Units.mk0 z hz0 ^ n : ℂˣ):ℂ) = _; simpa using hz)
  let : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let : Module.Injective ℤ (Additive ℂˣ) :=
    (Module.Baer.of_divisible (Additive ℂˣ)).injective
  let i := (MonoidHom.toAdditive f).toIntLinearMap
  let j := (MonoidHom.toAdditive ω).toIntLinearMap
  have hi : Function.Injective i := by
    intro x y h
    exact Additive.toMul.injective (hf (congrArg Additive.toMul h))
  obtain ⟨φ,hφ⟩ := Module.Injective.out i hi j
  let ψ : Λ →* ℂˣ := MonoidHom.toAdditive.symm φ.toAddMonoidHom
  let χ := ψ⁻¹
  refine ⟨χ,?_,((IsLocallyConstant.iff_continuous δ).mpr hd).comp
    (fun a => (χ a:ℂ)),?_⟩
  · intro x
    have he : ψ (δ x.val) = ω x := congrArg Additive.toMul (hφ (Additive.ofMul x))
    change (ψ (δ x.val))⁻¹*ω x=1
    rw [he,inv_mul_cancel]
  · intro K hK
    let H (a : Λ) := max ‖(χ a:ℂ)‖ ‖((χ a)⁻¹:ℂ)‖
    obtain ⟨c,hc⟩ := (hK.image hd).bddAbove_image (f:=H)
      continuous_of_discreteTopology.continuousOn
    refine ⟨max 1 c,le_max_left _ _,?_⟩
    intro g hg
    exact max_le_iff.mp ((hc (show H (δ g) ∈ H '' (δ '' K) from
      ⟨_,⟨g,hg,rfl⟩,rfl⟩)).trans (le_max_right _ _))
end

section
open scoped Pointwise in
open scoped Classical in
private theorem hc28p8 : ((∀ (G Λ:Type) [Group G] [CommGroup Λ] [TopologicalSpace G]
  [IsTopologicalGroup G] [TopologicalSpace Λ] [DiscreteTopology Λ]
  (δ:G →* Λ) (Ξ:Subgroup G),
  Continuous δ → Function.Injective (fun x:Ξ => δ x.val) →
  ∀ A B:Set G, IsCompact A → IsCompact B →
    ∃ C:Set G, IsCompact C ∧ ∀ x ∈ A, ∀ h:G,
      (∃ b ∈ B, ∃ ξ:Ξ, h⁻¹*x*h=b*ξ.val) → h⁻¹*x*h ∈ C)) := by
  classical
  intro G Λ _ _ _ _ _ _ δ Ξ hd hin A B ha hb
  let D := Set.image2 (fun b a : Λ => b⁻¹*a) (δ '' B) (δ '' A)
  have hD : D.Finite :=
    (hb.image hd).finite_of_discrete.image2 _ (ha.image hd).finite_of_discrete
  let S := (fun ξ:Ξ => δ ξ.val) ⁻¹' D
  have hS : S.Finite := hD.preimage hin.injOn
  refine ⟨B * (Subtype.val '' S), hb.mul (hS.image _).isCompact,?_⟩
  rintro x hx h ⟨b,hb',ξ,he⟩
  have hδ : δ x = δ b * δ ξ.val := by
    have h' := congrArg δ he
    rw [map_mul,map_mul,map_inv,map_mul,mul_right_comm,inv_mul_cancel,one_mul] at h'
    exact h'
  have hξ : ξ∈S := by
    change δ ξ.val ∈ D
    exact ⟨δ b,⟨b,hb',rfl⟩,δ x,⟨x,hx,rfl⟩,by rw [hδ]; exact inv_mul_cancel_left _ _⟩
  exact ⟨b,hb',ξ.val,⟨ξ,hξ,rfl⟩,he.symm⟩
end

section
namespace HC28Q
open Set Filter MeasureTheory Topology
open scoped Pointwise
private theorem selector {X Y : Type} [Nonempty X] [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (π : X → Y) (ho : IsOpenMap π) (hs : Function.Surjective π) (hi : IsLocallyInjective π) :
    ∃ sec : Y → X, Measurable sec ∧ ∀ y, π (sec y)=y := by
  classical
  choose U hU hx hinj using hi
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  let V (n : ℕ) := π '' U (f n)
  have hc (y : Y) : y ∈ ⋃ n, disjointed V n := by
    rw [iUnion_disjointed]
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hf (mem_univ x))
    exact mem_iUnion.mpr ⟨n,x,hn,rfl⟩
  have hex (y : Y) : ∃ x, π x=y ∧ ∃ n, y ∈ disjointed V n ∧ x ∈ U (f n) := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hc y)
    obtain ⟨x,hx',hxy⟩ := disjointed_le V n hn
    exact ⟨x,hxy,n,hn,hx'⟩
  choose sec hsec hmem using hex
  refine ⟨sec,measurable_of_isOpen ?_,hsec⟩
  intro S hS
  have he : sec ⁻¹' S = ⋃ n, disjointed V n ∩ π '' (S ∩ U (f n)) := by
    ext y
    obtain ⟨n,hn,hn'⟩ := hmem y
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨n,hn,sec y,⟨h,hn'⟩,hsec y⟩
    intro h
    obtain ⟨m,hm,x,⟨hxs,hxu⟩,hxy⟩ := mem_iUnion.mp h
    have hnm : n=m := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_disjointed V hne) hn hm
    subst m
    have hxe := hinj (f n) hxu hn' (hxy.trans (hsec y).symm)
    change sec y ∈ S
    exact hxe ▸ hxs
  rw [he]
  have hm (k : ℕ) : MeasurableSet (V k) := (ho _ (hU _)).measurableSet
  exact MeasurableSet.iUnion fun n => (MeasurableSet.disjointed hm n).inter
    (ho _ (hS.inter (hU _))).measurableSet

variable {G : Type} [Group G] (Ξ:Subgroup G) [Ξ.Normal]

private theorem mkOp (ξ : Ξ.op) (g : G) : QuotientGroup.mk' Ξ (ξ • g) = QuotientGroup.mk' Ξ g := by
  change QuotientGroup.mk' Ξ (g * (Ξ.equivOp.symm ξ).val) = _
  rw [map_mul,show QuotientGroup.mk' Ξ (Ξ.equivOp.symm ξ).val = 1 from
    (QuotientGroup.eq_one_iff _).mpr (Ξ.equivOp.symm ξ).property,mul_one]

private theorem same (g h : G) (he : QuotientGroup.mk' Ξ g = QuotientGroup.mk' Ξ h) :
    ∃ ξ : Ξ.op, ξ • g = h := by
  refine ⟨Ξ.equivOp ⟨g⁻¹*h,QuotientGroup.eq.mp he⟩,?_⟩
  change g*(g⁻¹*h) = h
  group

private theorem loc [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [DiscreteTopology Ξ] [IsClosed (Ξ:Set G)] : IsLocallyInjective (QuotientGroup.mk' Ξ) := by
  have ht : Tendsto Ξ.subtype cofinite (cocompact G) := by
    rw [← cocompact_eq_cofinite]
    exact (show IsClosed (Ξ : Set G) from inferInstance).isClosedEmbedding_subtypeVal.tendsto_cocompact
  let : ProperlyDiscontinuousSMul Ξ.op G := Ξ.properlyDiscontinuousSMul_opposite_of_tendsto_cofinite ht
  let : IsCancelSMul Ξ.op G := {
    right_cancel' := fun a b x h => by
      change x * a.val.unop = x * b.val.unop at h
      exact Subtype.ext (MulOpposite.unop_injective (mul_left_cancel h)) }
  exact (isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul
    (G := Ξ.op) (E := G)).isLocallyInjective

private theorem fund [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [MeasurableSpace (G ⧸ Ξ)] [BorelSpace (G ⧸ Ξ)]
    (sec : (G ⧸ Ξ) → G) (hsm : Measurable sec) (hsec : ∀ x, QuotientGroup.mk' Ξ (sec x)=x) :
    IsFundamentalDomain Ξ.op {g | sec (QuotientGroup.mk' Ξ g) = g} μ := by
  have hm : Measurable (QuotientGroup.mk' Ξ) := QuotientGroup.continuous_mk.measurable
  apply IsFundamentalDomain.mk' (measurableSet_eq_fun (hsm.comp hm) measurable_id).nullMeasurableSet
  intro g
  obtain ⟨ξ,hξ⟩ := same Ξ g (sec (QuotientGroup.mk' Ξ g)) (hsec _).symm
  refine ⟨ξ,?_,?_⟩
  · change sec (QuotientGroup.mk' Ξ (ξ • g)) = ξ • g
    rw [mkOp,hξ]
  intro a ha
  change sec (QuotientGroup.mk' Ξ (a • g)) = a • g at ha
  rw [mkOp] at ha
  have he : g * a.val.unop = g * ξ.val.unop := ha.symm.trans hξ.symm
  exact Subtype.ext (MulOpposite.unop_injective (mul_left_cancel he))

private theorem haar [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [DiscreteTopology Ξ] [IsClosed (Ξ:Set G)] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G ⧸ Ξ)] [BorelSpace (G ⧸ Ξ)] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {s : Set G}
    (hs : IsFundamentalDomain Ξ.op s μ) : ((μ.restrict s).map (QuotientGroup.mk' Ξ)).IsHaarMeasure := by
  let : Countable Ξ := countable_of_Lindelof_of_discrete
  let : Countable Ξ.op := Countable.of_equiv _ Ξ.equivOp
  let π := QuotientGroup.mk' Ξ
  let ν := (μ.restrict s).map π
  have hp : Continuous π := QuotientGroup.continuous_mk
  have ho : IsOpenMap π := QuotientGroup.isOpenMap_coe
  have hν (A : Set (G ⧸ Ξ)) (hA : MeasurableSet A) : ν A = μ (π ⁻¹' A ∩ s) := by
    unfold ν
    rw [Measure.map_apply hp.measurable hA, Measure.restrict_apply (hp.measurable hA)]
  let : ν.IsMulLeftInvariant := by
    constructor
    intro x
    obtain ⟨g,rfl⟩ : ∃ g, π g = x := QuotientGroup.mk_surjective x
    ext A hA
    have htr : IsFundamentalDomain Ξ.op (g • s) μ := hs.smul_of_comm g
    rw [Measure.map_apply (measurable_const_mul _) hA, hν _ ((measurable_const_mul _) hA),
      hν A hA,hs.measure_set_eq htr (hp.measurable hA) (fun ξ => ?_)]
    · rw [← measure_preimage_mul μ g (π ⁻¹' A ∩ g • s)]
      congr 1
      ext y
      simp only [mem_inter_iff,mem_preimage,map_mul,Set.mem_smul_set_iff_inv_smul_mem]
      simp
    ext y
    simp only [mem_preimage,π,mkOp]
  obtain ⟨K,hK,hK0⟩ := exists_compact_mem_nhds (1:G)
  have hI : (interior K).Nonempty := ⟨1,mem_interior_iff_mem_nhds.mpr hK0⟩
  have hπK := hK.image hp
  have hm := hν _ hπK.measurableSet
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior ν (π '' K) hπK
    ((hI.image π).mono (interior_maximal (image_mono interior_subset) (ho _ isOpen_interior)))
  · rw [hm]
    intro hz
    have hi (ξ : Ξ.op) : ξ • (π ⁻¹' (π '' K)) = π ⁻¹' (π '' K) := by
      ext x
      rw [mem_smul_set_iff_inv_smul_mem]
      simp only [mem_preimage,π,mkOp]
    have hzz := hs.measure_zero_of_invariant _ hi hz
    exact (isOpen_interior.measure_ne_zero μ hI) (measure_mono_null
      (interior_subset.trans (subset_preimage_image π K)) hzz)
  rw [hm]
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (hK.measure_lt_top (μ := μ))
  have he : π ⁻¹' (π '' K) ∩ s ⊆ ⋃ ξ : Ξ.op, ξ • K ∩ s := by
    rintro x ⟨⟨y,hy,hyx⟩,hx⟩
    obtain ⟨ξ,hξ⟩ := same Ξ y x hyx
    exact mem_iUnion.mpr ⟨ξ,⟨y,hy,hξ⟩,hx⟩
  exact (measure_mono he).trans ((measure_iUnion_le _).trans_eq (hs.measure_eq_tsum K).symm)

private theorem auto (φ : G → ℂ) (g : G) :
    (QuotientGroup.automorphize φ : G ⧸ Ξ → ℂ) (QuotientGroup.mk' Ξ g) =
      ∑' ξ : Ξ, φ (g*ξ.val) :=
  (Ξ.equivOp.tsum_eq (fun ξ : Ξ.op => φ (ξ • g))).symm

end HC28Q

open Set Filter MeasureTheory Topology HC28Q in
open scoped Pointwise in
open scoped Classical in
private theorem hc28p9 : ((∀ (G:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Ξ:Subgroup G) [Ξ.Normal]
  [DiscreteTopology Ξ] [MeasurableSpace (G ⧸ Ξ)] [BorelSpace (G ⧸ Ξ)]
  (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
  IsClosed (Ξ:Set G) →
  ∃ (ν:MeasureTheory.Measure (G ⧸ Ξ)), ν.IsHaarMeasure ∧
  ∃ sec:(G ⧸ Ξ) → G, Measurable sec ∧
    (∀ x, QuotientGroup.mk' Ξ (sec x)=x) ∧
    ∀ φ:G → ℂ, IsLocallyConstant φ → HasCompactSupport φ →
    let period := fun x => ∑' ξ:Ξ, φ (sec x*ξ.val)
    (∀ x, Set.Finite {ξ:Ξ | φ (sec x*ξ.val)≠0}) ∧
    IsLocallyConstant period ∧ HasCompactSupport period ∧
    ∀ c:(G ⧸ Ξ) → ℂ, Continuous c →
      (∫ g, φ g*c (QuotientGroup.mk' Ξ g) ∂μ)=(∫ x, period x*c x ∂ν))) := by
  classical
  intro G _ _ _ _ _ _ _ _ Ξ _ _ _ _ μ _ _ hΞ
  let : IsClosed (Ξ : Set G) := hΞ
  let : Countable Ξ := countable_of_Lindelof_of_discrete
  let π := QuotientGroup.mk' Ξ
  have hp : Continuous π := QuotientGroup.continuous_mk
  obtain ⟨sec,hm,hsec⟩ := selector π QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective (loc Ξ)
  have hf := fund Ξ μ sec hm hsec
  let s := {g | sec (π g) = g}
  let ν := (μ.restrict s).map π
  refine ⟨ν,haar Ξ μ hf,sec,hm,hsec,?_⟩
  intro φ hl hc period
  have hval (g : G) (ξ : Ξ) : π (g*ξ.val)=π g := by
    rw [map_mul,show π ξ.val = 1 from (QuotientGroup.eq_one_iff _).mpr ξ.property,mul_one]
  have ha (x : G ⧸ Ξ) : (QuotientGroup.automorphize φ : G ⧸ Ξ → ℂ) x = period x := by
    have h := auto Ξ φ (sec x)
    rw [show QuotientGroup.mk' Ξ (sec x) = x from hsec x] at h
    exact h
  have hK (K : Set G) (hk : IsCompact K) :
      {ξ : Ξ | ∃ g ∈ K, φ (g*ξ.val) ≠ 0}.Finite := by
    have hu : IsCompact (tsupport φ) := hc
    have hw := hΞ.isClosedEmbedding_subtypeVal.isCompact_preimage (hk.inv.mul hu)
    refine hw.finite_of_discrete.subset ?_
    rintro ξ ⟨g,hg,hξ⟩
    exact ⟨g⁻¹,inv_mem_inv.mpr hg,g*ξ.val,subset_tsupport φ hξ,inv_mul_cancel_left g ξ.val⟩
  have hfini (x : G ⧸ Ξ) : {ξ:Ξ | φ (sec x*ξ.val)≠0}.Finite :=
    (hK {sec x} isCompact_singleton).subset (fun _ h => ⟨sec x,rfl,h⟩)
  have hlp : IsLocallyConstant period := by
    have hh : IsLocallyConstant (period ∘ π) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro g
      obtain ⟨K,hk,hg⟩ := exists_compact_mem_nhds g
      let I := {ξ : Ξ | ∃ x ∈ K, φ (x*ξ.val) ≠ 0}
      have he : ∀ᶠ x in 𝓝 g, ∀ ξ ∈ I, φ (x*ξ.val) = φ (g*ξ.val) := by
        apply (hK K hk).eventually_all.mpr
        intro ξ _
        exact (continuous_id.mul continuous_const).continuousAt (hl.eventually_eq (g*ξ.val))
      filter_upwards [hg,he] with x hx hex
      rw [Function.comp_apply,Function.comp_apply,← ha,← ha,auto,auto]
      apply tsum_congr
      intro ξ
      by_cases hi : ξ ∈ I
      · exact hex ξ hi
      have h0 (z : G) (hz : z ∈ K) : φ (z*ξ.val) = 0 := by
        by_contra h
        exact hi ⟨z,hz,h⟩
      rw [h0 x hx,h0 g (mem_of_mem_nhds hg)]
    intro S
    exact (QuotientGroup.isQuotientMap_mk Ξ).isCoinducing.isOpen_preimage.mp (hh S)
  have hcp : HasCompactSupport period := by
    apply HasCompactSupport.of_support_subset_isCompact ((show IsCompact (tsupport φ) from hc).image hp)
    intro x hx
    by_contra h
    apply hx
    have h0 (ξ : Ξ) : φ (sec x*ξ.val) = 0 := by
      by_contra hξ
      exact h ⟨sec x*ξ.val,subset_tsupport φ hξ,(hval _ ξ).trans (hsec _)⟩
    simp only [period,h0,tsum_zero]
  refine ⟨hfini,hlp,hcp,?_⟩
  intro c hcc
  let f := fun g => φ g * c (π g)
  have hfi : Integrable f μ :=
    (hl.continuous.mul (hcc.comp hp)).integrable_of_hasCompactSupport hc.mul_right
  have he : (QuotientGroup.automorphize f : G ⧸ Ξ → ℂ) = fun x => period x*c x := by
    funext x
    have h := auto Ξ f (sec x)
    rw [show QuotientGroup.mk' Ξ (sec x) = x from hsec x] at h
    rw [h]
    simp only [f,hval,hsec,period,tsum_mul_right]
  have hmeas : AEStronglyMeasurable (QuotientGroup.automorphize f) ν := by
    rw [he]
    exact (hlp.continuous.mul hcc).aestronglyMeasurable
  have h := QuotientGroup.integral_eq_integral_automorphize hf hfi hmeas
  rw [he] at h
  exact h
end

section
open scoped Classical in
private theorem hc28p10 : (∀ (F G:Type) [Field F] [DecidableEq F] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  (v:AddValuation F (WithTop ℝ)) (D:G → F)
  (μ:MeasureTheory.Measure G) (boxes:ℝ → Set G) (U:ℕ → Subgroup G)
  (f Tf:G → ℂ) (τ:(G → ℂ) → ℂ) (C:Set G) (q:ℝ),
  let TH := fun H x => ∫ h in boxes H, f (h⁻¹*x*h) ∂μ
  let regular := {x:G | D x≠0}
  let RH := fun H x => if D x=0 then 0 else TH H x
  let RF := fun x => if D x=0 then 0 else Tf x
  ∃! spec:ℝ → ℝ → ℝ → Prop,
  spec=fun (b c ε:ℝ) => 1 ≤ b ∧ 1 ≤ c ∧ 0 < ε ∧
  (∀ n:ℕ, ∀ x ∈ C ∩ regular, v (D x) ≤ (n:WithTop ℝ) →
    (∀ H, b*(n+1) ≤ H → TH H x=Tf x) ∧
    (∀ u:U ⌈c*(n+1)⌉₊, Tf (u.val*x)=Tf x) ∧
    ‖Tf x‖ ≤ c*q^(c*(n+1)) ∧ ∀ H, ‖TH H x‖ ≤ c*q^(c*(n+1))) ∧
  (∀ n:ℕ, ∀ H,
    let shell := C ∩ {x | (n:WithTop ℝ) ≤ v (D x)}
    MeasureTheory.IntegrableOn (fun x => ‖RH H x‖^(1+ε)) shell μ ∧
    MeasureTheory.IntegrableOn (fun x => ‖RF x‖^(1+ε)) shell μ ∧
    (∫ x in shell, ‖RH H x‖^(1+ε) ∂μ)+(∫ x in shell, ‖RF x‖^(1+ε) ∂μ) ≤ c*q^(-ε*(n:ℝ))) ∧
  (∀ φ:G → ℂ, IsLocallyConstant φ → HasCompactSupport φ →
    MeasureTheory.Integrable (fun x => φ x*RF x) μ ∧ τ φ=∫ x, φ x*RF x ∂μ)) := by
  classical
  intro F G _ _ _ _ _ v D μ boxes U f Tf τ C q TH regular RH RF
  exact ⟨_,rfl,fun _ h => h⟩
end

theorem Conjectures.EdgePublic.HcCuspidalInputAndCentralPeriod : (by
  classical
  exact ((∀ (F:Type) [Field F] (r m:ℕ) (α:Fin m → F),
  let A := Matrix.diagonal (Sum.elim (fun _:Fin r => (1:F)) α)
  (A.charpoly.comp (Polynomial.X+1)).coeff r=∏ i, (1-α i) ∧
  ((A.charpoly.comp (Polynomial.X+1)).coeff r≠0 ↔ ∀ i, α i≠1)) ∧
  (∀ (F G:Type) [Field F] [Group G] (a r:ℕ) (Ξ:Subgroup G) [Ξ.Normal]
  (Ad:G →* (Matrix (Fin a) (Fin a) F)ˣ),
  (∀ ξ:Ξ, Ad ξ.val=1) → ∃ D:(G ⧸ Ξ) → F, ∀ g,
    D (QuotientGroup.mk' Ξ g)=((Ad g:Matrix (Fin a) (Fin a) F).charpoly.comp (Polynomial.X+1)).coeff r) ∧
  (∀ (G Λ:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] (I:Subgroup G) (h:Λ → G) (size:Λ → ℝ),
  let C := fun H => ⋃ l, ⋃ (_:size l ≤ H), Set.image2 (fun a b:G => a*h l*b) (I:Set G) I
  IsOpen (I:Set G) → IsCompact (I:Set G) →
  (∀ H, Set.Finite {l | size l ≤ H}) →
  (∀ g, ∃ l, ∃ a ∈ I, ∃ b ∈ I, g=a*h l*b) →
  Monotone C ∧ (∀ H, IsCompact (C H) ∧ IsOpen (C H)) ∧
  (∀ H k, k ∈ I → ∀ g, (k*g ∈ C H ↔ g ∈ C H)) ∧ (⋃ n:ℕ, C n)=Set.univ) ∧
  (∀ (N V:Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [T2Space N] [AddCommGroup V] [Module ℂ V] (ρ:N →* Module.End ℂ V),
  (∀ v, IsOpen {g:N | ρ g v=v}) →
  (∀ S:Finset N, ∃ U:Subgroup N, IsCompact (U:Set N) ∧ IsOpen (U:Set N) ∧ (↑S:Set N) ⊆ (U:Set N)) →
  Submodule.span ℂ {w:V | ∃ g v, w=ρ g v-v}=⊤ →
  ∀ v:V, ∃ U:Subgroup N, IsCompact (U:Set N) ∧ IsOpen (U:Set N) ∧
    ∃ o:Finset V, (∀ w, (w ∈ o ↔ ∃ g:U, ρ g.val v=w)) ∧ (∑ w ∈ o, w)=0) ∧
  (∀ (G V:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module ℂ V]
  (ρ:G →* Module.End ℂ V) (ell:Module.Dual ℂ V) (v:V)
  (KL KR:Subgroup G) (s:ℕ) (N:Fin s → Subgroup G),
  (∀ w, IsOpen {g:G | ρ g w=w}) →
  (∀ k:KL, ∀ w, ell (ρ k.val w)=ell w) → (∀ k:KR, ρ k.val v=v) →
  (∀ j, ∀ S:Finset (N j), ∃ U:Subgroup (N j),
    IsCompact (U:Set (N j)) ∧ IsOpen (U:Set (N j)) ∧ (↑S:Set (N j)) ⊆ (U:Set (N j))) →
  (∀ j, Submodule.span ℂ {w:V | ∃ g:N j, ∃ z, w=ρ g.val z-z}=⊤) →
  (∀ U:(j:Fin s) → Subgroup (N j),
    (∀ j, IsCompact (U j:Set (N j)) ∧ IsOpen (U j:Set (N j))) →
    ∃ C:Set G, IsCompact C ∧ ∀ g ∉ C,
      ∃ j, ∃ k:KL, ∃ a:G, ∃ i:KR, g=k.val*a*i.val ∧
        ∀ u:U j, a*u.val.val*a⁻¹ ∈ KL) →
  IsLocallyConstant (fun g => ell (ρ g v)) ∧ HasCompactSupport (fun g => ell (ρ g v))) ∧
  (∀ (G V:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup V] [Module ℂ V]
  (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (ρ:G →* Module.End ℂ V) (ell:Module.Dual ℂ V),
  ell≠0 → (∀ v, IsOpen {g:G | ρ g v=v}) →
  (∀ W:Submodule ℂ V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W=⊥ ∨ W=⊤) →
  (∀ U:Subgroup G, IsCompact (U:Set G) → IsOpen (U:Set G) →
    Module.Finite ℂ (↥(⨅ g:U, LinearMap.ker (ρ g.val-1)))) →
  (∀ v, HasCompactSupport (fun g => ell (ρ g v))) →
  let B := fun v w => ∫ g, ell (ρ g v)*star (ell (ρ g w)) ∂μ
  (∀ v, MeasureTheory.MemLp (fun g => ell (ρ g v)) 2 μ) ∧
  (∀ v w, (∀ᵐ g ∂μ, ell (ρ g v)=ell (ρ g w)) → v=w) ∧
  (∀ v w, B v w=star (B w v)) ∧
  (∀ u v w, B (u+v) w=B u w+B v w) ∧ (∀ t v w, B (t • v) w=t*B v w) ∧ (∀ v, v≠0 → 0 < (B v v).re) ∧
  (∀ g v w, B (ρ g v) (ρ g w)=B v w) ∧
  ∃ degree:ℝ, 0 < degree ∧ ∀ v w v' w',
    (∫ g, B (ρ g v) w*star (B (ρ g v') w') ∂μ)=
      ((degree⁻¹:ℝ):ℂ)*B v v'*star (B w w')) ∧
  (∀ (N V:Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [MeasurableSpace N] [BorelSpace N] [AddCommGroup V] [Module ℂ V]
  (ν:MeasureTheory.Measure N) [ν.IsMulRightInvariant]
  (ρ:N →* Module.End ℂ V) (ell:Module.Dual ℂ V) (v:V)
  (U:Subgroup N) (o:Finset V),
  (∀ w, (w ∈ o ↔ ∃ g:U, ρ g.val v=w)) → (∑ w ∈ o, w)=0 →
  MeasureTheory.Integrable (fun g => ell (ρ g v)) ν →
    (∫ g, ell (ρ g v) ∂ν)=0) ∧
  (∀ (G Λ:Type) [Group G] [CommGroup Λ] [TopologicalSpace G]
  [TopologicalSpace Λ] [DiscreteTopology Λ] (δ:G →* Λ)
  (Ξ:Subgroup G) (ω:Ξ →* ℂˣ),
  Continuous δ → Function.Injective (fun x:Ξ => δ x.val) →
  ∃ χ:Λ →* ℂˣ, (∀ x:Ξ, χ (δ x.val)*ω x=1) ∧
    IsLocallyConstant (fun g => (χ (δ g):ℂ)) ∧
    ∀ K:Set G, IsCompact K → ∃ C:ℝ, 1 ≤ C ∧
      ∀ g ∈ K, ‖(χ (δ g):ℂ)‖ ≤ C ∧ ‖((χ (δ g))⁻¹:ℂ)‖ ≤ C) ∧
  (∀ (G Λ:Type) [Group G] [CommGroup Λ] [TopologicalSpace G]
  [IsTopologicalGroup G] [TopologicalSpace Λ] [DiscreteTopology Λ]
  (δ:G →* Λ) (Ξ:Subgroup G),
  Continuous δ → Function.Injective (fun x:Ξ => δ x.val) →
  ∀ A B:Set G, IsCompact A → IsCompact B →
    ∃ C:Set G, IsCompact C ∧ ∀ x ∈ A, ∀ h:G,
      (∃ b ∈ B, ∃ ξ:Ξ, h⁻¹*x*h=b*ξ.val) → h⁻¹*x*h ∈ C) ∧
  (∀ (G:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Ξ:Subgroup G) [Ξ.Normal]
  [DiscreteTopology Ξ] [MeasurableSpace (G ⧸ Ξ)] [BorelSpace (G ⧸ Ξ)]
  (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
  IsClosed (Ξ:Set G) →
  ∃ (ν:MeasureTheory.Measure (G ⧸ Ξ)), ν.IsHaarMeasure ∧
  ∃ sec:(G ⧸ Ξ) → G, Measurable sec ∧
    (∀ x, QuotientGroup.mk' Ξ (sec x)=x) ∧
    ∀ φ:G → ℂ, IsLocallyConstant φ → HasCompactSupport φ →
    let period := fun x => ∑' ξ:Ξ, φ (sec x*ξ.val)
    (∀ x, Set.Finite {ξ:Ξ | φ (sec x*ξ.val)≠0}) ∧
    IsLocallyConstant period ∧ HasCompactSupport period ∧
    ∀ c:(G ⧸ Ξ) → ℂ, Continuous c →
      (∫ g, φ g*c (QuotientGroup.mk' Ξ g) ∂μ)=(∫ x, period x*c x ∂ν)) ∧
  ∀ (F G:Type) [Field F] [DecidableEq F] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  (v:AddValuation F (WithTop ℝ)) (D:G → F)
  (μ:MeasureTheory.Measure G) (boxes:ℝ → Set G) (U:ℕ → Subgroup G)
  (f Tf:G → ℂ) (τ:(G → ℂ) → ℂ) (C:Set G) (q:ℝ),
  let TH := fun H x => ∫ h in boxes H, f (h⁻¹*x*h) ∂μ
  let regular := {x:G | D x≠0}
  let RH := fun H x => if D x=0 then 0 else TH H x
  let RF := fun x => if D x=0 then 0 else Tf x
  ∃! spec:ℝ → ℝ → ℝ → Prop,
  spec=fun (b c ε:ℝ) => 1 ≤ b ∧ 1 ≤ c ∧ 0 < ε ∧
  (∀ n:ℕ, ∀ x ∈ C ∩ regular, v (D x) ≤ (n:WithTop ℝ) →
    (∀ H, b*(n+1) ≤ H → TH H x=Tf x) ∧
    (∀ u:U ⌈c*(n+1)⌉₊, Tf (u.val*x)=Tf x) ∧
    ‖Tf x‖ ≤ c*q^(c*(n+1)) ∧ ∀ H, ‖TH H x‖ ≤ c*q^(c*(n+1))) ∧
  (∀ n:ℕ, ∀ H,
    let shell := C ∩ {x | (n:WithTop ℝ) ≤ v (D x)}
    MeasureTheory.IntegrableOn (fun x => ‖RH H x‖^(1+ε)) shell μ ∧
    MeasureTheory.IntegrableOn (fun x => ‖RF x‖^(1+ε)) shell μ ∧
    (∫ x in shell, ‖RH H x‖^(1+ε) ∂μ)+(∫ x in shell, ‖RF x‖^(1+ε) ∂μ) ≤ c*q^(-ε*(n:ℝ))) ∧
  (∀ φ:G → ℂ, IsLocallyConstant φ → HasCompactSupport φ →
    MeasureTheory.Integrable (fun x => φ x*RF x) μ ∧ τ φ=∫ x, φ x*RF x ∂μ))) := by
  exact ⟨hc28p0, hc28p1, hc28p2, hc28p3, hc28p4, hc28p5, hc28p6, hc28p7, hc28p8, hc28p9, hc28p10⟩
