import Mathlib

namespace U05Depth
open MeasureTheory Topology
open scoped Pointwise
noncomputable section
variable {G F V : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]
  {Γ K : Subgroup G} (r : K →* F) (ρ : F →* (V ≃ₗ[ℂ] V))

def phi (g : G) : ℂ := @dite ℂ (g ∈ K) (Classical.propDecidable _)
  (fun h => LinearMap.trace ℂ V (ρ (r ⟨g,h⟩)).toLinearMap) (fun _ => 0)

def series (Γ : Subgroup G) (g : G) := ∑' γ : Γ, phi r ρ (γ.val * g)

lemma phi_in (x : K) : phi r ρ x.val = LinearMap.trace ℂ V (ρ (r x)).toLinearMap :=
  dite_eq_left x.property

lemma phi_out {x : G} (h : x ∉ K) : phi r ρ x = 0 := dite_eq_right h

lemma phi_move (g : G) (k : K) (h : r k = 1) : phi r ρ (g*k.val) = phi r ρ g := by
  by_cases e : g ∈ K
  · let x : K := ⟨g,e⟩
    change phi r ρ (x*k).val = phi r ρ x.val
    rw [phi_in,phi_in,map_mul,h,mul_one]
  · rw [phi_out r ρ ((K.mul_mem_cancel_right k.property).not.mpr e),phi_out r ρ e]

lemma period (γ : Γ) (g : G) : series r ρ Γ (γ.val*g) = series r ρ Γ g := by
  simpa only [series,Equiv.coe_mulRight,Subgroup.coe_mul,mul_assoc] using
    (Equiv.mulRight γ).tsum_eq (fun δ : Γ => phi r ρ (δ.val * g))

lemma level (g : G) (k : K) (h : r k = 1) : series r ρ Γ (g*k.val) = series r ρ Γ g := by
  exact tsum_congr fun δ => by rw [← mul_assoc,phi_move r ρ _ _ h]

section Compact
variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma loc {P : G → ℂ} (hK : IsOpen (K : Set G)) (ho : IsOpen (r.ker : Set K))
    (h : ∀ g k, r k = 1 → P (g*k.val) = P g) : IsLocallyConstant P := by
  let S : Set G := Subtype.val '' (r.ker : Set K)
  have hs : IsOpen S := hK.isOpenMap_subtype_val _ ho
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => x⁻¹*y) ⁻¹' S, hs.preimage (by fun_prop),?_,?_⟩
  · exact ⟨1,r.ker.one_mem,(inv_mul_cancel x).symm⟩
  · rintro y ⟨k,hk,he⟩
    simpa only [he,mul_inv_cancel_left] using h x k hk

variable [DiscreteTopology Γ]

lemma finiteSet (hc : IsClosed (Γ : Set G)) (hK : IsCompact (K : Set G)) (C : Set G)
    (hC : IsCompact C) :
    ∃ S : Finset Γ, ∀ γ : Γ, γ ∉ S → ∀ x ∈ C, γ.val * x ∉ K := by
  classical
  have hf := (hc.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.mul hC.inv)).finite_of_discrete
  refine ⟨hf.toFinset,fun γ hγ x hx e => hγ (hf.mem_toFinset.mpr ?_)⟩
  exact ⟨γ.val*x,e,x⁻¹,by simpa using hx,mul_inv_cancel_right _ _⟩

lemma singleSet (hc : IsClosed (Γ : Set G)) (hK : IsCompact (K : Set G)) (g : G) :
    {γ : Γ | γ.val * g ∈ K}.Finite := by
  obtain ⟨S,h⟩ := finiteSet hc hK {g} isCompact_singleton
  exact S.finite_toSet.subset fun γ e => by
    by_contra ne
    exact h γ ne g rfl e

lemma finiteInt (hc : IsClosed (Γ : Set G)) (hK : IsCompact (K : Set G)) :
    Finite (Γ ⊓ K : Subgroup G) := by
  let f : ↥(Γ ⊓ K) → {γ : Γ | γ.val * 1 ∈ K} :=
    fun a => ⟨⟨a.val,a.property.1⟩,by simpa using a.property.2⟩
  let _ := (singleSet hc hK 1).to_subtype
  exact Finite.of_injective f (fun _ _ e => Subtype.ext
    (congrArg (fun t => t.val.val) e))

end Compact

section Fixed
variable {H : Type} [Group H] [Fintype H] (p : H →* F)

def total : Module.End ℂ V := ∑ a : H, (ρ (p a)).toLinearMap

lemma totalFixed (h : H) (v : V) : ρ (p h) (total ρ p v) = total ρ p v := by
  simp only [total,LinearMap.sum_apply,LinearEquiv.coe_coe,map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro a
  rw [Equiv.coe_mulLeft,map_mul,map_mul]
  rfl

lemma totalTrace (b : F) :
    ∑ a : H, LinearMap.trace ℂ V (ρ (p a * b)).toLinearMap =
      LinearMap.trace ℂ V (total ρ p * (ρ b).toLinearMap) := by
  rw [total, Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul]
  rfl

lemma traceProj [FiniteDimensional ℂ V] (W : Submodule ℂ V)
    (hw : ∀ v, v ∈ W ↔ ∀ a : H, ρ (p a) v = v) :
    LinearMap.trace ℂ V (total ρ p) = (Fintype.card H : ℂ) * Module.finrank ℂ W := by
  have nz : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have proj : LinearMap.IsProj W ((Fintype.card H : ℂ)⁻¹ • total ρ p) := by
    constructor
    · intro v
      exact W.smul_mem _ ((hw _).mpr fun h => totalFixed ρ p h v)
    · intro v hv
      simp only [LinearMap.smul_apply,total,LinearMap.sum_apply,LinearEquiv.coe_coe,
        (hw _).mp hv,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,
        inv_smul_smul₀ nz]
  have e := proj.trace
  rw [map_smul,smul_eq_mul] at e
  rw [← e,mul_inv_cancel_left₀ nz]

end Fixed

def mid (Γ K : Subgroup G) : ↥(Γ ⊓ K) →* K where
  toFun x := ⟨x.val,x.property.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma onK [Fintype ↥(Γ ⊓ K)] (x : K) : series r ρ Γ x.val =
    LinearMap.trace ℂ V (total ρ (r.comp (mid Γ K)) * (ρ (r x)).toLinearMap) := by
  let j : ↥(Γ ⊓ K) → Γ := fun a => ⟨a.val,a.property.1⟩
  have inj : Function.Injective j := fun _ _ e => Subtype.ext (congrArg (fun x : Γ => x.val) e)
  unfold series
  have hs : Function.support (fun a : Γ => phi r ρ (a.val * x.val)) ⊆ Set.range j := by
    intro a ha
    have e : a.val * x.val ∈ K := by
      by_contra h
      exact ha (phi_out r ρ h)
    exact ⟨⟨a.val,a.property,(K.mul_mem_cancel_right x.property).mp e⟩,rfl⟩
  rw [← inj.tsum_eq hs, tsum_fintype, ← totalTrace]
  apply Finset.sum_congr rfl
  intro a _
  change phi r ρ ((mid Γ K a)*x).val = _
  rw [phi_in,map_mul]
  rfl

lemma nonzero [FiniteDimensional ℂ V] [Finite ↥(Γ ⊓ K)] (W : Submodule ℂ V)
    (hw : ∀ v, v ∈ W ↔ ∀ k : K, k.val ∈ Γ → ρ (r k) v = v) :
    series r ρ Γ 1 = (Nat.card ↥(Γ ⊓ K) : ℂ) * Module.finrank ℂ W ∧
      ((∃ g, series r ρ Γ g ≠ 0) ↔ W ≠ ⊥) := by
  classical
  let _ : Fintype ↥(Γ ⊓ K) := Fintype.ofFinite _
  let p := r.comp (mid Γ K)
  have he (v : V) : v ∈ W ↔ ∀ a, ρ (p a) v = v := by
    rw [hw]
    exact ⟨fun h a => h _ a.property.1,fun h k hk => h ⟨k.val,hk,k.property⟩⟩
  have e1 : series r ρ Γ 1 = (Nat.card ↥(Γ ⊓ K) : ℂ) * Module.finrank ℂ W := by
    have e := onK (Γ:=Γ) r ρ 1
    rw [map_one,map_one] at e
    change series r ρ Γ 1 = LinearMap.trace ℂ V (total ρ p * 1) at e
    rw [mul_one,traceProj _ p W he] at e
    rwa [Nat.card_eq_fintype_card]
  refine ⟨e1,?_,?_⟩
  · rintro ⟨g,hg⟩ hb
    obtain ⟨γ,hγ⟩ : ∃ γ : Γ, γ.val * g ∈ K := by
      by_contra! h
      apply hg
      simp [series,fun a => phi_out r ρ (h a)]
    have ez : total ρ p = 0 := by
      apply LinearMap.ext
      intro v
      have hv := (he _).mpr (fun a => totalFixed ρ p a v)
      rwa [hb,Submodule.mem_bot] at hv
    have e := onK (Γ:=Γ) r ρ ⟨γ.val*g,hγ⟩
    rw [show total ρ (r.comp (mid Γ K)) = 0 from ez,zero_mul,map_zero] at e
    exact hg ((period r ρ γ g).symm.trans e)
  · intro h
    refine ⟨1,?_⟩
    rw [e1]
    apply mul_ne_zero
    · exact_mod_cast Nat.card_pos.ne_zero
    · exact_mod_cast mt Submodule.finrank_eq_zero.mp h

lemma sumKill [Finite F] (N : Subgroup F)
    (hn : ∀ v, (∀ a ∈ N, ρ a v = v) → v = 0)
    [Fintype N] (f : N → K) (hf : ∀ a : N, r (f a) = a.val) (x : G) :
    ∑ a : N, phi r ρ ((f a).val*x) = 0 := by
  by_cases h : x ∈ K
  · let b : K := ⟨x,h⟩
    have ez : total ρ N.subtype = 0 := by
      apply LinearMap.ext
      intro v
      exact hn _ fun a ha => totalFixed ρ N.subtype ⟨a,ha⟩ v
    have e (a : N) : phi r ρ ((f a).val*x) =
        LinearMap.trace ℂ V (ρ (N.subtype a * r b)).toLinearMap := by
      change phi r ρ (f a * b).val = _
      rw [phi_in,map_mul,hf]
      rfl
    simp_rw [e]
    rw [totalTrace,ez,zero_mul,map_zero]
  · apply Finset.sum_eq_zero
    intro a _
    exact phi_out r ρ ((K.mul_mem_cancel_left (f a).property).not.mpr h)

section Cosets
variable (Γ U : Subgroup G)

def inGamma (l : Γ.subgroupOf U) : Γ := ⟨l.val.val,l.property⟩

lemma inGamma_inj : Function.Injective (inGamma Γ U) := by
  intro x y e
  exact Subtype.ext (Subtype.ext (congrArg (fun t : Γ => t.val) e))

def joinCoset (p : (Γ ⧸ U.subgroupOf Γ) × Γ.subgroupOf U) : Γ :=
  p.1.out * inGamma Γ U p.2

lemma joinClass (p : (Γ ⧸ U.subgroupOf Γ) × Γ.subgroupOf U) :
    (joinCoset Γ U p : Γ ⧸ U.subgroupOf Γ) = p.1 := by
  refine Eq.trans ?_ (QuotientGroup.out_eq' p.1)
  rw [QuotientGroup.eq,joinCoset,mul_inv_rev, mul_assoc,inv_mul_cancel,mul_one]
  exact U.inv_mem p.2.val.property

lemma joinBij : Function.Bijective (joinCoset Γ U) := by
  constructor
  · rintro ⟨x,l⟩ ⟨y,m⟩ e
    have h : x = y := (joinClass Γ U (x,l)).symm.trans
      ((congrArg (fun g : Γ => (g : Γ ⧸ U.subgroupOf Γ)) e).trans (joinClass Γ U (y,m)))
    subst y
    exact Prod.ext rfl (inGamma_inj Γ U (mul_left_cancel e))
  intro a
  let x : Γ ⧸ U.subgroupOf Γ := a
  let b := x.out⁻¹ * a
  have h : b ∈ U.subgroupOf Γ := QuotientGroup.eq.mp (QuotientGroup.out_eq' x)
  let l : Γ.subgroupOf U := ⟨⟨b.val,h⟩,b.property⟩
  refine ⟨(x,l),?_⟩
  change x.out * (x.out⁻¹ * a) = a
  rw [mul_inv_cancel_left]

lemma groupSum (f : Γ → ℂ) (hs : Summable f)
    (hz : ∀ a : Γ, ∑' l : Γ.subgroupOf U, f (a * inGamma Γ U l) = 0) :
    ∑' a, f a = 0 := by
  let e := Equiv.ofBijective (joinCoset Γ U) (joinBij Γ U)
  rw [← e.tsum_eq f]
  have h := e.summable_iff.mpr hs
  refine h.tsum_prod.trans ?_
  change ∑' x : Γ ⧸ U.subgroupOf Γ, ∑' l : Γ.subgroupOf U, f (x.out * inGamma Γ U l) = 0
  simp only [hz,tsum_zero]

lemma tiling [MeasurableSpace U] (μ : Measure U) (D : Set U) (hm : MeasurableSet D)
    (hd : ∀ u : U, ∃! d : D, (u * d.val⁻¹).val ∈ Γ) :
    IsFundamentalDomain (Γ.subgroupOf U) D μ := by
  apply IsFundamentalDomain.mk' hm.nullMeasurableSet
  intro u
  obtain ⟨d,h,hu⟩ := hd u
  let a : Γ.subgroupOf U := ⟨(u * d.val⁻¹)⁻¹,Γ.inv_mem h⟩
  have he : a.val * u = d.val := by simp [a]
  refine ⟨a,show a.val * u ∈ D from he.symm ▸ d.property,?_⟩
  intro b hb
  have h' : (u * (b.val * u)⁻¹).val ∈ Γ := by
    rw [mul_inv_rev, mul_inv_cancel_left]
    exact Γ.inv_mem b.property
  have eq : b.val * u = d.val := congrArg (fun x : D => x.val) (hu ⟨b.val*u,hb⟩ h')
  exact Subtype.ext (mul_right_cancel (eq.trans he.symm))

end Cosets

section Integrals
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {U : Subgroup G} [MeasurableSpace U] [BorelSpace U] (μ : Measure U) [μ.IsHaarMeasure]

def term (y g : G) (u : U) : ℂ := phi r ρ (y * (u.val * g))

omit [T2Space G] in
lemma termInt (hu : IsClosed (U : Set G)) (hk : IsCompact (K : Set G))
    (hp : Continuous (phi r ρ)) (y g : G) :
    Integrable (term r ρ y g) μ := by
  have hc : Continuous (term r ρ y g : U → ℂ) := hp.comp (by fun_prop)
  apply hc.integrable_of_hasCompactSupport
  have ht : IsCompact ((fun x => y⁻¹ * x * g⁻¹) '' (K : Set G)) := hk.image (by fun_prop)
  apply HasCompactSupport.of_support_subset_isCompact
    (hu.isClosedEmbedding_subtypeVal.isCompact_preimage ht)
  intro u h
  have he : y * (u.val*g) ∈ K := by
    by_contra e
    exact h (phi_out r ρ e)
  exact ⟨_,he,by simp⟩

omit [T2Space G] in
lemma termZero [Finite F] (hu : IsClosed (U : Set G)) (hk : IsCompact (K : Set G))
    (hp : Continuous (phi r ρ)) (y g : G) (N : Subgroup F)
    (hn : ∀ v, (∀ a ∈ N, ρ a v = v) → v = 0)
    (hh : ∀ a ∈ N, ∃ k : K, r k = a ∧ y⁻¹ * k.val * y ∈ U) :
    ∫ u : U, term r ρ y g u ∂μ = 0 := by
  classical
  let _ : Fintype N := Fintype.ofFinite _
  choose k h1 h2 using fun a : N => hh a.val a.property
  let m : N → U := fun a => ⟨y⁻¹ * (k a).val * y,h2 a⟩
  let f := (term r ρ y g : U → ℂ)
  have h (u : U) : ∑ a, f (m a * u) = 0 := by
    have he (a : N) : f (m a * u) = phi r ρ ((k a).val * (y * (u.val * g))) := by
      unfold f term
      congr 1
      rw [Subgroup.coe_mul]
      change y * (y⁻¹ * (k a).val * y * u.val * g) = _
      simp [mul_assoc]
    simp_rw [he]
    exact sumKill r ρ N hn k h1 _
  have hi : Integrable f μ := termInt r ρ μ hu hk hp y g
  have e : ∫ u, ∑ a, f (m a * u) ∂μ = 0 := by simp only [h,integral_zero]
  rw [integral_finsetSum _ (fun a _ => hi.comp_mul_left (m a))] at e
  simp only [integral_mul_left_eq_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

lemma unfoldSeries [DiscreteTopology Γ] (hc : IsClosed (Γ : Set G)) (hu : IsClosed (U : Set G))
    (hk : IsCompact (K : Set G)) (hp : Continuous (phi r ρ))
    {D : Set U} (hD : IsCompact D) (g : G) :
    let f := fun a : Γ => ∫ u in D, term r ρ a.val g u ∂μ
    Summable f ∧ (∫ u in D, series r ρ Γ (u.val * g) ∂μ) = ∑' a, f a := by
  classical
  let f := fun a : Γ => ∫ u in D, term r ρ a.val g u ∂μ
  let C := (fun u : U => u.val * g) '' D
  obtain ⟨S,hs⟩ := finiteSet hc hk C (hD.image (by fun_prop))
  have hz (a : Γ) (ha : a ∉ S) (u : U) (h : u ∈ D) : term r ρ a.val g u = 0 :=
    phi_out r ρ (hs _ ha _ ⟨u,h,rfl⟩)
  have z (a : Γ) (ha : a ∉ S) : f a = 0 := by
    exact (setIntegral_congr_fun hD.measurableSet (g:=fun _ => (0 : ℂ)) (μ:=μ)
      (fun u h => hz a ha u h)).trans (integral_zero _ _)
  refine ⟨summable_of_ne_finset_zero z,?_⟩
  have e (u : U) (h : u ∈ D) : series r ρ Γ (u.val * g) = ∑ a ∈ S, term r ρ a.val g u :=
    tsum_eq_sum (fun a ha => hz a ha u h)
  refine (setIntegral_congr_fun hD.measurableSet (g:=fun u => ∑ a ∈ S, term r ρ a.val g u)
    (μ:=μ) e).trans ?_
  rw [integral_finsetSum S (fun a _ => (termInt r ρ μ hu hk hp a.val g).integrableOn)]
  exact (tsum_eq_sum z).symm

lemma vanish [Finite F] [SecondCountableTopology G] [DiscreteTopology Γ]
    (hc : IsClosed (Γ : Set G)) (hu : IsClosed (U : Set G))
    (hk : IsCompact (K : Set G)) (hp : Continuous (phi r ρ))
    {D : Set U} (hD : IsCompact D) (hd : ∀ u : U, ∃! d : D, (u*d.val⁻¹).val ∈ Γ)
    {𝒩 : Set (Subgroup F)} (hN : ∀ N ∈ 𝒩, ∀ v, (∀ a ∈ N, ρ a v = v) → v = 0)
    (hh : ∀ y : G, ∃ N ∈ 𝒩, ∀ a ∈ N, ∃ k : K, r k = a ∧ y⁻¹*k.val*y ∈ U) (g : G) :
    (∫ u in D, series r ρ Γ (u.val * g) ∂μ) = 0 := by
  have _ : Countable Γ := countable_of_Lindelof_of_discrete
  have _ : Countable (Γ.subgroupOf U) := (inGamma_inj Γ U).countable
  obtain ⟨hs,he⟩ := unfoldSeries r ρ μ hc hu hk hp hD g
  refine he.trans (groupSum Γ U _ hs ?_)
  intro a
  obtain ⟨N,hn,h⟩ := hh a.val
  have fd := tiling Γ U μ D hD.measurableSet hd
  have eq := fd.integral_eq_tsum'' (term r ρ a.val g) (termInt r ρ μ hu hk hp a.val g)
  refine Eq.trans ?_ (eq.symm.trans (termZero r ρ μ hu hk hp _ g N (hN _ hn) h))
  apply tsum_congr
  intro l
  apply setIntegral_congr_fun hD.measurableSet
  intro u _
  change phi r ρ (a.val * l.val.val * (u.val*g)) =
    phi r ρ (a.val * (l.val.val * u.val * g))
  rw [mul_assoc,mul_assoc]

end Integrals
end
end U05Depth

open U05Depth MeasureTheory

theorem Conjectures.Liuxiv.DepthZeroPoincare : (∀ (G F V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [Group F] [Finite F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Γ K : Subgroup G) [DiscreteTopology Γ] (r : K →* F)
    (ρ : F →* (V ≃ₗ[ℂ] V)) (𝒩 : Set (Subgroup F)),
    IsClosed (Γ : Set G) → IsCompact (K : Set G) → IsOpen (K : Set G) →
    Function.Surjective r → IsOpen (r.ker : Set K) →
    (∀ N ∈ 𝒩, ∀ v : V, (∀ a ∈ N, ρ a v = v) → v = 0) →
    let φ : G → ℂ := fun g => @dite ℂ (g ∈ K) (Classical.propDecidable _)
      (fun h => LinearMap.trace ℂ V (ρ (r ⟨g,h⟩)).toLinearMap) (fun _ => 0)
    let P := fun g : G => ∑' γ : Γ, φ (γ.val * g)
    ∀ W : Submodule ℂ V,
    (∀ v, v ∈ W ↔ ∀ k : K, k.val ∈ Γ → ρ (r k) v = v) →
    (∀ g, {γ : Γ | γ.val * g ∈ K}.Finite) ∧
    (∀ (γ : Γ) (g : G) (k : K), r k = 1 → P (γ.val * g * k.val) = P g) ∧
    IsLocallyConstant P ∧
    P 1 = (Nat.card ↥(Γ ⊓ K) : ℂ) * Module.finrank ℂ W ∧
    ((∃ g, P g ≠ 0) ↔ W ≠ ⊥) ∧
    ∀ (U : Subgroup G) [MeasurableSpace U] [BorelSpace U]
      (μ : MeasureTheory.Measure U) [MeasureTheory.Measure.IsHaarMeasure μ] (D : Set U),
      IsClosed (U : Set G) → IsCompact D → IsOpen D →
      (∀ u : U, ∃! d : D, (u * d.val⁻¹).val ∈ Γ) →
      (∀ y : G, ∃ N ∈ 𝒩, ∀ a ∈ N, ∃ k : K, r k = a ∧ y⁻¹ * k.val * y ∈ U) →
      ∀ g : G, MeasureTheory.IntegrableOn (fun u : U => P (u.val * g)) D μ ∧
        MeasureTheory.integral (μ.restrict D) (fun u : U => P (u.val * g)) = 0) := by
  intro G F V _ _ _ _ _ _ _ _ _ _ _ Γ K _ r ρ 𝒩 hc hk ho _ hr hN φ P W hw
  have _ : Finite ↥(Γ ⊓ K) := finiteInt hc hk
  have hl : IsLocallyConstant (series r ρ Γ) := loc r ho hr (level r ρ)
  have hp : IsLocallyConstant (phi r ρ) := loc r ho hr (phi_move r ρ)
  obtain ⟨ht,hn⟩ := nonzero (Γ:=Γ) r ρ W hw
  refine ⟨singleSet hc hk,?_,hl,ht,hn,?_⟩
  · intro γ g k h
    exact (level r ρ _ k h).trans (period r ρ γ g)
  intro U _ _ μ _ D hu hD _ hd hh g
  have h : Continuous (fun u : U => series r ρ Γ (u.val*g)) := hl.continuous.comp (by fun_prop)
  exact ⟨h.continuousOn.integrableOn_compact hD,vanish r ρ μ hc hu hk hp.continuous hD hd hN hh g⟩
