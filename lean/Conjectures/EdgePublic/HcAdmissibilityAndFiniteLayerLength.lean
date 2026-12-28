import Mathlib

section
namespace HC6S
theorem cyclic {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (r : Representation ℂ G W) (hr : r.IsIrreducible) (v : W) (hv : v≠0) :
    Submodule.span ℂ (Set.range fun g:G => r g v)=⊤ := by
  let S := Submodule.span ℂ (Set.range fun g:G => r g v)
  have h (g : G) : S ≤ S.comap (r g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span (s := Set.range fun g:G => r g v) ⟨g*a,by simp⟩
  let T : Subrepresentation r := ⟨S,fun g _ hv => h g hv⟩
  rcases eq_bot_or_eq_top T with he|he
  · have hm : v ∈ T := Submodule.subset_span (s := Set.range fun g:G => r g v) ⟨1,by simp⟩
    rw [he] at hm
    exact (hv hm).elim
  · exact congrArg Subrepresentation.toSubmodule he

end HC6S

namespace HC6S
open Polynomial Cardinal
-- Noncommutative variant of Mathlib's Transcendental.linearIndependent_sub_inv.
-- Products of the linear factors are formed before evaluation in D.
private theorem resolvents {D : Type} [DivisionRing D] [Algebra ℂ D]
    {x : D} (hx : Transcendental ℂ x) :
    LinearIndependent ℂ (fun a : ℂ => (x-algebraMap ℂ D a)⁻¹) := by
  classical
  have h := transcendental_iff.mp hx
  have hn (a : ℂ) : x-algebraMap ℂ D a ≠ 0 :=
    fun he => X_sub_C_ne_zero a (h (X-C a) (by simpa using he))
  refine linearIndependent_iff'.mpr ?_
  intro s m hm i hi
  let P := fun t : Finset ℂ => ∏ a ∈ t, (X - C a)
  have cancel (a : ℂ) (ha : a∈s) :
      aeval x (P s) * (x-algebraMap ℂ D a)⁻¹ = aeval x (P (s.erase a)) := by
    have hP : P s = P (s.erase a) * (X-C a) := (s.prod_erase_mul _ ha).symm
    rw [hP,aeval_mul,map_sub,aeval_X,aeval_C,mul_inv_cancel_right₀ (hn a)]
  have hz : (∑ a ∈ s, C (m a) * P (s.erase a)) = 0 := by
    apply h
    rw [map_sum,← mul_zero (aeval x (P s)),←hm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [aeval_mul,aeval_C,mul_smul_comm,cancel a ha,Algebra.smul_def]
  have hi' := congrArg (aeval i) hz
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hi] at hi'
  · rw [map_mul, aeval_C,Algebra.algebraMap_self_apply] at hi'
    apply (mul_eq_zero.mp hi').resolve_right
    simp only [P,map_prod,map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply]
    exact Finset.prod_ne_zero_iff.mpr fun a ha =>
      sub_ne_zero.mpr (Finset.ne_of_mem_erase ha).symm
  · intro j _ hj
    rw [map_mul]
    have hz' : aeval i (P (s.erase j)) = 0 := by
      simp only [P,map_prod,map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm,hi⟩) (sub_self i)
    rw [hz',mul_zero]

private theorem scalars (D : Type) [DivisionRing D] [Algebra ℂ D]
    (hc : Module.rank ℂ D ≤ ℵ₀) : Function.Surjective (algebraMap ℂ D) := by
  have : Algebra.IsIntegral ℂ D := by
    constructor
    intro x
    apply IsAlgebraic.isIntegral
    by_contra h
    have ht : Transcendental ℂ x := h
    have hr := (resolvents ht).cardinal_le_rank.trans hc
    rw [mk_complex] at hr
    exact aleph0_lt_continuum.not_ge hr
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2


open scoped MonoidAlgebra
open Representation

private theorem small {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [AddCommGroup W] [Module ℂ W] (r : Representation ℂ G W)
    (hr : r.IsIrreducible) (ho : ∀ w, IsOpen {g : G | r g w=w}) (v : W) (hv : v≠0) :
    Module.rank ℂ W ≤ ℵ₀ := by
  let f := fun g : G => r g v
  have hc : (Set.range f).Countable := by
    obtain ⟨s,hs,hd⟩ := TopologicalSpace.exists_countable_dense G
    apply (hs.image f).mono
    rintro _ ⟨g,rfl⟩
    have hop : IsOpen {a : G | r (g⁻¹*a) v=v} :=
      (ho v).preimage (continuous_const.mul continuous_id)
    obtain ⟨a,ha,he⟩ := hd.exists_mem_open hop ⟨g,by simp⟩
    change r (g⁻¹*a) v = v at he
    refine ⟨a,ha,?_⟩
    simpa only [f, ← mul_apply_eq_comp, ← map_mul,mul_inv_cancel_left] using congrArg (r g) he
  have hs := rank_span_le (R := ℂ) (Set.range f)
  rw [cyclic r hr v hv,rank_top] at hs
  exact hs.trans (mk_le_aleph0_iff.mpr hc)

private theorem scalar {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W] (r : Representation ℂ G W)
    (hr : r.IsIrreducible) (v : W) (hv : v≠0) (hc : Module.rank ℂ W ≤ ℵ₀)
    (T : Module.End ℂ W) (hT : ∀ g, T*r g=r g*T) : ∃ a : ℂ, T=a • LinearMap.id := by
  let L : IntertwiningMap r r →ₗ[ℂ] W :=
    { toFun := fun A => A v
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective L := by
    intro A B he
    apply IntertwiningMap.ext
    apply LinearMap.ext_on_range (cyclic r hr v hv)
    intro g
    change A (r g v) = B (r g v)
    rw [A.isIntertwining,B.isIntertwining]
    exact congrArg (r g) he
  let e := IntertwiningMap.equivAlgEnd r
  have hd : Module.rank ℂ (Module.End ℂ[G] r.asModule) ≤ ℵ₀ :=
    e.toLinearEquiv.rank_eq.symm.le.trans ((L.rank_le_of_injective hi).trans hc)
  let A : IntertwiningMap r r := ⟨T,hT⟩
  obtain ⟨a,ha⟩ := scalars _ hd (e A)
  have he : A = algebraMap ℂ (IntertwiningMap r r) a :=
    e.injective (ha.symm.trans (e.commutes a).symm)
  exact ⟨a,congrArg IntertwiningMap.toLinearMap he⟩

end HC6S

open scoped Classical in
private theorem hc6p0 : ((∀ (G W : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
      [AddCommGroup W] [Module ℂ W] (r : Representation ℂ G W),
      r.IsIrreducible → (∀ w, IsOpen {g : G | r g w=w}) →
      Module.rank ℂ W≤Cardinal.aleph0 ∧
      (∀ T : Module.End ℂ W, (∀ g, T*r g=r g*T) → ∃ a : ℂ, T=a • LinearMap.id) ∧
      ∀ z ∈ Subgroup.center G, ∃ a : ℂ, r z=a • LinearMap.id)) := by
  classical
  intro G W _ _ _ _ _ _ r hr ho
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) r.asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  have hc := HC6S.small r hr ho v hv
  have h := HC6S.scalar r hr v hv hc
  refine ⟨hc,h,?_⟩
  intro z hz
  apply h
  intro g
  rw [← map_mul,← map_mul, (Subgroup.mem_center_iff.mp hz) g]
end

section
set_option maxHeartbeats 900000 in
open scoped Classical in
private theorem hc6p1 : ((∀ (G W T : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [SecondCountableTopology G] [AddCommGroup W] [Module ℂ W] [Fintype T]
      (r : Representation ℂ G W) (N : T → Subgroup G)
      (good : Set (Subgroup G)) (av : Subgroup G → Module.End ℂ W),
      r.IsIrreducible → (∀ w, IsOpen {g : G | r g w=w}) →
      (∀ U : Subgroup G, IsOpen (U:Set G) → IsCompact (U:Set G) → U ∈ good) →
      (∀ A ∈ good, LinearMap.range (av A)=(Representation.invariants (r.comp A.subtype)) ∧
        (∀ u ∈ A, av A*r u=av A) ∧
        ∀ L : Module.End ℂ W, (∀ u ∈ A, L*r u=L) → L*av A=L) →
      (∀ t (S : Finset G), (∀ g ∈ S, g ∈ N t) →
        ∃ A ∈ good, A≤N t ∧ ∀ g ∈ S, g ∈ A) →
      (∀ t, Submodule.span ℂ {x : W | ∃ u ∈ N t, ∃ w, x=r u w-w}=⊤) →
      (∃ v : W, v≠0 ∧ ∃ S : Finset W,
        ∀ U : Subgroup G, IsOpen (U:Set G) → IsCompact (U:Set G) →
        ∀ A : T → Subgroup G, (∀ t, A t ∈ good ∧ A t≤N t) →
        ∃ C : Set G, IsCompact C ∧ ∀ g : G,
          (¬∃ z ∈ Subgroup.center G, ∃ c ∈ C, g=z*c) →
          ∃ t a w, w ∈ S ∧ av U (r g v)=av U (r a w) ∧
            ∀ u ∈ A t, a*u*a⁻¹ ∈ U) →
      (∀ U : Subgroup G, IsOpen (U:Set G) → IsCompact (U:Set G) →
        FiniteDimensional ℂ (Representation.invariants (r.comp U.subtype))) ∧
      ∀ S : Finset W, ∃ A : T → Subgroup G, (∀ t, A t ∈ good ∧ A t≤N t) ∧
        ∀ t, ∀ w ∈ S, av (A t) w=0)) := by
  classical
  intro G W T _ _ _ _ _ _ _ r N good av hr ho hg hav hfin hspan hred
  have kill (t:T) (w:W) :
      ∃ S : Finset G,(∀ g ∈ S,g ∈ N t) ∧ ∀ A ∈ good,(∀ g ∈ S,g ∈ A) → av A w=0 := by
    have hw : w ∈ Submodule.span ℂ {x : W | ∃ u ∈ N t, ∃ z, x=r u z-z} := by
      rw [hspan];trivial
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,hg,z,rfl⟩ := hx
      refine ⟨{g},by simpa,?_⟩
      intro A hA h
      have he := (hav A hA).2.1 _ (h g (Finset.mem_singleton_self _))
      rw [map_sub,←mul_apply_eq_comp,he,sub_self]
    | zero => exact ⟨∅,by simp,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨S,hS,hs⟩ := hx
      obtain ⟨T',hT,ht⟩ := hy
      refine ⟨S ∪ T',?_,?_⟩
      · intro g h
        exact (Finset.mem_union.mp h).elim (hS g) (hT g)
      · intro A hA ha
        rw [map_add,hs A hA (fun g h => ha g (Finset.mem_union_left _ h)),
            ht A hA (fun g h => ha g (Finset.mem_union_right _ h)),add_zero]
    | smul a x _ hx =>
      obtain ⟨S,hS,hs⟩ := hx
      exact ⟨S,hS,fun A hA ha => by rw [map_smul,hs A hA ha,smul_zero]⟩
  have all (S:Finset W) : ∃ A : T → Subgroup G, (∀ t, A t ∈ good ∧ A t≤N t) ∧
      ∀ t, ∀ w ∈ S, av (A t) w=0 := by
    have ex (t:T) : ∃ A ∈ good,A ≤ N t ∧ ∀ w ∈ S,av A w=0 := by
      choose B hB using kill t
      obtain ⟨A,hA,ha,hh⟩ := hfin t (S.biUnion B) (by
        intro g h
        obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp h
        exact (hB w).1 g hw)
      exact ⟨A,hA,ha,fun w hw => (hB w).2 A hA
        (fun g h => hh g (Finset.mem_biUnion.mpr ⟨w,hw,h⟩))⟩
    choose A h using ex
    exact ⟨A,fun t => ⟨(h t).1,(h t).2.1⟩,fun t => (h t).2.2⟩
  refine ⟨?_,all⟩
  intro U hU hUc
  obtain ⟨v,hv,S,hS⟩ := hred
  obtain ⟨A,hA,hkill⟩ := all S
  obtain ⟨C,hC,hout⟩ := hS U hU hUc A hA
  have hu := hav U (hg U hU hUc)
  let V := fun c:G => {g:G | r (c⁻¹*g) v=v}
  have hvop (c:G) : IsOpen (V c) :=
    (ho v).preimage (continuous_const.mul continuous_id)
  obtain ⟨D,hD⟩ := hC.elim_finite_subcover V hvop (by
    intro g _
    refine Set.mem_iUnion.mpr ⟨g,?_⟩
    change r (g⁻¹*g) v=v
    simp)
  let Y := (fun c:G => av U (r c v)) '' (↑D:Set G)
  let P := Submodule.span ℂ Y
  have hy (g:G) : av U (r g v) ∈ P := by
    by_cases ht : ∃ z ∈ Subgroup.center G, ∃ c ∈ C, g=z*c
    · obtain ⟨z,hz,c,hc,rfl⟩ := ht
      obtain ⟨a,ha⟩ := (hc6p0 G W r hr ho).2.2 z hz
      obtain ⟨d,hd,h⟩ := Set.mem_iUnion₂.mp (hD hc)
      change r (d⁻¹*c) v=v at h
      have hcv : r c v=r d v := by
        calc
          _ = r (d*(d⁻¹*c)) v := by rw [mul_inv_cancel_left]
          _ = _ := by rw [map_mul,mul_apply_eq_comp,h]
      rw [map_mul,mul_apply_eq_comp,ha,LinearMap.smul_apply,LinearMap.id_apply,hcv,map_smul]
      exact P.smul_mem _ (Submodule.subset_span ⟨d,hd,rfl⟩)
    · obtain ⟨t,a,w,hw,he,hconj⟩ := hout g ht
      have hv' : av U*r a*av (A t)=av U*r a := by
        refine (hav _ (hA t).1).2.2 _ ?_
        intro u h
        calc
          _ = av U*r (a*u*a⁻¹)*r a := by rw [mul_assoc,←map_mul,mul_assoc,←map_mul,inv_mul_cancel_right]
          _ = _ := by rw [hu.2.1 _ (hconj u h)]
      rw [he,←mul_apply_eq_comp,←hv',mul_apply_eq_comp,hkill _ _ hw,map_zero]
      exact P.zero_mem
  have sub : LinearMap.range (av U) ≤ P := by
    rw [←Submodule.map_top,←HC6S.cyclic r hr v hv,Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact hy g
  have : FiniteDimensional ℂ P := Module.Finite.span_of_finite ℂ (D.finite_toSet.image _)
  rw [←hu.1]
  exact FiniteDimensional.of_injective _ (Submodule.inclusion_injective sub)
end

section
open scoped Classical in
private theorem hc6p2 : ((∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X],
      (∀ x : X, IsOpenMap (fun g : G => g • x)) →
      ∀ x : X, IsClosed (MulAction.orbit G x) ∧ IsCompact (MulAction.orbit G x) ∧
      ∀ U : Subgroup G, IsOpen (U:Set G) → ∃ S : Finset G,
        ∀ g : G, ∃ p : MulAction.stabilizer G x, ∃ c ∈ S, ∃ u : U,
          g=p.val*c*u.val)) := by
  classical
  intro G X _ _ _ _ _ _ _ ho x
  have hc : IsClosed (MulAction.orbit G x) := by
    rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨MulAction.orbit G y,?_,(ho y).isOpen_range,MulAction.mem_orbit_self _⟩
    intro z hz hzx
    exact hy (MulAction.orbit_eq_iff.mp
      ((MulAction.orbit_eq_iff.mpr hz).symm.trans (MulAction.orbit_eq_iff.mpr hzx)))
  refine ⟨hc,hc.isCompact,fun U hU => ?_⟩
  let W (c : G) := (fun u : G => u • (c⁻¹ • x)) '' (U : Set G)
  have hw : MulAction.orbit G x ⊆ ⋃ c, W c := by
    rintro _ ⟨g,rfl⟩
    exact Set.mem_iUnion.mpr ⟨g⁻¹,1,U.one_mem,by simp⟩
  obtain ⟨S,hS⟩ := hc.isCompact.elim_finite_subcover W (fun c => ho (c⁻¹ • x) _ hU) hw
  refine ⟨S,fun g => ?_⟩
  obtain ⟨c,hc',u,hu,he⟩ := Set.mem_iUnion₂.mp (hS (show g⁻¹ • x ∈ MulAction.orbit G x from
    ⟨g⁻¹,rfl⟩))
  have hp : g*u*c⁻¹ ∈ MulAction.stabilizer G x := by
    change (g*u*c⁻¹) • x = x
    change u • (c⁻¹ • x) = g⁻¹ • x at he
    rw [mul_smul,mul_smul,he,smul_inv_smul]
  refine ⟨⟨_,hp⟩,c,hc',⟨u⁻¹,U.inv_mem hu⟩,?_⟩
  change g = g*u*c⁻¹*c*u⁻¹
  group
end

section
open scoped Classical in
private theorem hc6p3 : ((∀ (G M W : Type) [Group G] [Group M] [TopologicalSpace G]
      [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W]
      (r : Representation ℂ G W) (P N : Subgroup G) (pr : P →* M),
      r.IsIrreducible → (∀ w, IsOpen {g : G | r g w=w}) →
      (∀ U : Subgroup G, IsOpen (U:Set G) → ∃ S : Finset G,
        ∀ g : G, ∃ p : P, ∃ c ∈ S, ∃ u : U, g=p.val*c*u.val) →
      let J := Representation.Coinvariants (r.comp N.subtype)
      let q := Representation.Coinvariants.mk (r.comp N.subtype)
      ∀ t : Representation ℂ M J,
      (∀ p : P, ∀ w, q (r p.val w)=t (pr p) (q w)) →
      Module.Finite (MonoidAlgebra ℂ M) t.asModule ∧
      (Nontrivial J → ∃ S : Submodule (MonoidAlgebra ℂ M) t.asModule,
        IsSimpleModule (MonoidAlgebra ℂ M) (t.asModule ⧸ S)))) := by
  classical
  intro G M W _ _ _ _ _ _ r P N pr hr ho hcov J q t he
  obtain ⟨v,hv⟩ : ∃ v : W, Submodule.span ℂ (Set.range fun g:G => r g v)=⊤ := by
    by_cases hh : ∃ v:W,v≠0
    · obtain ⟨v,hv⟩ := hh
      exact ⟨v,HC6S.cyclic r hr v hv⟩
    · refine ⟨0,eq_top_iff.mpr fun w _ => ?_⟩
      rw [show w=0 from by by_contra hn;exact hh ⟨w,hn⟩]
      exact Submodule.zero_mem _
  let U : Subgroup G :=
    { carrier := {g | r g v=v}
      one_mem' := by simp
      mul_mem' := by
        intro g h hg hh
        change r g v=v at hg
        change r h v=v at hh
        change r (g*h) v=v
        simp [hh,hg]
      inv_mem' := by
        intro g hg
        change r g v=v at hg
        change r g⁻¹ v=v
        calc
          _ = r g⁻¹ (r g v) := by rw [hg]
          _ = v := by simp [← mul_apply_eq_comp,←map_mul] }
  obtain ⟨S,hS⟩ := hcov U (ho v)
  let f := fun g:G => t.asModuleEquiv.symm (q (r g v))
  let D := Submodule.span (MonoidAlgebra ℂ M) (f '' (↑S:Set G))
  have hD (w:W) : t.asModuleEquiv.symm (q w) ∈ D := by
    have hw : w ∈ Submodule.span ℂ (Set.range fun g:G => r g v) := by rw [hv];trivial
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      obtain ⟨p,c,hc,u,rfl⟩ := hS g
      have hu : r u.val v=v := u.property
      dsimp only
      rw [map_mul,mul_apply_eq_comp,hu,map_mul,mul_apply_eq_comp,he,
        Representation.asModuleEquiv_symm_map_rho]
      exact D.smul_mem _ (Submodule.subset_span ⟨c,hc,rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,map_add];exact D.add_mem hx hy
    | smul a x _ hx =>
      rw [map_smul,Representation.asModuleEquiv_symm_map_smul]
      exact D.smul_mem _ hx
  have ht : D=⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨w,hw⟩ := Representation.Coinvariants.mk_surjective (r.comp N.subtype) (t.asModuleEquiv y)
    have hq : q w=t.asModuleEquiv y := hw
    simpa [hq] using hD w
  have hf : Module.Finite (MonoidAlgebra ℂ M) t.asModule := by
    constructor
    rw [← ht]
    exact Submodule.fg_span (S.finite_toSet.image f)
  refine ⟨hf,fun hn => ?_⟩
  have : Nontrivial t.asModule := t.asModuleEquiv.surjective.nontrivial
  obtain ⟨s,hs,_⟩ := (eq_top_or_exists_le_coatom
    (⊥ : Submodule (MonoidAlgebra ℂ M) t.asModule)).resolve_left bot_ne_top
  exact ⟨s,isSimpleModule_iff_isCoatom.mpr hs⟩
end

section
open scoped Classical in
private theorem hc6p4 : ((∀ (G M W V : Type) [Group G] [Group M]
      [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [TopologicalSpace M] [IsTopologicalGroup M]
      [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
      (r : Representation ℂ G W) (t : Representation ℂ M V)
      (P : Subgroup G) (pr : P →* M) (L : W →ₗ[ℂ] V),
      r.IsIrreducible → L≠0 → IsClosed (P:Set G) →
      Continuous pr → IsOpenMap pr →
      (∀ p : P, ∀ w, L (r p.val w)=t (pr p) (L w)) →
      (∀ U : Subgroup G, IsOpen (U:Set G) → ∃ S : Finset G,
        ∀ g : G, ∃ p : P, ∃ c ∈ S, ∃ u : U, g=p.val*c*u.val) →
      (∀ J : Subgroup M, IsOpen (J:Set M) → IsCompact (J:Set M) →
        FiniteDimensional ℂ (Representation.invariants (t.comp J.subtype))) →
      (∃ T : W →ₗ[ℂ] (G → V), Function.Injective T ∧
        ∀ w g, T w g=L (r g w)) ∧
      ∀ U : Subgroup G, IsOpen (U:Set G) → IsCompact (U:Set G) →
      let ind : Submodule ℂ (G → V) := ⨅ p : P, ⨅ g : G, LinearMap.ker
        ((LinearMap.proj (p.val*g))-(t (pr p)).comp (LinearMap.proj g : (G → V) →ₗ[ℂ] V) : (G → V) →ₗ[ℂ] V)
      let fix : Submodule ℂ (G → V) := ⨅ u : U, ⨅ g : G, LinearMap.ker
        ((LinearMap.proj (g*u.val) : (G → V) →ₗ[ℂ] V)-(LinearMap.proj g : (G → V) →ₗ[ℂ] V))
      FiniteDimensional ℂ (↥(ind ⊓ fix)) ∧
      FiniteDimensional ℂ (Representation.invariants (r.comp U.subtype)))) := by
  classical
  intro G M W V _ _ _ _ _ _ _ _ _ _ _ r t P pr L hr hL hP hpr opr hcov hfin had
  let T : W →ₗ[ℂ] (G → V) := LinearMap.pi fun g => L.comp (r g)
  have hT (w : W) (g : G) : T w g = L (r g w) := rfl
  have ht : Function.Injective T := by
    have hs (g : G) (w : W) (hw : w ∈ LinearMap.ker T) : r g w ∈ LinearMap.ker T := by
      change T w = 0 at hw
      apply LinearMap.mem_ker.mpr
      funext a
      have h := congrFun hw (a*g)
      rw [hT,map_mul] at h
      exact h
    let N : Subrepresentation r := ⟨LinearMap.ker T,hs⟩
    rcases IsSimpleOrder.eq_bot_or_eq_top N with h|h
    · exact LinearMap.ker_eq_bot.mp (congrArg Subrepresentation.toSubmodule h)
    exfalso
    apply hL
    apply LinearMap.ext
    intro w
    have hw : w ∈ N := by rw [h]; exact Submodule.mem_top
    change T w = 0 at hw
    have h1 := congrFun hw 1
    rw [hT,map_one,one_apply_eq_self] at h1
    exact h1
  refine ⟨⟨T,ht,hT⟩,?_⟩
  intro U ho hc ind fix
  let H := ind ⊓ fix
  have hi (f : G → V) : f ∈ ind ↔ ∀ (p : P) (g : G), f (p.val*g) = t (pr p) (f g) := by
    simp only [ind,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
      LinearMap.proj_apply,LinearMap.comp_apply,sub_eq_zero]
  have hf (f : G → V) : f ∈ fix ↔ ∀ (u : U) (g : G), f (g*u.val) = f g := by
    simp only [fix,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
      LinearMap.proj_apply,sub_eq_zero]
  let D (c : G) := U.comap ((MulAut.conj c).symm.toMonoidHom.comp P.subtype)
  let J (c : G) := (D c).map pr
  let Y (c : G) := Representation.invariants (t.comp (J c).subtype)
  have hfd (c : G) : FiniteDimensional ℂ (Y c) := by
    have he : Topology.IsClosedEmbedding (fun p : P => c⁻¹*p.val*c) :=
      (Homeomorph.mulRight c).isClosedEmbedding.comp
        ((Homeomorph.mulLeft c⁻¹).isClosedEmbedding.comp hP.isClosedEmbedding_subtypeVal)
    have hd : IsOpen (D c : Set P) := ho.preimage he.continuous
    have hdc : IsCompact (D c : Set P) := he.isCompact_preimage hc
    exact had (J c) (opr _ hd) (hdc.image hpr)
  have hy (c : G) (f : H) : f.val c ∈ Y c := by
    intro m
    obtain ⟨p,hp,hpm⟩ := m.property
    change t m.val (f.val c) = f.val c
    rw [← hpm,← (hi f.val).mp f.property.1 p c]
    let u : U := ⟨c⁻¹*p.val*c,hp⟩
    have he : p.val*c = c*u.val := by
      change p.val*c = c*(c⁻¹*p.val*c)
      group
    rw [he,(hf f.val).mp f.property.2 u c]
  obtain ⟨S,hS⟩ := hfin U ho
  let A : H →ₗ[ℂ] (∀ c : S, Y c.val) := LinearMap.pi fun c =>
    ((LinearMap.proj c.val).comp H.subtype).codRestrict (Y c.val) (hy c.val)
  have ha : Function.Injective A := by
    intro f g he
    apply Subtype.ext
    funext a
    obtain ⟨p,c,hc,u,rfl⟩ := hS a
    have hec : f.val c = g.val c := congrArg Subtype.val (congrFun he ⟨c,hc⟩)
    rw [(hf f.val).mp f.property.2 u,(hf g.val).mp g.property.2 u,
      (hi f.val).mp f.property.1 p,(hi g.val).mp g.property.1 p,hec]
  have hdim : FiniteDimensional ℂ H := by
    let : ∀ c : S, FiniteDimensional ℂ (Y c.val) := fun c => hfd c.val
    exact Module.Finite.of_injective A ha
  refine ⟨hdim,?_⟩
  let R := Representation.invariants (r.comp U.subtype)
  have hm (w : R) : T w.val ∈ H := by
    refine ⟨(hi _).mpr (fun p g => ?_),(hf _).mpr (fun u g => ?_)⟩
    · rw [hT,hT,map_mul,mul_apply_eq_comp,hcov]
    have hw : r u.val w.val = w.val := w.property u
    rw [hT,hT,map_mul,mul_apply_eq_comp,hw]
  let B := (T.comp R.subtype).codRestrict H hm
  exact Module.Finite.of_injective B (fun _ _ h => Subtype.ext (ht (congrArg Subtype.val h)))
end

section
open scoped Classical in
private theorem hc6p5 : ((∀ (R W B : Type) [Ring R] [Algebra ℂ R]
      [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
      [Nonempty B] (e : B → R),
      (∀ b, e b*e b=e b) →
      (∀ b c, ∃ d, e d*e b=e b ∧ e d*e c=e c) →
      (∀ w : W, ∃ b, e b • w=w) →
      IsFiniteLength R W →
      (∀ (S T : Submodule R W), T≤S →
        IsSimpleModule R (S ⧸ T.submoduleOf S) → ∀ b,
        FiniteDimensional ℂ (LinearMap.ker
          ((Algebra.lsmul ℂ ℂ (S ⧸ T.submoduleOf S)) (e b)-1))) →
      Module.Finite R W ∧ (∃ b, Submodule.span R {w : W | e b • w=w}=⊤) ∧
      ∀ b, FiniteDimensional ℂ
        (LinearMap.ker ((Algebra.lsmul ℂ ℂ W) (e b)-1)))) := by
  classical
  intro R W B _ _ _ _ _ _ _ e _he hd hw hf hq
  have hN := (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).1
  have hfin : Module.Finite R W := inferInstance
  refine ⟨hfin,?_,?_⟩
  · have hfix : ∀ L : Finset W, ∃ b, ∀ w ∈ L, e b • w = w := by
      intro L
      induction L using Finset.induction_on with
      | empty => exact ⟨Classical.arbitrary B, by simp⟩
      | @insert w L _ ih =>
        obtain ⟨b,hb⟩ := ih
        obtain ⟨c,hc⟩ := hw w
        obtain ⟨d,hdb,hdc⟩ := hd b c
        refine ⟨d,?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · calc
            _ = e d • (e c • z) := by rw [hc]
            _ = z := by rw [← mul_smul,hdc,hc]
        · calc
            _ = e d • (e b • z) := by rw [hb z hz]
            _ = z := by rw [← mul_smul,hdb,hb z hz]
    obtain ⟨L,hL⟩ := Module.finite_def.mp hfin
    obtain ⟨b,hb⟩ := hfix L
    exact ⟨b,eq_top_iff.mpr (hL ▸ Submodule.span_mono (show (L:Set W) ⊆
      {w : W | e b • w=w} from fun w h => hb w h))⟩
  intro b
  let V : Submodule ℂ W := LinearMap.ker ((Algebra.lsmul ℂ ℂ W) (e b) - 1)
  let K : Submodule R W → Submodule ℂ V :=
    fun S => (S.restrictScalars ℂ).comap V.subtype
  obtain ⟨s,hs,ht⟩ := isFiniteLength_iff_exists_compositionSeries.mp hf
  have hk (i : Fin (s.length+1)) : FiniteDimensional ℂ (K (s i)) := by
    induction i using Fin.induction with
    | zero =>
      change FiniteDimensional ℂ (K s.head)
      rw [hs]
      have hz : K ⊥ = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        exact Subtype.ext (show x.val = 0 from hx)
      rw [hz]
      infer_instance
    | succ i ih =>
      let S := s i.succ
      let T := s i.castSucc
      have hts : T ⋖ S := s.step i
      let U := T.submoduleOf S
      let Z : Submodule ℂ (S ⧸ U) :=
        LinearMap.ker ((Algebra.lsmul ℂ ℂ (S ⧸ U)) (e b) - 1)
      have hZ : FiniteDimensional ℂ Z :=
        hq S T hts.le ((covBy_iff_quot_is_simple hts.le).mp hts) b
      let u : K S →ₗ[ℂ] S :=
        (V.subtype.comp (K S).subtype).codRestrict (S.restrictScalars ℂ) (fun x => x.property)
      let q : K S →ₗ[ℂ] (S ⧸ U) := (U.mkQ.restrictScalars ℂ).comp u
      have hker : FiniteDimensional ℂ (LinearMap.ker q) := by
        let g : LinearMap.ker q →ₗ[ℂ] K T :=
          ((K S).subtype.comp (LinearMap.ker q).subtype).codRestrict (K T) (by
            intro x
            exact (Submodule.Quotient.mk_eq_zero U (x:=u x.val)).mp (LinearMap.mem_ker.mp x.property))
        exact FiniteDimensional.of_injective g (fun x y h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : K T => z.val) h)))
      have hfq : FiniteDimensional ℂ (Z.comap q) := inferInstance
      have htop : Z.comap q = ⊤ := by
        apply eq_top_iff.mpr
        intro x _
        have hx : e b • x.val.val = x.val.val :=
          sub_eq_zero.mp (LinearMap.mem_ker.mp x.val.property)
        have hu : e b • u x = u x := Subtype.ext hx
        exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
          (show e b • (q x) = q x from congrArg U.mkQ hu))
      rw [htop] at hfq
      change FiniteDimensional ℂ (K S)
      exact Module.finite_def.mpr (Module.Finite.iff_fg.mp hfq)
  have ht' : FiniteDimensional ℂ (K ⊤) := ht ▸ (show FiniteDimensional ℂ (K s.last) from hk _)
  exact FiniteDimensional.of_surjective (K ⊤).subtype
    (fun x => ⟨⟨x,show x.val ∈ (⊤ : Submodule R W) from Submodule.mem_top⟩,rfl⟩)
end

section
open scoped Classical in
private theorem hc6p6 : (∀ (R W I : Type) [Ring R] [Algebra ℂ R]
      [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
      (e : R) (f : I → R),
      e*e=e → (∀ i, e*f i=f i) →
      FiniteDimensional ℂ (LinearMap.ker ((Algebra.lsmul ℂ ℂ W) e-1)) →
      (∀ w : W, ∃ L : Finset (R × I × R),
        w=∑ a ∈ L, (a.1*f a.2.1*a.2.2) • w) →
      (∀ (S T : Submodule R W), T≤S → S≠T →
        ∃ z : S ⧸ T.submoduleOf S, z≠0 ∧ e • z=z) ∧
      (∀ S : Submodule R W, ∀ z : W ⧸ S, e • z=z →
        ∃ w : W, e • w=w ∧ Submodule.Quotient.mk w=z) ∧
      IsFiniteLength R W ∧ Module.length R W≤
        (Module.finrank ℂ (LinearMap.ker ((Algebra.lsmul ℂ ℂ W) e-1)) : ℕ∞)) := by
  classical
  intro R W I _ _ _ _ _ _ e f he hef _hfd hsum
  have sep (S T : Submodule R W) (h : T < S) :
      ∃ x : W, x ∈ S ∧ x ∉ T ∧ e • x = x := by
    by_contra! hk
    apply h.not_ge
    intro w hw
    obtain ⟨L,hL⟩ := hsum w
    rw [hL]
    apply T.sum_mem
    intro a _
    rw [mul_assoc,mul_smul]
    apply T.smul_mem
    by_contra h'
    apply hk _ (S.smul_mem _ hw) h'
    rw [← mul_smul,← mul_assoc,hef]
  refine ⟨?_,?_,?_⟩
  · intro S T hle hne
    obtain ⟨x,hx,hx',he'⟩ := sep S T (lt_of_le_of_ne hle (Ne.symm hne))
    let y : S := ⟨x,hx⟩
    refine ⟨Submodule.Quotient.mk y,fun hz => hx' ((Submodule.Quotient.mk_eq_zero (T.submoduleOf S) (x:=y)).mp hz),?_⟩
    have hy : e • y = y := Subtype.ext he'
    exact congrArg (fun z : S => (Submodule.Quotient.mk z : S ⧸ T.submoduleOf S)) hy
  · intro S z hz
    obtain ⟨y,rfl⟩ := S.mkQ_surjective z
    exact ⟨e • y,by rw [← mul_smul,he],hz⟩
  let V : Submodule ℂ W := LinearMap.ker ((Algebra.lsmul ℂ ℂ W) e - 1)
  let θ : Submodule R W → Submodule ℂ V :=
    fun S => (S.restrictScalars ℂ).comap V.subtype
  have hs : StrictMono θ := by
    intro T S h
    obtain ⟨x,hx,hx',he'⟩ := sep S T h
    have hv : x ∈ V := by
      rw [LinearMap.mem_ker]
      exact sub_eq_zero.mpr he'
    refine lt_of_le_not_ge (fun y hy => h.le (show y.val ∈ T from hy)) ?_
    exact fun h' => hx' (h' (show (⟨x,hv⟩ : V) ∈ θ S from hx))
  have hle : Module.length R W ≤ (Module.finrank ℂ V : ℕ∞) := by
    rw [← Module.length_eq_finrank,← WithBot.coe_le_coe,Module.coe_length,Module.coe_length]
    exact Order.krullDim_le_of_strictMono θ hs
  exact ⟨Module.length_ne_top_iff.mp (lt_of_le_of_lt hle (by simp)).ne,hle⟩
end

theorem Conjectures.EdgePublic.HcAdmissibilityAndFiniteLayerLength : (by
  classical
  exact ((∀ (G W : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
      [AddCommGroup W] [Module ℂ W] (r : Representation ℂ G W),
      r.IsIrreducible → (∀ w, IsOpen {g : G | r g w=w}) →
      Module.rank ℂ W≤Cardinal.aleph0 ∧
      (∀ T : Module.End ℂ W, (∀ g, T*r g=r g*T) → ∃ a : ℂ, T=a • LinearMap.id) ∧
      ∀ z ∈ Subgroup.center G, ∃ a : ℂ, r z=a • LinearMap.id) ∧
    (∀ (G W T : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [SecondCountableTopology G] [AddCommGroup W] [Module ℂ W] [Fintype T]
      (r : Representation ℂ G W) (N : T → Subgroup G)
      (good : Set (Subgroup G)) (av : Subgroup G → Module.End ℂ W),
      r.IsIrreducible → (∀ w, IsOpen {g : G | r g w=w}) →
      (∀ U : Subgroup G, IsOpen (U:Set G) → IsCompact (U:Set G) → U ∈ good) →
      (∀ A ∈ good, LinearMap.range (av A)=(Representation.invariants (r.comp A.subtype)) ∧
        (∀ u ∈ A, av A*r u=av A) ∧
        ∀ L : Module.End ℂ W, (∀ u ∈ A, L*r u=L) → L*av A=L) →
      (∀ t (S : Finset G), (∀ g ∈ S, g ∈ N t) →
        ∃ A ∈ good, A≤N t ∧ ∀ g ∈ S, g ∈ A) →
      (∀ t, Submodule.span ℂ {x : W | ∃ u ∈ N t, ∃ w, x=r u w-w}=⊤) →
      (∃ v : W, v≠0 ∧ ∃ S : Finset W,
        ∀ U : Subgroup G, IsOpen (U:Set G) → IsCompact (U:Set G) →
        ∀ A : T → Subgroup G, (∀ t, A t ∈ good ∧ A t≤N t) →
        ∃ C : Set G, IsCompact C ∧ ∀ g : G,
          (¬∃ z ∈ Subgroup.center G, ∃ c ∈ C, g=z*c) →
          ∃ t a w, w ∈ S ∧ av U (r g v)=av U (r a w) ∧
            ∀ u ∈ A t, a*u*a⁻¹ ∈ U) →
      (∀ U : Subgroup G, IsOpen (U:Set G) → IsCompact (U:Set G) →
        FiniteDimensional ℂ (Representation.invariants (r.comp U.subtype))) ∧
      ∀ S : Finset W, ∃ A : T → Subgroup G, (∀ t, A t ∈ good ∧ A t≤N t) ∧
        ∀ t, ∀ w ∈ S, av (A t) w=0) ∧
    (∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X],
      (∀ x : X, IsOpenMap (fun g : G => g • x)) →
      ∀ x : X, IsClosed (MulAction.orbit G x) ∧ IsCompact (MulAction.orbit G x) ∧
      ∀ U : Subgroup G, IsOpen (U:Set G) → ∃ S : Finset G,
        ∀ g : G, ∃ p : MulAction.stabilizer G x, ∃ c ∈ S, ∃ u : U,
          g=p.val*c*u.val) ∧
    (∀ (G M W : Type) [Group G] [Group M] [TopologicalSpace G]
      [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W]
      (r : Representation ℂ G W) (P N : Subgroup G) (pr : P →* M),
      r.IsIrreducible → (∀ w, IsOpen {g : G | r g w=w}) →
      (∀ U : Subgroup G, IsOpen (U:Set G) → ∃ S : Finset G,
        ∀ g : G, ∃ p : P, ∃ c ∈ S, ∃ u : U, g=p.val*c*u.val) →
      let J := Representation.Coinvariants (r.comp N.subtype)
      let q := Representation.Coinvariants.mk (r.comp N.subtype)
      ∀ t : Representation ℂ M J,
      (∀ p : P, ∀ w, q (r p.val w)=t (pr p) (q w)) →
      Module.Finite (MonoidAlgebra ℂ M) t.asModule ∧
      (Nontrivial J → ∃ S : Submodule (MonoidAlgebra ℂ M) t.asModule,
        IsSimpleModule (MonoidAlgebra ℂ M) (t.asModule ⧸ S))) ∧
    (∀ (G M W V : Type) [Group G] [Group M]
      [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [TopologicalSpace M] [IsTopologicalGroup M]
      [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
      (r : Representation ℂ G W) (t : Representation ℂ M V)
      (P : Subgroup G) (pr : P →* M) (L : W →ₗ[ℂ] V),
      r.IsIrreducible → L≠0 → IsClosed (P:Set G) →
      Continuous pr → IsOpenMap pr →
      (∀ p : P, ∀ w, L (r p.val w)=t (pr p) (L w)) →
      (∀ U : Subgroup G, IsOpen (U:Set G) → ∃ S : Finset G,
        ∀ g : G, ∃ p : P, ∃ c ∈ S, ∃ u : U, g=p.val*c*u.val) →
      (∀ J : Subgroup M, IsOpen (J:Set M) → IsCompact (J:Set M) →
        FiniteDimensional ℂ (Representation.invariants (t.comp J.subtype))) →
      (∃ T : W →ₗ[ℂ] (G → V), Function.Injective T ∧
        ∀ w g, T w g=L (r g w)) ∧
      ∀ U : Subgroup G, IsOpen (U:Set G) → IsCompact (U:Set G) →
      let ind : Submodule ℂ (G → V) := ⨅ p : P, ⨅ g : G, LinearMap.ker
        ((LinearMap.proj (p.val*g))-(t (pr p)).comp (LinearMap.proj g : (G → V) →ₗ[ℂ] V) : (G → V) →ₗ[ℂ] V)
      let fix : Submodule ℂ (G → V) := ⨅ u : U, ⨅ g : G, LinearMap.ker
        ((LinearMap.proj (g*u.val) : (G → V) →ₗ[ℂ] V)-(LinearMap.proj g : (G → V) →ₗ[ℂ] V))
      FiniteDimensional ℂ (↥(ind ⊓ fix)) ∧
      FiniteDimensional ℂ (Representation.invariants (r.comp U.subtype))) ∧
    (∀ (R W B : Type) [Ring R] [Algebra ℂ R]
      [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
      [Nonempty B] (e : B → R),
      (∀ b, e b*e b=e b) →
      (∀ b c, ∃ d, e d*e b=e b ∧ e d*e c=e c) →
      (∀ w : W, ∃ b, e b • w=w) →
      IsFiniteLength R W →
      (∀ (S T : Submodule R W), T≤S →
        IsSimpleModule R (S ⧸ T.submoduleOf S) → ∀ b,
        FiniteDimensional ℂ (LinearMap.ker
          ((Algebra.lsmul ℂ ℂ (S ⧸ T.submoduleOf S)) (e b)-1))) →
      Module.Finite R W ∧ (∃ b, Submodule.span R {w : W | e b • w=w}=⊤) ∧
      ∀ b, FiniteDimensional ℂ
        (LinearMap.ker ((Algebra.lsmul ℂ ℂ W) (e b)-1))) ∧
    ∀ (R W I : Type) [Ring R] [Algebra ℂ R]
      [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
      (e : R) (f : I → R),
      e*e=e → (∀ i, e*f i=f i) →
      FiniteDimensional ℂ (LinearMap.ker ((Algebra.lsmul ℂ ℂ W) e-1)) →
      (∀ w : W, ∃ L : Finset (R × I × R),
        w=∑ a ∈ L, (a.1*f a.2.1*a.2.2) • w) →
      (∀ (S T : Submodule R W), T≤S → S≠T →
        ∃ z : S ⧸ T.submoduleOf S, z≠0 ∧ e • z=z) ∧
      (∀ S : Submodule R W, ∀ z : W ⧸ S, e • z=z →
        ∃ w : W, e • w=w ∧ Submodule.Quotient.mk w=z) ∧
      IsFiniteLength R W ∧ Module.length R W≤
        (Module.finrank ℂ (LinearMap.ker ((Algebra.lsmul ℂ ℂ W) e-1)) : ℕ∞))) := by
  exact ⟨hc6p0, hc6p1, hc6p2, hc6p3, hc6p4, hc6p5, hc6p6⟩
