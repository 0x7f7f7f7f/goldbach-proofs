import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Infinitesimal
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Reflections

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


def normGrp (T : TorusChart r G) : Subgroup (MatGroup n K) :=
  G ⊓ Subgroup.normalizer (T.t.range : Set (MatGroup n K))

variable [IsAlgClosed K]

theorem finite_conjugates (T : TorusChart r G) (t : SplitPoints r K) :
    Set.Finite (Set.range (fun g : normGrp T => (g.val * T.t t * g.val⁻¹).val)) := by
  classical
  obtain ⟨s,A,hA,hw⟩ := ST.decompose T
  let f : Module.End K (ST.Mat n K) := LinearMap.mulLeft K (T.t t).val
  let C : Set K := insert 0 {z | f.HasEigenvalue z}
  let _ : Fintype C := (f.finite_hasEigenvalue.insert 0).fintype
  let v := fun b : ↥s → C => ∑ i : ↥s, (b i).val • A i.val
  apply (Set.finite_range v).subset
  rintro _ ⟨g,rfl⟩
  have hgt := (show g.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K))
    from g.property.2) (T.t t)
  obtain ⟨u,hu⟩ := hgt.mp (show T.t t ∈ (T.t.range : Set (MatGroup n K)) from ⟨_,rfl⟩)
  have hval : (T.t t).val * (g.val⁻¹).val = (g.val⁻¹).val * (T.t u).val := by
    rw [hu,Units.val_mul,Units.val_mul,← mul_assoc,← mul_assoc,Units.inv_mul,one_mul]
  have coef (i : ↥s) : ∃ z : C, (T.t u).val * A i.val = z.val • A i.val := by
    by_cases h : A i.val = 0
    · exact ⟨⟨0,Set.mem_insert _ _⟩,by simp [h]⟩
    have hne : (g.val⁻¹).val * A i.val ≠ 0 := by
      intro e
      apply h
      simpa only [← mul_assoc,Units.mul_inv,one_mul,mul_zero] using
        congrArg (fun x => g.val.val * x) e
    have hz : f.HasEigenvalue (ST.ev i.val u) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hne⟩
      change (T.t t).val * ((g.val⁻¹).val * A i.val) = _
      rw [← mul_assoc,hval,mul_assoc,(hw u i.val i.property).1,mul_smul_comm]
    exact ⟨⟨_, Set.mem_insert_of_mem _ hz⟩,(hw u i.val i.property).1⟩
  choose b hb using coef
  refine ⟨b,?_⟩
  change v b = (g.val * T.t t * g.val⁻¹).val
  rw [← hu]
  dsimp only [v]
  simp_rw [← hb]
  rw [← Finset.mul_sum]
  have eq : (∑ i : ↥s, A i.val) = ∑ i ∈ s, A i := Finset.sum_attach s A
  rw [eq,hA,mul_one]

theorem finite_fixed_image {Y : Type} (T : TorusChart r G) (D : Subgroup (MatGroup n K))
    (hc : ZClosed D) (hd : D ≤ G) (hb : T.t.range ≤ D)
    (f : MatGroup n K → Y)
    (hinv : ∀ x ∈ G, ∀ d ∈ D, f (x*d) = f x) :
    (f '' {g | g ∈ G ∧ ∀ t, g⁻¹*T.t t*g ∈ D}).Finite := by
  classical
  obtain ⟨t,ht⟩ := ST.reg_element T
  let F : normGrp T → ST.Mat n K := fun g => (g.val*T.t t*g.val⁻¹).val
  have hp (v w : normGrp T) (he : F v = F w) : f v.val = f w.val := by
    have h : v.val*T.t t*v.val⁻¹ = w.val*T.t t*w.val⁻¹ := Units.ext he
    have hD : w.val⁻¹*v.val ∈ D := by
      apply hb
      refine ht _ (G.mul_mem (G.inv_mem w.property.1) v.property.1) ?_
      calc
        _ = w.val⁻¹*(v.val*T.t t*v.val⁻¹)*v.val := by group
        _ = _ := by rw [h];group
    simpa using hinv w.val w.property.1 _ hD
  let a (z : Set.range F) : normGrp T := z.property.choose
  have ha (z : Set.range F) : F (a z) = z.val := z.property.choose_spec
  let _ : Fintype (Set.range F) := (finite_conjugates T t).fintype
  apply (Set.finite_range (fun z => f (a z).val)).subset
  rintro _ ⟨g,⟨hg,hg'⟩,rfl⟩
  obtain ⟨w,hw,hw',d,hd',rfl⟩ := fixed_lift T D hc hd hb g hg hg'
  let v : normGrp T := ⟨w,hw,hw'⟩
  refine ⟨⟨F v,v,rfl⟩,?_⟩
  rw [hinv w hw d hd']
  exact hp _ v (ha _)

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


open scoped Pointwise
variable {V : Type} [AddCommGroup V] [Module K V]
    (ρ : G →* Module.End K V)

theorem action_ne {v : V} (hv : v ≠ 0) (g : G) : ρ g v ≠ 0 := by
  intro h
  apply hv
  calc v = ρ g⁻¹ (ρ g v) := by simp [← mul_apply_eq_comp,← map_mul]
       _ = 0 := by rw [h,map_zero]

def fixedLine (v : V) : Subgroup G where
  carrier := {g | ∃ a : K, ρ g v = a • v}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨b*a,by rw [map_mul,mul_apply_eq_comp,hb,map_smul,ha,smul_smul]⟩
  inv_mem' := by
    rintro g ⟨a,ha⟩
    have h : v = a • ρ g⁻¹ v := by
      rw [← map_smul,← ha,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    by_cases h0 : a = 0
    · rw [h0,zero_smul] at h
      exact ⟨0,by simp [h]⟩
    refine ⟨a⁻¹,?_⟩
    exact (inv_smul_smul₀ h0 _).symm.trans (congrArg (a⁻¹ • ·) h.symm)

def LineStab (v : V) : Subgroup (MatGroup n K) := (fixedLine ρ v).map G.subtype

theorem LineStab_le (v : V) : LineStab ρ v ≤ G := by
  rintro _ ⟨g,_,rfl⟩
  exact g.property

theorem mem_lineStab (v : V) (g : G) :
    g.val ∈ LineStab ρ v ↔ ∃ a : K, ρ g v = a • v := by
  constructor
  · rintro ⟨u,hu,h⟩
    have e : u = g := Subtype.ext h
    subst u
    exact hu
  · exact fun h => ⟨g,h,rfl⟩

theorem lineStab_closed (hc : ZClosed G) (hr : Regular (ST.coords G) ρ)
    (v : V) (hv : v ≠ 0) : ZClosed (LineStab ρ v) := by
  intro x h
  have hx : x ∈ G := hc x fun p hp => h p fun g hg => hp _ (LineStab_le ρ v hg)
  let g : G := ⟨x,hx⟩
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hv
  refine (mem_lineStab ρ v g).mpr ⟨l (ρ g v), ?_⟩
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro m
  obtain ⟨p,hp⟩ := (hr v m).1
  obtain ⟨q,hq⟩ := (hr v l).1
  have hz : eval (entriesInv x) (p-q*C (m v)) = 0 := by
    apply h
    intro y hy
    let u : G := ⟨y,LineStab_le ρ v hy⟩
    obtain ⟨b,hb⟩ := (mem_lineStab ρ v u).mp hy
    change eval (ST.coords G u) (p-q*C (m v)) = 0
    rw [map_sub,map_mul,eval_C,← hp,← hq]
    simp [hb,hl]
  change eval (ST.coords G g) (p-q*C (m v)) = 0 at hz
  rw [map_sub,map_mul,eval_C,← hp,← hq] at hz
  rw [map_sub,map_smul,smul_eq_mul]
  exact hz

theorem stab_translates {v w : V} {a : K} (ha : a ≠ 0) (g : G)
    (he : w = a • ρ g v) (u : G) :
    u.val ∈ LineStab ρ w ↔ g.val⁻¹ * u.val * g.val ∈ LineStab ρ v := by
  change _ ↔ (g⁻¹ * u * g).val ∈ LineStab ρ v
  rw [mem_lineStab,mem_lineStab]
  subst w
  simp only [map_smul,map_mul,mul_apply_eq_comp]
  constructor
  · rintro ⟨b,hb⟩
    rw [smul_comm b] at hb
    have hs := congrArg (a⁻¹ • ·) hb
    simp only [inv_smul_smul₀ ha] at hs
    refine ⟨b,?_⟩
    rw [hs,map_smul,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    have hs := congrArg (ρ g) hb
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,map_smul] at hs
    rw [hs,smul_comm a]

theorem finite_fixed_lines [IsAlgClosed K] (T : TorusChart r G) (hc : ZClosed G)
    (hr : Regular (ST.coords G) ρ) (v : V) (hv : v ≠ 0) (ht : T.t.range ≤ LineStab ρ v) :
    Set.Finite {p : Submodule K V | ∃ g : G, p = Submodule.span K {ρ g v} ∧
      T.t.range ≤ LineStab ρ (ρ g v)} := by
  classical
  let f := fun g : MatGroup n K =>
    if h : g ∈ G then Submodule.span K {ρ ⟨g,h⟩ v} else ⊥
  have fe (g : G) : f g.val = Submodule.span K {ρ g v} := by simp [f,g.property]
  have eq (g : MatGroup n K) (hg : g ∈ G) (d : MatGroup n K) (hd : d ∈ LineStab ρ v) :
      f (g*d) = f g := by
    let x : G := ⟨g,hg⟩
    let y : G := ⟨d,LineStab_le ρ v hd⟩
    obtain ⟨a,ha⟩ := (mem_lineStab ρ v y).mp hd
    have hn : a ≠ 0 := by rintro rfl;exact action_ne ρ hv y (ha.trans (zero_smul K v))
    change f (x*y).val = f x.val
    rw [fe,fe,map_mul,mul_apply_eq_comp,ha,map_smul]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn) _
  apply (finite_fixed_image T (LineStab ρ v) (lineStab_closed ρ hc hr v hv)
    (LineStab_le ρ v) ht f eq).subset
  rintro p ⟨g,rfl,h⟩
  refine ⟨g.val,⟨g.property,fun t => ?_⟩,fe g⟩
  exact (stab_translates ρ one_ne_zero g (one_smul K (ρ g v)).symm
    (torusMon T t)).mp (h ⟨t,rfl⟩)

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS ST Finset
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]

structure HomCone (ρ : G →* Module.End K V) (C : Set V) : Prop where
  hc : ZClosed G
  hi : ZIrreducible G
  hr : Regular (ST.coords G) ρ
  closed : ClosedCone K C
  nonzero : ∃ v ∈ C, v ≠ 0
  stable : ∀ g : G, ∀ v ∈ C, ρ g v ∈ C
  trans : ∀ v ∈ C, v ≠ 0 → ∀ w ∈ C, w ≠ 0 →
    ∃ (g : G) (a : K), a ≠ 0 ∧ w = a • ρ g v

variable {T : TorusChart r G} {ρ : G →* Module.End K V} {C : Set V}

theorem VWeight.stab {a : Weight r} {v : V} (h : VWeight T ρ a v) :
    T.t.range ≤ LineStab ρ v := by
  rintro _ ⟨t,rfl⟩
  exact (mem_lineStab ρ v (torusMon T t)).mpr ⟨_,h t⟩

theorem HomCone.t_stable (hc : HomCone ρ C) (T : TorusChart r G) :
    ∀ t, ∀ v ∈ C, ρ (torusMon T t) v ∈ C := fun t => hc.stable (torusMon T t)

theorem HomCone.in_one (hc : HomCone ρ C) (A : Module.End K V)
    (S : Set (Submodule K V)) (hS : S.Finite) (hm : ∀ v ∈ C, ∃ U ∈ S, A v ∈ U) :
    ∃ U ∈ S, ∀ v ∈ C, A v ∈ U := by
  classical
  obtain ⟨v,hv,hne⟩ := hc.nonzero
  suffices ∃ U ∈ S, ∀ g : G, A (ρ g v) ∈ U by
    obtain ⟨U,hU,h⟩ := this
    refine ⟨U,hU,fun w hw => ?_⟩
    by_cases hn : w = 0
    · simp [hn]
    obtain ⟨g,a,_,rfl⟩ := hc.trans _ hv hne _ hw hn
    rw [map_smul]
    exact U.smul_mem _ (h g)
  by_contra! h
  choose g hg using fun U : S => h _ U.property
  choose l hl hd using fun U : S => Submodule.exists_le_ker_of_notMem (hg U)
  let _ : Fintype S := hS.fintype
  let _ : IsDomain (regAlg (ST.coords G)) := domain_of_irred hc.hi
  let F (U : S) : regAlg (ST.coords G) :=
    ⟨_,(mem_regAlg _ _).mpr (hc.hr v ((l U).comp A)).1⟩
  have hn (U : S) : F U ≠ 0 := fun he =>
    hl U (congrArg (fun f : regAlg (ST.coords G) => f.val (g U)) he)
  have hz : ∏ U : S, F U = 0 := by
    apply Subtype.ext
    funext x
    change (regAlg (ST.coords G)).val (∏ U : S, F U) x = 0
    rw [map_prod,Finset.prod_apply]
    obtain ⟨U,hU,hx⟩ := hm _ (hc.stable x _ hv)
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨U,hU⟩ : S))
      (LinearMap.mem_ker.mp (hd ⟨U,hU⟩ hx))
  exact (Finset.prod_ne_zero_iff.mpr (fun U _ => hn U)) hz

variable [IsAlgClosed K]

theorem HomCone.projected_line (hc : HomCone ρ C) (D : VSplit T ρ)
    (a : Weight r) (ha : a ∈ D.S) (hp : ∀ x ∈ C, D.P a x ∈ C) :
    ∃ w : V, ∀ y ∈ C, D.P a y ∈ Submodule.span K {w} := by
  classical
  obtain ⟨b,_,⟨v,hv,hv0,hvb⟩,_,_⟩ := D.peak hc.closed hc.nonzero (hc.t_stable T)
  let S := {p : Submodule K V | ∃ g : G, p = Submodule.span K {ρ g v} ∧
      T.t.range ≤ LineStab ρ (ρ g v)}
  have hf : S.Finite := finite_fixed_lines ρ T hc.hc hc.hr v hv0 hvb.stab
  have hm (y : V) (hy : y ∈ C) : ∃ U ∈ S, D.P a y ∈ U := by
    by_cases h0 : D.P a y = 0
    · exact ⟨Submodule.span K {ρ 1 v},⟨1,rfl,by simpa using hvb.stab⟩,by simp [h0]⟩
    obtain ⟨g,c,hn,he⟩ := hc.trans v hv hv0 _ (hp y hy) h0
    have hu : VWeight T ρ a (ρ g v) := by
      intro t
      have hi := D.is_weight ha y t
      rw [he,map_smul,smul_comm (ST.ev a t)] at hi
      exact smul_right_injective _ hn hi
    refine ⟨Submodule.span K {ρ g v},⟨g,rfl,hu.stab⟩,?_⟩
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨U,⟨g,rfl,_⟩,h⟩ := hc.in_one _ S hf hm
  exact ⟨_,h⟩

end
end FL
end
