import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Detection
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Reflections

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]


variable {n r : ℕ} {G B H : Subgroup (MatGroup n K)}

def restrictTorus (T : TorusChart r G) {L : Subgroup (MatGroup n K)}
    (ht : T.t.range ≤ L) (hl : L ≤ G) : TorusChart r L where
  t := T.t
  inside := ht
  injective := T.injective
  regular := T.regular
  inverse := T.inverse
  maximal g hg := T.maximal g (hl hg)

theorem restrict_positive (T : TorusChart r G) {L : Subgroup (MatGroup n K)}
    (ht : T.t.range ≤ L) (hl : L ≤ G) (a : Weight r) :
    Positive (restrictTorus T ht hl) L a ↔ Positive T L a := Iff.rfl

theorem restrict_coroot (T : TorusChart r G) {L : Subgroup (MatGroup n K)}
    (ht : T.t.range ≤ L) (hl : L ≤ G) (a b : Weight r) :
    CorootOf (restrictTorus T ht hl) a b ↔ CorootIn T L a b := Iff.rfl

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


open Module
variable {V : Type} [AddCommGroup V] [Module K V]
  {ρ : G →* Module.End K V} {T : TorusChart r G}
  {C : Set V} {v : V}

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem aligned_factor (T : TorusChart r G) (a : Weight r) (i : ℕ) :
    aligned T (i • a) ≤ aligned T a := by
  have ha : rayAlg (K:=K) (i • a) ≤ rayAlg a := by
    apply Algebra.adjoin_le
    rintro _ ⟨m,rfl⟩
    have eq : (rayChar (K:=K) (i • a) m : SplitPoints r K → K) =
        fun t => ((wtEval a t)^((i:ℤ)*m) : Kˣ).val := by
      funext t
      change ((wtEval (i • a) t)^m : Kˣ).val = _
      rw [show i • a = (i:ℤ) • a by simp,wt_smul,zpow_mul]
    change (rayChar (K:=K) (i • a) m : SplitPoints r K → K) ∈ rayAlg a
    rw [eq]
    exact power_mem _ _
  intro g hg
  exact ⟨fun i j => ha (hg.1 i j),fun i j => ha (hg.2 i j)⟩

def Reflections (T : TorusChart r G) : Prop :=
  ∀ a, Positive T G a → ∃ w ∈ rayNorm T a, w ∉ T.t.range

theorem Reflections.coroot (hr : Reflections T) (a : Weight r) (ha : Positive T G a) :
    ∃ b, CorootOf T a b := by
  obtain ⟨w,hw,hn⟩ := hr a ha
  have norm : ∀ t, w * T.t t * w⁻¹ ∈ T.t.range := fun t =>
    ((show w ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)) from hw.1.2) (T.t t)).mp ⟨_,rfl⟩
  exact coroot_normalized T G le_rfl a ha.choose_spec.1 w hw.1.1 hn hw.2 norm

theorem Reflections.full_ray (hr : Reflections T) (hG : GeomReductive G)
    (hB : IsBorelOf B G) (ht : T.t.range ≤ B)
    {a : Weight r} {u : K → MatGroup n K} (hu : RootMap T G a u) :
    Set.range u = (posStream T G a : Set (MatGroup n K)) := by
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨σ,U,y,h,hf⟩ := full_flags hG hB T ht
  obtain ⟨D⟩ := split_rep T σ h.regular
  obtain ⟨w,hw,hwt⟩ := hr a ⟨u,hu⟩
  obtain ⟨δ,hδ,hd⟩ := primitive_exists hu.1
  have ha := posRay_symm hδ
  have hw' : w ∈ rayNorm T δ := by
    refine ⟨hw.1,?_⟩
    obtain ⟨i,_,e⟩ := hd.2.le ha
    exact aligned_factor T δ i (e ▸ hw.2)
  let z : G := ⟨w,hw.1.1⟩
  rw [← posStream_eq T G hδ]
  exact root_range_eq hd D h hf hG hB (w := z) hw' hwt ha hu

def AlignedLimit (T : TorusChart r G) (ρ : G →* End K V) (C : Set V)
    (D : VSplit T ρ) : Prop :=
  ∀ (v : V), v ∈ C → v ≠ 0 → T.t.range ≤ LineStab ρ v →
    ∀ (u w : G) (δ b : Weight r), u.val ∈ aligned T δ →
    w.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)) → b ∈ D.S →
    (∀ i ∈ D.S, D.P i (ρ u v) ≠ 0 → i ≠ b → pairing i δ < pairing b δ) →
    (∃ k : K, k ≠ 0 ∧ D.P b (ρ u v) = k • ρ w v) → w.val ∈ aligned T δ

theorem lift_reflection [Module.Finite K V] (h : FlagOrbit ρ C v T B)
    (hf : LineFlags ρ C) (hG : GeomReductive G) (hB : IsBorelOf B G)
    (D : VSplit T ρ) (hlim : AlignedLimit T ρ C D) : Reflections T := by
  intro a
  rintro ⟨u,hu⟩
  let z : G := ⟨u 1,hu.2.2.2.1 1⟩
  have hz : z.val ∈ posStream T G a := root_in_posStream hG.1 hu 1
  have ha : z.val ∈ aligned T a := root_aligned T G a 1 u (by simpa using hu) 1
  have hz1 : z.val ≠ 1 := fun he => one_ne_zero (root_inj hu (he.trans hu.2.1.symm))
  obtain ⟨x,hx,hx0,ht,hmove⟩ := h.pos_moves hf hG hB hu.1 hz hz1
  have hom := h.toHomCone hG.1 hG.2.1
  obtain ⟨p,_,hwt⟩ := D.fixed_weight hx0 (fun t =>
    (mem_lineStab ρ x (torusMon T t)).mp (ht ⟨t,rfl⟩))
  obtain ⟨b,ends,hb⟩ := D.moved_high hom hu.1 (u := z) hz ha hx hx0 hwt hmove
  have hin := ends.hi_in D
  have ht' := ends.right_high hom (D.align_rail hom z ha hwt) (hom.stable z x hx)
  have hm := D.highest hom.closed (hom.t_stable T) _ (hom.stable z x hx) b a hin ht'
  obtain ⟨w,hw,he⟩ := fixed_lines_trans ρ T hG.1 hom.hr hx0 ht
    (D.is_weight hin (ρ z x)).stab (hom.trans x hx hx0 _ hm hb)
  have hwa := hlim x hx hx0 ht z w a b ha hw hin ht' he
  refine ⟨w.val,⟨⟨w.property,hw⟩,hwa⟩,?_⟩
  intro hwT
  obtain ⟨c,hc⟩ := (mem_lineStab ρ x w).mp (ht hwT)
  obtain ⟨k,_,hk⟩ := he
  have hwb : VWeight T ρ p (D.P b (ρ z x)) := by
    intro t
    rw [hk,hc,map_smul,map_smul,hwt t,smul_comm (ev p t) k,smul_comm (ev p t) c]
  have hel := D.project_eq hwb hin (show D.P b (D.P b (ρ z x)) ≠ 0 by
    rw [(D.project_self (D.is_weight hin _) hb).2]
    exact hb)
  exact ends.different hel

end
end FL
end
