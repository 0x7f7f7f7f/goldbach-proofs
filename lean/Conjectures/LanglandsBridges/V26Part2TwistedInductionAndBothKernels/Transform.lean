import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Boundary

/-! The integral on the surviving stratum kills all compactly supported
twisted relations. Factor through the quotient to extend it to every vector
of the induction. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

variable [LocallyCompactSpace k]

abbrev IsDist (Λ : ↥D.S →ₗ[ℂ] ℂ) := IT.Distribution D.r D.un D.stab D.stages D.avg Λ

def Formula (T : Set G) (Λ : ↥D.S →ₗ[ℂ] ℂ)
    (F : (G → ℂ) →ₗ[ℂ] (↥D.H → ℂ)) : Prop :=
  ∀ x ∈ D.away T, ∀ h : ↥D.H, F x.val h = Λ (D.act h x)

def Good (F : (G → ℂ) →ₗ[ℂ] (↥D.H → ℂ)) : Prop :=
  ∀ v ∈ D.S, D.dst (F v) ∧ (F v = 0 ↔ v ∈ D.rel) ∧
    ∀ a : ↥D.H, ∀ h, F (Avg.right G a v) h = F v (h*a)

theorem index_shift {h} (hh : h ∈ D.H) (i) :
    ∃ j, IT.pull h (D.stages i) ≤ D.stages j := by
  obtain ⟨j,hj⟩ := D.stage_conj _ (D.H.inv_mem hh) i
  refine ⟨j,fun a ha => ?_⟩
  have he := hj _ (IT.mem_pull.mp ha)
  simpa only [inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using he

theorem distrib_bor {Λ} (hl : D.IsDist Λ) {b} (hb : b ∈ D.bor)
    (v : ↥D.S) (hv : IT.BoundedAt D.r D.un D.stab D.stages v)
    (hw : IT.BoundedAt D.r D.un D.stab D.stages (D.act b v)) :
    Λ (D.act b v) = D.out b * Λ v := by
  have he := IT.Distribution.transform D.data hl b (D.chi (D.r*b*D.r⁻¹)) 1 (D.delta b)
    (D.pull_bor hb) (fun u hu => (D.conj _ hb.1 _ hu).2)
    (D.index_shift hb.1) (D.index_shift (D.H.inv_mem hb.1))
    (IW.modulus_U D.sc D.g D.gi D.hg b (IW.middle_of_H D.hg D.hs hb.1))
    (D.modulus b hb) (D.bor_cov hb) v (D.act b v) hv hw (fun _ => rfl)
  rwa [D.transfer hb.1 (D.upper_of_bor hb)] at he

omit [LocallyCompactSpace k] in
theorem right_smooth (v : ↥D.S) (F : (G → ℂ) →ₗ[ℂ] (↥D.H → ℂ))
    (heq : ∀ a : ↥D.H, ∀ x, F (Avg.right G a v.val) x = F v.val (x*a)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ↥D.H, D.near a ε → ∀ x, F v.val (x*a) = F v.val x := by
  obtain ⟨ε,hε,h⟩ := D.sm v
  refine ⟨ε,hε,fun a ha x => ?_⟩
  rw [← heq a x,show Avg.right G a v.val = v.val from funext (h a ha)]

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (emb : Topology.IsClosedEmbedding D.g)
    {T : Set G} (ht : D.Boundary T)
include emb ht

omit [T2Space G] [SecondCountableTopology G] in
theorem quotient_dist {Λ} (hl : D.IsDist Λ) :
    ∃ L : ↥D.S →ₗ[ℂ] ℂ, (∀ x ∈ D.away T, L x = Λ x) ∧ ∀ x ∈ D.R, L x = 0 := by
  have hk (x) (hx : x ∈ D.away T) (hz : D.R.mkQ x = 0) : Λ x ∈ (⊥ : Submodule ℂ ℂ) := by
    obtain ⟨m,hm⟩ := D.avg_zero x ((Submodule.Quotient.mk_eq_zero _).mp hz)
    apply (IT.Distribution.zero_iff D.data hl x (D.bounded emb ht x hx)).mpr
    exact ⟨m,fun u _ => by rw [hm];rfl⟩
  obtain ⟨E,hE⟩ := Avg.extension_mod (D.away T) D.R.mkQ Λ ⊥ hk
  refine ⟨E.comp D.R.mkQ,fun x hx => sub_eq_zero.mp (hE x hx),fun x hx => ?_⟩
  rw [LinearMap.comp_apply,show D.R.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero]

omit [T2Space G] [SecondCountableTopology G] in
theorem formula_borel {Λ} (hl : D.IsDist Λ) {F} (hf : D.Formula T Λ F)
    (x) (hx : x ∈ D.away T) (a : ↥D.H) (ha : Flag.upper D.g a) (t : ↥D.H) :
    F x.val (a*t) = D.out a * F x.val t := by
  have hv := D.away_act ht hx t.property
  rw [hf x hx,hf x hx,Subgroup.coe_mul,map_mul]
  exact D.distrib_bor hl ((D.bor_iff a).mpr ⟨a.property,ha⟩) _ (D.bounded emb ht _ hv)
    (D.bounded emb ht _ (D.away_act ht hv a.property))

theorem exists_transform :
    ∃ (Λ : ↥D.S →ₗ[ℂ] ℂ) (F : (G → ℂ) →ₗ[ℂ] (↥D.H → ℂ)),
      D.IsDist Λ ∧ D.Formula T Λ F ∧ D.Good F := by
  obtain ⟨Λ,hl⟩ := D.data.distribution
  obtain ⟨L,hL,hR⟩ := D.quotient_dist emb ht hl
  let f : ↥D.S →ₗ[ℂ] (↥D.H → ℂ) := LinearMap.pi fun h => L.comp (D.act h.val)
  obtain ⟨F,hF⟩ := f.exists_extend
  have fe (x : ↥D.S) (h : ↥D.H) : F x.val h = L (D.act h x) :=
    congrFun (LinearMap.ext_iff.mp hF x) h
  have hf : D.Formula T Λ F := fun x hx h =>
    (fe x h).trans (hL _ (D.away_act ht hx h.property))
  have hz (x : ↥D.S) (hx : x ∈ D.R) : F x.val = 0 := by
    funext h
    exact (fe x h).trans (hR _ (D.H_stable D.act _ h.property _ hx))
  refine ⟨Λ,F,hl,hf,?_⟩
  intro v hv
  let x : ↥D.S := ⟨v,hv⟩
  have heq (a : ↥D.H) (h : ↥D.H) : F (Avg.right G a v) h = F v (h*a) := by
    change F (D.act a x).val h = F x.val (h*a)
    rw [fe,fe,Subgroup.coe_mul,map_mul]
    rfl
  obtain ⟨y,hy,hyx⟩ := D.cut emb ht x
  have he : F y.val = F v := by
    have h := hz (y-x) hyx
    rw [Submodule.coe_sub,map_sub,sub_eq_zero] at h
    exact h
  refine ⟨⟨?_,D.right_smooth x F heq⟩,⟨?_,fun h => hz x ((D.mem_R x).mpr h)⟩,heq⟩
  · intro a ha t
    rw [← he]
    exact D.formula_borel emb ht hl hf y hy a ha t
  intro h
  apply (D.mem_R x).mp
  have hyr : y ∈ D.R := by
    apply D.kernel_test emb
    intro a ha
    apply (IT.Distribution.zero_iff D.data hl _
      (D.bounded emb ht _ (D.away_act ht hy ha))).mp
    rw [← hf y hy (⟨a,ha⟩ : ↥D.H),he,h]
    rfl
  simpa only [sub_sub_cancel] using D.R.sub_mem hyr hyx

end Setup
end TJ
