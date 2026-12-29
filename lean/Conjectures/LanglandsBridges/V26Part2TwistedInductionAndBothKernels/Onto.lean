import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Forbidden

/-! Prescribing the average on the standard compact piece yields the entire
target induction. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

variable [LocallyCompactSpace k]

def Onto (F : (G → ℂ) →ₗ[ℂ] (↥D.H → ℂ)) :=
  ∀ w, D.dst w → ∃ v ∈ D.S, F v = w

theorem eval_piece {T : Set G} {Λ} (hl : D.IsDist Λ) {F} (hf : D.Formula T Λ F)
    {x : ↥D.S} (hx : x ∈ D.away T) (c : ↥D.H) (w : ℂ)
    (he : ∀ a ∈ D.stages 0, x.val (D.r*a*c.val) = D.xi a * w)
    (hz : ∀ u ∈ D.un, D.r*u ∉ D.box → x.val (D.r*u*c.val) = 0) :
    F x.val c = w := by
  let y := D.act c.val x
  have hy : IT.Within D.r D.un D.stab (D.stages 0) y := by
    intro u hu hne
    apply (D.box_iff u hu).mp
    exact Classical.byContradiction fun h => hne (hz u hu h)
  have hratio : IT.ratio D.stab (D.stages 0) (D.stages 0) = 1 := by
    simp [IT.ratio]
  rw [hf x hx c,hl y 0 hy,hratio,one_mul]
  let L : ↥D.S →ₗ[ℂ] ℂ := (LinearMap.proj D.r).comp D.S.subtype
  change L (D.avg 0 y) = w
  apply (D.isAvg 0).push y L w
  intro z a ha hz'
  change z.val D.r = w
  rw [hz',IT.rot]
  change (D.xi a)⁻¹ * x.val (D.r*a*c.val) = w
  rw [he _ ha,inv_mul_cancel_left₀ ((D.isAvg 0).nonzero _ ha)]

theorem onto [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (emb : Topology.IsClosedEmbedding D.g) {T} (ht : D.Boundary T)
    {Λ} (hl : D.IsDist Λ) {F} (hf : D.Formula T Λ F) (hg : D.Good F) : D.Onto F := by
  intro w hw
  obtain ⟨C,hc⟩ := D.reps_exist emb
  obtain ⟨x,hx,he,hz⟩ := D.extend_reps emb ht hc hw
  have hrep (c) (hc' : c ∈ C) : D.expand (F x.val) c = D.expand w c := by
    rw [D.expand_apply _ _ (hc.sub hc')]
    apply D.eval_piece hl hf hx
    · exact fun a ha => he a ha c hc'
    intro u hu hbox
    have hu' : D.r*u ∈ D.orb := ⟨1,D.parG.one_mem,u,hu,by rw [one_mul]⟩
    exact hz _ (Or.inr ⟨_,subset_closure ⟨hu',hbox⟩,c,hc',rfl⟩)
  refine ⟨x.val,x.property,?_⟩
  funext a
  obtain ⟨b,hb,c,hc',he'⟩ := hc.onto _ a.property
  have h : D.expand (F x.val) a = D.expand w a := by
    rw [he',D.expand_bor (hg _ x.property).1 hb (hc.sub hc'),
      D.expand_bor hw hb (hc.sub hc'),hrep _ hc']
  rwa [D.expand_apply _ _ a.property,D.expand_apply _ _ a.property] at h

theorem full_transform :
    ∃ F : (G → ℂ) →ₗ[ℂ] (↥D.H → ℂ), D.Good F ∧ D.Onto F := by
  let _ : TopologicalSpace G := TopologicalSpace.induced D.g inferInstance
  obtain ⟨htop,h2,hlc,hsc,emb⟩ := model_topology D.gi D.hg
  obtain ⟨T,ht⟩ := D.boundary emb
  obtain ⟨Λ,F,hl,hf,hg⟩ := D.exists_transform emb ht
  exact ⟨F,hg,D.onto emb ht hl hf hg⟩

end Setup
end TJ
