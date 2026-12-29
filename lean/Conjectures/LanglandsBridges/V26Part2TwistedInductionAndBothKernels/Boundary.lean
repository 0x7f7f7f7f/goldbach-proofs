import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Selection

/-! A closed boundary, away from which every restriction to the selected
unipotent orbit has bounded support modulo its stabilizer. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

abbrev orb := IT.orbit D.parG D.un D.r

structure Boundary [TopologicalSpace G] (T : Set G) : Prop where
  closed : IsClosed T
  stable : IT.Stable D.parG (triSub (lev n) D.hg) T
  out : D.r ∉ T
  frontier : closure D.orb \ D.orb ⊆ T

def away (T : Set G) : Submodule ℂ ↥D.S :=
  Submodule.ofLinearComb {x : ↥D.S | ∀ y ∈ T, x.val y = 0} ⟨0,fun _ _ => rfl⟩ (by
    intro x hx y hy c d t ht
    change c * x.val t + d * y.val t = 0
    rw [hx _ ht,hy _ ht,mul_zero,mul_zero,zero_add])

variable [TopologicalSpace G] {T : Set G}

theorem stable_N (ht : D.Boundary T) : IT.Stable D.parG D.un T :=
  fun _ hx _ hp _ hu => ht.stable _ hx _ hp _ (u_lev hu)

theorem stable_H (ht : D.Boundary T) (h) (hh : h ∈ D.H) (x) (hx : x ∈ T) :
    x*h ∈ T := by
  simpa only [one_mul] using ht.stable _ hx _ D.parG.one_mem _ (D.hdiag h hh).tri

theorem disjoint (ht : D.Boundary T) (p) (hp : p ∈ D.parG)
    (u) (hu : u ∈ D.un) (h) (hh : h ∈ D.H) : p*D.r*u*h ∉ T := by
  intro he
  have h₁ := D.stable_H ht _ (D.H.inv_mem hh) _ he
  rw [mul_inv_cancel_right] at h₁
  have h₂ := D.stable_N ht _ h₁ _ (D.parG.inv_mem hp) _ (D.un.inv_mem hu)
  apply ht.out
  simpa only [← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right] using h₂

variable [LocallyCompactSpace k]

theorem away_act (ht : D.Boundary T) {x} (hx : x ∈ D.away T) {h} (hh : h ∈ D.H) :
    D.act h x ∈ D.away T :=
  fun y hy => hx (y*h) (D.stable_H ht h hh y hy)

variable [IsTopologicalGroup G] (emb : Topology.IsClosedEmbedding D.g)
include emb

omit [LocallyCompactSpace k] in
theorem boundary : ∃ T, D.Boundary T := by
  obtain ⟨T,hT,hs,hr,hf⟩ := cell_boundary D.hg emb.continuous (level_axis n)
    (signed_std D.hn) D.hr
  refine ⟨T,hT,hs,hr,?_⟩
  simpa only [mul_one] using hf 1 (IW.Diag.one D.g).tri

omit [IsTopologicalGroup G] in
theorem stage_compact (m) : IsCompact (D.stages m : Set G) :=
  emb.isEmbedding.isInducing.isCompact_iff.mpr (IT.stage_compact D.g D.sc D.hg m)

variable [LocallyCompactSpace G]

theorem bounded (ht : D.Boundary T) (x : ↥D.S) (hx : x ∈ D.away T) :
    IT.BoundedAt D.r D.un D.stab D.stages x := by
  obtain ⟨C,hc,hC⟩ := Flag.ambient emb D.hg
  exact IT.bounded_at D.parG D.un D.stab C D.stages D.r x
    (triClosed D.hg emb.continuous _) hc hC (D.stage_compact emb) D.mono D.sub D.union
    (cell_local D.hg emb.continuous _) D.stab_iff (closed_support emb.continuous (D.sm x))
    (D.zeros x) (fun y hy => hx y (ht.frontier hy))

variable [T2Space G] [SecondCountableTopology G]

theorem cut (ht : D.Boundary T) (v : ↥D.S) :
    ∃ x ∈ D.away T, x-v ∈ D.R := by
  have hz : ∃ m, ∀ y ∈ T, (D.avg m v).val y = 0 := by
    by_contra! he
    obtain ⟨p,hp,b,hb,u,hu,hy,_⟩ := D.detect emb v ht.closed (D.stable_N ht) he
    have hc : b*u*b⁻¹ ∈ D.un := (D.conj b hb u hu).1
    apply D.disjoint ht p hp _ hc b hb
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using hy
  obtain ⟨m,hm⟩ := hz
  exact ⟨D.avg m v,hm,D.avg_mod m v⟩

end Setup
end TJ
