import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Representatives

/-! Closed sets on which the extension must vanish. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

open scoped Pointwise

variable [TopologicalSpace G] {T C : Set G}

def forbid (T C : Set G) := T ∪ closure (D.orb \ D.box) * C

variable [IsTopologicalGroup G]

theorem forbid_closed (ht : D.Boundary T) (hc : D.Reps C) : IsClosed (D.forbid T C) :=
  ht.closed.union (isClosed_closure.mul_right_of_isCompact hc.compact)

theorem forbid_left (ht : D.Boundary T) (p) (hp : p ∈ D.parG) (a) (ha : a ∈ D.forbid T C) :
    p*a ∈ D.forbid T C := by
  rcases ha with h|⟨y,hy,d,hd,rfl⟩
  · left
    simpa only [mul_one] using D.stable_N ht _ h _ hp _ D.un.one_mem
  right
  refine ⟨p*y,?_,d,hd,mul_assoc _ _ _⟩
  have hm : D.orb \ D.box ⊆ (fun t => p*t) ⁻¹' closure (D.orb \ D.box) := by
    intro t ht
    apply subset_closure
    refine ⟨?_,fun h => ht.2 ((D.box_left hp).mp h)⟩
    simpa only [mul_one] using IT.orbit_stable D.parG D.un D.r _ ht.1 _ hp _ D.un.one_mem
  exact closure_minimal hm (isClosed_closure.preimage (continuous_const.mul continuous_id)) hy

variable [LocallyCompactSpace k] [LocallyCompactSpace G] [T2Space G]
  (emb : Topology.IsClosedEmbedding D.g)
include emb

theorem forbid_out (ht : D.Boundary T) (hc : D.Reps C) (a) (ha : a ∈ D.stages 0)
    (c) (hC : c ∈ C) : D.r*a*c ∉ D.forbid T C := by
  have hn : D.r*a*c ∉ T := by
    simpa only [one_mul] using D.disjoint ht _ D.parG.one_mem a (D.sub _ ha) c (hc.sub hC)
  rintro (h|⟨y,hy,d,hd,he⟩)
  · exact hn h
  have hy' : y ∈ D.orb := by
    by_contra he'
    exact hn (he ▸ D.stable_H ht _ (hc.sub hd) y
      (ht.frontier ⟨closure_mono Set.sdiff_subset hy,he'⟩))
  obtain ⟨p,hp,u,hu,rfl⟩ := hy'
  have h := D.overlap hc ha hC hu hd hp (by rw [← he]; simp only [mul_assoc])
  apply D.box_separated emb ht _ _ hy
  rw [mul_assoc]
  exact (D.box_left hp).mpr h.2.2.2

theorem extend_reps (ht : D.Boundary T) (hc : D.Reps C)
    {w : ↥D.H → ℂ} (hw : D.dst w) :
    ∃ x ∈ D.away T, (∀ a ∈ D.stages 0, ∀ c ∈ C,
      x.val (D.r*a*c) = D.xi a * D.expand w c) ∧ ∀ y ∈ D.forbid T C, x.val y = 0 := by
  obtain ⟨v,hv,⟨J,ho,_,hj,_⟩,he,hz⟩ :=
    Ext.extend_orbit D.parG (D.stages 0) D.H D.chi D.xi D.r C (D.expand w) (D.forbid T C)
      (D.basis emb) (triClosed D.hg emb.continuous _) D.chi_mul
      ((D.near_nhds emb zero_lt_one).mono (fun _ ha => D.chi_small ha))
      (D.stage_compact emb 0) hc.compact hc.sub
      (Ext.local_character_on (fun a ha b hb => D.xi_mul a (D.sub _ ha) b (D.sub _ hb))
        ((D.xi_near emb).mono fun _ ha _ => ha))
      (D.expand_local emb hw) (D.compatible hc hw) (D.forbid_closed ht hc)
      (D.forbid_left ht) (D.forbid_out emb ht hc)
  obtain ⟨ε,hε,h⟩ := D.neighborhood emb (p := fun a => a ∈ J) (ho.mem_nhds J.one_mem)
  have hsv : v ∈ D.S := ⟨hv,ε,hε,fun a ha => hj a (h a ha)⟩
  exact ⟨⟨v,hsv⟩,fun y hy => hz y (Or.inl hy),he,hz⟩

end Setup
end TJ
