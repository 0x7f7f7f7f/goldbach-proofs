import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Onto

/-! Finite images on the compact stages of the unipotent radical. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

omit [Group G] in
theorem finite_image_on [TopologicalSpace G] {Y : Type} {C : Set G} (hc : IsCompact C)
    (f : G → Y) (hf : ∀ a ∈ C, ∀ᶠ b in 𝓝[C] a, f b = f a) : (f '' C).Finite := by
  obtain ⟨t,_,ht⟩ := hc.elim_nhdsWithin_subcover (fun a => {b | f b = f a}) hf
  apply (t.finite_toSet.image f).subset
  rintro _ ⟨b,hb,rfl⟩
  obtain ⟨a,ha,he⟩ := Set.mem_iUnion₂.mp (ht hb)
  exact ⟨a,ha,Eq.symm he⟩

theorem cover [LocallyCompactSpace k] : Avg.Cover (Avg.right G) (U D.g) D.xi D.S := by
  let _ : TopologicalSpace G := TopologicalSpace.induced D.g inferInstance
  obtain ⟨htop,_,_,_,emb⟩ := model_topology D.gi D.hg
  intro t ht
  obtain ⟨m,hm⟩ := IT.stage_contains D.g D.sc (t : Set G) ht (t.finite_toSet.image D.g).isCompact
  have hc := D.stage_compact emb m
  refine ⟨D.stages m,hm,fun _ h => D.sub m h,finite_image_on hc _ ?_,?_⟩
  · exact Ext.local_character_on (fun a ha b hb => D.xi_mul a (D.sub _ ha) b (D.sub _ hb))
      ((D.xi_near emb).mono fun _ ha _ => ha)
  intro v hv
  obtain ⟨ε,hε,hv'⟩ := D.sm ⟨v,hv⟩
  apply finite_image_on hc
  intro a _
  have h : Tendsto (fun b : G => a⁻¹*b) (𝓝 a) (𝓝 1) := by
    have hcont : Continuous (fun b : G => a⁻¹*b) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using hcont.tendsto a
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [h.eventually (D.near_nhds emb hε)] with b hb
  funext x
  change v (x*b) = v (x*a)
  simpa only [mul_assoc,mul_inv_cancel_left] using hv' _ hb (x*a)

end Setup
end TJ
