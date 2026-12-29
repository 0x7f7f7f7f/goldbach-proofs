import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.FlagCharts

/-! Compact sets of changes of frame, using a finite subcover. -/
noncomputable section
namespace TJ.Flag
open LiuInert LiuInert.Inert LiuInert.IW
open Topology
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n m : ℕ}
  {g : G →* M k n} {H : Subgroup G}
namespace Data
variable (D : Data g H m)

variable [LocallyCompactSpace k] [TopologicalSpace G]
    (emb : Topology.IsClosedEmbedding g)

def Moves (i : Fin m) (x : P k n) (u : G) : Prop :=
  (g u).mulVec x = D.E i ∧ ∀ j < i, (g u).mulVec (D.E j) = D.E j

include emb

set_option maxHeartbeats 500000 in
theorem patch (i : Fin m) (x : P k n) (hx : x ∈ D.shell i) :
    ∃ U ∈ 𝓝 x, ∃ C : Set G, IsCompact C ∧ C ⊆ H ∧
      ∀ t ∈ D.shell i, t ∈ U → ∃ u ∈ C, D.Moves i t u := by
  obtain ⟨y,hy,b,hb,hyq,hbq,hyp,hbp,hxy,hbe⟩ := D.chart i x hx
  have hxq := (refl_send hx.2.1 hyq hxy).1
  have ho : IsOpen {t : P k n | Q (t-y) ≠ 0} :=
    isOpen_ne_fun (IT.continuous_Q.comp (continuous_id.sub continuous_const)) continuous_const
  let _ : ProperSpace k := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace k
  obtain ⟨U,hU,hsub,hc⟩ := local_compact_nhds (ho.mem_nhds hxq)
  let R (t : P k n) := reflM b * reflM (t-y)
  let C := {u ∈ H | g u ∈ R '' (D.shell i ∩ U)}
  have ht (t) (hs : t ∈ D.shell i ∩ U) : ∃ u ∈ H, g u = R t :=
    D.lift _ (D.T.sub_mem hs.1.1 hy) _ hb (hsub hs.2) hbq
  refine ⟨U,hU,C,?_,fun _ hu => hu.1,?_⟩
  · have he : g '' C = R '' (D.shell i ∩ U) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨u,hu,rfl⟩
        exact hu.2
      rintro _ ⟨t,hs,rfl⟩
      obtain ⟨u,hu,he⟩ := ht t hs
      exact ⟨u,⟨hu,t,hs,he.symm⟩,he⟩
    rw [emb.isEmbedding.isInducing.isCompact_iff,he]
    apply ((D.shell_compact i).inter_right hc.isClosed).image_of_continuousOn
    intro t hs
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.mul ((cont_refl (show Q (t-y) ≠ 0 from hsub hs.2)).comp (f := fun u => u - y)
      (continuousAt_id.sub continuousAt_const))
  intro t hs hu
  obtain ⟨u,hm,he⟩ := ht t ⟨hs,hu⟩
  have hn : pol t y ≠ 0 := by
    intro e
    exact hsub hu (by rw [Q_sub,hs.2.1,hyq,e,zero_add,sub_self])
  refine ⟨u,⟨hm,t,⟨hs,hu⟩,he.symm⟩,?_,?_⟩
  all_goals change g u = reflM b * reflM (t-y) at he
  · rw [he,← Matrix.mulVec_mulVec,(refl_send hs.2.1 hyq hn).2,hbe]
  intro j hj
  have hj' : D.E j ∈ D.old i := ⟨j,hj,rfl⟩
  rw [he,← Matrix.mulVec_mulVec,refl_fix ((pol_swap _ _).trans ((hs.2.2.1.sub hyp) _ hj')),
    refl_fix ((pol_swap _ _).trans (hbp _ hj'))]

theorem cover (i : Fin m) :
    ∃ C : Set G, IsCompact C ∧ C ⊆ H ∧ ∀ t ∈ D.shell i, ∃ u ∈ C, D.Moves i t u := by
  choose U hU C hc hh hm using D.patch emb i
  obtain ⟨s,hs⟩ := (D.shell_compact i).elim_nhds_subcover' U hU
  refine ⟨⋃ a ∈ s, C a.val a.property,
    s.isCompact_biUnion (fun a _ => hc a.val a.property),?_,?_⟩
  · intro x hx
    obtain ⟨a,_,ha⟩ := Set.mem_iUnion₂.mp hx
    exact hh a.val a.property ha
  intro t ht
  obtain ⟨a,ha,ht'⟩ := Set.mem_iUnion₂.mp (hs ht)
  obtain ⟨u,hu,h⟩ := hm a.val a.property t ht ht'
  exact ⟨u,Set.mem_iUnion₂.mpr ⟨a,ha,hu⟩,h⟩

end Data
end TJ.Flag
