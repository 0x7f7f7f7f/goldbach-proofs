import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

/-! # Model identity on an ordinary comparison branch with only padding

The original successor maps are identities and the original limits have
representatives at earlier stages. Thus the root map is onto. Transitivity
then identifies its source and target as the same membership model.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_padding_prefix_onto_d / js_padding_prefix_onto_m (zero T Q G k v) in M :=
  ⟪Rd_entry_d(v, k, T) → ∀ f d X R, It_map_d(G, zero, v, f) → Rd_entry_d(v, d, Q) →
    KPair_d(d, X, R) → ∀ y ∈ X, ∃ x, Rd_entry_d(x, y, f)⟫

/-- In the original ordinary tree the maps from the root through a branch
    consisting of padding and limits are onto its literal models. -/
private theoremₛ js_local_core_padding_prefix_onto_l
    {ω zero c γ T Q G E k : M.Domain}
    (tree : It_tree_core_d Z ω c γ T Q G E) (empty : ∀ x, ¬ M.mem x zero)
    (noActive : ∀ {v j r b a d e p}, Rd_entry_d v k T → M.SuccessorOf v j →
      It_pred_d T r v → Rd_entry_d j b Q → Rd_entry_d r a Q → Rd_entry_d v d Q → It_map_d G r v e →
      Rd_entry_d j p E → It_active_d Z ω b a d e p → False) :
    ∀ v f d X R, Rd_entry_d v k T → It_map_d G zero v f → Rd_entry_d v d Q →
      KPair_d M d X R → ∀ y, M.mem y X → ∃ x, Rd_entry_d x y f := by
  let dia := tree.diagram
  let order := dia.order
  let φ : UnarySchema 5 := {
    code := closedₛ js_padding_prefix_onto_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest }
  let ρ : Env M 5 := ⟨Fin.cases zero (Fin.cases T (Fin.cases Q (Fin.cases G (fun _ => k)))), fun _ => zero⟩
  have sat v : φ.denote ρ v ↔ Js_padding_prefix_onto_d zero T Q G k v := by
    simp only [φ, schema_eval, js_padding_prefix_onto_sat_l Z.1]
    rfl
  suffices induction : ∀ v, (∀ w, M.mem w v → φ.denote ρ w) → φ.denote ρ v by
    intro v f d X R vk endMap tipRow pair y hy
    exact (sat v).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ induction v) vk f d X R endMap tipRow pair y hy
  intro v ih
  apply (sat v).mpr
  intro vk f d X R endMap tipRow pair y hy
  have hv := (order.bound v k vk).1
  obtain_dep ⟨X₀, R₀, tip⟩ := dia.models v d tipRow
  obtain ⟨sameX, sameR⟩ := kpair_injective_l M tip.1 pair
  subst X₀ R₀
  have liftEntry i g x (hi : M.mem i v) (iv : Rd_entry_d i v T)
      (incoming : It_map_d G i v g) (xy : Rd_entry_d x y g) : ∃ w, Rd_entry_d w y f := by
    have ik := order.trans i v k iv vk
    have hiγ := (order.bound i v iv).1
    obtain_dep ⟨a, ia⟩ := (dia.model_domain i).mp hiγ
    obtain_dep ⟨A, U, stage⟩ := dia.models i a ia
    obtain_dep ⟨p, fromRoot⟩ := dia.map_l Z (order.root_l Z empty i hiγ)
    have edge := dia.elementary i v g a A U d X R incoming ia tipRow stage tip
    obtain_dep ⟨w, wx⟩ := (sat i).mp (ih i hi) ik p a A U fromRoot ia stage.1 x
      (edge.1.1.input_mem_of_pairMember xy)
    exact ⟨w, dia.comp zero i v p g f fromRoot incoming endMap w x y wx xy⟩
  rcases (order.ordinal.mem hv).classify Z.1 with isEmpty | ⟨j, _, succ⟩ | limit
  · have same := Z.1.eq_of_same_members v zero (fun x => iff_of_false (isEmpty x) (empty x))
    subst v
    have self := dia.elementary zero zero f d X R d X R endMap tipRow tipRow tip tip
    obtain_dep ⟨y', _, yy⟩ := self.1.1.2.2 y hy
    exact ⟨y, (dia.identity zero f endMap y y' yy).symm ▸ yy⟩
  · obtain_dep ⟨r, b, a, q, e, p, pred, ownerRow, parentRow, stageRow, edge, move, kind⟩ :=
      tree.steps j v hv succ
    rcases kind with ⟨_, ownerIsParent, sameStage, identity⟩ | active
    · have above := order.ordinal.transitive v hv r pred.1
      have rv : Rd_entry_d r v T := (pred.2 r).mpr (Or.inr (order.refl r above))
      have parentCode := dia.model_function.2 r a b parentRow (ownerIsParent.symm ▸ ownerRow)
      have stageCode := dia.model_function.2 v q d stageRow tipRow
      have row : Rd_entry_d r d Q := (parentCode.trans (sameStage.symm.trans stageCode)) ▸ parentRow
      have step := dia.elementary r v e d X R d X R edge row tipRow tip tip
      obtain_dep ⟨y', _, yy⟩ := step.1.1.2.2 y hy
      exact liftEntry r e y pred.1 rv edge ((identity y y' yy).symm ▸ yy)
    · exact (noActive vk succ pred ownerRow parentRow stageRow edge move active).elim
  · obtain_dep ⟨i, hi, iv, g, edge, x, xy⟩ := tree.limits v hv limit d X R tipRow tip.1 y hy
    exact liftEntry i g x hi iv edge xy

/-- Even when there are arbitrarily many padding moves before an active
    step, its predecessor has the original model if its entire ancestor
    branch contains no active step. -/
theoremₛ js_local_core_padding_prefix_identity_l
    {ω zero c γ T Q G E k a W R X P : M.Domain}
    (tree : It_tree_core_d Z ω c γ T Q G E) (empty : ∀ x, ¬ M.mem x zero)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (parentRow : Rd_entry_d k a Q) (parent : Smem_d (kp_pair_l (ZF.modelsKP Z)) a X P) (tx : M.TransitiveSet X)
    (noActive : ∀ {v j r b a d e p}, Rd_entry_d v k T → M.SuccessorOf v j →
      It_pred_d T r v → Rd_entry_d j b Q → Rd_entry_d r a Q → Rd_entry_d v d Q → It_map_d G r v e →
      Rd_entry_d j p E → It_active_d Z ω b a d e p → False) :
    a = c ∧ ∃ u, It_map_d G zero k u ∧ ∀ x, M.mem x W → Rd_entry_d x x u := by
  let dia := tree.diagram
  have hk := (dia.model_domain k).mpr ⟨a, parentRow⟩
  obtain_dep ⟨u, fromRoot⟩ := dia.map_l Z (dia.order.root_l Z empty k hk)
  have map := dia.elementary zero k u c W R a X P fromRoot (tree.root zero empty) parentRow root.1 parent.1
  have onto := js_local_core_padding_prefix_onto_l Z tree empty noActive k u a X P
    (dia.order.refl k hk) fromRoot parentRow parent.1.1
  have fixed := mem_embedding_fixed_l Z tw map.1
    (fun _ _ _ _ hx hy => Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z tree.omega root parent map hx hy) tx onto
  have same := Z.1.eq_of_same_members X W (fun x => ⟨fixed.1 x, fun hx => by
    obtain_dep ⟨y, hy, xy⟩ := map.1.1.2.2 x hx
    exact (map.1.2 x y y xy (fixed.2 y hy)).symm ▸ hy⟩)
  subst X
  exact ⟨(smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 parent root).1, u, fromRoot, fixed.2⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
