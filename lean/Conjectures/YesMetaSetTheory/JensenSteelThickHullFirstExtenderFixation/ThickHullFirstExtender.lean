import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.SetTheory.FinitaryHullSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement

/-! # 厚壳比较中的首用扩张子

Jensen–Steel 4.27 的局部比较。先以原坍塌和延拓图计算首步像的低段，
再查右树上同一扩张子行。临界点界给出原比较图在该低段的恒等值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_thick_hull_first_image_l
    {ω α H Hbar W V P F A cH rH cW cV rV cP rP i e t j : M.Domain}
    (hω : M.IsOmega ω) (ordinal : M.IsOrdinal α) (lower : M.MemberSubset α H)
    (trans : M.TransitiveSet Hbar) (collapse : Mc_iso_d H Hbar F)
    (hull : M.MemberSubset H W) (aH : M.mem A H)
    (leftSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) cH Hbar rH)
    (middle : Smem_d (kp_pair_l (ZF.modelsKP Z)) cV V rV) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) cP P rP)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cH cP Hbar P i) (first : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cW cV W V e)
    (tail : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cV cP V P t) (composite : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) j)
    (compose : It_comp_d e t j)
    (leftFixed : ∀ x, M.mem x α → Rd_entry_d x x i)
    (tailFixed : ∀ x, M.mem x α → Rd_entry_d x x t)
    (agrees : ∀ a d, Rd_entry_d A a F → Rd_entry_d a d i → Rd_entry_d A d j) :
    ∃ a b d, Rd_entry_d A a F ∧ Rd_entry_d A b e ∧ Rd_entry_d a d i ∧
      Rd_entry_d b d t ∧ Rd_entry_d A d j ∧
      ∀ x, M.mem x α → (M.mem x b ↔ M.mem x A) := by
  have K := ZF.models_kpi_l Z
  obtain_dep ⟨a, aHbar, Aa⟩ := collapse.function.2.1 A aH
  obtain_dep ⟨b, bV, Ab⟩ := first.1.1.2.2 A (hull A aH)
  obtain_dep ⟨d, _, ad⟩ := left.1.1.2.2 a aHbar
  obtain_dep ⟨d', _, bd'⟩ := tail.1.1.2.2 b bV
  have Ad := agrees a d Aa ad
  have Ad' := (compose.2 A d').mpr ⟨b, Ab, bd'⟩
  have equal := composite.2 A d' d Ad' Ad
  subst d'
  refine ⟨a, b, d, Aa, Ab, ad, bd', Ad, ?_⟩
  intro x hx
  obtain_dep ⟨y, _, xy⟩ := collapse.function.2.1 x (lower x hx)
  have fixes := mc_fixed_transitive_l K ordinal.transitive lower hx
    (collapse.toMc_map_d.canonical_l K trans xy)
  subst y
  have hullTrace := collapse.member x A x a xy Aa
  have leftTrace := Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω leftSource target left (leftFixed x hx) ad
  have tailTrace := Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω middle target tail (tailFixed x hx) bd'
  exact tailTrace.trans (leftTrace.symm.trans hullTrace.symm)

/-- 原树首步及其在栈上的延拓共用同一个扩张子。若原序列对此扩张子的
    低临界点排除了 A 的反射，则临界点至少为 α，原图及栈上复合图均逐点固定 α 以下。 -/
theoremₛ js_thick_hull_first_extender_fixed_l
    {ω c₀ θ T Q G E n s k m q κ ℓ U f g h cO cX cY O X Y rO rX rY
      α H Hbar W V P F A cH rH cW cV rV cP rP i e t j seq row index
      labels skolem seed : M.Domain}
    (tree : It_tree_d Z ω c₀ θ T Q G E) (sθ : M.mem s θ) (successor : M.SuccessorOf s n)
    (predecessor : It_pred_d T k s) (move : Rd_entry_d n q E) (payload : It_payload_d q κ ℓ U)
    (ownerRow : Rd_entry_d n cO Q) (parentRow : Rd_entry_d k cX Q) (tipRow : Rd_entry_d s cY Q)
    (firstArrow : It_map_d G k s f) (tailArrow : It_map_d G s m g) (rightArrow : It_map_d G k m h)
    (ownerMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) cO O rO) (ownerTrans : M.TransitiveSet O) (power : Sc_power_d O)
    (parentMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) cX X rX) (parentTrans : M.TransitiveSet X)
    (tipMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) cY Y rY) (tipTrans : M.TransitiveSet Y)
    (ordinal : M.IsOrdinal α) (seedLower : M.MemberSubset α seed)
    (trans : M.TransitiveSet Hbar) (collapse : Mc_iso_d H Hbar F)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω W labels skolem seed H) (aH : M.mem A H)
    (leftSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) cH Hbar rH)
    (middle : Smem_d (kp_pair_l (ZF.modelsKP Z)) cV V rV) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) cP P rP)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cH cP Hbar P i) (first : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cW cV W V e)
    (tail : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cV cP V P t) (composite : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) j) (compose : It_comp_d e t j)
    (extendFirst : ∀ x y, Rd_entry_d x y f → Rd_entry_d x y e)
    (extendTail : ∀ x y, Rd_entry_d x y g → Rd_entry_d x y t)
    (leftFixed : ∀ x, M.mem x α → Rd_entry_d x x i)
    (tailFixed : ∀ x, M.mem x α → Rd_entry_d x x g)
    (agrees : ∀ a d, Rd_entry_d A a F → Rd_entry_d a d i → Rd_entry_d A d j)
    (onSequence : M.mem row seq) (sequenceData : Rd_triple_d row index κ U)
    (nonreflect : ∀ r d p μ L E' b, M.mem r seq → Rd_triple_d r d μ E' →
      Rd_entry_d n p E → It_payload_d p μ L E' → M.mem μ α →
      Rd_entry_d A b e → ¬ (∀ x, M.mem x α → (M.mem x b ↔ M.mem x A))) :
    ¬ M.mem κ α ∧ (∀ x, M.mem x α → Rd_entry_d x x h ∧ Rd_entry_d x x j) ∧
    ∃ a b d, Rd_entry_d A a F ∧ Rd_entry_d A b e ∧ Rd_entry_d a d i ∧
      Rd_entry_d b d t ∧ Rd_entry_d A d j ∧
      ∀ x, M.mem x α → (M.mem x b ↔ M.mem x A) := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨k₀,cO₀,cX₀,cY₀,f₀,q₀,actualPred,actualOwner,actualParent,actualTip,
    actualArrow,actualMove,step⟩ := tree.steps n s sθ successor
  have samePred := actualPred.unique_l Z tree.diagram.order predecessor sθ
  subst k₀
  have sameArrow := tree.diagram.map_unique_l Z actualArrow firstArrow
  subst f₀
  have sameMove := tree.move_function.2 n q₀ q actualMove move
  subst q₀
  have sameOwner := tree.diagram.model_function.2 n cO₀ cO actualOwner ownerRow
  have sameParent := tree.diagram.model_function.2 k cX₀ cX actualParent parentRow
  have sameTip := tree.diagram.model_function.2 s cY₀ cY actualTip tipRow
  subst cO₀ cX₀ cY₀
  have active : It_active_d Z ω cO cX cY f q := by
    rcases step with ⟨empty, _, _, _⟩ | activity
    · obtain_dep ⟨_, pair, _⟩ := payload
      obtain_dep ⟨a, _, _, _, members⟩ := pair
      exact (empty a ((members a).mpr (Or.inl rfl))).elim
    · exact activity
  obtain_dep ⟨O₀,rO₀,_,originalOwner,owner⟩ := (tree.sources n cO ownerRow).mem_l Z
    ⟨O,rO,ownerMem,ownerTrans⟩
  obtain_dep ⟨X₀,rX₀,_,originalParent,parent⟩ := (tree.sources k cX parentRow).mem_l Z
    ⟨X,rX,parentMem,parentTrans⟩
  obtain ⟨sameO,sameRO⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) originalOwner.1 ownerMem.1
  obtain ⟨sameX,sameRX⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) originalParent.1 parentMem.1
  subst O₀ rO₀ X₀ rX₀
  obtain_dep ⟨loc,agreement,ultra⟩ := active.read_l Z owner parent ownerMem parentMem tipMem tipTrans payload
  have oκ := (loc.ordinals_l kp owner.transitive owner.code).1
  obtain_dep ⟨_,κO,_,_,pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  have κL : M.mem κ ℓ := pre.1.2.2.2.2.1
  obtain_dep ⟨_,ownerκ⟩ := owner.rebase_l κO (oκ.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l Z owner.omega owner.transitive ownerMem owner.theory κO oκ)
  obtain_dep ⟨_,parentκ⟩ := agreement.subset_l.alphabet_l Z ownerκ parent oκ
  have reverse : Ea_agree_d ω κ X O := fun len D B hlen space sub =>
    (agreement len D B hlen space sub).symm
  have measures := (loc.measures_l Z owner.omega (ownerκ.read_source_l Z) ownerκ.code
    ownerκ.theory (fun _ D _ hD _ => power D hD)).transfer_l agreement
  have map := ultra.elementary_l Z parentMem.1 tipMem.1
  obtain_dep ⟨κ', _, image⟩ := map.1.1.2.2 κ parentκ.cardinal_mem
  have critical := ultra.critical_l Z parentκ measures ownerκ reverse loc κL parentMem tipMem image
  have lower : M.MemberSubset α H := fun x hx => hull.1 x (seedLower x hx)
  obtain_dep ⟨a,b,d,Aa,Ab,ad,bd,Ad,trace⟩ := js_thick_hull_first_image_l Z tree.omega ordinal lower
    trans collapse hull.2.1 aH leftSource middle target left first tail composite compose
    leftFixed (fun x hx => extendTail x x (tailFixed x hx)) agrees
  have bound : ¬ M.mem κ α := fun below =>
    nonreflect row index q κ ℓ U b onSequence sequenceData move payload below Ab trace
  refine ⟨bound, ?_, a, b, d, Aa, Ab, ad, bd, Ad, trace⟩
  intro x hx
  have xκ : M.mem x κ := by
    rcases KP.ordinal_trichotomy_l kp ordinal critical.ordinal with equal | below | above
    · exact equal ▸ hx
    · exact critical.ordinal.transitive α below x hx
    · exact (bound above).elim
  have fixedFirst := critical.fixed x xκ
  have fixedTail := tailFixed x hx
  exact ⟨tree.diagram.comp k s m f g h firstArrow tailArrow rightArrow x x x fixedFirst fixedTail,
    (compose.2 x x).mpr ⟨x, extendFirst x x fixedFirst, extendTail x x fixedTail⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
