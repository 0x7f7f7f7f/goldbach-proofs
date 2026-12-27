import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickHullDef
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # Common fixed points in the weasel-root comparison

The equalizer of two actual comparison graphs is a set in the background
model. It is closed under the original finitary operations when both graphs
transport their evaluations to the same target. A thick set of common fixed
points therefore forces the graphs to agree on `Defᵂ`.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Steel CMIP 5.1 and 6.11. Read the common fixed points directly from the
    two actual maps. The Skolem evaluation hypothesis transports one primitive
    table entry at a time. The agreement of the lifted parameter tuples follows
    from preservation of each entry and the fixed internal natural numbers. -/
theoremₛ js_local_core_def_common_image_l
    {ω W R Y S b d f g T D K K' U : M.Domain}
    (hw : M.IsOmega ω) (ωW : M.mem ω W) (tw : M.TransitiveSet W) (ty : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) b W R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d W Y f) (right : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d W Y g)
    (terms : M.MemberSubset T ω) (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D W)
    (targetGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) K')
    (finiteInside : ∀ n s, M.mem n ω → Fn0_d n W s →
      M.mem s W ∧ ∃ A, M.mem A W ∧ Fn0_d n A s)
    (transport : ∀ {j t s p x s' x'}, (j = f ∨ j = g) → Rd_entry_d t t j →
      M.mem t T → KPair_d M p t s → Rd_entry_d p x K → Rd_entry_d s s' j →
      Rd_entry_d x x' j → ∃ p', KPair_d M p' t s' ∧ Rd_entry_d p' x' K')
    (thick : ∀ Δ, (∀ x, M.mem x Δ ↔ M.mem x W ∧ Rd_entry_d x x f ∧ Rd_entry_d x x g) → M.mem Δ U) :
    ∀ x, Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W T K U x → ∃ y, Rd_entry_d x y f ∧ Rd_entry_d x y g := by
  obtainₛ Δ, fixed := ⟪x ∈ W | Rd_entry_d(x, x, f) ∧ Rd_entry_d(x, x, g)⟫
  obtainₛ A, agree := ⟪x ∈ W | ∃ y, Rd_entry_d(x, y, f) ∧ Rd_entry_d(x, y, g)⟫
  have deltaW : M.MemberSubset Δ W := fun x hx => ((fixed x).mp hx).1
  have seed : M.MemberSubset Δ A := by
    intro x hx
    obtain ⟨xW, fx, gx⟩ := (fixed x).mp hx
    exact (agree x).mpr ⟨xW, x, fx, gx⟩
  have leftNat := left.natural_l Z hw tw ty source target ωW
  have rightNat := right.natural_l Z hw tw ty source target ωW
  have closed : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T K A := by
    intro x value
    obtain_dep ⟨n, s, t, p, hn, hs, ht, hp, px⟩ := value
    have sInW := hs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (fun y hy => ((agree y).mp hy).1)
    obtain_dep ⟨sW, B, BW, seq⟩ := finiteInside n s hn (fn0_of_function_l (ZF.modelsKP Z) sInW)
    obtain_dep ⟨BL, _, bbL⟩ := left.1.1.2.2 B BW
    obtain_dep ⟨BR, _, bbR⟩ := right.1.1.2.2 B BW
    obtain_dep ⟨sL, _, ssL⟩ := left.1.1.2.2 s sW
    obtain_dep ⟨sR, _, ssR⟩ := right.1.1.2.2 s sW
    have leftSeq := (left.function_l Z hw tw ty source target (leftNat n hn) bbL ssL).mp seq
    have rightSeq := (right.function_l Z hw tw ty source target (rightNat n hn) bbR ssR).mp seq
    have sameTuple : sL = sR := leftSeq.ext_l Z.1 rightSeq (by
      intro i hi
      have iω := (hw.transitive (ZF.modelsKP Z)) n hn i hi
      obtain_dep ⟨a, aA, ia⟩ := hs.2.2 i hi
      obtain_dep ⟨_, y, ayL, ayR⟩ := (agree a).mp aA
      refine ⟨y, ?_, ?_⟩
      · exact (left.entry_l Z hw tw ty source target (leftNat i iω) ayL ssL).mp ia
      · exact (right.entry_l Z hw tw ty source target (rightNat i iω) ayR ssR).mp ia)
    have xW := sourceGraph.output_mem_of_pairMember px
    obtain_dep ⟨xL, _, xxL⟩ := left.1.1.2.2 x xW
    obtain_dep ⟨xR, _, xxR⟩ := right.1.1.2.2 x xW
    obtain_dep ⟨pL, pairL, pxL⟩ := transport (Or.inl rfl) (leftNat t (terms t ht)) ht hp px ssL xxL
    obtain_dep ⟨pR, pairR, pxR⟩ := transport (Or.inr rfl) (rightNat t (terms t ht)) ht hp px ssR xxR
    have key := kpair_unique_l M Z.1 pairL (sameTuple.symm ▸ pairR)
    have sameValue := targetGraph.2 pR xL xR (key ▸ pxL) pxR
    exact (agree x).mpr ⟨xW, xL, xxL, sameValue.symm ▸ xxR⟩
  obtain_dep ⟨_, _, H, _, _, _, _, _, hull⟩ := ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hw (T := T) sourceGraph deltaW
  have memberU := thick Δ fixed
  intro x defMember
  have xH := defMember.2 Δ memberU H hull
  exact ((agree x).mp (hull.2.2.2 A seed closed x xH)).2

/-- The two actual terminal graphs cannot have different first moved
    ordinals if they agree on `Defᵂ` and the first one moves below `α`. -/
theoremₛ js_local_core_compare_critical_l
    {ω W Y b d f g α κ κ' μ ν : M.Domain}
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d W Y f) (right : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d W Y g)
    (oα : M.IsOrdinal α) (rightOrdinal : M.IsOrdinal κ') (κα : M.mem κ α)
    (agrees : ∀ x, M.mem x α → ∃ y, Rd_entry_d x y f ∧ Rd_entry_d x y g)
    (fMoves : Rd_entry_d κ μ f) (fDifferent : κ ≠ μ)
    (gMoves : Rd_entry_d κ' ν g) (gDifferent : κ' ≠ ν)
    (fFixed : ∀ x, M.mem x κ → Rd_entry_d x x f)
    (gFixed : ∀ x, M.mem x κ' → Rd_entry_d x x g) : κ = κ' := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (oα.mem κα) rightOrdinal with eq | leftBelowRight | rightBelowLeft
  · exact eq
  · obtain_dep ⟨y, fy, gy⟩ := agrees κ κα
    have ey := right.1.1.1.2 κ y κ gy (gFixed κ leftBelowRight)
    exact (fDifferent (left.1.1.1.2 κ κ μ (ey ▸ fy) fMoves)).elim
  · obtain_dep ⟨y, fy, gy⟩ := agrees κ' (oα.transitive κ κα κ' rightBelowLeft)
    have ey := left.1.1.1.2 κ' y κ' fy (fFixed κ' rightBelowLeft)
    exact (gDifferent (right.1.1.1.2 κ' κ' ν (ey ▸ gy) gMoves)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
