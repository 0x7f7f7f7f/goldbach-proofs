import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCollapsedOwnerCriticalPower
import YesMetaZFC.Model.SetTheory.Source.Elementary

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (ambient : M.Models ZFC)

/-- Transport the subset formula through the actual elementary hull inclusion.
    Source transitivity ensures that its model quantifier sees every member
    of the source node. The candidate power node belongs to the same hull. -/
theoremₛ js_cover_compared_hull_relative_power_l
    {ω μ X R c d H S P : M.Domain}
    (hω : M.IsOmega ω) (trans : M.TransitiveSet X)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) c X R)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) c d X R H S)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω c d)
    (muHull : M.mem μ H) (powerHull : M.mem P H)
    (power : Source_d X μ P) :
    ∀ node, M.mem node H →
      (Rd_entry_d node P S ↔ ∀ element, M.mem element H →
        Rd_entry_d element node S → Rd_entry_d element μ S) := by
  intro node nodeHull
  have hullModel := smem_sub_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) source sub
  have nodeSource := sub.subset node nodeHull
  let φ : Formula 1 2 := Formula.subset (.bound 1) .newest
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (R := R) sub.source.2.1) 2 :=
    ⟨Fin.cases ⟨μ, sub.subset μ muHull⟩ (fun _ => ⟨node, nodeSource⟩),
      fun _ => ⟨node, nodeSource⟩⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (R := S) sub.target.2.1) 2 :=
    ⟨Fin.cases ⟨μ, muHull⟩ (fun _ => ⟨node, nodeHull⟩), fun _ => ⟨node, nodeHull⟩⟩
  have read := selem_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) hω sub elementary φ
    (by simp -implicitDefEqProofs [φ, Formula.subset, Definitional.Formula.FreeClosed])
    ρ η (Fin.cases rfl (fun _ => rfl))
  simp only [φ, Formula.satisfies_subset_iff] at read
  change (∀ x : {x // M.mem x X}, Rd_entry_d x.val node R → Rd_entry_d x.val μ R) ↔
    (∀ x : {x // M.mem x H}, Rd_entry_d x.val node S → Rd_entry_d x.val μ S) at read
  constructor
  · intro edge
    have ambientEdge := ((hullModel.2 node P).mp edge).2.2
    have subset := ((power node).mp ambientEdge).2
    have sourceRead : ∀ x : {x // M.mem x X},
        Rd_entry_d x.val node R → Rd_entry_d x.val μ R := by
      intro x entry
      exact (source.2 x.val μ).mpr ⟨x.property, sub.subset μ muHull,
        subset x.val ((source.2 x.val node).mp entry).2.2⟩
    exact fun x hx => read.mp sourceRead ⟨x, hx⟩
  · intro subset
    have sourceRead := read.mpr (fun x => subset x.val x.property)
    have literalSubset : M.MemberSubset node μ := by
      intro x hx
      have xX := trans node nodeSource x hx
      exact ((source.2 x μ).mp (sourceRead ⟨x, xX⟩
        ((source.2 x node).mpr ⟨xX, nodeSource, hx⟩))).2.2
    exact (hullModel.2 node P).mpr ⟨nodeHull, powerHull,
      (power node).mpr ⟨nodeSource, literalSubset⟩⟩

/-- Feed the derived row to the existing coded-hull collapse consumer.  The
    original base is `μ`; `base'` and `power'` are the images of that same base
    and of the actual source relative power in the common collapse shell. -/
theoremₛ js_cover_owner_power_numbering_to_collapse_of_compared_hull_l
    {ω μ cover sourceSet sourceRel sourceCode hullCode
      hullSet rel base length power numbering collapsed graph
      base' length' power' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode)
    (powerMem : M.mem power sourceSet)
    (sourcePower : Source_d sourceSet μ power)
    (iso : Wc_iso_d hullSet rel collapsed graph)
    (hullMem : M.mem hullSet sourceSet) (relMem : M.mem rel sourceSet)
    (lengthMem : M.mem length sourceSet)
    (hb : Rd_entry_d base base' graph) (hl : Rd_entry_d length length' graph)
    (hp : Rd_entry_d power power' graph)
    (baseEq : base = μ)
    (numberingMem : M.mem numbering sourceSet)
    (hullNumber : Sc_coded_hull_power_numbering_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) hullSet rel length power numbering)
    (graphMem : M.mem graph sourceSet)
    (length'Mem : M.mem length' sourceSet) (power'Mem : M.mem power' sourceSet) :
    ∃ transported, M.mem transported sourceSet ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) transported length' power' ∧
      Source_d collapsed base' power' := by
  subst base
  have baseHull : M.mem μ hullSet := (iso.function.bound_l hb).1
  have powerHull : M.mem power hullSet := (iso.function.bound_l hp).1
  have relative := js_cover_compared_hull_relative_power_l ambient
    source.omega source.transitive sourceModel sub elementary baseHull powerHull sourcePower
  exact js_cover_owner_power_numbering_to_collapse_of_coded_hull_l ambient source iso
    hullMem relMem lengthMem powerMem hb hl hp relative numberingMem hullNumber
    graphMem length'Mem power'Mem

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
