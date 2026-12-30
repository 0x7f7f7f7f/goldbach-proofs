import YesMetaZFC.Model.SetTheory.Source.Presentation
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerRelativePowerSmallRankSource

/-! # Transport a hull-relative power numbering through a Mostowski collapse -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

/-- Read back the subsets in the transitive collapse from the relative power
node of the coded hull, using its relation to express the subset predicate. -/
theoremₛ js_cover_relative_power_of_coded_hull_collapse_l
    {hull rel collapsed graph base power base' power' : host.Domain}
    (iso : Wc_iso_d hull rel collapsed graph)
    (hb : Rd_entry_d base base' graph) (hp : Rd_entry_d power power' graph)
    (relative : ∀ p, host.mem p hull →
      (Rd_entry_d p power rel ↔ ∀ a, host.mem a hull →
        Rd_entry_d a p rel → Rd_entry_d a base rel)) :
    Source_d collapsed base' power' := by
  have member a b x y (hax : Rd_entry_d a x graph) (hby : Rd_entry_d b y graph) :=
    iso.member a (iso.function.bound_l hax).1 b (iso.function.bound_l hby).1
      x (iso.function.bound_l hax).2 y (iso.function.bound_l hby).2 hax hby
  intro p'
  constructor
  · intro hp'
    have hp'Collapsed := iso.transitive power' (iso.function.bound_l hp).2 p' hp'
    obtain_dep ⟨p, hpHull, hpp'⟩ := iso.onto p' hp'Collapsed
    refine ⟨hp'Collapsed, ?_⟩
    intro a' ha'
    obtain_dep ⟨a, haHull, haa'⟩ := iso.onto a' (iso.transitive p' hp'Collapsed a' ha')
    exact (member a base a' base' haa' hb).mp
      ((relative p hpHull).mp ((member p power p' power' hpp' hp).mpr hp')
        a haHull ((member a p a' p' haa' hpp').mpr ha'))
  · rintro ⟨hp'Collapsed, subset⟩
    obtain_dep ⟨p, hpHull, hpp'⟩ := iso.onto p' hp'Collapsed
    apply (member p power p' power' hpp' hp).mp
    apply (relative p hpHull).mpr
    intro a haHull hap
    obtain_dep ⟨a', _, haa'⟩ := iso.function.2.1 a haHull
    exact (member a base a' base' haa' hb).mpr (subset a'
      ((member a p a' p' haa' hpp').mp hap))

/-- Separate the exact transported graph over the source-owned rectangle.
The two bounded witnesses are the original index and the original value. -/
theoremₛ js_cover_owner_power_numbering_to_collapse_l
    {ω μ cover sourceSet sourceRel hull rel base length power numbering
      indices values collapsed graph base' length' power' : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (iso : Wc_iso_d hull rel collapsed graph)
    (hb : Rd_entry_d base base' graph) (hl : Rd_entry_d length length' graph)
    (hp : Rd_entry_d power power' graph)
    (relative : ∀ p, host.mem p hull →
      (Rd_entry_d p power rel ↔ ∀ a, host.mem a hull →
        Rd_entry_d a p rel → Rd_entry_d a base rel))
    (indexSet : ∀ a, host.mem a indices ↔ host.mem a hull ∧ Rd_entry_d a length rel)
    (valueSet : ∀ a, host.mem a values ↔ host.mem a hull ∧ Rd_entry_d a power rel)
    (number : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering indices values)
    (graphMem : host.mem graph sourceSet)
    (numberMem : host.mem numbering sourceSet)
    (indicesMem : host.mem indices sourceSet) (valuesMem : host.mem values sourceSet)
    (length'Mem : host.mem length' sourceSet) (power'Mem : host.mem power' sourceSet) :
    ∃ transported, host.mem transported sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) transported length' power' ∧
      Source_d collapsed base' power' ∧
      ∀ i z, Rd_entry_d i z transported ↔
        ∃ x, host.mem x indices ∧ ∃ y, host.mem y values ∧
          Rd_entry_d x i graph ∧ Rd_entry_d x y numbering ∧ Rd_entry_d y z graph := by
  obtain_dep ⟨_, model⟩ := source.code
  have member a b x y (hax : Rd_entry_d a x graph) (hby : Rd_entry_d b y graph) :=
    iso.member a (iso.function.bound_l hax).1 b (iso.function.bound_l hby).1
      x (iso.function.bound_l hax).2 y (iso.function.bound_l hby).2 hax hby
  have image (pred node imageNode : host.Domain)
      (hnode : Rd_entry_d node imageNode graph)
      (predecessors : ∀ a, host.mem a pred ↔ host.mem a hull ∧ Rd_entry_d a node rel) :
      (∀ a x, Rd_entry_d a x graph → (host.mem a pred ↔ host.mem x imageNode)) ∧
      (∀ x, host.mem x imageNode → ∃ a, host.mem a pred ∧ Rd_entry_d a x graph) := by
    have test a x (ha : Rd_entry_d a x graph) : host.mem a pred ↔ host.mem x imageNode :=
      ⟨fun h => (member a node x imageNode ha hnode).mp ((predecessors a).mp h).2,
        fun h => (predecessors a).mpr ⟨(iso.function.bound_l ha).1,
          (member a node x imageNode ha hnode).mpr h⟩⟩
    refine ⟨test, ?_⟩
    intro x hx
    obtain_dep ⟨a, _, ha⟩ :=
      iso.onto x (iso.transitive imageNode (iso.function.bound_l hnode).2 x hx)
    exact ⟨a, (test a x ha).mpr hx, ha⟩
  have index := image indices length length' hl indexSet
  have value := image values power power' hp valueSet
  have graphBij := iso.bijection_l (ZF.modelsKP (ZFC.models_zf_l ambient))
  let ρ : Env host 4 :=
    ⟨Fin.cases graph (Fin.cases numbering (Fin.cases indices (fun _ => values))),
      fun _ => values⟩
  let φ : BinarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 4) (Formula.existsMem (.bound 6)
      (.conj (rd_entry0_m (.bound 1) (.bound 3) (.bound 4))
        (.conj (rd_entry0_m (.bound 1) .newest (.bound 5))
          (rd_entry0_m .newest (.bound 2) (.bound 4))))) }
  have sat i z : φ.denote ρ i z ↔
      ∃ x, host.mem x indices ∧ ∃ y, host.mem y values ∧
        Rd_entry_d x i graph ∧ Rd_entry_d x y numbering ∧ Rd_entry_d y z graph := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l (ZFC.models_zf_l ambient).1]
    rfl
  obtain_dep ⟨transported, owned, relation, read⟩ :=
    sc_relation_source_l (ZFC.models_zf_l ambient) source.omega source.transitive model source.theory φ
      (by
        simp only [schema_read, φ]
        exact .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
          (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))
      ρ (Fin.cases graphMem (Fin.cases numberMem (Fin.cases indicesMem (fun _ => valuesMem))))
      length'Mem power'Mem
  have evaluation i z : Rd_entry_d i z transported ↔
      ∃ x, host.mem x indices ∧ ∃ y, host.mem y values ∧
        Rd_entry_d x i graph ∧ Rd_entry_d x y numbering ∧ Rd_entry_d y z graph := by
    rw [read i z, sat i z]
    exact ⟨fun h => h.2.2, fun h => by
      obtain_dep ⟨x, hx, y, hy, hxi, hxy, hyz⟩ := h
      exact ⟨(index.1 x i hxi).mp hx, (value.1 y z hyz).mp hy, x, hx, y, hy, hxi, hxy, hyz⟩⟩
  have total i (hi : host.mem i length') :
      ∃ z, host.mem z power' ∧ Rd_entry_d i z transported := by
    obtain_dep ⟨x, hx, hxi⟩ := index.2 i hi
    obtain_dep ⟨y, hy, hxy⟩ := number.1.1.2.2 x hx
    obtain_dep ⟨z, _, hyz⟩ := iso.function.2.1 y ((valueSet y).mp hy).1
    exact ⟨z, (value.1 y z hyz).mp hy, (evaluation i z).mpr ⟨x, hx, y, hy, hxi, hxy, hyz⟩⟩
  have single i z z' (hiz : Rd_entry_d i z transported) (hiz' : Rd_entry_d i z' transported) :
      z = z' := by
    obtain_dep ⟨x, _, y, _, hxi, hxy, hyz⟩ := (evaluation i z).mp hiz
    obtain_dep ⟨x', _, y', _, hx'i, hx'y', hy'z'⟩ := (evaluation i z').mp hiz'
    have eqX := graphBij.1.2 x x' i hxi hx'i
    subst x'
    have eqY := number.1.1.1.2 x y y' hxy hx'y'
    subst y'
    exact graphBij.1.1.1.2 y z z' hyz hy'z'
  have injective i i' z (hiz : Rd_entry_d i z transported) (hi'z : Rd_entry_d i' z transported) :
      i = i' := by
    obtain_dep ⟨x, _, y, _, hxi, hxy, hyz⟩ := (evaluation i z).mp hiz
    obtain_dep ⟨x', _, y', _, hx'i', hx'y', hy'z⟩ := (evaluation i' z).mp hi'z
    have eqY := graphBij.1.2 y y' z hyz hy'z
    subst y'
    have eqX := number.1.2 x x' y hxy hx'y'
    subst x'
    exact graphBij.1.1.1.2 x i i' hxi hx'i'
  have onto z (hz : host.mem z power') :
      ∃ i, host.mem i length' ∧ Rd_entry_d i z transported := by
    obtain_dep ⟨y, hy, hyz⟩ := value.2 z hz
    obtain_dep ⟨x, hx, hxy⟩ := number.2 y hy
    obtain_dep ⟨i, _, hxi⟩ := iso.function.2.1 x ((indexSet x).mp hx).1
    exact ⟨i, (index.1 x i hxi).mp hx, (evaluation i z).mpr ⟨x, hx, y, hy, hxi, hxy, hyz⟩⟩
  have function : host.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) transported length' power' := by
    refine ⟨⟨relation, single⟩, fun i => ⟨?_, ?_⟩, total⟩
    · intro hi
      obtain_dep ⟨z, _, hiz⟩ := total i hi
      exact ⟨z, hiz⟩
    · rintro ⟨z, hiz⟩
      exact ((read i z).mp hiz).1
  exact ⟨transported, owned, ⟨⟨function, injective⟩, onto⟩,
    js_cover_relative_power_of_coded_hull_collapse_l iso hb hp relative, evaluation⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
