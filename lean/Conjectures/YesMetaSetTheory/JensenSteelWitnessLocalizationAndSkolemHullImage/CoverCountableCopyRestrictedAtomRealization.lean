import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverCountableCopyShortRestrictionFamily
import Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests.CoverCountableTestRecords

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ Js_countable_measure_record_d.restrict_l
    {ω L B K K' π : M.Domain} {v : Fin 26 → M.Domain} {w : Fin 8 → M.Domain}
    (short : Fn0_d (w 0) B (w 1))
    (record : Js_countable_measure_record_d ω L K K' π v w) :
    Js_countable_measure_record_d ω B K K' π v w := by
  obtain_dep ⟨hn, hc, fq₀, p₀, fq₁, p₁, fq₂, p₂, space, edge, hit, sub, test⟩ := record
  exact ⟨hn, short, fq₀, p₀.retarget_l short, fq₁, p₁.retarget_l short,
    fq₂, p₂.retarget_l short, space, edge, hit, sub, test⟩

theoremₛ js_cover_countable_measure_record_exists_injective_l
    {ω N V V₀ δ P P' π L K K' : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    {v : Fin 26 → M.Domain} (atom : Js_countable_measure_atom_d ω L π v) :
    ∃ w : Fin 8 → M.Domain, Js_countable_measure_record_d ω L K K' π v w ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) (w 1) (w 0) L := by
  obtain_dep ⟨n, c, q₀, q₁, q₂, D, T, T', hn, hc, f₀, p₀, f₁, p₁, f₂, p₂,
      space, edge, hit, read⟩ :=
    js_cover_countable_first_measure_row_l Z hw tN tV emb rud rank limit power ωL low upper
      fixedω fixed imageK spaces atom.length₀ atom.length₁ atom.length₂
      atom.support₀ atom.support₁ atom.support₂ atom.domain₀ atom.domain₁ atom.domain₂
      atom.function₀ atom.function₁ atom.function₂ atom.support_bound atom.family_bound
      atom.subset_bound atom.component_bound
  let w : Fin 8 → M.Domain := fun i => [n, c, q₀, q₁, q₂, D, T, T'].get i
  refine ⟨w, ⟨hn, fn0_of_function_l (ZF.modelsKP Z) hc.1, f₀, p₀, f₁, p₁, f₂, p₂, space, edge, hit,
    fun s hs => ((read s).mp hs).1,
    fun s hs => (read s).trans ⟨And.right, fun yes => ⟨hs, yes⟩⟩⟩, hc⟩

include Z in
theoremₛ js_countable_measure_record_short_support_l
    {ω L B K K' π : M.Domain} {v : Fin 26 → M.Domain} {w : Fin 8 → M.Domain}
    (hw : M.IsOmega ω) (hL : M.IsOrdinal L) (hB : M.IsOrdinal B)
    (record : Js_countable_measure_record_d ω L K K' π v w)
    (nonempty : ∃ i x, Rd_entry_d i x (w 1))
    (supportBound : ∀ n ξ, M.mem n ω → Fn0_d n L (w 1) →
      Js_finite_support_maximum_d L (w 1) n ξ → M.mem ξ B) :
    Fn0_d (w 0) B (w 1) := by
  obtain_dep ⟨hn, hc, fq₀, p₀, fq₁, p₁, fq₂, p₂, space, edge, hit, sub, test⟩ := record
  obtain_dep ⟨ξ, maximum⟩ := js_support_maximum_l Z hw hn hL hc nonempty
  have hξB := supportBound (w 0) ξ hn hc maximum
  have coordinatesB i x (hix : Rd_entry_d i x (w 1)) : M.mem x B := by
    rcases maximum.2.2.2 i x (hc.bound_l hix).1 hix with same | before
    · subst x
      exact hξB
    · exact hB.transitive ξ hξB x before
  have fnB : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) (w 1) (w 0) B := by
    refine ⟨(fn0_function_l (ZF.modelsKP Z) hc).1, (fn0_function_l (ZF.modelsKP Z) hc).2.1, ?_⟩
    intro i hi
    obtain_dep ⟨x, _, hix⟩ := (fn0_function_l (ZF.modelsKP Z) hc).2.2 i hi
    exact ⟨x, coordinatesB i x hix, hix⟩
  exact fn0_of_function_l (ZF.modelsKP Z) fnB

theoremₛ js_restricted_representative_read_l
    {ω κ L B X R F J O Zcode A p T V q C W
      J₀ O₀ Z₀ A₀ p₀ T₀ V₀ q₀ C₀ W₀ G g a f η : M.Domain}
    (family : Em_source_d ω κ L X F)
    (family₀ : Em_source_d ω κ B X G)
    (below : M.MemberSubset B L)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Zcode A p T V)
    (limit : Di_limit_d A p T V q C W)
    (small : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R G J₀ O₀ Z₀ A₀ p₀ T₀ V₀)
    (limit₀ : Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀)
    (read : ∀ a f E E', Ep_repr_d q₀ a f E →
      (Rd_entry_d E E' g ↔ Ep_repr_d q a f E'))
    {n : M.Domain} (hn : M.mem n ω) (ha : Fn0_d n B a)
    (hinj : ∀ i j x, Rd_entry_d i x a → Rd_entry_d j x a → i = j)
    (repr : Ep_repr_d q a f η) :
    ∃ E, Ep_repr_d q₀ a f E ∧ Rd_entry_d E η g := by
  obtain_dep ⟨hfX, m, hm, haL, D, hD, hff⟩ := repr.source_l Z family full limit
  have sameDomain : m = n := haL.domain_eq_l Z.1 (ha.mono_target_l below)
  subst m
  have haJ₀ := (small.indices a).mpr ⟨n, hn, ha, hinj⟩
  obtain_dep ⟨E, _, short⟩ :=
    ep_repr_exists_l Z family₀ small limit₀ haJ₀ ha hD hfX hff
  exact ⟨E, short, (read a f E η short).mpr repr⟩

theoremₛ js_cover_countable_restricted_atom_record_l
    {ω κ N V V₀ δ P P' π L B K K' Ksource X R F J O Zcode A p T Vtable q C W c : M.Domain}
    (hw : M.IsOmega ω) (hL : M.IsOrdinal L) (hB : M.IsOrdinal B)
    (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limitOrdinal : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksource X R)
    (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F)
    (below : M.MemberSubset B L)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Zcode A p T Vtable)
    (limit : Di_limit_d A p T Vtable q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W)
    {v : Fin 26 → M.Domain} (atom : Js_countable_measure_atom_d ω L π v)
    (nonempty : ∃ i x, Rd_entry_d i x (v 3) ∨ Rd_entry_d i x (v 4) ∨
      Rd_entry_d i x (v 5))
    (supportBound : ∀ n a ξ, M.mem n ω → Fn0_d n L a →
      Js_finite_support_maximum_d L a n ξ → M.mem ξ B) :
    ∃ H G q₀ g Z₀ w Measure d₀ d₁,
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H ∧
      Em_source_d ω κ B X G ∧
      Js_countable_measure_record_d ω L K K' π v w ∧
      Js_countable_measure_record_d ω B K K' π v w ∧
      Js_countable_measure_atom_d ω B π v ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) (w 1) (w 0) B ∧
      Rd_entry_d (w 1) Measure F ∧ Rd_entry_d (w 1) Measure G ∧
      Rd_entry_d (w 1) d₀ Z₀ ∧ Rd_entry_d (w 1) d₁ Zcode ∧
      Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F (w 1) d₁ ∧
      Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R G (w 1) d₀ ∧ d₀ = d₁ ∧
      ∀ f η, Ep_repr_d q (w 1) f η → ∃ E,
        Ep_repr_d q₀ (w 1) f E ∧ Rd_entry_d E η g := by
  obtain_dep ⟨H, G, J₀, O₀, Z₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g,
      supports, restriction, family₀, _, small, limit₀, _, _, _, read, _,
      oldComponent⟩ :=
    js_short_restriction_family_l Z source family coherent below full limit model
  obtain_dep ⟨w, record, injective⟩ :=
    js_cover_countable_measure_record_exists_injective_l Z hw tN tV emb rud rank
      limitOrdinal power ωL low upper fixedω fixed imageK spaces atom
  have recordData := record
  obtain_dep ⟨hn, hc, fq₀, p₀, fq₁, p₁, fq₂, p₂, space, edge, hit, sub, test⟩ := recordData
  have commonNonempty : ∃ i x, Rd_entry_d i x (w 1) := by
    rcases nonempty with ⟨i, x, hix | hix | hix⟩
    · obtain_dep ⟨r, hr, hrx⟩ := (p₀.entry_l fq₀ hc).mp hix
      exact ⟨r, x, hrx⟩
    · obtain_dep ⟨r, hr, hrx⟩ := (p₁.entry_l fq₁ hc).mp hix
      exact ⟨r, x, hrx⟩
    · obtain_dep ⟨r, hr, hrx⟩ := (p₂.entry_l fq₂ hc).mp hix
      exact ⟨r, x, hrx⟩
  have shortSupport : Fn0_d (w 0) B (w 1) :=
    js_countable_measure_record_short_support_l Z hw hL hB record commonNonempty
      (fun n ξ hn ha maximum => supportBound n (w 1) ξ hn ha maximum)
  have shortRecord : Js_countable_measure_record_d ω B K K' π v w :=
    Js_countable_measure_record_d.restrict_l shortSupport record
  have shortInjective : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) (w 1) (w 0) B :=
    ⟨fn0_function_l (ZF.modelsKP Z) shortSupport, fun i j x hi hj => injective.2 i j x hi hj⟩
  have shortRecordData := shortRecord
  obtain_dep ⟨_, _, _, sp₀, _, sp₁, _, sp₂, _, _, _, _, _⟩ := shortRecordData
  have shortAtom : Js_countable_measure_atom_d ω B π v :=
    ⟨atom.length₀, atom.length₁, atom.length₂, sp₀.1, sp₁.1, sp₂.1,
      atom.domain₀, atom.domain₁, atom.domain₂, atom.function₀, atom.function₁,
      atom.function₂, atom.source₀, atom.source₁, atom.source₂, atom.support_bound,
      atom.family_bound, atom.subset_bound, atom.component_bound⟩
  have haJ₀ := (small.indices (w 1)).mpr ⟨w 0, hn, shortSupport, shortInjective.2⟩
  obtain_dep ⟨d₀, d₁, ad₀, ad₁, same, _⟩ := oldComponent (w 1) haJ₀
  have shortComp : Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R G (w 1) d₀ :=
    small.components (w 1) d₀ ad₀
  have oldComp : Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F (w 1) d₁ :=
    full.components (w 1) d₁ ad₁
  have shortCompData := shortComp
  have oldCompData := oldComp
  obtain_dep ⟨m, D, Measure, pool, r, R', S, hm, hb, space, shortMeasure, reps, comp⟩ :=
    shortCompData
  obtain_dep ⟨m', D', oldMeasureSet, pool', r', R'', S', hm', hb', space', oldMeasure, reps', comp'⟩ :=
    oldCompData
  have oldShortMeasure : Rd_entry_d (w 1) Measure F :=
    ((restriction.2 (w 1) Measure).mp shortMeasure).2
  have sameMeasure : Measure = oldMeasureSet :=
    family.function (w 1) Measure oldMeasureSet oldShortMeasure oldMeasure
  subst oldMeasureSet
  have readback : ∀ f η, Ep_repr_d q (w 1) f η → ∃ E,
      Ep_repr_d q₀ (w 1) f E ∧ Rd_entry_d E η g := by
    intro f η repr
    exact js_restricted_representative_read_l Z family family₀ below full limit small
      limit₀ read hn shortSupport shortInjective.2 repr
  exact_pack ⟨H, G, q₀, g, Z₀, w, Measure, d₀, d₁, supports, restriction, family₀,
    record, shortRecord, shortAtom, shortInjective, oldMeasure, shortMeasure,
    ad₀, ad₁, oldComp, shortComp, same, readback⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
