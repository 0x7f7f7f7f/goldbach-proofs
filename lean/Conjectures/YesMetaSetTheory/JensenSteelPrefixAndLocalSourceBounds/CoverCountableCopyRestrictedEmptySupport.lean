import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverCountableCopyRestrictedAtomRealization

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ jcm_fixed_coordinates_empty_support_l
    {ω N V P P' π m n q : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N)
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (hm : M.mem m ω) (hn : M.mem n ω) (hq : Fn0_d m n q) : Rd_entry_d q q π := by
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  have wN := map.input_mem_of_pairMember fixedω
  have hqω := hq.mono_target_l (hw.transitive (ZF.modelsKP Z) n hn)
  have qN := sc_finite_function_l (ZF.modelsKP Z) hw tN
    (fun a b ha hb => rud.exists_l (ZF.modelsKP Z) .pair ha hb ha)
    (fun a ha => rud.exists_l (ZF.modelsKP Z) .union ha ha ha) wN (tN ω wN) hm hqω
  obtain_dep ⟨q', _, qq'⟩ := map.2.2 q qN
  have hq' := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (fixed m hm) (fixed n hn) qq').mp hq
  have eq := hq.ext_l Z.1 hq' fun i hi => by
    obtain_dep ⟨j, hj, ij⟩ := hq.2.1 i hi
    exact ⟨j, ij, (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (fixed i (hw.transitive (ZF.modelsKP Z) m hm i hi))
      (fixed j (hw.transitive (ZF.modelsKP Z) n hn j hj)) qq').mp ij⟩
  exact eq.symm ▸ qq'

private theoremₛ jcm_empty_support_domain_l
    {D L a : M.Domain} (support : Fn0_d D L a)
    (empty : ∀ i x, Rd_entry_d i x a → False) : ∀ i, M.mem i D → False := by
  intro i hi
  obtain_dep ⟨x, _, hix⟩ := support.2.1 i hi
  exact empty i x hix

include Z in
private theoremₛ jcm_empty_support_entries_l
    {D L a : M.Domain} (support : Fn0_d D L a)
    (empty : ∀ i x, Rd_entry_d i x a → False) : ∀ p, M.mem p a → False := by
  intro p hp
  obtain_dep ⟨i, x, code⟩ := (fn0_function_l (ZF.modelsKP Z) support).1.1 p hp
  exact empty i x ⟨p, code, hp⟩

theoremₛ js_cover_countable_first_measure_row_empty_l
    {ω N V V₀ δ P P' π L K K' m₀ m₁ m₂ a₀ a₁ a₂ D₀ D₀' D₁ D₁' D₂ D₂'
      h₀ h₀' h₁ h₁' h₂ h₂' A A' B B' C C' U U' : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    (hm₀ : M.mem m₀ ω) (hm₁ : M.mem m₁ ω) (hm₂ : M.mem m₂ ω)
    (ha₀ : Fn0_d m₀ L a₀) (ha₁ : Fn0_d m₁ L a₁) (ha₂ : Fn0_d m₂ L a₂)
    (empty₀ : ∀ i x, Rd_entry_d i x a₀ → False)
    (empty₁ : ∀ i x, Rd_entry_d i x a₁ → False)
    (empty₂ : ∀ i x, Rd_entry_d i x a₂ → False)
    (imageD₀ : Rd_entry_d D₀ D₀' π) (imageD₁ : Rd_entry_d D₁ D₁' π) (imageD₂ : Rd_entry_d D₂ D₂' π)
    (imageH₀ : Rd_entry_d h₀ h₀' π) (imageH₁ : Rd_entry_d h₁ h₁' π) (imageH₂ : Rd_entry_d h₂ h₂' π)
    (imageA : Rd_entry_d A A' π) (imageB : Rd_entry_d B B' π)
    (imageC : Rd_entry_d C C' π) (imageU : Rd_entry_d U U' π) :
    ∃ n c q₀ q₁ q₂ D T T', M.mem n ω ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) c n L ∧
      Fn0_d m₀ n q₀ ∧ Cp0_d m₀ n L q₀ c a₀ ∧
      Fn0_d m₁ n q₁ ∧ Cp0_d m₁ n L q₁ c a₁ ∧
      Fn0_d m₂ n q₂ ∧ Cp0_d m₂ n L q₂ c a₂ ∧
      Ep_space_d K n D ∧ Rd_entry_d T T' π ∧ M.mem c T' ∧
      (∀ s, M.mem s T ↔ M.mem s D ∧
        (Jcm_point_d K n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ A B C U s ↔
          Jcm_point_d K' n m₀ m₁ m₂ q₀ q₁ q₂ D₀' D₁' D₂' h₀' h₁' h₂' A' B' C' U' c)) ∧
      ∀ i x, Rd_entry_d i x c → False := by
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  have noInput₀ := jcm_empty_support_domain_l ha₀ empty₀
  have noInput₁ := jcm_empty_support_domain_l ha₁ empty₁
  have noInput₂ := jcm_empty_support_domain_l ha₂ empty₂
  have noRow₀ := jcm_empty_support_entries_l Z ha₀ empty₀
  have noRow₁ := jcm_empty_support_entries_l Z ha₁ empty₁
  have noRow₂ := jcm_empty_support_entries_l Z ha₂ empty₂
  have sameDomain₁ : m₀ = m₁ := Z.1.eq_of_same_members m₀ m₁ fun i =>
    ⟨fun hi => (noInput₀ i hi).elim, fun hi => (noInput₁ i hi).elim⟩
  have sameDomain₂ : m₀ = m₂ := Z.1.eq_of_same_members m₀ m₂ fun i =>
    ⟨fun hi => (noInput₀ i hi).elim, fun hi => (noInput₂ i hi).elim⟩
  have sameSupport₁ : a₀ = a₁ := Z.1.eq_of_same_members a₀ a₁ fun p =>
    ⟨fun hp => (noRow₀ p hp).elim, fun hp => (noRow₁ p hp).elim⟩
  have sameSupport₂ : a₀ = a₂ := Z.1.eq_of_same_members a₀ a₂ fun p =>
    ⟨fun hp => (noRow₀ p hp).elim, fun hp => (noRow₂ p hp).elim⟩
  subst m₁ m₂ a₁ a₂
  have inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) a₀ m₀ L :=
    ⟨fn0_function_l (ZF.modelsKP Z) ha₀, fun i _ x hix _ => (empty₀ i x hix).elim⟩
  have reorder : Fn0_d m₀ m₀ a₀ := ha₀.retarget_l fun i x hix => (empty₀ i x hix).elim
  have project : Cp0_d m₀ m₀ L a₀ a₀ a₀ := ⟨ha₀, fun i hi => (noInput₀ i hi).elim⟩
  have fixedReorder := jcm_fixed_coordinates_empty_support_l Z hw tN tV emb rud fixedω fixed
    hm₀ hm₀ reorder
  have supportInTarget : M.mem a₀ V := (power a₀).mpr fun p hp => (noRow₀ p hp).elim
  obtain_dep ⟨D, dN, space⟩ := spaces m₀ hm₀
  obtain_dep ⟨D', _, edge⟩ := map.2.2 D dN
  have fixedLength := fixed m₀ hm₀
  have seed := es_seed_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV fixedLength imageK edge space upper supportInTarget ha₀
  obtain_dep ⟨T, T', image, hit, test⟩ := js_cover_countable_measure_test_l Z hw tN tV emb power
    imageK edge seed fixedLength fixedLength fixedLength fixedLength
    fixedReorder fixedReorder fixedReorder imageD₀ imageD₁ imageD₂
    imageH₀ imageH₁ imageH₂ imageA imageB imageC imageU
  exact ⟨m₀, a₀, a₀, a₀, a₀, D, T, T', hm₀, inj, reorder, project, reorder,
    project, reorder, project, space, image, hit, test, empty₀⟩


theoremₛ js_cover_countable_measure_record_exists_empty_l
    {ω N V V₀ δ P P' π L K K' : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    {v : Fin 26 → M.Domain} (atom : Js_countable_measure_atom_d ω L π v)
    (empty₀ : ∀ i x, Rd_entry_d i x (v 3) → False)
    (empty₁ : ∀ i x, Rd_entry_d i x (v 4) → False)
    (empty₂ : ∀ i x, Rd_entry_d i x (v 5) → False) :
    ∃ w : Fin 8 → M.Domain, Js_countable_measure_record_d ω L K K' π v w ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) (w 1) (w 0) L ∧
      ∀ i x, Rd_entry_d i x (w 1) → False := by
  obtain_dep ⟨n, c, q₀, q₁, q₂, D, T, T', hn, hc, f₀, p₀, f₁, p₁, f₂, p₂,
      space, edge, hit, read, emptyCommon⟩ :=
    js_cover_countable_first_measure_row_empty_l Z hw tN tV emb rud rank limit power ωL low upper
      fixedω fixed imageK spaces atom.length₀ atom.length₁ atom.length₂
      atom.support₀ atom.support₁ atom.support₂ empty₀ empty₁ empty₂
      atom.domain₀ atom.domain₁ atom.domain₂ atom.function₀ atom.function₁ atom.function₂
      atom.support_bound atom.family_bound atom.subset_bound atom.component_bound
  let w : Fin 8 → M.Domain := fun i => [n, c, q₀, q₁, q₂, D, T, T'].get i
  refine ⟨w, ⟨hn, fn0_of_function_l (ZF.modelsKP Z) hc.1, f₀, p₀, f₁, p₁, f₂, p₂, space, edge, hit,
    fun s hs => ((read s).mp hs).1,
    fun s hs => (read s).trans ⟨And.right, fun yes => ⟨hs, yes⟩⟩⟩, hc, emptyCommon⟩

theoremₛ js_countable_measure_record_short_support_of_empty_l
    {ω L B K K' π : M.Domain} {v : Fin 26 → M.Domain} {w : Fin 8 → M.Domain}
    (record : Js_countable_measure_record_d ω L K K' π v w)
    (empty : ∀ i x, Rd_entry_d i x (w 1) → False) :
    Fn0_d (w 0) B (w 1) := by
  obtain_dep ⟨_, hc, _, _, _, _, _, _, _, _, _, _, _⟩ := record
  exact hc.retarget_l fun i x hix => (empty i x hix).elim

theoremₛ js_cover_countable_restricted_atom_record_of_empty_common_l
    {ω κ π L B K K' Ksource X R F J O Zcode A p T Vtable q C W c : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksource X R)
    (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F)
    (below : M.MemberSubset B L)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Zcode A p T Vtable)
    (limit : Di_limit_d A p T Vtable q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W)
    {v : Fin 26 → M.Domain} (atom : Js_countable_measure_atom_d ω L π v)
    {w : Fin 8 → M.Domain} (record : Js_countable_measure_record_d ω L K K' π v w)
    (injective : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) (w 1) (w 0) L)
    (emptyCommon : ∀ i x, Rd_entry_d i x (w 1) → False) :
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
  have hn := record.1
  have shortSupport : Fn0_d (w 0) B (w 1) :=
    js_countable_measure_record_short_support_of_empty_l record emptyCommon
  have shortRecord : Js_countable_measure_record_d ω B K K' π v w :=
    Js_countable_measure_record_d.restrict_l shortSupport record
  have shortInjective : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) (w 1) (w 0) B :=
    ⟨fn0_function_l (ZF.modelsKP Z) shortSupport, fun i j x hi hj => injective.2 i j x hi hj⟩
  have shortRecordRead := shortRecord
  obtain_dep ⟨_, _, _, sp₀, _, sp₁, _, sp₂, _, _, _, _, _⟩ := shortRecordRead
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
  have shortCompRead := shortComp
  obtain_dep ⟨_, _, Measure, _, _, _, _, _, _, _, shortMeasure, _, _⟩ := shortCompRead
  have oldMeasure : Rd_entry_d (w 1) Measure F :=
    ((restriction.2 (w 1) Measure).mp shortMeasure).2
  have readback : ∀ f η, Ep_repr_d q (w 1) f η → ∃ E,
      Ep_repr_d q₀ (w 1) f E ∧ Rd_entry_d E η g := by
    intro f η repr
    exact js_restricted_representative_read_l Z family family₀ below full limit small
      limit₀ read hn shortSupport shortInjective.2 repr
  exact_pack ⟨H, G, q₀, g, Z₀, w, Measure, d₀, d₁, supports, restriction, family₀,
    record, shortRecord, shortAtom, shortInjective, oldMeasure, shortMeasure,
    ad₀, ad₁, oldComp, shortComp, same, readback⟩

theoremₛ js_cover_countable_restricted_atom_record_empty_l
    {ω κ N V V₀ δ P P' π L B K K' Ksource X R F J O Zcode A p T Vtable q C W c : M.Domain}
    (hw : M.IsOmega ω)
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
    (empty₀ : ∀ i x, Rd_entry_d i x (v 3) → False)
    (empty₁ : ∀ i x, Rd_entry_d i x (v 4) → False)
    (empty₂ : ∀ i x, Rd_entry_d i x (v 5) → False) :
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
  obtain_dep ⟨w, record, injective, emptyCommon⟩ :=
    js_cover_countable_measure_record_exists_empty_l Z hw tN tV emb rud rank limitOrdinal power
      ωL low upper fixedω fixed imageK spaces atom empty₀ empty₁ empty₂
  exact js_cover_countable_restricted_atom_record_of_empty_common_l Z source family coherent
    below full limit model atom record injective emptyCommon

theoremₛ js_cover_countable_restricted_atom_record_all_supports_l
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
  classical
  by_cases nonempty : ∃ i x, Rd_entry_d i x (v 3) ∨ Rd_entry_d i x (v 4) ∨
      Rd_entry_d i x (v 5)
  · exact js_cover_countable_restricted_atom_record_l Z hw hL hB tN tV emb rud rank
      limitOrdinal power ωL low upper fixedω fixed imageK spaces source family coherent
      below full limit model atom nonempty supportBound
  · have empty₀ : ∀ i x, Rd_entry_d i x (v 3) → False := by
      intro i x hix
      exact nonempty ⟨i, x, Or.inl hix⟩
    have empty₁ : ∀ i x, Rd_entry_d i x (v 4) → False := by
      intro i x hix
      exact nonempty ⟨i, x, Or.inr (Or.inl hix)⟩
    have empty₂ : ∀ i x, Rd_entry_d i x (v 5) → False := by
      intro i x hix
      exact nonempty ⟨i, x, Or.inr (Or.inr hix)⟩
    exact js_cover_countable_restricted_atom_record_empty_l Z hw tN tV emb rud rank
      limitOrdinal power ωL low upper fixedω fixed imageK spaces source family coherent
      below full limit model atom empty₀ empty₁ empty₂

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
