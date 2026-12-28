import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverEarlyRootInitialOrderWitness

/-! # Claim 5.23：从实际 Jensen 初段序取得源内截口载体 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 取包含候选集合的实际有序微层。整个原规范良序的前驱沿两层间的
    初段关系落入同一个源内载体。 -/
theoremₛ js_early_skolem_jensen_cut_carrier_l (Z : M.Models ZF)
    {A α γ X L C : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (hC : M.mem C X) :
    ∃ D, M.mem D X ∧ M.TransitiveSet D ∧ M.MemberSubset D X ∧
      M.MemberSubset C D ∧ (∀ t r, M.mem r C → Rd_entry_d t r L → M.mem t D) := by
  obtain_dep ⟨b, D, hDX, S, ob, hDS, hrD⟩ :=
    ja_order_cover_l Z oa level hC
  have trD : M.TransitiveSet D :=
    (ra_order_coherence_l (ZF.models_kpi_l Z) ob hDS).1
  have initial : Rw_end_d D S X L :=
    ra_order_inside_l (ZF.models_kpi_l Z) ob og hDS order hDX
  have subCD : M.MemberSubset C D := fun r hr => trD C hrD r hr
  exact ⟨D, hDX, trD, initial.1, subCD,
    fun t r hr edge => ((initial.2 t r (subCD r hr)).mp edge).1⟩

/-- 从实际 Jensen 规范序自动取得截口载体，并接回原有界最小值读法。 -/
theoremₛ js_early_skolem_jensen_initial_order_bounded_minimum_read_l
    {A α γ C X L u a i s x r : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (hC : M.mem C X)
    (predecessor_mem : ∀ t w, M.mem w X → Rd_entry_d t w L → M.mem t X)
    (hrC : M.mem r C)
    (hr : Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A C u a i s r) :
    ∃ D, M.mem D X ∧ M.TransitiveSet D ∧ M.MemberSubset D X ∧
      M.MemberSubset C D ∧ M.mem r D ∧
      (∀ t, M.mem t X → Rd_entry_d t r L → M.mem t D) ∧
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A D u a i s r ∧
      (js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
        (js_early_skolem_bounded_minimum_env A D L u a i) s x ↔
        Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x) := by
  obtain_dep ⟨D, hDX, trD, subDX, subCD, inside⟩ :=
    js_early_skolem_jensen_cut_carrier_l Z oa level og order hC
  have hrD' : M.mem r D := subCD r hrC
  have hrDpack : Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A D u a i s r :=
    Js_early_skolem_witness_pack_d.of_mem_l trD hrD' hr
  have initial : ∀ t, M.mem t X → Rd_entry_d t r L → M.mem t D := by
    exact fun t _ edge => inside t r hrC edge
  have read := js_early_skolem_initial_order_bounded_minimum_read_l Z
    (s := s) (x := x) subDX trD
    (ra_order_coherence_l (ZF.models_kpi_l Z) og order).2.1 predecessor_mem
    hrD' hrDpack initial
  exact ⟨D, hDX, trD, subDX, subCD, hrD', initial, hrDpack, read⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
