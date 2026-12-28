import YesMetaZFC.SetTheory.CumulativeRank
import YesMetaZFC.SetTheory.InnerModel.Relative.SeedAbsoluteness

namespace Reinhardt.SetTheory

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project

universe u

structure VSuccRank {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (ε : M.Domain) where
  index : M.Domain
  base : M.Domain
  carrier : M.Domain
  index_ordinal : M.IsOrdinal index
  successor : M.SuccessorOf index ε
  base_rank : V_d I ε base
  carrier_rank : V_d I index carrier

theorem VSuccRank.nonempty_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (hZF : M.Models ZF) {ε : M.Domain}
    (hε : M.IsOrdinal ε) : Nonempty (VSuccRank I ε) := by
  obtain ⟨index, hIndex, hSuccessor⟩ := KP.ordinal_successor_l (ZF.modelsKP hZF) hε
  obtain ⟨base, hBase⟩ := ZF.v_exists_l I hZF hε
  obtain ⟨carrier, hCarrier⟩ := ZF.v_exists_l I hZF hIndex
  exact Nonempty.intro {
    index := index
    base := base
    carrier := carrier
    index_ordinal := hIndex
    successor := hSuccessor
    base_rank := hBase
    carrier_rank := hCarrier }

theorem VSuccRank.carrier_transitive_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (rank : VSuccRank I ε) :
    M.TransitiveSet rank.carrier :=
  v_transitive_l I rank.carrier_rank

theorem VSuccRank.base_mem_carrier_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (hZF : M.Models ZF)
    (rank : VSuccRank I ε) : M.mem rank.base rank.carrier :=
  ZF.v_mem_l I hZF rank.base_rank rank.carrier_rank rank.successor.predecessor_mem

theorem VSuccRank.base_subset_carrier_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (hZF : M.Models ZF)
    (rank : VSuccRank I ε) : M.MemberSubset rank.base rank.carrier :=
  ZF.v_mono_l I hZF rank.base_rank rank.carrier_rank
    (fun value hValue => (rank.successor value).mpr (Or.inl hValue))

noncomputable def VSuccRank.model {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (rank : VSuccRank I ε)
    (hZF : M.Models ZF) : Structure.{u} :=
  Relative.la_model_l rank.carrier (ZF.models_kpi_l hZF)

noncomputable def VSuccRank.seed {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (rank : VSuccRank I ε)
    (hZF : M.Models ZF) : (rank.model hZF).Domain :=
  ⟨rank.carrier, Relative.la_seed_l rank.carrier (ZF.models_kpi_l hZF)⟩

@[simp] theorem VSuccRank.seed_val_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (rank : VSuccRank I ε)
    (hZF : M.Models ZF) : (rank.seed hZF).val = rank.carrier :=
  rfl

theorem VSuccRank.seed_as_element_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (rank : VSuccRank I ε)
    (hZF : M.Models ZF) : Relative.La_d rank.carrier rank.carrier :=
  Relative.la_seed_l rank.carrier (ZF.models_kpi_l hZF)

theorem VSuccRank.carrier_member_mem_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (rank : VSuccRank I ε)
    (hZF : M.Models ZF) {value : M.Domain} (hValue : M.mem value rank.carrier) :
    Relative.La_d rank.carrier value :=
  Relative.la_transitive_l rank.carrier (ZF.models_kpi_l hZF) rank.carrier_transitive_l
    (Relative.la_seed_l rank.carrier (ZF.models_kpi_l hZF)) hValue

theorem VSuccRank.ordinal_mem_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (rank : VSuccRank I ε)
    (hZF : M.Models ZF) {ordinal : M.Domain} (hOrdinal : M.IsOrdinal ordinal) :
    Relative.La_d rank.carrier ordinal :=
  Relative.la_ordinal_l rank.carrier (ZF.models_kpi_l hZF)
    rank.carrier_transitive_l hOrdinal

theorem VSuccRank.mem_read_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (rank : VSuccRank I ε)
    (hZF : M.Models ZF) (left right : (rank.model hZF).Domain) :
    (rank.model hZF).mem left right ↔ M.mem left.val right.val :=
  Iff.rfl

theorem VSuccRank.full_read_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (rank : VSuccRank I ε)
    (hZF : M.Models ZF) (element : (rank.model hZF).Domain) (value : M.Domain) :
    M.mem value element.val ↔
      ∃ member : (rank.model hZF).Domain,
        (rank.model hZF).mem member element ∧ member.val = value :=
  Relative.la_full_l rank.carrier (ZF.models_kpi_l hZF)
    rank.carrier_transitive_l element value

theorem VSuccRank.model_zf_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (rank : VSuccRank I ε)
    (hZF : M.Models ZF) : (rank.model hZF).Models ZF :=
  Relative.la_model_zf_l rank.carrier hZF rank.carrier_transitive_l

theorem VSuccRank.seed_transitiveClosure_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain} (rank : VSuccRank I ε)
    (hZF : M.Models ZF) :
    ∃ closure, Tc_d rank.carrier closure ∧ Relative.La_d rank.carrier closure := by
  obtain ⟨closure, hClosure⟩ := ZF.tc_exists_l I hZF rank.carrier
  exact ⟨closure, hClosure, Relative.la_tc_l hZF rank.carrier_transitive_l
    (Relative.la_seed_l rank.carrier (ZF.models_kpi_l hZF)) hClosure⟩

end Reinhardt.SetTheory
