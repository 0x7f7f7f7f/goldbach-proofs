import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.ZFBridge

namespace Reinhardt.LargeCardinals

open YesMetaZFC.SetTheory
open Reinhardt.Logic

variable {M : Structure.{0}} (hZF : M.Models ZF)

noncomputable def ProtoBerkeley (δ : M.Domain) : Prop :=
  letI := BerkeleyZF.model hZF
  Bk.Ord δ ∧ ∀ domain, Bk.TransSet domain → M.mem δ domain →
    ∃ graph critical, Bk.Elementary domain graph ∧ Bk.CriticalAt graph critical ∧
      M.mem critical δ

noncomputable def Berkeley (δ : M.Domain) : Prop :=
  letI := BerkeleyZF.model hZF
  Bk.Cardinal δ ∧ Bk.Berkeley δ

noncomputable def ClubBerkeley (δ : M.Domain) : Prop :=
  letI := BerkeleyZF.model hZF
  Bk.RegularUncountable δ ∧
    ∀ domain, Bk.TransSet domain → M.mem δ domain → ∀ club, Bk.ClubAt δ club →
      ∃ graph critical, Bk.Elementary domain graph ∧ Bk.CriticalAt graph critical ∧
        M.mem critical club

noncomputable def LimitClubBerkeley (δ : M.Domain) : Prop :=
  ClubBerkeley hZF δ ∧
    ∀ bound, M.mem bound δ →
      ∃ κ, M.mem κ δ ∧ M.mem bound κ ∧ Berkeley hZF κ

theorem Berkeley.toProto {δ : M.Domain} (h : Berkeley hZF δ) :
    ProtoBerkeley hZF δ := by
  letI := BerkeleyZF.model hZF
  obtain ⟨bound, hBound⟩ := Bk.exists_mem h.2.2.1
  refine ⟨h.2.1, ?_⟩
  intro domain hTrans hδ
  obtain ⟨graph, critical, hElementary, hCritical, _, hBelow⟩ :=
    h.2.2.2 domain hTrans hδ bound hBound
  exact ⟨graph, critical, hElementary, hCritical, hBelow⟩

theorem ClubBerkeley.toBerkeley {δ : M.Domain} (h : ClubBerkeley hZF δ) :
    Berkeley hZF δ := by
  letI := BerkeleyZF.model hZF
  exact Bk.ClubBerkeley.berkeley h

theorem LimitClubBerkeley.toClub {δ : M.Domain} (h : LimitClubBerkeley hZF δ) :
    ClubBerkeley hZF δ := h.1

theorem no_protoBerkeley (δ : M.Domain) : ¬ ProtoBerkeley hZF δ := by
  letI := BerkeleyZF.model hZF
  exact Bk.no_proto_berkeley δ

theorem no_berkeley (δ : M.Domain) : ¬ Berkeley hZF δ :=
  fun h => no_protoBerkeley hZF δ (h.toProto hZF)

theorem no_clubBerkeley (δ : M.Domain) : ¬ ClubBerkeley hZF δ :=
  fun h => no_berkeley hZF δ (h.toBerkeley hZF)

theorem no_limitClubBerkeley (δ : M.Domain) : ¬ LimitClubBerkeley hZF δ :=
  fun h => no_clubBerkeley hZF δ (h.toClub hZF)

end Reinhardt.LargeCardinals
