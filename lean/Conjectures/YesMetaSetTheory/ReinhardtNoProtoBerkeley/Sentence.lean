import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Fragment

namespace Bk
namespace Test
open Formula
variable {α V : Type} [ZF V]
private abbrev s2 (i : α) := some (some i)

def criticalF (j c : α) : Formula α :=
  and (ordinalF c) (and (valueF j c c).neg
    (all (imp (mem none (some c)) (valueF (some j) none none))))

def oneResponse (M d : α) : Formula α :=
  ex (ex (and (mem none (s2 d)) (and (fragmentF (s2 M) (some none))
    (criticalF (some none) none))))

def aboveResponse (M d η : α) : Formula α :=
  ex (ex (and (mem none (s2 d)) (and (mem (s2 η) none)
    (and (fragmentF (s2 M) (some none)) (criticalF (some none) none)))))

def protoF (d : α) : Formula α :=
  and (ordinalF d) (all (imp (and (transF none) (mem (some d) none))
    (oneResponse none (some d))))

def weakF (d : α) : Formula α :=
  and (ordinalF d) (and (ex (mem none (some d))) (all (imp (mem none (some d))
    (all (imp (and (transF none) (mem (s2 d) none))
      (aboveResponse none (s2 d) (some none)))))))

def sentence : Formula Empty :=
  all (all (imp (and (weakF none) (protoF (some none))) (mem (some none) none).neg))

theorem holds_criticalF {v : α → V} {j c : α} {M : V}
    (tr : TransSet M) (f : IsFun (v j) M M) (hc : v c ∈ M) :
    (criticalF j c).holds v ↔ CriticalAt (v j) (v c) := by
  simp only [criticalF,holds_ordinalF,holds,holds_valueF,extendEnv,holds_imp,f.op_mem,
    and_iff_right hc,CriticalAt]
  apply and_congr_right
  intro _
  apply and_congr
  · exact not_congr eq_comm
  · apply forall_congr'
    intro x
    apply imp_congr_right
    intro hx
    rw [and_iff_right (tr _ hc _ hx)]
    exact eq_comm

theorem holds_pair_of_conditions {v : α → V} {M j c : α} (t : TransSet (v M))
    (hc : v c ∈ v M) :
    ((fragmentF M j).holds v ∧ (criticalF j c).holds v) ↔
      Fragment (v M) (v j) ∧ CriticalAt (v j) (v c) := by
  rw [holds_fragmentF t]
  exact and_congr_right (fun f => holds_criticalF t f.selfMap hc)

theorem holds_one {v : α → V} {M d : α} (t : TransSet (v M)) (hd : v d ∈ v M) :
    (oneResponse M d).holds v ↔
      ∃ j c, Fragment (v M) j ∧ CriticalAt j c ∧ c ∈ v d ∧ True := by
  simp only [oneResponse,holds_ex,holds,extendEnv,s2]
  apply exists_congr
  intro j
  apply exists_congr
  intro c
  let w := extendEnv (extendEnv v j) c
  have e (hc : c ∈ v d) :=
    holds_pair_of_conditions (v := w) (j := some none) (M := s2 M) (c := none)
      t (t _ hd _ hc)
  exact ⟨fun ⟨hc,h⟩ => ⟨((e hc).mp h).1,((e hc).mp h).2,hc,trivial⟩,
    fun ⟨s,h,hc,_⟩ => ⟨hc,(e hc).mpr ⟨s,h⟩⟩⟩

theorem holds_above {v : α → V} {M d η : α} (t : TransSet (v M)) (hd : v d ∈ v M) :
    (aboveResponse M d η).holds v ↔
      ∃ j c, Fragment (v M) j ∧ CriticalAt j c ∧ c ∈ v d ∧ v η ∈ c := by
  simp only [aboveResponse,holds_ex,holds,extendEnv,s2]
  apply exists_congr
  intro j
  apply exists_congr
  intro c
  let w := extendEnv (extendEnv v j) c
  have e (hc : c ∈ v d) :=
    holds_pair_of_conditions (v := w) (j := some none) (M := s2 M) (c := none)
      t (t _ hd _ hc)
  exact ⟨fun ⟨hc,l,h⟩ => ⟨((e hc).mp h).1,((e hc).mp h).2,hc,l⟩,
    fun ⟨s,h,hc,l⟩ => ⟨hc,l,(e hc).mpr ⟨s,h⟩⟩⟩

theorem holds_proto {v : α → V} {d : α} :
    (protoF d).holds v ↔ WeakProto (v d) := by
  simp only [protoF,holds,holds_imp,holds_ordinalF,holds_transF,and_imp,
    extendEnv,WeakProto,Responses]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro M
  exact imp_congr_right fun t => imp_congr_right fun hd => holds_one t hd

theorem holds_weak {v : α → V} {d : α} :
    (weakF d).holds v ↔ WeakBerkeley (v d) := by
  simp only [weakF,holds,holds_ex,holds_imp,holds_ordinalF,holds_transF,
    and_imp,s2,extendEnv,WeakBerkeley,Responses]
  have e : (∃ x, x ∈ v d) ↔ v d ≠ ∅ :=
    ⟨fun ⟨_,hx⟩ => neEmpty_of_mem hx,exists_mem⟩
  rw [e]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro η
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro M
  exact imp_congr_right fun t => imp_congr_right fun hd => holds_above t hd

theorem meaning (v : Empty → V) :
    sentence.holds v ↔
      ∀ δ θ : V, WeakBerkeley θ ∧ WeakProto δ → δ ∉ θ := by
  simp only [sentence,holds,holds_imp,holds_proto,holds_weak,extendEnv]

theorem follows_from_limit_club (v : Empty → V) (h : ∃ δ : V, LimitClubBerkeley δ) :
    ¬ sentence.holds v := by
  rintro yes
  obtain ⟨δ,cl,l⟩ := h
  obtain ⟨y,hy,_,sm⟩ := l _ cl.1.2.1
  exact (meaning v).mp yes y δ ⟨cl.berkeley.2.weak,sm.2.weak.proto⟩ hy

end Test

theorem ModelsZF.obstruction {V : Type} [Membership V V] (m : ModelsZF V) :
    Test.sentence.holds (Empty.elim : Empty → V) := by
  letI := m.interface
  exact (Test.meaning _).mpr fun _ _ h lt => Bk.obstruction h.1 h.2 lt

theorem ModelsZF.no_limit {V : Type} [Membership V V] (m : ModelsZF V) :
    letI := m.interface
    ¬ ∃ δ : V, LimitClubBerkeley δ := by
  letI := m.interface
  exact fun h => Test.follows_from_limit_club _ h m.obstruction

end Bk
