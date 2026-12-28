import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Sentence
import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.TwoMaps

namespace Bk

namespace Test
open Formula

def singleSentence : Formula Empty := all (protoF none).neg

theorem single_meaning {V : Type} [ZF V] (v : Empty → V) :
    singleSentence.holds v ↔ ∀ δ : V, ¬ WeakProto δ := by
  simp only [singleSentence, holds, holds_proto, extendEnv]

theorem single_obstruction {V : Type} [ZF V] (v : Empty → V) :
    singleSentence.holds v :=
  (single_meaning v).mpr no_weak_proto

end Test

theorem no_berkeley_cardinal {V : Type} [ZF V] : ¬ ∃ δ : V, BerkeleyCardinal δ :=
  fun ⟨δ,bc⟩ => no_berkeley δ bc.2

theorem no_club_berkeley {V : Type} [ZF V] : ¬ ∃ δ : V, ClubBerkeley δ :=
  fun ⟨δ,cl⟩ => no_berkeley δ cl.berkeley.2

theorem ModelsZF.single_obstruction {V : Type} [Membership V V] (m : ModelsZF V) :
    Test.singleSentence.holds (Empty.elim : Empty → V) := by
  letI := m.interface
  exact Test.single_obstruction _

end Bk
