import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Derivation
import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.FiniteNames

namespace Bk

theorem zf_entails_obstruction : ZFEntails Test.sentence :=
  fun _ _ m => m.modelsZF.obstruction

theorem zf_entails_no_proto : ZFEntails Test.singleSentence :=
  fun _ _ m => m.modelsZF.single_obstruction

theorem zf_proves_no_proto : ZFProves Test.singleSentence :=
  zf_entails_no_proto.complete

theorem zf_proves_obstruction : ZFProves Test.sentence :=
  zf_entails_obstruction.complete

variable {V : Type} [Membership V V]

theorem ModelsZFAxioms.no_proto (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, ProtoBerkeley δ := by
  letI := m.modelsZF.interface
  exact fun ⟨δ,p⟩ => no_proto_berkeley δ p

theorem ModelsZFAxioms.no_berkeley (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, BerkeleyCardinal δ := by
  letI := m.modelsZF.interface
  exact no_berkeley_cardinal

theorem ModelsZFAxioms.no_club (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, ClubBerkeley δ := by
  letI := m.modelsZF.interface
  exact no_club_berkeley

theorem ModelsZFAxioms.at_most_one (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ θ : V, BerkeleyCardinal δ → BerkeleyCardinal θ → δ = θ := by
  letI := m.modelsZF.interface
  exact fun _ _ => at_most_one_berkeley_cardinal

theorem ModelsZFAxioms.no_limit_club_berkeley (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, LimitClubBerkeley δ := m.modelsZF.no_limit

end Bk
