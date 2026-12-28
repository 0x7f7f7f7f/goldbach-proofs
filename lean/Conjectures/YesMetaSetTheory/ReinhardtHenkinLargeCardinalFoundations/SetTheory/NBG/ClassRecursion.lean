import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.NBG.ClassAxioms
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
import YesMetaZFC.SetTheory.Card.Basic

namespace Reinhardt.SetTheory.NBG.ClassPart

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open Henkin

universe u
variable {V : Structure.{u}} (X : ClassPart V) {n : Nat}

theorem mem (i j : Fin n) : X.has (fun t => V.mem (t i) (t j)) :=
  X.ofDef (Definable.mem i j)

theorem memLeft (a : V.Domain) (i : Fin n) : X.has (fun t => V.mem a (t i)) := by
  refine X.ofDef ⟨1, fun _ => a, fun v s =>
    ⟨.mem (.bound (s 0)) (.bound (v i)), ⟨rfl,rfl⟩, ?_⟩⟩
  intro ρ h
  rw [Formula.satisfies_mem_iff, Term.eval_bound, Term.eval_bound, h 0]
  rfl

theorem equal (he : Extensional V) (i j : Fin n) : X.has (fun t => t i = t j) := by
  refine X.ofDef ⟨0, Fin.elim0, fun v _ =>
    ⟨Formula.extensionalEq (.bound (v i)) (.bound (v j)), ?_, ?_⟩⟩
  · exact (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl,rfl⟩
  · exact fun ρ _ => Formula.satisfies_extensionalEq_iff_eq he ρ _ _

theorem ordinal (i : Fin n) : X.has (fun t => V.IsOrdinal (t i)) :=
  X.ofDef ⟨0, Fin.elim0, fun v _ => ⟨Formula.isOrdinal (.bound (v i)),
    Formula.isOrdinal_freeClosed _ rfl, fun ρ _ => Formula.satisfies_isOrdinal_iff ρ _⟩⟩

theorem successor (i j : Fin n) : X.has (fun t => V.SuccessorOf (t i) (t j)) :=
  X.ofDef ⟨0, Fin.elim0, fun v _ => ⟨Formula.isSuccessor (.bound (v i)) (.bound (v j)),
    Formula.isSuccessor_freeClosed _ _ rfl rfl, fun ρ _ => Formula.satisfies_isSuccessor_iff ρ _ _⟩⟩

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)

theorem sequence (he : Extensional V) (s k : Fin n) :
    X.has (fun t => V.IsSequenceOfLength I (t s) (t k)) := by
  refine X.ofDef ⟨0, Fin.elim0, fun v' _ =>
    ⟨Formula.isSequenceOfLength 𝒞 (.bound (v' s)) (.bound (v' k)), ?_, ?_⟩⟩
  · exact Formula.isSequenceOfLength_freeClosed 𝒞 _ _ rfl rfl
  · exact fun ρ _ => Formula.satisfies_isSequenceOfLength_iff I he ρ _ _

theorem restriction (r s i : Fin n) :
    X.has (fun t => V.IsRestrictionOf I (t r) (t s) (t i)) := by
  refine X.ofDef ⟨0, Fin.elim0, fun v' _ =>
    ⟨Formula.isRestriction 𝒞 (.bound (v' r)) (.bound (v' s)) (.bound (v' i)), ?_, ?_⟩⟩
  · exact Formula.isRestriction_freeClosed 𝒞 _ _ _ rfl rfl rfl
  · exact fun ρ _ => Formula.satisfies_isRestriction_iff I ρ _ _ _

theorem pair (i v s : Fin n) :
    X.has (fun t => V.PairMember I (t i) (t v) (t s)) := by
  refine X.ofDef ⟨0, Fin.elim0, fun v' _ =>
    ⟨Formula.orderedPairMem 𝒞 (.bound (v' i)) (.bound (v' v)) (.bound (v' s)), ?_, ?_⟩⟩
  · exact Formula.orderedPairMem_freeClosed 𝒞 _ _ _ rfl rfl rfl
  · exact fun ρ _ => Formula.satisfies_orderedPairMem_iff I ρ _ _ _

theorem zeroLength (he : Extensional V) (s : Fin n) :
    X.has (fun t => V.IsZeroLengthSequence I (t s)) := by
  refine X.ofDef ⟨0, Fin.elim0, fun v' _ =>
    ⟨Formula.isZeroLengthSequence 𝒞 (.bound (v' s)), ?_, ?_⟩⟩
  · exact Formula.isZeroLengthSequence_freeClosed 𝒞 _ rfl
  · exact fun ρ _ => Formula.satisfies_isZeroLengthSequence_iff I he ρ _

theorem lastValue (he : Extensional V) (s v : Fin n) :
    X.has (fun t => V.IsSuccessorLengthSequenceWithLast I (t s) (t v)) := by
  refine X.ofDef ⟨0, Fin.elim0, fun v' _ =>
    ⟨Formula.isSuccessorLengthSequenceWithLast 𝒞 (.bound (v' s)) (.bound (v' v)), ?_, ?_⟩⟩
  · exact Formula.isSuccessorLengthSequenceWithLast_freeClosed 𝒞 _ _ rfl rfl
  · exact fun ρ _ => Formula.satisfies_isSuccessorLengthSequenceWithLast_iff I he ρ _ _

theorem limitUnion (he : Extensional V) (s v : Fin n) :
    X.has (fun t => V.IsLimitLengthSequenceWithUnion I (t s) (t v)) := by
  refine X.ofDef ⟨0, Fin.elim0, fun v' _ =>
    ⟨Formula.isLimitLengthSequenceWithUnion 𝒞 (.bound (v' s)) (.bound (v' v)), ?_, ?_⟩⟩
  · exact Formula.isLimitLengthSequenceWithUnion_freeClosed 𝒞 _ _ rfl rfl
  · exact fun ρ _ => Formula.satisfies_isLimitLengthSequenceWithUnion_iff I he ρ _ _

theorem cardinal (he : Extensional V) (i : Fin n) :
    X.has (fun t => V.IsCardinal I (t i)) := by
  refine X.ofDef ⟨0, Fin.elim0, fun v' _ =>
    ⟨Formula.isCardinal 𝒞 (.bound (v' i)), ?_, ?_⟩⟩
  · exact Formula.isCardinal_freeClosed 𝒞 _ rfl
  · exact fun ρ _ => Formula.satisfies_isCardinal_iff I he ρ _

theorem entry (g : V.Domain) (i j : Fin n) : X.has (fun t => V.PairMember I (t i) (t j) g) := by
  refine X.ofDef ⟨1, fun _ => g, fun v s =>
    ⟨Formula.orderedPairMem 𝒞 (.bound (v i)) (.bound (v j)) (.bound (s 0)), ?_, ?_⟩⟩
  · exact Formula.orderedPairMem_freeClosed 𝒞 _ _ _ rfl rfl rfl
  · intro ρ h
    rw [Formula.satisfies_orderedPairMem_iff I, Term.eval_bound, Term.eval_bound,
      Term.eval_bound, h 0]
    rfl

theorem recursionValue (he : Extensional V) {op : V.Domain → V.Domain → Prop}
    (ho : X.Relates op) : X.Relates (V.IsRecursionValue I op) := by

  have step := X.ex (n := 5) (X.conj (X.restriction I 0 3 2) (X.binaryAt ho 0 1))
  have obey := X.all (n := 3) (X.imp (X.mem 0 2)
    (X.all (X.imp (X.pair I 1 0 2) step)))
  apply X.congr (X.ex (n := 2)
    (X.conj (X.conj (X.sequence I he 0 1) obey) (X.binaryAt ho 0 2)))
  intro t
  rfl

theorem criticalOperator (he : Extensional V) {R : V.Domain → V.Domain → Prop}
    (hr : X.Relates R) (a : V.Domain) :
    X.Relates (V.IsZeroSuccessorLimitStep I (fun x => x = a) R) := by
  have start := X.conj (X.zeroLength I he (0 : Fin 2)) (X.ofDef (Definable.eqParam he 1 a))
  have step := X.ex (n := 2) (X.conj (X.lastValue I he 1 0) (X.binaryAt hr 0 2))
  apply X.congr (X.disj start (X.disj step (X.limitUnion I he 0 1)))
  intro t
  rfl

end Reinhardt.SetTheory.NBG.ClassPart
