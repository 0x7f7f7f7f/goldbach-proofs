import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Pattern

-- Four-shore argument from the public FiveFlow eleven-cut route.
open Finset CanonicalFlowPartitionSwitchingAux
open scoped Classical
namespace FourShore
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)

lemma sizes : ∀ i j : C, i ≠ j → ∀ z : M,
    (group i j z).card = (anti i j z).card ∧
    (group i j z).card + (left i j z).card = 3 ∧
    ((group i j z).card = 1 ∨ (group i j z).card = 2) := by
  decide +kernel

lemma has_two : ∀ i j : C, i ≠ j → ∃ z : M, (group i j z).card = 2 := by
  decide +kernel

lemma sw_group (i j : C) (z : M) : group i j z = group j i z := by
  ext
  simp [group, and_comm]

lemma sw_anti (i j : C) (z : M) : anti i j z = anti j i z := by
  ext
  simp [anti, and_comm]

lemma partner : ∀ (z : M) (a b c d : C),
    a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    (group a b z).card = 2 → (group c d z).card = 2 →
    ((∃ w ∈ group a b z, w ∈ anti c d z) ∧
     rate a c z + rate a d z + rate b c z + rate b d z ≤ 2) := by
  decide +kernel

end FourShore
