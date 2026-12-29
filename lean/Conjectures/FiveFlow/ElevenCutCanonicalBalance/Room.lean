import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Mass
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Cuts

-- Marked triples in the eleven-cut route after Mazzuoccolo and Steffen.
open Finset CanonicalFlowPartitionSwitchingAux
namespace FourShore

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)

theorem roomy (H : Hyp t h c Z) {m : M → V} {s : C → Finset V}
    (W : Config t h c Z m s)
    {F : M → Finset V} (fl : ∀ z, 11 ≤ (F z).card)
    (fm : ∀ z, m z ∈ F z) (fr : ∀ z, RC t h c (F z))
    (fd : ∀ z w, z ≠ w → Disjoint (F z) (F w))
    {S : Finset V} (r : RC t h c S) (three : (Z ∩ S).card = 3)
    (z : M) (sub : F z ⊆ S) : 17 ≤ S.card := by
  have one : (Z ∩ S) ∩ F z ⊆ {m z} := by
    intro v hv
    obtain ⟨hvs, hvf⟩ := mem_inter.mp hv
    obtain ⟨w, rfl⟩ := (W.onto v).mp (mem_inter.mp hvs).1
    have hw : w = z := by
      by_contra hn
      exact disjoint_left.mp (fd w z hn) (fm w) hvf
    exact mem_singleton.mpr (congrArg m hw)
  have bound := card_le_card one
  rw [card_singleton] at bound
  have split := card_inter_add_card_sdiff (Z ∩ S) (F z)
  have rem := (mass t h c Z H (rc_sub t h c r (fr z))).1
  rw [show Z ∩ (S \ F z) = (Z ∩ S) \ F z by ext; simp [and_assoc]] at rem
  have sizes := card_inter_add_card_sdiff S (F z)
  rw [inter_eq_right.mpr sub] at sizes
  have := fl z
  omega

theorem offshore (H : Hyp t h c Z) {m : M → V} {s : C → Finset V}
    (W : Config t h c Z m s) {Q : Finset V} (r : RC t h c Q)
    (few : (Z ∩ Q).card ≤ 2) : 9 ≤ (Finset.univ \ Q).card := by
  have eq : Z = univ.image m := by
    ext v
    simp only [W.onto, mem_image, mem_univ, true_and]
  have six : Z.card = 6 := by
    rw [eq, card_image_of_injective _ W.inj, card_univ, Fintype.card_fin]
  have split := card_inter_add_card_sdiff Z Q
  have rem := (mass t h c Z H (rc_inv t h c r)).1
  rw [show Z ∩ (univ \ Q) = Z \ Q by ext; simp] at rem
  omega

end FourShore
