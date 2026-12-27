import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BoxControl
-- SPDX-License-Identifier: Apache-2.0
-- The equivariance argument extends dhw1225's cubic-81 unit_arcs.

/-!
# Restricting the local graph to the original order

Store the original residue modulo two beside the corrected residue.
That record makes the correction injective. Multiplication by the chosen
units permutes the corrected vertices and leaves the number of edges fixed.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Supply
open Residue Orders Overlap Fejer Edge

variable {m : Level} [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]

lemma order_arcs (r : Residue.Ring m) (g : Expo) :
    arcs (supportSet m) (r * (residueUnit m g : Residue.Ring m)) =
      arcs (supportSet m) r := by
  have h (a : Expo) (x d : Residue.Ring m) (hx : x ∈ accept (supportSet m) d) :
      x * residueUnit m a ∈ accept (supportSet m) (d * residueUnit m a) := by
    simp only [accept,mem_filter,in_support,← add_mul] at *
    exact ⟨hx.1.shift a,hx.2.shift a⟩
  symm
  unfold arcs
  congr 1
  refine card_bij' (fun x _ => x * residueUnit m g) (fun x _ => x * residueUnit m g⁻¹)
    (fun x hx => h g x r hx) ?_ (by intros; simp [mul_assoc]) (by intros; simp [mul_assoc])
  intro x hx
  simpa [mul_assoc] using h g⁻¹ x (r * residueUnit m g) hx

lemma labelled_arcs {E : ℕ} (he : 2 ∣ E)
    (hM : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1)
    (z : Quad) (i : Label E) :
    arcs (supportSet m) (Covers.displace he hM z i) =
      arcs (supportSet m) (res m z) := by
  obtain ⟨a,rfl⟩ := labelMap_surjective E i
  rw [Covers.displace,labelUnit_apply]
  exact order_arcs _ _

lemma arc_loss (hm : 0 < m) {z : Quad} (hz : Parity z) :
    arcs (univ.filter (IsUnit : Residue.Ring m → Prop)) (res m z) ≤
      16 * arcs (supportSet m) (res m z) := by
  obtain ⟨k,hk⟩ := correction hm hz
  let A := univ.filter (IsUnit : Residue.Ring m → Prop)
  let B := supportSet m
  let v := Function.surjInv (res_onto m)
  have hv (x : Residue.Ring m) : res m (v x) = x := Function.surjInv_eq _ x
  let f (x : Residue.Ring m) : Grid 2 × Residue.Ring m :=
    (reduce 2 (v x),x + res m (adjust k (reduce 2 (v x))))
  have hi : Function.Injective f := by
    intro x y he
    have h : reduce 2 (v x) = reduce 2 (v y) := congrArg Prod.fst he
    have ht : x + res m (adjust k (reduce 2 (v x))) =
        y + res m (adjust k (reduce 2 (v y))) := congrArg Prod.snd he
    rw [h] at ht
    exact add_right_cancel ht
  have ha (x) (hx : x ∈ accept A (res m z)) : f x ∈ univ ×ˢ accept B (res m z) := by
    simp only [accept,A,mem_filter,mem_univ,true_and] at hx
    simp only [mem_product,f,mem_univ,true_and,accept,B,mem_filter,in_support]
    have hh := hk (v x)
    rw [hv] at hh
    exact hh hx.1 hx.2
  have hc := Finset.card_le_card_of_injOn f ha hi.injOn
  rw [card_product,card_univ,grid_card] at hc
  change (accept A (res m z)).card ≤ 16 * (accept B (res m z)).card at hc
  unfold arcs
  exact_mod_cast hc

end Quartic5.Supply
end
