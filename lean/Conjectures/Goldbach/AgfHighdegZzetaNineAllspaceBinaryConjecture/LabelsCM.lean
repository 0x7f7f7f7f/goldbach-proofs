import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.CorrelationCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from RealWindows in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


namespace NineCM.Word
structure Residue (K : Type*) [Field K] where
  map : Triple →+ K
  one : map NineCM.one = 1
  mul : ∀ a b, map (prod a b) = map a * map b
end NineCM.Word
section

/-! Actual prime-ideal labels in the common quotient model. To count
deleted points, translate each of them by one small representative of
each class and keep the original class as a second coordinate. -/
namespace NineCM.Fock
open Finset
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Supply Edge NineCM.Field Mid

abbrev wordField (P : Ideal O) (hp : Prime P) : Field (LocalField P) := by
  let _ : (checked P).IsMaximal := by
    rw [checked_eq hp]
    exact (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  exact Ideal.Quotient.field (checked P)

def wordResidue (P : Ideal O) (hp : Prime P) :
    let _ := wordField P hp
    Word.Residue (LocalField P) := by
  let _ := wordField P hp
  refine ⟨localMap P,?_,?_⟩
  · change Ideal.Quotient.mk (checked P) (ofTriple one) = 1
    rw [ofTriple_one,map_one]
  intro u v
  change Ideal.Quotient.mk (checked P) (ofTriple (NineCM.prod u v)) = _
  rw [ofTriple_mul,map_mul]
  rfl

lemma wordResidue_map (P : Ideal O) (hp : Prime P) :
    let _ := wordField P hp
    (wordResidue P hp).map = localMap P := rfl

lemma wordResidue_grid {N T : ℕ} [NeZero N] (hn : T.factorial ∣ N) {P : Ideal O}
    (hp : Prime P) (ht : P.absNorm ≤ T) (x : Triple) :
    let _ := wordField P hp
    (wordResidue P hp).map x = gridMap N P (reduce N x) := (gridMap_small hn hp ht x).symm

abbrev LabelSpace (J : Finset (Ideal O)) := ∀ i : J, LocalField i.val

def labelMap (J : Finset (Ideal O)) : Triple →+ LabelSpace J where
  toFun x i := localMap i.val x
  map_zero' := by funext; simp
  map_add' x y := by funext; simp

variable {J : Finset (Ideal O)}

lemma labelMap_onto (hp : ∀ P ∈ J, Prime P) : Function.Surjective (labelMap J) := by
  intro y
  choose u hu using fun i : J => Ideal.Quotient.mk_surjective (y i)
  obtain ⟨x,hx⟩ := Sieve.reduce_surjective hp (fun i : J => Ideal.Quotient.mk i.val (u i))
  refine ⟨x,funext fun i => ?_⟩
  change localMap i.val x = y i
  rw [← hu i]
  exact (localMap_eq (hp _ i.property) x _).mpr (congrFun hx i)

lemma label_card (hp : ∀ P ∈ J, Prime P) :
    Fintype.card (LabelSpace J) = ∏ P ∈ J, P.absNorm := by
  rw [Fintype.card_pi,prod_subtype J (p := fun P => P ∈ J) (fun _ => Iff.rfl)]
  exact prod_congr rfl fun i _ => field_card (hp _ i.property)

lemma label_card_le {T : ℕ} (hp : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) :
    Fintype.card (LabelSpace J) ≤ T^J.card := by
  rw [label_card (fun P hP => (hp P hP).1),← prod_const]
  exact prod_le_prod fun P hP => (hp P hP).2

section Count
variable {K : Type*} [AddCommGroup K] [Fintype K] {T : ℕ} {τ : Triple →+ K}

lemma label_lift (hs : Function.Surjective τ) (ht : Fintype.card K ≤ T) (k : K) :
    ∃ x : Triple, ‖x‖ ≤ T ∧ τ x = k := by
  let _ : NeZero (Fintype.card K) := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨y,rfl⟩ := hs k
  obtain ⟨x,hx,hb⟩ := grid_balanced (reduce (Fintype.card K) y)
  obtain ⟨z,hz⟩ := reduce_diff hx
  have hk : (Fintype.card K:ℝ) ≤ T := Nat.cast_le.mpr ht
  refine ⟨x,hb.trans (by linarith only [hk,show 0 ≤ (T:ℝ) from Nat.cast_nonneg T]),?_⟩
  rw [sub_eq_iff_eq_add.mp hz,map_add,map_nsmul,card_nsmul_eq_zero,zero_add]

lemma bad_count [DecidableEq K] (hs : Function.Surjective τ) (ht : Fintype.card K ≤ T) (D : Finset K) :
    ((box3 T).filter fun x => τ x ∈ D).card * Fintype.card K ≤
      (box3 (2*T:ℕ)).card * D.card := by
  choose u hu hv using label_lift hs ht
  let f (p : Triple × K) := (p.1 + u p.2, τ p.1)
  have hf : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    change (x+u i, τ x) = (y+u j, τ y) at h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have hh := congrArg τ h1
    rw [map_add,map_add,h2,hv,hv] at hh
    obtain rfl := add_left_cancel hh
    rw [add_right_cancel h1]
  rw [← card_univ,← card_product,← card_product]
  apply card_le_card_of_injOn f _ hf.injOn
  intro p hp
  have h := mem_filter.mp (mem_product.mp hp).1
  apply mem_product.mpr
  refine ⟨box_mem.mpr ?_,h.2⟩
  change ‖p.1 + u p.2‖ ≤ _
  push_cast
  exact (norm_add_le _ _).trans (by linarith only [box_mem.mp h.1,hu p.2])

end Count

theorem bad_card {T : ℕ} (hP : ∀ P ∈ J, Prime P)
    (hh : Fintype.card (∀ i : J, LocalField i.val) ≤ T)
    (D : Finset (∀ i : J, LocalField i.val)) {γ : Triple}
    (hγ : (normForm γ).natAbs = 1) :
    (((box3 T).filter fun x =>
        (fun i : J => localMap i.val (-(NineCM.prod γ x))) ∈ D).card:ℝ) *
        Fintype.card (∀ i : J, LocalField i.val) ≤ 729*(2*(T:ℝ)+1)^6 * D.card := by
  let τ := (labelMap J).comp (-(leftMul γ))
  have hs : Function.Surjective τ := by
    apply (labelMap_onto hP).comp
    intro y
    obtain ⟨x,hx⟩ := leftMul_surj hγ (-y)
    exact ⟨x,by rw [AddMonoidHom.neg_apply,hx,neg_neg]⟩
  have hb : (((box3 T).filter fun x => τ x ∈ D).card:ℝ) * Fintype.card (LabelSpace J) ≤
      ((box3 (2*T:ℕ)).card:ℝ) * D.card := by
    rw [← Nat.cast_mul,← Nat.cast_mul]
    exact Nat.cast_le.mpr (bad_count hs hh D)
  apply hb.trans
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [box_card_nat]
  push_cast
  rw [show (729:ℝ) = 3^6 by norm_num,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [show 0 ≤ (T:ℝ) from Nat.cast_nonneg T]) _

end
end NineCM.Fock

end
