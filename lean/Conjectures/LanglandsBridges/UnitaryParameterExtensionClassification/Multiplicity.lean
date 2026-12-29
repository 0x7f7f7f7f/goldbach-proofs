import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.PairBase
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Schur
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Dual

noncomputable section
open scoped Classical
namespace UPEC

variable {k H : Type} [Field k] [Group H] {n m l : ℕ}
variable {r : H →* Mat k n} {a : H →* Mat k m}
variable {E : Mat k n} {i j : RecMat k n m} {p q : RecMat k m n}

private def splitCut (hc : Cut r E a i p) (hE : Proj r E) (b : H →* Mat k l) :
    On r E b ≃ₗ[k] On r (E - i * p) b × HomSpace a b := by
  let F := E - i * p
  have hf : Proj r F := hc.rem hE
  have hEF : E * F = F := hc.left_rem hE
  have hFi : F * i = 0 := hc.rem_incl
  have hpF : p * F = 0 := hc.proj_rem
  have hEy (y : On r F b) : E * y.val = y.val := by
    calc
      E * y.val = E * (F * y.val) := by rw [y.property.2]
      _ = y.val := by rw [← Matrix.mul_assoc, hEF, y.property.2]
  have hpy (y : On r F b) : p * y.val = 0 := by
    calc
      p * y.val = p * (F * y.val) := by rw [y.property.2]
      _ = 0 := by rw [← Matrix.mul_assoc, hpF, Matrix.zero_mul]
  refine
    { toFun := fun x =>
        (⟨F * x.val, hom_mul hf.hom x.property.1, by rw [← Matrix.mul_assoc, hf.sq]⟩,
         ⟨p * x.val, hom_mul hc.proj x.property.1⟩)
      invFun := fun y =>
        ⟨y.1.val + i * y.2.val, (HomSpace r b).add_mem y.1.property.1
            (hom_mul hc.incl_hom y.2.property),
          by rw [Matrix.mul_add, hEy, ← Matrix.mul_assoc, hc.fixed]⟩
      map_add' := ?_
      map_smul' := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro x y
    exact Prod.ext (Subtype.ext (Matrix.mul_add F x.val y.val))
      (Subtype.ext (Matrix.mul_add p x.val y.val))
  · intro c x
    exact Prod.ext (Subtype.ext (Matrix.mul_smul F c x.val))
      (Subtype.ext (Matrix.mul_smul p c x.val))
  · intro x
    apply Subtype.ext
    change (E - i * p) * x.val + i * (p * x.val) = x.val
    rw [Matrix.sub_mul, Matrix.mul_assoc, sub_add_cancel, x.property.2]
  · intro y
    apply Prod.ext <;> apply Subtype.ext
    · change F * (y.1.val + i * y.2.val) = y.1.val
      rw [Matrix.mul_add, y.1.property.2, ← Matrix.mul_assoc, hFi, Matrix.zero_mul, add_zero]
    · change p * (y.1.val + i * y.2.val) = y.2.val
      rw [Matrix.mul_add, hpy, ← Matrix.mul_assoc, hc.retract, Matrix.one_mul, zero_add]

theorem Cut.mult (hc : Cut r E a i p) (hE : Proj r E) (b : H →* Mat k l) :
    MultOn r E b = MultOn r (E - i * p) b + Mult a b :=
  (splitCut hc hE b).finrank_eq.trans Module.finrank_prod

private theorem cancel_even_summand {M N d : ℕ} {P : Prop} (hd : P → Even d) :
    (M + d = N + d ∧ (P → Even (M + d))) ↔ (M = N ∧ (P → Even M)) := by
  rw [Nat.add_right_cancel_iff]
  apply and_congr Iff.rfl
  constructor
  · intro h hp
    exact (Nat.even_add.mp (h hp)).mpr (hd hp)
  · intro h hp
    exact (h hp).add (hd hp)

variable [CharZero k] [IsAlgClosed k] {τ : H →* H} {u : H} {ε : k}

theorem balance_cut_iff (ht : Twist τ u) (he : ε * ε = 1) (hE : Proj r E) (_hm : 0 < m)
    (ha : Irr a) (hc : Cut r E a i p) (haε : Sign τ u a ε) :
    BalanceOn τ u r ε E ↔ BalanceOn τ u r ε (E - i * p) := by
  unfold BalanceOn
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun b =>
    forall_congr' fun hb => ?_
  rw [hc.mult hE b, hc.mult hE (Dual τ b), ← mult_dual ht ha hb, mult_dual_left_of_sign haε b]
  apply cancel_even_summand
  intro sb
  rw [mult_eq_zero_of_opposite_sign ht he ha hb haε sb]
  exact ⟨0, rfl⟩

omit [CharZero k] in
theorem balance_two_iff (ht : Twist τ u) (_he : ε * ε = 1) (hE : Proj r E) (_hm : 0 < m)
    (ha : Irr a) (hc : Cut r E a i p) (hd : Cut r (E - i * p) (Dual τ a) j q) :
    BalanceOn τ u r ε E ↔ BalanceOn τ u r ε (E - i * p - j * q) := by
  unfold BalanceOn
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun b =>
    forall_congr' fun hb => ?_
  rw [hc.mult hE b, hd.mult (hc.rem hE) b, hc.mult hE (Dual τ b), hd.mult (hc.rem hE) (Dual τ b),
    mult_dual_dual ht ha hb, ← mult_dual ht ha hb, Nat.add_assoc, Nat.add_assoc,
    Nat.add_comm (Mult a b) (Mult (Dual τ a) b)]
  apply cancel_even_summand
  intro sb
  rw [mult_dual ht ha hb, mult_dual_right_of_sign a sb]
  exact ⟨_, rfl⟩

end UPEC
