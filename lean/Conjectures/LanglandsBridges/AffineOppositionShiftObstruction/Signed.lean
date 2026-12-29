import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

noncomputable section
open scoped Classical
namespace Shift
open ECO Matrix
variable {p r n : ℕ} {F : Type} [Field F]

def signed (a : Fin n → Vec r) (p : ℕ) (d : Bool × Fin n × F) :
    Matrix (Slot r n) (Slot r n) F :=
  let u := if d.1 then a d.2.1 else -(a d.2.1)
  let t := d.2.2
  Matrix.of fun l j : Slot r n =>
    let v := root a j
    (if l = j then (1 : F) else 0) +
    match j with
    | Sum.inl q =>
        let z := (B p u (e q) + B p (e q) u) / len p q
        if root a l = u then -(z : F) * t else 0
    | Sum.inr _ =>
        if v = -u then
          (match l with
          | Sum.inl q =>
              let z := u q * len p q / B p u u
              (-(z : F) * t)
          | Sum.inr _ => if root a l = u then t ^ 2 else 0)
        else
          let b := ((Finset.range 3).filter (fun j =>
            isRoot a (v - (j + 1) • u))).card
          let sign : F := if B p u v % 2 = 0 then 1 else -1
          ∑ d ∈ Finset.Icc (1 : ℕ) 3,
            if root a l = v + d • u then sign * (Nat.choose (b + d) d : F) * t ^ d
            else 0

def flip : Slot r n ≃ Slot r n :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ : Bool ≃ Bool) (Equiv.refl _))

theorem flip_flip (i : Slot r n) : flip (flip i) = i := by
  rcases i with i | ⟨_ | _, i⟩ <;> rfl

def eps (F : Type) [Field F] : Slot r n → F := Sum.elim (fun _ => -1) (fun _ => 1)

theorem flip_root (a : Fin n → Vec r) (i : Slot r n) :
    root a (flip i) = -root a i := by
  rcases i with i | ⟨_ | _,i⟩
  · exact (neg_zero).symm
  · exact (neg_neg (a i)).symm
  · rfl

private theorem neg_ite_zero (P : Prop) [Decidable P] (x : ℤ) :
    (if P then -x else 0) = -(if P then x else 0) := by split <;> simp

theorem bNeg (p : ℕ) (x y : Vec r) : B p (-x) y = -B p x y := by
  simp [B, neg_ite_zero, Finset.sum_neg_distrib]
  abel

theorem bNeg' (p : ℕ) (x y : Vec r) : B p x (-y) = -B p x y := by
  simp [B, neg_ite_zero, Finset.sum_neg_distrib]
  abel

private theorem count_neg (a : Fin n → Vec r) (v u : Vec r) :
    ((Finset.range 3).filter fun m => isRoot a (-v - (m + 1) • -u)) =
    ((Finset.range 3).filter fun m => isRoot a (v - (m + 1) • u)) := by
  apply Finset.filter_congr
  intro m _
  rw [smul_neg,show -v - -((m+1) • u) = -(v - (m+1) • u) by abel]
  simp only [isRoot,neg_neg,or_comm]

def DivNeg (p : ℕ) (a : Fin n → Vec r) : Prop :=
  ∀ (i : Fin n) (q : Fin r),
    (-(B p (a i) (e q)) + -(B p (e q) (a i))) / len p q =
      -((B p (a i) (e q) + B p (e q) (a i)) / len p q) ∧
    (-(a i q) * len p q / B p (a i) (a i)) =
      -(a i q * len p q / B p (a i) (a i))

def sw (t : Bool × Fin n) : Bool × Fin n := (!t.1,t.2)
theorem flip_inr (t : Bool × Fin n) : flip (Sum.inr t : Slot r n) = Sum.inr (sw t) := rfl
theorem flip_inl (q : Fin r) : flip (Sum.inl q : Slot r n) = Sum.inl q := rfl
theorem root_sw (a : Fin n → Vec r) (t : Bool × Fin n) :
    root a (.inr (sw t)) = -root a (.inr t) := flip_root a (.inr t)

private theorem negMatch (x v u : Vec r) (d : ℕ) :
    (-x = -v + d • -u) ↔ x = v + d • u := by rw [smul_neg, ← neg_add, neg_inj]

theorem signed_pos (a : Fin n → Vec r) (p : ℕ) (i : Fin n) (t : F) :
    signed a p (true,i,t) = step a p i t := rfl

theorem bSmul (p : ℕ) (x : Vec r) (d : ℕ) :
    B p (d • x) (d • x) = (d:ℤ)^2 * B p x x := by
  simp only [B,Pi.smul_apply,nsmul_eq_mul,mul_sub,Finset.mul_sum,mul_ite,mul_zero]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split <;> ring

theorem signed_neg {a : Fin n → Vec r} (hd : DivNeg p a) (ha : Good p a)
    (i : Fin n) (t : F) (l j : Slot r n) :
    signed a p (false,i,t) (flip l) (flip j) =
      eps F l * (step a p i t l j) * eps F j := by
  rcases j with q | j
  · rcases l with b | l
    · have hn := (pos_ne ha i).symm
      simp [signed,step,eps,flip_inl,root_cart,hn,pos_ne ha i]
      split <;> simp
    · simp only [signed,step,Matrix.of_apply,Bool.false_eq_true,ite_false,flip_inl,
        flip_inr,root_sw,neg_inj,bNeg,bNeg',(hd i q).1,Int.cast_neg,eps]
      simp
      split <;> simp
  · by_cases hj : root a (.inr j) = -a i
    · rcases l with b | l
      · simp only [signed,step,Matrix.of_apply,Bool.false_eq_true,ite_false,flip_inl,
          flip_inr,root_sw,hj,ite_true,bNeg,bNeg',neg_neg,Pi.neg_apply,(hd i b).2,
          Int.cast_neg,eps]
        simp
      · have he : (Sum.inr (sw l) : Slot r n) = .inr (sw j) ↔
            (Sum.inr l : Slot r n) = .inr j := by
          change flip (Sum.inr l : Slot r n) = flip (Sum.inr j) ↔ _
          exact flip.apply_eq_iff_eq
        simp only [signed,step,Matrix.of_apply,Bool.false_eq_true,ite_false,flip_inr,
          root_sw,hj,ite_true,neg_inj,he,eps,Sum.elim_inr,one_mul,mul_one]
    · have hj' := (neg_inj (a := root a (.inr j)) (b := -a i)).not.mpr hj
      have hZ (d : ℕ) (hd' : d ∈ Finset.Icc 1 3) :
          (0 : Vec r) ≠ root a (.inr j) + d • a i := by
        intro he
        have h1 := (Finset.mem_Icc.mp hd').1
        have h2 := (Finset.mem_Icc.mp hd').2
        have e' := eq_neg_of_add_eq_zero_left he.symm
        have hq : B p (root a (.inr j)) (root a (.inr j)) = 1 ∨
            B p (root a (.inr j)) (root a (.inr j)) = 3 := by
          rcases j with ⟨s,k⟩
          have hk := (((ha.2 (a k)).mp ⟨k,rfl⟩).2).imp_right And.right
          cases s <;> simpa only [root_neg,root_pos,bNeg,bNeg',neg_neg] using hk
        rw [e',bNeg,bNeg',neg_neg,bSmul] at hq
        have hi := ((ha.2 (a i)).mp ⟨i,rfl⟩).2
        interval_cases d
        · rw [one_smul] at e'
          exact hj e'
        · norm_num at hq
          omega
        · norm_num at hq
          omega
      rcases l with b | l
      · have hz (d : ℕ) (hd' : d ∈ Finset.Icc 1 3) :
            (0 : Vec r) ≠ -root a (.inr j) + d • -(a i) := by
          rw [smul_neg,← neg_add,ne_eq,eq_neg_iff_add_eq_zero,zero_add]
          exact (hZ d hd').symm
        simp only [signed,step,Matrix.of_apply,Bool.false_eq_true,ite_false,flip_inr,
          flip_inl,root_sw,hj,hj',root_cart,eps,Sum.elim_inr,Sum.elim_inl]
        erw [Finset.sum_eq_zero (fun d h => ite_eq_right (hz d h)),
          Finset.sum_eq_zero (fun d h => ite_eq_right (hZ d h))]
        simp
      · have he : (Sum.inr (sw l) : Slot r n) = .inr (sw j) ↔
            (Sum.inr l : Slot r n) = .inr j := by
          change flip (Sum.inr l : Slot r n) = flip (Sum.inr j) ↔ _
          exact flip.apply_eq_iff_eq
        simp only [signed,step,Matrix.of_apply,Bool.false_eq_true,ite_false,flip_inr,
          root_sw,show -root a (.inr j) ≠ a i by simpa only [neg_neg] using hj',bNeg,bNeg',neg_neg,hj,he,count_neg,negMatch,eps,Sum.elim_inr,one_mul,mul_one]
end Shift
