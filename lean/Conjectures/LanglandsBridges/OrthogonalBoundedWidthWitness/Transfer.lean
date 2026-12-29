import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.Prod
import Conjectures.LanglandsBridges.OrthogonalBoundedWidthWitness.Extremal
import Conjectures.LanglandsBridges.OrthogonalBoundedWidthWitness.Contraction

/- 相邻补格给出符号为正的测试项。同步比较任意系数域和有理双曲模型，所得有理系数相同，故非零性可以传回原函子。 -/

-- 每行按连续两格配对。
section
namespace OW

open Equiv

variable {r : ℕ} {μ ν : Fin r → ℕ}

abbrev Pair (μ ν : Fin r → ℕ) := Box (fun i => (ν i - μ i) / 2)

theorem pad_ext {a b : Box ν} (hi : a.1 = b.1) (hj : a.2.val = b.2.val) :
    a = b :=
  Sigma.ext hi ((Fin.heq_ext_iff (congrArg ν hi)).mpr hj)

theorem pad_coords {a b : Box ν} (h : a = b) :
    a.1 = b.1 ∧ a.2.val = b.2.val := by
  subst b
  exact ⟨rfl, rfl⟩

def old (hle : ∀ i, μ i ≤ ν i) : Box μ ↪ Box ν where
  toFun a := ⟨a.1, a.2.castLE (hle a.1)⟩
  inj' := by
    intro a b h
    exact pad_ext (pad_coords h).1 (pad_coords h).2

def left (μ ν : Fin r → ℕ) : Pair μ ν ↪ Box ν where
  toFun p := ⟨p.1, ⟨μ p.1 + 2 * p.2.val, by
    have hp : p.2.val < (ν p.1 - μ p.1) / 2 := p.2.isLt
    omega⟩⟩
  inj' := by
    intro a b h
    have hi : a.1 = b.1 := (pad_coords h).1
    have hj : μ a.1 + 2 * a.2.val = μ b.1 + 2 * b.2.val := (pad_coords h).2
    have hm := congrArg μ hi
    exact pad_ext hi (by omega)

def right (μ ν : Fin r → ℕ) : Pair μ ν ↪ Box ν where
  toFun p := ⟨p.1, ⟨μ p.1 + 2 * p.2.val + 1, by
    have hp : p.2.val < (ν p.1 - μ p.1) / 2 := p.2.isLt
    omega⟩⟩
  inj' := by
    intro a b h
    have hi : a.1 = b.1 := (pad_coords h).1
    have hj : μ a.1 + 2 * a.2.val + 1 = μ b.1 + 2 * b.2.val + 1 := (pad_coords h).2
    have hm := congrArg μ hi
    exact pad_ext hi (by omega)

theorem old_ne_left (hle : ∀ i, μ i ≤ ν i) (a : Box μ) (p : Pair μ ν) :
    old hle a ≠ left μ ν p := by
  intro h
  have hi : a.1 = p.1 := (pad_coords h).1
  have hj : a.2.val = μ p.1 + 2 * p.2.val := (pad_coords h).2
  have ha := a.2.isLt
  have hm := congrArg μ hi
  omega

theorem old_ne_right (hle : ∀ i, μ i ≤ ν i) (a : Box μ) (p : Pair μ ν) :
    old hle a ≠ right μ ν p := by
  intro h
  have hi : a.1 = p.1 := (pad_coords h).1
  have hj : a.2.val = μ p.1 + 2 * p.2.val + 1 := (pad_coords h).2
  have ha := a.2.isLt
  have hm := congrArg μ hi
  omega

theorem left_ne_right (μ ν : Fin r → ℕ) (a b : Pair μ ν) :
    left μ ν a ≠ right μ ν b := by
  intro h
  have hi : a.1 = b.1 := (pad_coords h).1
  have hj : μ a.1 + 2 * a.2.val = μ b.1 + 2 * b.2.val + 1 := (pad_coords h).2
  have hm := congrArg μ hi
  omega

def padMap (hle : ∀ i, μ i ≤ ν i) :
    Box μ ⊕ (Pair μ ν ⊕ Pair μ ν) → Box ν :=
  Sum.elim (old hle) (Sum.elim (left μ ν) (right μ ν))

theorem padMap_inj (hle : ∀ i, μ i ≤ ν i) : Function.Injective (padMap hle) := by
  rintro (a | a | a) (b | b | b) h
  · rw [(old hle).injective h]
  · exact False.elim (old_ne_left hle a b h)
  · exact False.elim (old_ne_right hle a b h)
  · exact False.elim (old_ne_left hle b a h.symm)
  · rw [(left μ ν).injective h]
  · exact False.elim (left_ne_right μ ν a b h)
  · exact False.elim (old_ne_right hle b a h.symm)
  · exact False.elim (left_ne_right μ ν b a h.symm)
  · rw [(right μ ν).injective h]

theorem pad_card (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i)) :
    Fintype.card (Box μ ⊕ (Pair μ ν ⊕ Pair μ ν)) = Fintype.card (Box ν) := by
  simp only [Pair, Box, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := hle i
  have he := Nat.even_iff.mp (heven i)
  omega

noncomputable def packing (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i)) :
    Box μ ⊕ (Pair μ ν ⊕ Pair μ ν) ≃ Box ν :=
  Equiv.ofBijective (padMap hle)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨padMap_inj hle, pad_card hle heven⟩)

theorem packing_old (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i))
    (a : Box μ) : packing hle heven (.inl a) = old hle a := rfl

theorem packing_left (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i))
    (p : Pair μ ν) : packing hle heven (.inr (.inl p)) = left μ ν p := rfl

theorem packing_right (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i))
    (p : Pair μ ν) : packing hle heven (.inr (.inr p)) = right μ ν p := rfl

def altCost (d : ℕ) : ℤ := if d % 2 = 0 then -(d : ℤ) else (d : ℤ)

def pairCost (μ : Fin r → ℕ) (a : Box ν) : ℤ := altCost (a.2.val - μ a.1)

theorem altCost_pair (d : ℕ) :
    altCost d + altCost (d + 1) = if d % 2 = 0 then (1 : ℤ) else -1 := by
  unfold altCost
  split <;> split <;> omega

theorem cost_old (hle : ∀ i, μ i ≤ ν i) (a : Box μ) :
    pairCost μ (old hle a) = 0 := by
  change altCost (a.2.val - μ a.1) = 0
  rw [Nat.sub_eq_zero_of_le a.2.isLt.le]
  rfl

theorem cost_pair (μ ν : Fin r → ℕ) (p : Pair μ ν) :
    pairCost μ (left μ ν p) + pairCost μ (right μ ν p) = 1 := by
  change altCost (μ p.1 + 2 * p.2.val - μ p.1) +
    altCost (μ p.1 + 2 * p.2.val + 1 - μ p.1) = 1
  rw [Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left, altCost_pair]
  split <;> omega

theorem pad_sum (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i))
    (f : Box ν → ℤ) :
    ∑ a, f a = (∑ a, f (old hle a)) +
      ∑ p, (f (left μ ν p) + f (right μ ν p)) := by
  rw [← Equiv.sum_comp (packing hle heven) f, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

theorem pad_sum_new (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i))
    (σ : Perm (Box ν)) (τ : Perm (Box μ))
    (ho : ∀ a, σ (old hle (τ a)) = old hle a) :
    (∑ p, (pairCost μ (σ (left μ ν p)) + pairCost μ (σ (right μ ν p)))) =
    ∑ _ : Pair μ ν, (1 : ℤ) := by
  have hall := Equiv.sum_comp σ (pairCost μ)
  rw [pad_sum hle heven, pad_sum hle heven (pairCost μ)] at hall
  have hc : ∀ a, pairCost μ (σ (old hle a)) = 0 := by
    intro a
    obtain ⟨b, rfl⟩ := τ.surjective a
    rw [ho, cost_old]
  simpa only [hc, cost_old, cost_pair, Finset.sum_const_zero, zero_add] using hall

theorem cost_new (hle : ∀ i, μ i ≤ ν i) (σ : Perm (Box ν)) (τ : Perm (Box μ))
    (ho : ∀ a, σ (old hle (τ a)) = old hle a) (p : Pair μ ν) :
    μ (σ (left μ ν p)).1 ≤ (σ (left μ ν p)).2.val := by
  by_contra! h
  let a : Box μ := ⟨(σ (left μ ν p)).1, ⟨(σ (left μ ν p)).2.val, h⟩⟩
  have ha : σ (old hle (τ a)) = σ (left μ ν p) := ho a
  exact old_ne_left hle (τ a) p (σ.injective ha)

theorem cost_images (hle : ∀ i, μ i ≤ ν i) (σ : Perm (Box ν)) (τ : Perm (Box μ))
    (hσ : ∀ b, (σ b).2.val = b.2.val) (ho : ∀ a, σ (old hle (τ a)) = old hle a)
    (hpair : ∀ p, (σ (left μ ν p)).1 = (σ (right μ ν p)).1)
    (p : Pair μ ν) :
    pairCost μ (σ (left μ ν p)) + pairCost μ (σ (right μ ν p)) =
      if ((σ (left μ ν p)).2.val - μ (σ (left μ ν p)).1) % 2 = 0 then (1 : ℤ) else -1 := by
  have h := cost_new hle σ τ ho p
  have hc : (σ (right μ ν p)).2.val = (σ (left μ ν p)).2.val + 1 := by
    rw [hσ, hσ]
    rfl
  have hd : (σ (right μ ν p)).2.val - μ (σ (right μ ν p)).1 =
      (σ (left μ ν p)).2.val - μ (σ (left μ ν p)).1 + 1 := by
    have hm := congrArg μ (hpair p)
    omega
  unfold pairCost
  rw [hd, altCost_pair]

theorem pad_preserved (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i))
    (σ : Perm (Box ν)) (τ : Perm (Box μ))
    (hσ : ∀ b, (σ b).2.val = b.2.val) (ho : ∀ a, σ (old hle (τ a)) = old hle a)
    (hpair : ∀ p, (σ (left μ ν p)).1 = (σ (right μ ν p)).1) (p : Pair μ ν) :
    ∃ q : Pair μ ν, σ (left μ ν p) = left μ ν q ∧ σ (right μ ν p) = right μ ν q := by
  have hsum := pad_sum_new hle heven σ τ ho
  have hp : pairCost μ (σ (left μ ν p)) + pairCost μ (σ (right μ ν p)) = 1 :=
    (Finset.sum_eq_sum_iff_of_le (fun q _ => by
      rw [cost_images hle σ τ hσ ho hpair q]
      split <;> omega)).mp hsum p (Finset.mem_univ p)
  rw [cost_images hle σ τ hσ ho hpair p] at hp
  have he : ((σ (left μ ν p)).2.val - μ (σ (left μ ν p)).1) % 2 = 0 := by
    split at hp <;> omega
  let a := σ (left μ ν p)
  have h := cost_new hle σ τ ho p
  change μ a.1 ≤ a.2.val at h
  change (a.2.val - μ a.1) % 2 = 0 at he
  have hb : a.2.val < ν a.1 := a.2.isLt
  have hev := Nat.even_iff.mp (heven a.1)
  have h1 : μ a.1 + 2 * ((a.2.val - μ a.1) / 2) = a.2.val := by omega
  let q : Pair μ ν := ⟨a.1, ⟨(a.2.val - μ a.1) / 2, by
    change (a.2.val - μ a.1) / 2 < (ν a.1 - μ a.1) / 2
    omega⟩⟩
  refine ⟨q, pad_ext rfl h1.symm, pad_ext (hpair p).symm ?_⟩
  calc
    (σ (right μ ν p)).2.val = a.2.val + 1 := by
      dsimp only [a]
      rw [hσ, hσ]
      rfl
    _ = (right μ ν q).2.val := congrArg (fun x => x + 1) h1.symm

theorem column_sign (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i))
    (σ : Perm (Box ν)) (τ : Perm (Box μ))
    (hσ : ∀ b, (σ b).2.val = b.2.val) (hτ : ∀ b, (τ b).2.val = b.2.val)
    (hold : ∀ z, (σ (old hle (τ z))).1 = z.1)
    (hpair : ∀ p, (σ (left μ ν p)).1 = (σ (right μ ν p)).1) :
    Perm.sign σ * Perm.sign τ = 1 := by
  have ho : ∀ a, σ (old hle (τ a)) = old hle a := by
    intro a
    apply pad_ext (hold a)
    rw [hσ]
    exact hτ a
  choose g hg using pad_preserved hle heven σ τ hσ ho hpair
  have inj : Function.Injective g := by
    intro p q hpq
    apply (left μ ν).injective
    apply σ.injective
    rw [(hg p).1, (hg q).1, hpq]
  let π : Perm (Pair μ ν) := Equiv.ofBijective g inj.bijective_of_finite
  have hs : Perm.sign ((τ⁻¹).sumCongr (π.sumCongr π)) = Perm.sign σ := by
    refine Perm.sign_eq_sign_of_equiv _ _ (packing hle heven) ?_
    rintro (a | p | p)
    · change old hle (τ⁻¹ a) = σ (old hle a)
      have ha := (ho (τ.symm a)).symm
      rw [τ.apply_symm_apply] at ha
      exact ha
    · exact (hg p).1.symm
    · exact (hg p).2.symm
  rw [← hs, Perm.sign_sumCongr, Perm.sign_sumCongr, Perm.sign_inv, Int.units_mul_self,
    mul_one, Int.units_mul_self]

end OW
end

-- 双曲模型的非零矩阵元。
section
noncomputable section
open Equiv Finset
open scoped Classical
namespace OW

variable {r : ℕ} {μ ν : Fin r → ℕ}

def lowWord (μ : Fin r → ℕ) (a : Box μ) : Fin r × Bool := (a.1, false)

def highWord (μ ν : Fin r → ℕ) (a : Box ν) : Fin r × Bool :=
  (a.1, decide ((a.2.val - μ a.1) % 2 = 1))

theorem high_old (hle : ∀ i, μ i ≤ ν i) (a : Box μ) :
    highWord μ ν (old hle a) = lowWord μ a := by
  change (a.1, decide ((a.2.val - μ a.1) % 2 = 1)) = (a.1, false)
  rw [Nat.sub_eq_zero_of_le a.2.isLt.le]
  rfl

theorem high_left (μ ν : Fin r → ℕ) (p : Pair μ ν) :
    highWord μ ν (left μ ν p) = (p.1, false) := by
  change (p.1, decide ((μ p.1 + 2 * p.2.val - μ p.1) % 2 = 1)) = (p.1, false)
  rw [decide_eq_false (by omega)]

theorem high_right (μ ν : Fin r → ℕ) (p : Pair μ ν) :
    highWord μ ν (right μ ν p) = (p.1, true) := by
  change (p.1, decide ((μ p.1 + 2 * p.2.val + 1 - μ p.1) % 2 = 1)) = (p.1, true)
  rw [decide_eq_true (by omega)]

theorem cup_word (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i)) :
    cup (hyp r) (packing hle heven) (highWord μ ν) (lowWord μ) = 1 := by
  simp only [cup, Matrix.of_apply, packing_old, packing_left, packing_right,
    high_old, high_left, high_right, hyp]
  simp

theorem cup_colour (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i))
    (v : Box ν → Fin r × Bool) (u : Box μ → Fin r × Bool)
    (h : cup (hyp r) (packing hle heven) v u ≠ 0) :
    (∀ a, v (old hle a) = u a) ∧ (∀ p, (v (left μ ν p)).1 = (v (right μ ν p)).1) ∧
      0 ≤ cup (hyp r) (packing hle heven) v u := by
  simp only [cup, Matrix.of_apply] at h ⊢
  have ho : (fun z => v (packing hle heven (.inl z))) = u := by
    by_contra hn
    rw [ite_eq_right hn, zero_mul] at h
    exact h rfl
  rw [ite_eq_left ho, one_mul] at h ⊢
  simp only [packing_left, packing_right] at h ⊢
  have hp (p : Pair μ ν) : hyp r (v (left μ ν p)) (v (right μ ν p)) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp h) p (mem_univ p)
  refine ⟨fun a => congrFun ho a, ?_, ?_⟩
  · intro p
    have hq := hp p
    simp only [hyp, Matrix.of_apply] at hq
    split at hq
    · exact (by assumption : (v (left μ ν p)).1 = (v (right μ ν p)).1 ∧
        (v (left μ ν p)).2 ≠ (v (right μ ν p)).2).1
    · exact False.elim (hq rfl)
  · apply Finset.prod_nonneg
    intro p _
    simp only [hyp, Matrix.of_apply]
    split
    · exact zero_le_one
    · exact le_rfl

theorem cup_sgn {v : Box ν → Fin r × Bool} {u : Box μ → Fin r × Bool}
    (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i))
    (σ : Perm (Box ν)) (τ : Perm (Box μ))
    (hσ : σ ∈ blocks (fun x : Box ν => x.2.val))
    (hτ : τ ∈ blocks (fun x : Box μ => x.2.val))
    (hv : ∀ a, (v a).1 = (σ a).1) (hu : ∀ a, (u a).1 = (τ a).1) :
    0 ≤ sgn ℚ σ * sgn ℚ τ * cup (hyp r) (packing hle heven) v u := by
  by_cases h : cup (hyp r) (packing hle heven) v u = 0
  · rw [h, mul_zero]
  obtain ⟨ho, hp, hn⟩ := cup_colour hle heven v u h
  have hs : Perm.sign σ * Perm.sign τ⁻¹ = 1 := by
    apply column_sign hle heven σ τ⁻¹ ((mem_blocks _ _).mp hσ)
      ((mem_blocks _ _).mp (blocks_inv hτ))
    · intro a
      rw [← hv, ho, hu, Perm.inv_def, τ.apply_symm_apply]
    · intro p
      rw [← hv, ← hv, hp]
  rw [Perm.sign_inv] at hs
  unfold sgn
  rw [← Int.cast_mul, ← Units.val_mul, hs, Units.val_one, Int.cast_one, one_mul]
  exact hn

theorem sandwich_entry {E : Type} [Field E] {I : Type} [Fintype I] [DecidableEq I]
    (X : Mat E I (Box ν) (Box μ)) (v : Box ν → I) (u : Box μ → I) :
    (Y E I ν * X * (Y E I μ).transpose) v u =
    ∑ s ∈ blocks (fun x : Box ν => x.1), ∑ σ ∈ blocks (fun x : Box ν => x.2.val),
    ∑ t ∈ blocks (fun x : Box μ => x.1), ∑ τ ∈ blocks (fun x : Box μ => x.2.val),
      sgn E σ * sgn E τ * X (v ∘ (s * σ)) (u ∘ (t * τ)) := by
  rw [Y_expand ν, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [Y_expand μ, Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro τ _
  rw [Matrix.transpose_smul, permM_transpose, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_permM, permM_mul, mul_assoc]
  rfl

theorem pad_positive {A B : Type} [One A] [One B]
    {S U : Finset A} {T V : Finset B} {f : A → A → B → B → ℚ}
    (hs : 1 ∈ S) (hu : 1 ∈ U) (ht : 1 ∈ T) (hv : 1 ∈ V)
    (h : ∀ s ∈ S, ∀ a ∈ U, ∀ t ∈ T, ∀ b ∈ V, 0 ≤ f s a t b)
    (h1 : 0 < f 1 1 1 1) :
    0 < ∑ s ∈ S, ∑ a ∈ U, ∑ t ∈ T, ∑ b ∈ V, f s a t b := by
  have h₁ (s) (h' : s ∈ S) (a) (h'' : a ∈ U) (t) (h''' : t ∈ T) :=
    Finset.sum_nonneg (h s h' a h'' t h''')
  have h₂ (s) (h' : s ∈ S) (a) (h'' : a ∈ U) := Finset.sum_nonneg (h₁ s h' a h'')
  have h₃ (s) (h' : s ∈ S) := Finset.sum_nonneg (h₂ s h')
  refine Finset.sum_pos' h₃ ⟨1, hs, ?_⟩
  refine Finset.sum_pos' (h₂ 1 hs) ⟨1, hu, ?_⟩
  refine Finset.sum_pos' (h₁ 1 hs 1 hu) ⟨1, ht, ?_⟩
  exact Finset.sum_pos' (h 1 hs 1 hu 1 ht) ⟨1, hv, h1⟩

theorem cup_detect (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i)) :
    ∃ w : Box ν → Fin r × Bool,
      (Y ℚ (Fin r × Bool) ν * cup (hyp r) (packing hle heven) *
        (Y ℚ (Fin r × Bool) μ).transpose) w (fun x => (x.1, false)) ≠ 0 := by
  refine ⟨highWord μ ν, ne_of_gt ?_⟩
  rw [sandwich_entry]
  apply pad_positive (blocks_one _) (blocks_one _) (blocks_one _) (blocks_one _)
  · intro s hs σ hσ t ht τ hτ
    apply cup_sgn hle heven σ τ hσ hτ
    · intro a
      exact (mem_blocks _ _ |>.mp hs) (σ a)
    · intro a
      exact (mem_blocks _ _ |>.mp ht) (τ a)
  · have hsg {A : Type} [Fintype A] [DecidableEq A] : sgn ℚ (1 : Perm A) = 1 := by
      simp [sgn]
    rw [hsg, hsg, one_mul, one_mul, one_mul, one_mul]
    change 0 < cup (hyp r) (packing hle heven) (highWord μ ν) (lowWord μ)
    rw [cup_word]
    exact zero_lt_one

end OW
end
end

-- 各向同性坐标上的投影与有理数平方和。
section
noncomputable section
open Equiv Finset
open scoped Classical
namespace OW

variable {A B U : Type}

def tint (r : ℕ) (A : Type) [Fintype A] [DecidableEq A] :
    Mat ℚ (Fin r × Bool) A A :=
  Matrix.diagonal fun v => if (∀ a : A, (v a).2 = false) then (1 : ℚ) else 0

theorem tint_perm (r : ℕ) [Fintype A] [DecidableEq A] (s : Perm A) :
    tint r A * permM ℚ (Fin r × Bool) s = permM ℚ (Fin r × Bool) s * tint r A := by
  ext v u
  rw [tint, Matrix.diagonal_mul, Matrix.mul_diagonal, permM_apply]
  by_cases h : v ∘ s = u
  · subst u
    have he : (∀ a, ((v ∘ s) a).2 = false) ↔ ∀ a, (v a).2 = false := by
      constructor
      · intro ha a
        obtain ⟨x,rfl⟩ := s.surjective a
        exact ha x
      · intro ha a
        exact ha (s a)
    simp only [he, ite_true, one_mul, mul_one]
  · simp [h]

theorem tint_cap (r : ℕ) [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A]
    (e : U ⊕ Bool ≃ A) : (plug (hyp r) e).transpose * tint r A = 0 := by
  ext u v
  rw [tint, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.zero_apply]
  by_cases hv : ∀ a : A, (v a).2 = false
  · simp [plug, hyp, hv]
  · simp [hv]

theorem tint_Y {r : ℕ} (μ : Fin r → ℕ) :
    tint r (Box μ) * Y ℚ (Fin r × Bool) μ =
      Y ℚ (Fin r × Bool) μ * tint r (Box μ) := by
  simp only [Y_expand, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, tint_perm]

theorem tint_square (r : ℕ) [Fintype A] [DecidableEq A] :
    tint r A * (tint r A).transpose = tint r A := by
  rw [tint, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext u
  split <;> simp

theorem gram_zero [Fintype A] (X : Matrix A B ℚ)
    (h : X.transpose * X = 0) : X = 0 := by
  ext i j
  have hs := congrArg (fun D : Matrix B B ℚ => D j j) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hs
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun a => X a j * X a j) (fun a _ => mul_self_nonneg _)).mp hs i (mem_univ i)
  exact (mul_eq_zero.mp h0).elim id id

theorem gram_cancel [Fintype A] [Fintype B] (Z : Matrix B A ℚ) (D : Matrix A A ℚ)
    (h : Z.transpose * Z * D = 0) : Z * D = 0 := by
  apply gram_zero
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Z.transpose, h,
    Matrix.mul_zero]

theorem gram_detect [Fintype A] [Fintype B] (W : Matrix B A ℚ) (Y K : Matrix A A ℚ)
    (hKY : K * Y = Y * K) (hK : K * K.transpose = K)
    (h : W * Y.transpose * K ≠ 0) :
    (W * Y.transpose).transpose * (W * Y.transpose) * (Y * K) ≠ 0 := by
  let Z := W * Y.transpose
  intro he
  have hz : Z * (Y * K) = 0 := gram_cancel Z (Y * K) he
  rw [← hKY, ← Matrix.mul_assoc] at hz
  have h0 : (Z * K) * (Z * K).transpose = 0 := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Z K, hK]
    unfold Z
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc _ Y]
    exact (congrArg (fun C : Matrix B A ℚ => C * W.transpose) hz).trans (Matrix.zero_mul _)
  apply h
  change Z * K = 0
  have h1 := gram_zero (Z * K).transpose (by rw [Matrix.transpose_transpose]; exact h0)
  simpa only [Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose h1

theorem model_nonzero {r : ℕ} {μ ν : Fin r → ℕ}
    (hle : ∀ i, μ i ≤ ν i) (heven : ∀ i, Even (ν i - μ i)) :
    let Z := Y ℚ (Fin r × Bool) ν * cup (hyp r) (packing hle heven) *
      (Y ℚ (Fin r × Bool) μ).transpose
    Z.transpose * Z * (Y ℚ (Fin r × Bool) μ * tint r (Box μ)) ≠ 0 := by
  apply gram_detect _ _ _ (tint_Y μ) (tint_square r)
  obtain ⟨w, hw⟩ := cup_detect hle heven
  intro h
  have hh := congrArg (fun C : Mat ℚ (Fin r × Bool) (Box ν) (Box μ) =>
    C w (fun x => (x.1, false))) h
  simp only [tint, Matrix.mul_diagonal, ite_true, implies_true, mul_one, Matrix.zero_apply] at hh
  exact hw hh

end OW
end
end

-- 核对冻结矩阵元及空图。
section
noncomputable section
open Equiv Finset
open scoped Classical
namespace OW

theorem y_filter (E : Type) [Field E] {r : ℕ} (l : Fin r → ℕ) (g : Perm (Box l)) :
    y E l g =
      ∑ s ∈ blocks (fun x : Box l => x.1), ∑ t ∈ blocks (fun x : Box l => x.2.val),
        if s * t = g then sgn E t else 0 := by
  simp only [y, blocks, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro s _
  by_cases hs : ∀ b, (s b).1 = b.1
  · rw [ite_eq_left hs]
    refine Finset.sum_congr rfl ?_
    intro t _
    by_cases ht : ∀ b, (t b).2.val = b.2.val <;> simp [hs, ht, sgn]
  · simp [hs]

theorem Y_frozen (E : Type) [Field E] (I : Type) [Fintype I] [DecidableEq I]
    {r : ℕ} (l : Fin r → ℕ) :
    (Matrix.of fun i j : Box l → I =>
      ∑ g : Perm (Box l), if (∀ b, i (g b) = j b) then y E l g else 0) = Y E I l := by
  rw [Y_expand]
  ext i j
  have hk (g : Perm (Box l)) :
      (if (∀ b, i (g b) = j b) then y E l g else 0) = permM E I g i j * y E l g := by
    simp [permM_apply, funext_iff, ite_mul]
  simp only [Matrix.of_apply, hk]
  simp only [y_filter, Finset.mul_sum, Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro t _
  simp [mul_ite, Matrix.smul_apply, mul_comm]

theorem blocks_trivial {A J : Type} [Fintype A] [DecidableEq A] [IsEmpty A]
    (f : A → J) : blocks f = {1} := by
  ext s
  have hs : s = 1 := by
    ext x
    exact isEmptyElim x
  simp [hs]

theorem Y_empty (E : Type) [Field E] (I : Type) [Fintype I] [DecidableEq I]
    (r : ℕ) : Y E I (0 : Fin r → ℕ) = 1 := by
  let : IsEmpty (Box (0 : Fin r → ℕ)) := ⟨fun x => Fin.elim0 x.2⟩
  simp [Y_expand, blocks_trivial, sgn]

theorem hyp_symm (r : ℕ) : (hyp r).transpose = hyp r := by
  ext i j
  simp [hyp, eq_comm]

theorem hyp_flip (r : ℕ) (i j : Fin r × Bool) :
    hyp r i j = if (i.1, !i.2) = j then (1 : ℚ) else 0 := by
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  cases b <;> cases c <;> simp [hyp]

theorem hyp_mul (r : ℕ) : hyp r * hyp r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (i.1, !i.2) (Finset.mem_univ _)]
  · simp [hyp_flip, Matrix.one_apply]
  · intro a _ ha
    rw [hyp_flip, ite_eq_right ha.symm, zero_mul]

end OW
end
end

-- 在两个域中同步展开置换的整数线性组合。
section
open Equiv Finset
open scoped Classical
noncomputable section
namespace OW

variable {E I J A K L W V : Type} [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]

def Combo (X : Mat E I A A) (X₀ : Mat ℚ J A A) : Prop :=
  ∃ (U : Type) (s : Finset U) (p : U → Perm A) (c : U → ℤ),
    X = ∑ u ∈ s, c u • permM E I (p u) ∧ X₀ = ∑ u ∈ s, c u • permM ℚ J (p u)

omit [Fintype I] [Fintype J] in
theorem Combo.rows (a : A → K) : Combo (OW.rows E I a) (OW.rows ℚ J a) :=
  ⟨Perm A, blocks a, id, fun _ => 1, by simp [OW.rows], by simp [OW.rows]⟩

omit [Fintype I] [Fintype J] in
theorem Combo.cols (b : A → K) : Combo (OW.cols E I b) (OW.cols ℚ J b) := by
  refine ⟨Perm A, blocks b, id, fun s => (Perm.sign s : ℤ), ?_, ?_⟩ <;>
    simp only [OW.cols, sgn, id, Int.cast_smul_eq_zsmul]

theorem Combo.mul {X Y : Mat E I A A} {X₀ Y₀ : Mat ℚ J A A}
    (hx : Combo X X₀) (hy : Combo Y Y₀) : Combo (X * Y) (X₀ * Y₀) := by
  obtain ⟨U,s,p,c,hx,hx'⟩ := hx
  obtain ⟨U',t,q,d,hy,hy'⟩ := hy
  refine ⟨U × U', s ×ˢ t, fun i => p i.1 * q i.2, fun i => c i.1 * d i.2, ?_, ?_⟩
  · rw [hx,hy, Matrix.sum_mul, sum_product]
    simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, permM_prod, mul_smul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _
  · rw [hx',hy', Matrix.sum_mul, sum_product]
    simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, permM_prod, mul_smul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem Combo.transpose {X : Mat E I A A} {X₀ : Mat ℚ J A A}
    (hx : Combo X X₀) : Combo X.transpose X₀.transpose := by
  obtain ⟨U,s,p,c,hx,hx'⟩ := hx
  refine ⟨U, s, fun i => (p i).symm, c, ?_, ?_⟩
  · simp only [hx, Matrix.transpose_sum, Matrix.transpose_smul, permM_transpose]
  · simp only [hx', Matrix.transpose_sum, Matrix.transpose_smul, permM_transpose]

theorem Combo.young {r : ℕ} (l : Fin r → ℕ) : Combo (Y E I l) (Y ℚ J l) :=
  (Combo.rows _).mul (Combo.cols _)

variable [AddCommGroup W] [Module ℚ W] [AddCommGroup V] [Module ℚ V]

def Parallel (x : W) (y : V) (u : W) (v : V) : Prop := ∃ c : ℚ, u = c • x ∧ v = c • y

variable {x u : W} {y v : V}

theorem Parallel.zero (x : W) (y : V) : Parallel x y 0 0 :=
  ⟨0, (zero_smul ℚ _).symm, (zero_smul ℚ _).symm⟩

theorem Parallel.sum {s : Finset K} {w : K → W} {t : K → V}
    (h : ∀ i ∈ s, Parallel x y (w i) (t i)) :
    Parallel x y (∑ i ∈ s, w i) (∑ i ∈ s, t i) := by
  have hi (i : K) : ∃ c : ℚ, i ∈ s → w i = c • x ∧ t i = c • y := by
    by_cases hm : i ∈ s
    · obtain ⟨c,hc⟩ := h i hm
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun hh => (hm hh).elim⟩
  let c := fun i => (hi i).choose
  refine ⟨∑ i ∈ s, c i,?_,?_⟩
  · rw [Finset.sum_smul]
    exact sum_congr rfl fun i hi' => ((hi i).choose_spec hi').1
  · rw [Finset.sum_smul]
    exact sum_congr rfl fun i hi' => ((hi i).choose_spec hi').2

theorem Parallel.int (k : ℤ) (h : Parallel x y u v) : Parallel x y (k • u) (k • v) := by
  obtain ⟨c,hu,hv⟩ := h
  refine ⟨(k : ℚ) * c,?_,?_⟩
  · rw [hu, mul_smul, Int.cast_smul_eq_zsmul]
  · rw [hv, mul_smul, Int.cast_smul_eq_zsmul]

theorem Parallel.nat (k : ℕ) (h : Parallel x y u v) : Parallel x y (k • u) (k • v) := by
  simpa only [natCast_zsmul] using h.int (k : ℤ)

theorem Parallel.ne (h : Parallel x y u v) (hx : x ≠ 0) (hv : v ≠ 0) : u ≠ 0 := by
  obtain ⟨c,rfl,rfl⟩ := h
  have hc : c ≠ 0 := by intro hz; rw [hz, zero_smul] at hv; exact hv rfl
  intro hz
  exact hx (by rw [← inv_smul_smul₀ hc x, hz, smul_zero])

end OW
end
end

-- 将展开式按重接与旧格收缩分类。
section
open Equiv Finset
open scoped Classical
noncomputable section
namespace OW

variable {G E I J A B P W V S : Type} [Field E] [CharZero E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S]
  [AddCommGroup W] [Module E W] [AddCommGroup V] [Module ℚ V]
  {r M : ℕ} {ρ : G → Matrix I I E} {D H : Matrix I I E} {D₀ H₀ : Matrix J J ℚ}

def Kills (ρ : G → Matrix I I E) (D : Matrix I I E) (F : Mat E I A A →ₗ[E] W) : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] (e : U ⊕ Bool ≃ A) (Z : Mat E I A U),
    Maps ρ Z → F (Z * (plug D e).transpose) = 0

def KillsAll (D₀ : Matrix J J ℚ) (F : Mat ℚ J A A →ₗ[ℚ] V) : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] (e : U ⊕ Bool ≃ A) (Z : Mat ℚ J A U),
    F (Z * (plug D₀ e).transpose) = 0

theorem Smallest.kills {t : Mat E I S S →ₗ[E] W} {l : Fin r → ℕ} (hs : Smallest ρ t M l)
    (hd : ∀ g, (ρ g).transpose * D * ρ g = D)
    (b : Box l → ℕ) (hb : ∀ x, b x < M)
    {U : Mat E I S (Box l)} {V' : Mat E I (Box l) S} (hu : Maps ρ U) (hv : Maps ρ V') :
    Kills ρ D (test t U (rows E I (fun x : Box l => x.1) * cols E I b * V')) := by
  intro A' fa da e Z hz
  simpa only [test, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc] using
    hs.cap hd e b hb (hu.mul hz) hv

omit [CharZero E] in
theorem Wired.sides {X : Mat E I A A} {X₀ : Mat ℚ J A A}
    (hw : Wired ρ D D₀ X X₀) (s t : Perm A) :
    Wired ρ D D₀ (permM E I s * X * permM E I t) (permM ℚ J s * X₀ * permM ℚ J t) := by
  rcases hw with ⟨k,p,hx,hx'⟩ | ⟨U,fu,du,e,h⟩
  · refine Or.inl ⟨k,s*p*t,?_,?_⟩
    · rw [hx, Matrix.mul_smul, Matrix.smul_mul, permM_prod, permM_prod]
    · rw [hx', Matrix.mul_smul, Matrix.smul_mul, permM_prod, permM_prod]
  · let _ := fu
    let _ := du
    obtain ⟨Z,Z₀,hz,hx,hx'⟩ := h
    refine Or.inr ⟨U,fu,du,e.trans t.symm,permM E I s * Z,permM ℚ J s * Z₀,
      (Maps.perm _).mul hz,?_,?_⟩
    · rw [hx, ← Matrix.mul_assoc (permM E I s), Matrix.mul_assoc, cap_permM]
    · rw [hx', ← Matrix.mul_assoc (permM ℚ J s), Matrix.mul_assoc, cap_permM]

variable [Module ℚ W] {F : Mat E I A A →ₗ[E] W} {F₀ : Mat ℚ J A A →ₗ[ℚ] V} {a : A → Fin r}

theorem Wired.compare {X : Mat E I A A} {X₀ : Mat ℚ J A A}
    (hw : Wired ρ D D₀ X X₀) (hf : High a F) (hf₀ : High a F₀)
    (hk : Kills ρ D F) (hk₀ : KillsAll D₀ F₀) :
    Parallel (F (rows E I a)) (F₀ (rows ℚ J a)) (F (rows E I a * X)) (F₀ (rows ℚ J a * X₀)) := by
  rcases hw with ⟨k,p,hx,hx'⟩ | ⟨U,fu,du,e,h⟩
  · obtain ⟨c,hc⟩ := row_recursion a p
    rw [hx,hx',Matrix.mul_smul,Matrix.mul_smul,map_nsmul,map_nsmul]
    exact Parallel.nat _ ⟨c,hf.coeff p c hc,hf₀.coeff p c hc⟩
  · let _ := fu
    let _ := du
    obtain ⟨Z,Z₀,hz,hx,hx'⟩ := h
    rw [hx,hx', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk e _ ((Maps.rows a).mul hz),
      hk₀ e]
    exact Parallel.zero _ _

def partNet (D H : Matrix I I E) (e : A ⊕ (P ⊕ P) ≃ B)
    (L : Mat E I A A) (N : Mat E I B B) (R : Mat E I A A) : Mat E I A A :=
  L * ((cup D e).transpose * (N * cup H e)) * R

theorem net_compare (hs : D.transpose = D) (ht : H.transpose = H) (hh : D * H = 1)
    (hs₀ : D₀.transpose = D₀) (ht₀ : H₀.transpose = H₀) (hh₀ : D₀ * H₀ = 1)
    (hc : Fintype.card I = Fintype.card J)
    (hd : ∀ g, (ρ g).transpose * D * ρ g = D) (hi : ∀ g, ρ g * H * (ρ g).transpose = H)
    (e : A ⊕ (P ⊕ P) ≃ B)
    (hf : High a F) (hf₀ : High a F₀) (hk : Kills ρ D F) (hk₀ : KillsAll D₀ F₀)
    {L R : Mat E I A A} {N : Mat E I B B}
    {L₀ R₀ : Mat ℚ J A A} {N₀ : Mat ℚ J B B}
    (hL : Combo L L₀) (hN : Combo N N₀) (hR : Combo R R₀) :
    Parallel (F (rows E I a)) (F₀ (rows ℚ J a))
      (F (rows E I a * partNet D H e L N R))
      (F₀ (rows ℚ J a * partNet D₀ H₀ e L₀ N₀ R₀)) := by
  obtain ⟨U,s,u,c,hl,hl'⟩ := hL
  obtain ⟨U',s',v,d,hn,hn'⟩ := hN
  obtain ⟨U'',s'',w,k,hr,hr'⟩ := hR
  rw [hl,hl',partNet,partNet, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_sum, map_sum, map_sum]
  refine Parallel.sum fun i _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, map_zsmul]
  apply Parallel.int
  rw [hr,hr',Matrix.mul_sum _ _ (_ * _), Matrix.mul_sum _ _ (_ * _),
    Matrix.mul_sum,Matrix.mul_sum,map_sum,map_sum]
  refine Parallel.sum fun j _ => ?_
  simp only [Matrix.mul_smul, map_zsmul]
  apply Parallel.int
  simp only [hn, hn', Matrix.sum_mul, Matrix.mul_sum, map_sum]
  refine Parallel.sum fun m _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, map_zsmul, permM_cup]
  exact Parallel.int _ (((wire hs ht hh hs₀ ht₀ hh₀ hc hd hi e (e.trans (v m))).sides
    (u i) (w j)).compare hf hf₀ hk hk₀)

end OW
end
end

-- 传递到同一次数的近矩形见证。
section
open Equiv Finset
open scoped Classical
noncomputable section
namespace OW

variable {r M : ℕ}

def model (l : Fin r → ℕ) :
    Mat ℚ (Fin r × Bool) (Box l) (Box l) →ₗ[ℚ] Mat ℚ (Fin r × Bool) (Box l) (Box l) where
  toFun X := X * (Y ℚ (Fin r × Bool) l * tint r (Box l))
  map_add' X Z := Matrix.add_mul X Z _
  map_smul' x X := Matrix.smul_mul x X _

theorem model_high {l : Fin r → ℕ} (hl : Antitone l) :
    High (fun x : Box l => x.1) (model l) := by
  constructor
  · intro s h X
    simp only [model, LinearMap.coe_mk, AddHom.coe_mk, Y, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (permM ℚ (Fin r × Bool) s), permM_rows h]
  · intro p b i hi
    simp only [model, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (rows _ _ (Function.update _ _ _)), model_garnir _ _ l hl b i hi,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]

theorem model_kills (l : Fin r → ℕ) : KillsAll (hyp r) (model l) := by
  intro U fu du e Z
  change Z * (plug (hyp r) e).transpose * (Y ℚ (Fin r × Bool) l * tint r (Box l)) = 0
  rw [← tint_Y, Matrix.mul_assoc, ← Matrix.mul_assoc (plug _ _).transpose,
    tint_cap, Matrix.zero_mul, Matrix.mul_zero]

variable {G E I S W : Type} [Field E] [CharZero E] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [AddCommGroup W] [Module E W] [Module ℚ W]
  {ρ : G → Matrix I I E} {D H : Matrix I I E} {t : Mat E I S S →ₗ[E] W}

def leftNet {μ ν : Fin r → ℕ} (D : Matrix I I E) (hle : ∀ i, μ i ≤ ν i)
    (heven : ∀ i, Even (ν i - μ i)) : Mat E I (Box μ) (Box ν) :=
  Y E I μ * (cup D (packing hle heven)).transpose * (Y E I ν).transpose

def rightNet {μ ν : Fin r → ℕ} (H : Matrix I I E) (hle : ∀ i, μ i ≤ ν i)
    (heven : ∀ i, Even (ν i - μ i)) : Mat E I (Box ν) (Box μ) :=
  cup H (packing hle heven) * (Y E I μ).transpose

omit [CharZero E] in
theorem folded {μ ν : Fin r → ℕ} (D H : Matrix I I E) (hle : ∀ i, μ i ≤ ν i)
    (heven : ∀ i, Even (ν i - μ i)) :
    rows E I (fun x : Box μ => x.1) *
      partNet D H (packing hle heven) (cols E I (fun x : Box μ => x.2.val))
        ((Y E I ν).transpose * Y E I ν) (Y E I μ).transpose =
    leftNet D hle heven * Y E I ν * rightNet H hle heven := by
  simp only [partNet, leftNet, rightNet, Y, Matrix.mul_assoc]

theorem folded_model {μ ν : Fin r → ℕ} (hle : ∀ i, μ i ≤ ν i)
    (heven : ∀ i, Even (ν i - μ i)) :
    model μ (leftNet (hyp r) hle heven * Y ℚ (Fin r × Bool) ν * rightNet (hyp r) hle heven) ≠ 0 := by
  have h := model_nonzero hle heven
  simpa only [model, LinearMap.coe_mk, AddHom.coe_mk, leftNet, rightNet,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using h

theorem bridge {μ ν : Fin r → ℕ} (hl : Antitone μ) (hle : ∀ i, μ i ≤ ν i)
    (heven : ∀ i, Even (ν i - μ i))
    (hc : Fintype.card I = Fintype.card (Fin r × Bool))
    (hs : D.transpose = D) (ht : H.transpose = H) (hh : D * H = 1)
    (hd : ∀ g, (ρ g).transpose * D * ρ g = D) (hi : ∀ g, ρ g * H * (ρ g).transpose = H)
    {F : Mat E I (Box μ) (Box μ) →ₗ[E] W} (hf : High (fun x : Box μ => x.1) F)
    (hk : Kills ρ D F) (hn : F 1 ≠ 0) :
    F (leftNet D hle heven * Y E I ν * rightNet H hle heven) ≠ 0 := by
  have h := net_compare hs ht hh (hyp_symm r) (hyp_symm r) (hyp_mul r) hc hd hi
    (packing hle heven) hf (model_high hl) hk (model_kills μ)
    (Combo.cols (fun x : Box μ => x.2.val)) ((Combo.young ν).transpose.mul (Combo.young ν))
    (Combo.young μ).transpose
  rw [folded,folded] at h
  exact h.ne (hf.nonzero hn) (folded_model hle heven)

theorem raise_shape {μ ν : Fin r → ℕ} (hl : Antitone μ) (hle : ∀ i, μ i ≤ ν i)
    (heven : ∀ i, Even (ν i - μ i))
    (hc : Fintype.card I = Fintype.card (Fin r × Bool))
    (hs : D.transpose = D) (ht : H.transpose = H) (hh : D * H = 1)
    (hd : ∀ g, (ρ g).transpose * D * ρ g = D) (hi : ∀ g, ρ g * H * (ρ g).transpose = H)
    (hdet : Detect ρ t M (fun x : Box μ => x.1)) (hm : Smallest ρ t M μ) :
    ∃ (U : Mat E I S (Box ν)) (V : Mat E I (Box ν) S),
      Maps ρ U ∧ Maps ρ V ∧ t (U * Y E I ν * V) ≠ 0 := by
  obtain ⟨b,U,V,hb,hu,hv,hn⟩ := hdet
  let X := rows E I (fun x : Box μ => x.1) * cols E I b
  have hx : Maps ρ X := (Maps.rows _).mul (Maps.cols _)
  have h1 : test t U (X * V) 1 ≠ 0 := by
    simpa only [test, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
      X] using hn
  have hn' := bridge hl hle heven hc hs ht hh hd hi (hm.high b hb hu hv)
    (hm.kills hd b hb hu hv) h1
  refine ⟨U * leftNet D hle heven, rightNet H hle heven * (X * V),
    hu.mul (((Maps.young μ).mul (Maps.caps hs hd _)).mul (Maps.youngT ν)),
    ((Maps.cups ht hi _).mul (Maps.youngT μ)).mul (hx.mul hv), ?_⟩
  simpa only [test, LinearMap.coe_mk, AddHom.coe_mk, X, Matrix.mul_assoc] using hn'

end OW
end
end
