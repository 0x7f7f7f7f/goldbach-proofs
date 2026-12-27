import Conjectures.Goldbach.TwoListRestrictedSums.DiffTotals

/-!
两张表的禁差和集。每两个禁差至多损失两个总和。
给出适用于两个不同列表的版本，并特化到奇素数域。
-/

open Finset TwoListRestrictedSumsGridPowers TwoListRestrictedSumsPackingTotals
noncomputable section
namespace TwoListRestrictedSumsTwoRestricted

variable {F : Type} [Field F] [DecidableEq F] {p l m : ℕ}

def values (A B R : Finset F) : Finset F :=
  ((A ×ˢ B).filter fun z => z.1 - z.2 ∉ R).image fun z => z.1 + z.2

def tables (A B : Finset F) (i : Fin 2) := if i = 0 then B else A

theorem transfer {A B R : Finset F} {t : ℕ} {D : Fin 2 →₀ ℕ}
    (h : Fits (tables A B) (2*m) t D) (hr : R.card ≤ 2*m) :
    t < (values A B R).card := by
  apply lt_of_lt_of_le (TwoListRestrictedSumsDiffTotals.avoid h (fun _ => R) (fun _ _ _ => hr))
  apply card_le_card
  intro s hs
  obtain ⟨x,hx,he,rfl⟩ := (mem_sums _ _ _).mp hs
  have hu : x 1 ∈ A := by simpa [tables] using hx 1
  have hv : x 0 ∈ B := by simpa [tables] using hx 0
  exact mem_image.mpr ⟨(x 1,x 0),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,
    he 0 1 (by decide)⟩,by rw [Fin.sum_univ_two,add_comm]⟩

theorem lower {A B R : Finset F} (ha : l ≤ A.card) (hb : l ≤ B.card) (hr : R.card ≤ 2*m)
    (hp : Odd p) (hm : 2*m < p) (hf : ∀ j : ℕ, 0 < j → j < p → (j:F) ≠ 0) :
    min p (2*l-1-2*m) ≤ (values A B R).card := by
  by_contra! hn
  let r := ((values A B R).card+1) / 2
  have h1 : (values A B R).card < p := lt_of_lt_of_le hn (min_le_left _ _)
  have h2 : (values A B R).card < 2*l-1-2*m := lt_of_lt_of_le hn (min_le_right _ _)
  obtain ⟨a,he⟩ := hp
  have hg : TwoListRestrictedSumsEvenTotal.Good F 2 m r 0 := by
    intro j hj ht
    apply hf j hj
    unfold r at ht
    rw [mul_comm m 2] at ht
    omega
  have hs (i : Fin 2) : TwoListRestrictedSumsSeparatedRanks.width m r 0 i < (tables A B i).card := by
    unfold TwoListRestrictedSumsSeparatedRanks.width TwoListRestrictedSumsSeparatedRanks.bonus r tables
    simp only [Nat.not_lt_zero,↓reduceIte,show 2-1=1 by decide,mul_one]
    split <;> omega
  have hc := transfer (TwoListRestrictedSumsPackingTotals.even hg (by decide) hs) hr
  unfold r at hc
  omega

/-- 奇素数域中，两张表各取至少 l 个值。禁差集必须真小于全域。 -/
theorem prime [Fact p.Prime] (hp : p ≠ 2) {A B R : Finset (ZMod p)}
    (ha : l ≤ A.card) (hb : l ≤ B.card) (hr : R.card < p) :
    min p (2*l-1-2*((R.card+1)/2)) ≤ (values A B R).card := by
  have ho := (Fact.out : p.Prime).odd_of_ne_two hp
  refine lower ha hb (by omega) ho ?_ ?_
  · obtain ⟨a,h⟩ := ho
    omega
  · intro j hj ht
    exact mt (ZMod.natCast_eq_zero_iff j p).mp (Nat.not_dvd_of_pos_of_lt hj ht)

/-- 模素数的远距和。规范代表的距离超过 H 时，只扣去 2H+2 个名额。 -/
theorem far [Fact p.Prime] (hp : p ≠ 2) (L : Finset (ZMod p)) (H : ℕ)
    (hh : 2*H+1 < p) :
    let R := Finset.univ.filter fun x : ZMod p => min x.val (-x).val ≤ H
    min p (2*L.card-2*H-3) ≤ (values L L R).card := by
  intro R
  have hc : R.card ≤ 2*H+1 := by
    let f := fun i : ℕ => (i : ZMod p)
    have hs : R ⊆ (range (H+1)).image f ∪ (range H).image (fun j => -f (j+1)) := by
      intro x hx
      have hx' := (mem_filter.mp hx).2
      apply mem_union.mpr
      by_cases hu : x.val ≤ H
      · exact Or.inl (mem_image.mpr ⟨x.val,mem_range.mpr (by omega),ZMod.natCast_zmod_val x⟩)
      have hl : 0 < (-x).val := by
        by_contra! he
        have h0 : -x = 0 := by
          rw [← ZMod.natCast_zmod_val (-x),show (-x).val = 0 by omega,Nat.cast_zero]
        rw [neg_eq_zero.mp h0,ZMod.val_zero] at hu
        omega
      exact Or.inr (mem_image.mpr ⟨(-x).val-1,mem_range.mpr (by omega),by
        rw [Nat.sub_add_cancel hl]
        exact congrArg Neg.neg (ZMod.natCast_zmod_val (-x)) |>.trans (neg_neg x)⟩)
    have ht := (card_le_card hs).trans (card_union_le _ _)
    have hx := ht.trans (Nat.add_le_add card_image_le card_image_le)
    rw [card_range,card_range] at hx
    omega
  apply le_trans _ (prime hp le_rfl le_rfl (lt_of_le_of_lt hc hh))
  omega

end TwoListRestrictedSumsTwoRestricted
