import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

-- IntKernel
section
/-!
A direction on the moving coordinates. Each requested sum gives one
linear equation, and no movement is allowed off the given set.
-/
open Finset
noncomputable section
namespace HD01.Rounding

variable {α : Type} [DecidableEq α]

def pad (F : Finset α) (u : ↥F → ℝ) (a : α) : ℝ :=
  if h : a ∈ F then u ⟨a,h⟩ else 0

def measureRows (F : Finset α) (C : Finset (Finset α)) :
    (↥F → ℝ) →ₗ[ℝ] (↥C → ℝ) where
  toFun u A := ∑ a ∈ A.val, pad F u a
  map_add' u v := by
    ext A
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by by_cases h : a ∈ F <;> simp [pad,h]
  map_smul' t u := by
    ext A
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun a _ => by by_cases h : a ∈ F <;> simp [pad,h]

theorem free_direction (F : Finset α) (C : Finset (Finset α)) (hc : C.card < F.card) :
    ∃ d : α → ℝ, (∀ a, a ∉ F → d a = 0) ∧ (∃ a ∈ F, d a ≠ 0) ∧
      ∀ A ∈ C, ∑ a ∈ A, d a = 0 := by
  have hn : ¬ Function.Injective (measureRows F C) := by
    intro hinj
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe,Fintype.card_coe] at h
    exact hc.not_ge h
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨u,v,he,hu⟩ := hn
  have hz : measureRows F C (u - v) = 0 := by rw [map_sub,he,sub_self]
  refine ⟨pad F (u-v),fun a ha => by simp [pad,ha],?_,?_⟩
  · by_contra! h
    apply hu
    funext a
    have hh := h a.val a.property
    simpa [pad,a.property,sub_eq_zero] using hh
  · intro A hA
    exact congrFun hz ⟨A,hA⟩

theorem oriented (F : Finset α) (C : Finset (Finset α)) (hc : C.card < F.card)
    (T : Finset α) (W : α → ℝ) :
    ∃ d : α → ℝ, (∀ a, a ∉ F → d a = 0) ∧ (∃ a ∈ F, d a ≠ 0) ∧
      (∀ A ∈ C, ∑ a ∈ A, d a = 0) ∧ 0 ≤ ∑ a ∈ T, d a * W a := by
  obtain ⟨d,h0,⟨a,ha,hne⟩,hz⟩ := free_direction F C hc
  rcases le_total 0 (∑ a ∈ T, d a * W a) with h|h
  · exact ⟨d,h0,⟨a,ha,hne⟩,hz,h⟩
  refine ⟨fun a => -d a, fun a ha => by simp [h0 a ha],⟨a,ha,neg_ne_zero.mpr hne⟩,?_,?_⟩
  · intro A hA
    simp only [sum_neg_distrib,hz A hA,neg_zero]
  · simp only [neg_mul,sum_neg_distrib,neg_nonneg,h]

end HD01.Rounding
end
end

-- IntRows
section
/-!
One cell equation for every touched cell, plus label equations
only for labels which occur at least nine times among moving entries.
-/
open Finset
open scoped Classical
noncomputable section
namespace HD01.Rounding

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def fixed (t : ℝ) : Prop := ∃ z : ℤ, t = (z:ℝ)

def floating (T : Finset α) (x : α → ℝ) := T.filter fun e => ¬ fixed (x e)

def fiber (T : Finset α) (f : α → β) (b : β) := T.filter fun e => f e = b

omit [DecidableEq α] in
theorem fiber_ok {T : Finset α} {f : α → β} {b : β} {a : α} :
    a ∈ fiber T f b ↔ a ∈ T ∧ f a = b := mem_filter

omit [DecidableEq α] in
theorem fixed_sum {T : Finset α} {x : α → ℝ} (h : ∀ a ∈ T, fixed (x a)) :
    fixed (∑ a ∈ T, x a) := by
  choose! z hz using h
  refine ⟨∑ a ∈ T, z a, ?_⟩
  rw [Int.cast_sum]
  exact sum_congr rfl hz

theorem pairs {T : Finset α} {k : α → β} {x : α → ℝ}
    (hk : ∀ b, ∑ a ∈ fiber T k b, x a = 0) (b : β) (hb : b ∈ (floating T x).image k) :
    2 ≤ (fiber (floating T x) k b).card := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  have hm : a ∈ fiber (floating T x) k (k a) := fiber_ok.mpr ⟨ha,rfl⟩
  have hp := card_pos.mpr ⟨a,hm⟩
  by_contra! h
  have hone : (fiber (floating T x) k (k a)).card = 1 := by omega
  obtain ⟨c,hc⟩ := card_eq_one.mp hone
  have he : a = c := mem_singleton.mp (hc ▸ hm)
  subst c
  have ha' : a ∈ fiber T k (k a) := fiber_ok.mpr ⟨(mem_filter.mp ha).1,rfl⟩
  have hf : ∀ d ∈ (fiber T k (k a)).erase a, fixed (x d) := by
    intro d hd
    obtain ⟨hne,hmem⟩ := mem_erase.mp hd
    obtain ⟨hdT,hkd⟩ := fiber_ok.mp hmem
    by_contra hbad
    have hm' : d ∈ fiber (floating T x) k (k a) :=
      fiber_ok.mpr ⟨mem_filter.mpr ⟨hdT,hbad⟩,hkd⟩
    exact hne (mem_singleton.mp (hc ▸ hm'))
  obtain ⟨z,hz⟩ := fixed_sum hf
  have hsum := (sum_erase_add _ x ha').trans (hk _)
  apply (mem_filter.mp ha).2
  exact ⟨-z,by rw [Int.cast_neg]; linarith⟩

theorem light_count {T : Finset α} {k : α → β} {x : α → ℝ}
    (hk : ∀ b, ∑ a ∈ fiber T k b, x a = 0) :
    2 * ((floating T x).image k).card ≤ (floating T x).card := by
  calc
    _ = ∑ _ ∈ (floating T x).image k, 2 := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ b ∈ (floating T x).image k, (fiber (floating T x) k b).card :=
      sum_le_sum (pairs hk)
    _ = _ := (card_eq_sum_card_image k _).symm

def heavy (F : Finset α) (f : α → γ) :=
  (F.image f).filter fun c => 9 ≤ (fiber F f c).card

omit [DecidableEq α] in
theorem heavy_ok {F : Finset α} {f : α → γ} {c : γ}
    (h : 9 ≤ (fiber F f c).card) : c ∈ heavy F f := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (fiber F f c).card by omega)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨a,fiber_ok.mp ha⟩,h⟩

omit [DecidableEq α] in
theorem heavy_count (F : Finset α) (f : α → γ) :
    9 * (heavy F f).card ≤ F.card := by
  calc
    _ = ∑ _ ∈ heavy F f, 9 := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ c ∈ heavy F f, (fiber F f c).card :=
      sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ c ∈ F.image f, (fiber F f c).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := (card_eq_sum_card_image f _).symm

def rows (T F : Finset α) (k : α → β) (l : Fin 4 → α → γ) :=
  (F.image k).image (fiber T k) ∪
    univ.biUnion fun i => (heavy F (l i)).image (fiber T (l i))

theorem few_rows {T : Finset α} {k : α → β} {x : α → ℝ}
    (l : Fin 4 → α → γ) (hk : ∀ b, ∑ a ∈ fiber T k b, x a = 0)
    (hf : 0 < (floating T x).card) :
    (rows T (floating T x) k l).card < (floating T x).card := by
  let F := floating T x
  let r := fun i => (heavy F (l i)).image (fiber T (l i))
  have hu : 9 * (univ.biUnion r).card ≤ 4 * F.card := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    calc
      _ ≤ ∑ _i : Fin 4, F.card := sum_le_sum fun i _ =>
          (Nat.mul_le_mul_left _ card_image_le).trans (heavy_count F (l i))
      _ = _ := by simp [smul_eq_mul]
  have hk' : 2 * ((F.image k).image (fiber T k)).card ≤ F.card :=
    (Nat.mul_le_mul_left 2 card_image_le).trans (light_count hk)
  refine (card_union_le _ _).trans_lt ?_
  change ((F.image k).image (fiber T k)).card + (univ.biUnion r).card < F.card
  change 0 < F.card at hf
  omega

end HD01.Rounding
end
end

-- IntMove
section
open Finset
open scoped Classical
noncomputable section
namespace HD01.Rounding

private def stop (x d : ℝ) : ℝ := if 0 < d then (1-x)/d else (-1-x)/d

private theorem stop_pos {x d : ℝ} (hx : |x| ≤ 1) (hf : ¬ fixed x) (hd : d ≠ 0) :
    0 < stop x d := by
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  have hr : x ≠ 1 := fun h => hf ⟨1,by simpa using h⟩
  have hl : x ≠ -1 := fun h => hf ⟨-1,by simpa using h⟩
  unfold stop
  split
  · exact div_pos (sub_pos.mpr (lt_of_le_of_ne hb hr)) (by assumption)
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (lt_of_le_of_ne ha (Ne.symm hl)))
      (lt_of_le_of_ne (le_of_not_gt (by assumption)) hd)

private theorem bounded {x d t : ℝ} (hx : |x| ≤ 1) (hd : d ≠ 0)
    (ht : 0 ≤ t) (he : t ≤ stop x d) : |x + t*d| ≤ 1 := by
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  unfold stop at he
  apply abs_le.mpr
  split at he
  · rename_i h
    constructor
    · linarith [mul_nonneg ht h.le]
    · linarith [(le_div_iff₀ h).mp he]
  · have h : d < 0 := lt_of_le_of_ne (le_of_not_gt (by assumption)) hd
    constructor
    · linarith [(le_div_iff_of_neg h).mp he]
    · linarith [mul_nonpos_of_nonneg_of_nonpos ht h.le]

private theorem stop_fixed {x d : ℝ} (hd : d ≠ 0) :
    fixed (x + stop x d * d) := by
  unfold stop
  split
  · exact ⟨1,by rw [div_mul_cancel₀ _ hd,Int.cast_one]; ring⟩
  · exact ⟨-1,by rw [div_mul_cancel₀ _ hd,Int.cast_neg,Int.cast_one]; ring⟩

variable {α : Type}

theorem move {T : Finset α} {x d : α → ℝ}
    (hx : ∀ a ∈ T, |x a| ≤ 1)
    (h0 : ∀ a, a ∉ floating T x → d a = 0) (hne : ∃ a ∈ floating T x, d a ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ a ∈ T, |x a + t*d a| ≤ 1) ∧
      (floating T (fun a => x a + t*d a)).card < (floating T x).card := by
  let G := T.filter fun a => d a ≠ 0
  have hG : G.Nonempty := by
    obtain ⟨a,ha,hd⟩ := hne
    exact ⟨a,mem_filter.mpr ⟨(mem_filter.mp ha).1,hd⟩⟩
  obtain ⟨a,ha,hmin⟩ := exists_min_image G (fun a => stop (x a) (d a)) hG
  obtain ⟨haT,hda⟩ := mem_filter.mp ha
  have hfa : a ∈ floating T x := Classical.byContradiction fun h => hda (h0 a h)
  have ht := stop_pos (hx a haT) (mem_filter.mp hfa).2 hda
  refine ⟨_,ht,?_,?_⟩
  · intro e he
    by_cases hde : d e = 0
    · simpa [hde] using hx e he
    exact bounded (hx e he) hde ht.le (hmin e (mem_filter.mpr ⟨he,hde⟩))
  · apply card_lt_card
    constructor
    · intro e he
      obtain ⟨het,hf⟩ := mem_filter.mp he
      by_contra hbad
      apply hf
      simp only [h0 e hbad,mul_zero,add_zero]
      exact of_not_not fun h => hbad (mem_filter.mpr ⟨het,h⟩)
    · intro hs
      exact (mem_filter.mp (hs hfa)).2 (stop_fixed hda)

end HD01.Rounding
end
end
