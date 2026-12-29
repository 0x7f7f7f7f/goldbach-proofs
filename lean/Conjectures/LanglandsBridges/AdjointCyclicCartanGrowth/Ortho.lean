import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.HighBasics
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Form

noncomputable section
open scoped Classical
open EIC
namespace ACG

namespace Ortho

private theorem nonpos_of_disjoint {a b : L} (ha : Nonneg a) (hb : Nonneg b)
    (hz : ∀ i, a i * b i = 0) : D a b ≤ 0 := by
  unfold D
  rw [Finset.sum_eq_zero (fun i _ => hz i)]
  simp only [sub_eq_add_neg]
  repeat' first
    | exact le_rfl
    | exact neg_nonpos.mpr (mul_nonneg (ha _) (hb _))
    | apply add_nonpos

private theorem overlap {a b : L} (ha : Nonneg a) (hb : Nonneg b) (h : ip a b = 1) :
    ∃ i, 0 < a i ∧ 0 < b i := by
  by_contra hn
  have hz (i : I) : a i * b i = 0 := by
    rcases (ha i).eq_or_lt with he | hp
    · rw [← he, zero_mul]
    have he : b i ≤ 0 := le_of_not_gt fun hg => hn ⟨i, hp, hg⟩
    rw [le_antisymm he (hb i), mul_zero]
  have hx := nonpos_of_disjoint ha hb hz
  have hy := nonpos_of_disjoint hb ha (fun i => (mul_comm _ _).trans (hz i))
  unfold ip at h
  omega

-- A root between the two ends forces them into standard order.
private theorem between {a b c : L} (ha : Rt a) (hb : Rt b) (hc : Rt c)
    (h : ip a b = 0) (hac : ip a c = 1) (hbc : ip b c = 1)
    (hu : Positive (a - c)) (hv : Positive (c - b)) : precedes a b := by
  have h₁ (i : I) : c i ≤ a i := sub_nonneg.mp (hu.1 i)
  have h₂ (i : I) : b i ≤ c i := sub_nonneg.mp (hv.1 i)
  refine ⟨fun i => (h₂ i).trans (h₁ i), ?_⟩
  rcases root_sign hb with hp | hnb
  · exact Or.inl hp.1
  rcases root_sign ha with hpa | hn
  · refine Or.inr (Or.inr (Or.inl ?_))
    rcases root_sign hc with hp | hn
    · have hx : ip (a - c) (-b) = 1 := by
        rw [ip_neg_right, ip_sub_left, ip_comm c b, hbc, h]
        decide
      obtain ⟨i, hi, hj⟩ := overlap hu.1 hnb.1 hx
      exact ⟨i, (hp.1 i).trans_lt (sub_pos.mp hi), neg_pos.mp hj⟩
    · have hx : ip a (c - b) = 1 := by
        rw [ip_sub_right, hac, h]
        decide
      obtain ⟨i, hi, hj⟩ := overlap hpa.1 hv.1 hx
      exact ⟨i, hi, (sub_pos.mp hj).trans_le (neg_nonneg.mp (hn.1 i))⟩
  · exact Or.inr (Or.inl hn.1)

private theorem taller {u v : L} (h : Positive (u - v)) : ht v < ht u := by
  have hh := h.ht_pos
  rw [sub_eq_add_neg, ht_add, ht_neg] at hh
  omega

-- The two root tests imply that c pairs to one with each endpoint.
-- Both differences then have the same sign unless one order is standard.
private theorem outside {a b c : L} (ha : Rt a) (hb : Rt b) (hc : Rt c)
    (h : ip a b = 0) (hn : ¬precedes a b) (hm : ¬precedes b a)
    (hu : Rt (a - c)) (hv : Rt (a - c - -b)) :
    (ht c < ht a ∧ ht c < ht b) ∨ (ht a < ht c ∧ ht b < ht c) := by
  have hac := (rt_sub_iff ha hc).mp hu
  have hbc : ip b c = 1 := by
    have hl := (rt_sub_iff hu (rt_neg hb)).mp hv
    rw [ip_neg_right, ip_sub_left, ip_comm c b, h] at hl
    omega
  have hv' := (rt_sub_iff hb hc).mpr hbc
  rcases root_sign hu with hu | hu <;> rcases root_sign hv' with hv | hv
  · exact Or.inl ⟨taller hu, taller hv⟩
  · rw [neg_sub] at hv
    exact (hn (between ha hb hc h hac hbc hu hv)).elim
  · rw [neg_sub] at hu
    exact (hm (between hb ha hc ((ip_comm _ _).trans h) hbc hac hv hu)).elim
  · rw [neg_sub] at hu hv
    exact Or.inr ⟨taller hu, taller hv⟩

variable {K : Type} [Field K] {a b : Root}

private theorem no_sum (h : ip a.val b.val = 0) : ¬Rt (a.val + b.val) := by
  rw [rt_add_iff a.property b.property, h]
  decide

private theorem killed (h : ip a.val b.val = 0) (x : Space K) :
    (rootOp K (-b.val) x).2 a = 0 := by
  have hn : a.val ≠ -b.val := by
    intro he
    rw [he, ip_neg_left, ip_self b.property] at h
    omega
  have hd : ¬Rt (a.val - -b.val) := by rw [sub_neg_eq_add]; exact no_sum h
  rw [← coord_rt _ a.property, coord_rootOp _ _ a.property, ite_eq_right hn,
    coord_not _ hd, mul_zero, add_zero]

private theorem charge_killed (h : ip a.val b.val = 0) (x : Space K) :
    charge a.val (rootOp K (-b.val) x).1 = 0 := by
  have he : (rootOp K (-b.val) x).1 =
      (-coord x (- -b.val)) • (cor K (-b.val)).1 := by
    funext i
    change -(coord x (- -b.val) * ((-b.val) i : K)) = -coord x (- -b.val) * ((-b.val) i : K)
    rw [neg_mul]
  rw [he, charge_smul, charge_cor, ip_neg_right, h, neg_zero, Int.cast_zero, mul_zero]

private def term (K : Type) [Field K] (a b c : Root) (x : ↥(Cone K)) :=
  x.val.2 c * (sign K c.val (a.val - c.val) *
    coord (rootOp K (-b.val) x.val) (a.val - c.val))

-- The toral part of the outer bracket and the Cartan contribution from
-- the inner bracket both vanish after projection to a.
private theorem coord_sum_terms (h : ip a.val b.val = 0) (x : ↥(Cone K)) :
    coord (ad x.val (rootOp K (-b.val) x.val)) a.val = (∑ c, term K a b c) x := by
  have ht : coord (torOp x.val.1 (rootOp K (-b.val) x.val)) a.val = 0 := by
    rw [coord_rt _ a.property]
    change charge a.val x.val.1 * (rootOp K (-b.val) x.val).2 a = 0
    rw [killed h, mul_zero]
  rw [ad, LinearMap.add_apply, coord_add, ht, zero_add, LinearMap.sum_apply,
    coord_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.smul_apply, coord_smul, coord_rootOp _ _ a.property]
  have hz : (if a.val = c.val then -charge c.val (rootOp K (-b.val) x.val).1 else 0) = 0 := by
    split
    · next he => rw [← he, charge_killed h, neg_zero]
    · rfl
  rw [hz, zero_add]
  rfl

-- A surviving term has root coordinates c and d with d = a + b - c.
private theorem term_mem (h : ip a.val b.val = 0) (hn : ¬precedes a.val b.val)
    (hm : ¬precedes b.val a.val) (c : Root) :
    term K a b c ∈ high K (cost (.inl a) + cost (.inl b)) := by
  by_cases hu : Rt (a.val - c.val)
  swap
  · have he : term K a b c = 0 := by
      funext x
      rw [term, coord_not _ hu, mul_zero, mul_zero]
      rfl
    rw [he]
    exact Submodule.zero_mem _
  have hne : a.val - c.val ≠ -b.val := by
    intro he
    have hh : a.val + b.val = c.val := by rw [sub_eq_iff_eq_add.mp he]; abel
    exact no_sum h (hh.symm ▸ c.property)
  by_cases hv : Rt (a.val - c.val - -b.val)
  swap
  · have he : term K a b c = 0 := by
      funext x
      rw [term, coord_rootOp _ _ hu, ite_eq_right hne, coord_not _ hv,
        mul_zero, add_zero, mul_zero, mul_zero]
      rfl
    rw [he]
    exact Submodule.zero_mem _
  let d : Root := ⟨a.val - c.val - -b.val, hv⟩
  have he : c.val + d.val = a.val + b.val := by dsimp [d]; abel
  have hlt := cost_lt_of_outside he (outside a.property b.property c.property h hn hm hu hv)
  have ht : term K a b c = (sign K c.val (a.val - c.val) * sign K (-b.val) d.val) •
      pairV K (.inl c) (.inl d) := by
    funext x
    rw [term, coord_rootOp _ _ hu, ite_eq_right hne, zero_add, coord_rt _ hv]
    change x.val.2 c * (sign K c.val (a.val - c.val) * (sign K (-b.val) d.val * x.val.2 d)) =
      (sign K c.val (a.val - c.val) * sign K (-b.val) d.val) * (x.val.2 c * x.val.2 d)
    ring
  rw [ht]
  exact Submodule.smul_mem _ _ (pair_high K (.inl c) (.inl d) hlt)

end Ortho

-- Evaluate the normalized extremal equation on the negative root vector
-- for b and take the coordinate at a.
open Ortho in
theorem straight_ortho (K : Type) [Field K] [CharZero K] (a b : Root)
    (h : ip a.val b.val = 0) (hn : ¬precedes a.val b.val) (hm : ¬precedes b.val a.val) :
    pairV K (.inl a) (.inl b) ∈ high K (cost (.inl a) + cost (.inl b)) := by
  refine ((high K _).smul_mem_iff (s := (2 : K)) (by norm_num)).mp ?_
  have he : (2 : K) • pairV K (.inl a) (.inl b) = -(∑ c, term K a b c) := by
    funext x
    rw [Pi.neg_apply, ← coord_sum_terms h]
    have hx := congrArg (fun y => coord y a.val) (extremal_rv_neg x b)
    rw [ad_rv_right _ (rt_neg b.property), map_neg, coord_neg, coord_smul] at hx
    rw [hx, coord_rt _ a.property]
    change (2 : K) * (x.val.2 a * x.val.2 b) = 2 * x.val.2 b * x.val.2 a
    ring
  rw [he]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun c _ => term_mem h hn hm c)

end ACG
