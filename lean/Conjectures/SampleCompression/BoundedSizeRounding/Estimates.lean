import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SetFamily.Shatter

open Finset
open scoped Classical

namespace SCBounded

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Table (X : Type) := Sample X → X → Bool

variable {X : Type}

def Fits (f : X → Bool) (S : Sample X) : Prop :=
  ∀ x y, (x,y) ∈ S → f x = y

def Realizes (H : Set (X → Bool)) (S : Sample X) : Prop :=
  ∃ h ∈ H, Fits h S

def Weighted (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∀ F : Finset (Sample X), (∀ S ∈ F, Realizes H S) → ∀ w : Sample X → ℕ,
    ∃ g : Table X, (∑ S ∈ F, w S) ≤ ∑ S ∈ F, ∑ T ∈ S.powerset,
      if T.card ≤ k ∧ Fits (g T) S then w S else 0

def Hit (g : Table X) (r : ℕ) (S : Sample X) : Prop :=
  ∃ T ⊆ S, T.card ≤ r ∧ Fits (g T) S

noncomputable def tick (f : X → Bool) (S : Sample X) : ℕ :=
  if Fits f S then 1 else 0

noncomputable def countHits (g : Table X) (r : ℕ) (S : Sample X) : ℕ :=
  ∑ R ∈ S.powersetCard r, tick (g R) S

noncomputable def charge (g : Table X) (r : ℕ) (S : Sample X) : ℕ :=
  2 ^ ((S.powersetCard r).card - countHits g r S)

noncomputable def credit (r : ℕ) (S R : Sample X) (f : X → Bool) : ℕ :=
  if R ∈ S.powersetCard r then tick f S else 0

theorem tick_le (f : X → Bool) (S : Sample X) : tick f S ≤ 1 := by
  unfold tick
  split <;> omega

theorem hits_le (g : Table X) (r : ℕ) (S : Sample X) :
    countHits g r S ≤ (S.powersetCard r).card := by
  simpa only [nsmul_eq_mul, Nat.cast_id, mul_one, countHits] using
    (Finset.sum_le_card_nsmul (S.powersetCard r) (fun R => tick (g R) S) 1
      fun R _ => tick_le (g R) S)

theorem update_balance (g : Table X) (r : ℕ) (S R : Sample X) (f : X → Bool) :
    countHits (Function.update g R f) r S + credit r S R (g R) =
    countHits g r S + credit r S R f := by
  unfold countHits credit
  by_cases hR : R ∈ S.powersetCard r
  · rw [ite_eq_left hR, ite_eq_left hR, ← Finset.sum_erase_add _ _ hR,
        ← Finset.sum_erase_add _ (fun T => tick (g T) S) hR,
        Function.update_self]
    have hs : (∑ T ∈ (S.powersetCard r).erase R, tick ((Function.update g R f) T) S) =
        ∑ T ∈ (S.powersetCard r).erase R, tick (g T) S := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [Function.update_of_ne (Finset.mem_erase.mp hT).1]
    rw [hs]
    exact Nat.add_right_comm _ _ _
  · rw [ite_eq_right hR, ite_eq_right hR]
    congr 1
    apply Finset.sum_congr rfl
    intro T hT
    rw [Function.update_of_ne (show T ≠ R from fun e => hR (e ▸ hT))]

private theorem cost_change {a b i j n : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) (hi : i ≤ 1) (hj : j ≤ 1)
    (he : b + i = a + j) :
    2 * 2 ^ (n - b) + j * 2 ^ (n - a) ≤ 2 * 2 ^ (n - a) + 2 * (i * 2 ^ (n - a)) := by
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rw [show b = a by omega]
      omega
    · rw [show j = 0 by omega, show n - b = n - a + 1 by omega, pow_succ]
      omega
  · rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rw [show i = 0 by omega, show n - a = n - b + 1 by omega, pow_succ]
      omega
    · rw [show i = 0 by omega, show j = 0 by omega, show b = a by omega]
      omega

/-- 单独替换一条消息，新增一次命中使代价减半，失去一次使之翻倍。 -/
theorem local_change (g : Table X) (r : ℕ) (S R : Sample X) (f : X → Bool) :
    2 * charge (Function.update g R f) r S + credit r S R f * charge g r S ≤
    2 * charge g r S + 2 * (credit r S R (g R) * charge g r S) := by
  apply cost_change (hits_le g r S) (hits_le _ r S) _ _ (update_balance g r S R f)
  · unfold credit
    split
    · exact tick_le _ _
    · exact Nat.zero_le _
  · unfold credit
    split
    · exact tick_le _ _
    · exact Nat.zero_le _

/-- 将逐点的代价加上任意固定的整数倍数，可以同时平衡不同的样本长度。 -/
theorem weighted_choice (F : Finset (Sample X)) (r : ℕ) (a : Sample X → ℕ) :
    ∃ g : Table X, ∀ (R : Sample X) (f : X → Bool),
      (∑ S ∈ F, credit r S R f * (a S * charge g r S)) ≤
      2 * ∑ S ∈ F, credit r S R (g R) * (a S * charge g r S) := by
  let cost (g : Table X) := ∑ S ∈ F, a S * charge g r S
  have hex : ∃ n, ∃ g : Table X, cost g = n := ⟨_, (fun _ _ => false), rfl⟩
  obtain ⟨g, hmin⟩ := Nat.find_spec hex
  refine ⟨g, fun R f => ?_⟩
  have hle : cost g ≤ cost (Function.update g R f) := by
    rw [hmin]
    exact Nat.find_min' hex ⟨_, rfl⟩
  have hx (S : Sample X) :
      2 * (a S * charge (Function.update g R f) r S) +
          credit r S R f * (a S * charge g r S) ≤
      2 * (a S * charge g r S) + 2 * (credit r S R (g R) * (a S * charge g r S)) := by
    have h := Nat.mul_le_mul_left (a S) (local_change g r S R f)
    rw [mul_add, mul_add, mul_left_comm (a S) 2, mul_left_comm (a S) (credit r S R f),
        mul_left_comm (a S) 2, mul_left_comm (a S) 2,
        mul_left_comm (a S) (credit r S R (g R))] at h
    exact h
  have hc := Finset.sum_le_sum (s := F) fun S _ => hx S
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hc
  unfold cost at hle
  omega

end SCBounded

namespace SCBounded

variable {X : Type} {k r m : ℕ}

/-- 先统一补到长度 k，再从剩余位置任取 r-k 个点。 -/
theorem extensions (S T : Sample X) (hm : S.card = m) (hst : T ⊆ S)
    (ht : T.card ≤ k) (hkr : k ≤ r) (hrm : r ≤ m) :
    (m - k).choose (r - k) ≤ ((S.powersetCard r).filter fun R => T ⊆ R).card := by
  obtain ⟨K, htk, hks, hc⟩ :=
    Finset.exists_subsuperset_card_eq hst ht (show k ≤ S.card by omega)
  have hd (V : Sample X) (hv : V ∈ (S \ K).powersetCard (r-k)) : Disjoint K V := by
    apply Finset.disjoint_left.mpr
    intro a hk ha
    exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hv).1 ha)).2 hk
  have hin : ((S \ K).powersetCard (r-k)).card ≤
      ((S.powersetCard r).filter fun R => T ⊆ R).card := by
    apply Finset.card_le_card_of_injOn (fun V => K ∪ V)
    · intro V hv
      obtain ⟨hvs, hcv⟩ := Finset.mem_powersetCard.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.union_subset hks (hvs.trans Finset.sdiff_subset)
      · rw [Finset.card_union_of_disjoint (hd V hv), hc, hcv, Nat.add_sub_of_le hkr]
      · exact htk.trans Finset.subset_union_left
    · intro V hv W hw he
      change K ∪ V = K ∪ W at he
      ext x
      constructor
      · intro hx
        have h := (Finset.mem_union.mpr (Or.inr hx) : x ∈ K ∪ V)
        rw [he] at h
        exact (Finset.mem_union.mp h).resolve_left
          (fun hk => Finset.disjoint_left.mp (hd V hv) hk hx)
      · intro hx
        have h := (Finset.mem_union.mpr (Or.inr hx) : x ∈ K ∪ W)
        rw [← he] at h
        exact (Finset.mem_union.mp h).resolve_left
          (fun hk => Finset.disjoint_left.mp (hd W hw) hk hx)
  rwa [Finset.card_powersetCard, Finset.card_sdiff_of_subset hks, hm, hc] at hin

/-- 固定一份样本，将每个成功的短消息计入它的所有长扩展。 -/
theorem extend_score (S : Sample X) (hm : S.card = m) (hkr : k ≤ r) (hrm : r ≤ m)
    (b : Table X) (w : ℕ) :
    (m-k).choose (r-k) * (∑ T ∈ S.powerset,
      if T.card ≤ k ∧ Fits (b T) S then w else 0) ≤
      ∑ R ∈ S.powersetCard r, ∑ T ∈ R.powerset, tick (b T) S * w := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ T ∈ S.powerset, ∑ R ∈ S.powersetCard r,
          if T ⊆ R then tick (b T) S * w else 0 := by
      apply Finset.sum_le_sum
      intro T ht
      split
      next h =>
        rw [← Finset.sum_filter, Finset.sum_const_nat (m := w)]
        · exact Nat.mul_le_mul_right w
            (extensions S T hm (Finset.mem_powerset.mp ht) h.1 hkr hrm)
        · intro R _
          rw [tick, ite_eq_left h.2, one_mul]
      next => simp only [mul_zero, Nat.zero_le]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro R hR
      rw [← Finset.sum_filter]
      have hind : S.powerset.filter (fun T => T ⊆ R) = R.powerset := by
        ext T
        rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
        exact ⟨And.right, fun h => ⟨h.trans (Finset.mem_powersetCard.mp hR).1, h⟩⟩
      rw [hind]

variable [Fintype X]

theorem total_credit (S : Sample X) (g : Table X) (r : ℕ) (w : ℕ) :
    (∑ R : Sample X, credit r S R (g R) * w) = countHits g r S * w := by
  rw [← Finset.sum_mul]
  unfold credit countHits
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem extend_credit (S : Sample X) (hm : S.card = m) (hkr : k ≤ r) (hrm : r ≤ m)
    (b : Table X) (w : ℕ) :
    (m-k).choose (r-k) * (∑ T ∈ S.powerset,
      if T.card ≤ k ∧ Fits (b T) S then w else 0) ≤
      ∑ R : Sample X, ∑ T ∈ R.powerset, credit r S R (b T) * w := by
  apply (extend_score S hm hkr hrm b w).trans
  apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.subset_univ (S.powersetCard r)))
  apply Finset.sum_le_sum
  intro R hR
  apply Finset.sum_le_sum
  intro T _
  rw [credit, ite_eq_left hR]

omit [Fintype X] in
/-- 同一长消息最多对应二的 r 次方个短消息，逐项应用最优表的替换不等式。 -/
theorem cap_credit (F : Finset (Sample X)) (g b : Table X) (w : Sample X → ℕ)
    (hg : ∀ (R : Sample X) (f : X → Bool),
      (∑ S ∈ F, credit r S R f * w S) ≤
      2 * ∑ S ∈ F, credit r S R (g R) * w S) (R : Sample X) :
    (∑ S ∈ F, ∑ T ∈ R.powerset, credit r S R (b T) * w S) ≤
      2^(r+1) * ∑ S ∈ F, credit r S R (g R) * w S := by
  by_cases hR : R.card = r
  · rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (fun T _ => hg R (b T))).trans ?_
    rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_powerset, hR, pow_succ, mul_assoc]
  · have hn (S : Sample X) : R ∉ S.powersetCard r :=
      fun h => hR (Finset.mem_powersetCard.mp h).2
    simp only [credit, hn, ite_false, zero_mul, Finset.sum_const_zero, mul_zero, le_refl]

/-- 同一张表覆盖多个长度，扩展倍数按各自长度计算。 -/
theorem mixed_credit (F : Finset (Sample X)) (a : Sample X → ℕ)
    (hkr : k ≤ r) (hr : ∀ S ∈ F, r ≤ S.card)
    (hw : ∀ w : Sample X → ℕ, ∃ b : Table X, (∑ S ∈ F, w S) ≤
      ∑ S ∈ F, ∑ T ∈ S.powerset, if T.card ≤ k ∧ Fits (b T) S then w S else 0) :
    ∃ g : Table X,
      (∑ S ∈ F, (S.card-k).choose (r-k) * (a S * charge g r S)) ≤
      2^(r+1) * ∑ S ∈ F, countHits g r S * (a S * charge g r S) := by
  obtain ⟨g, hg⟩ := weighted_choice F r a
  let w (S : Sample X) := a S * charge g r S
  obtain ⟨b, hb⟩ := hw (fun S => (S.card-k).choose (r-k) * w S)
  refine ⟨g, hb.trans ?_⟩
  have he (S : Sample X) (hs : S ∈ F) :
      (∑ T ∈ S.powerset, if T.card ≤ k ∧ Fits (b T) S then
          (S.card-k).choose (r-k) * w S else 0) ≤
      ∑ R : Sample X, ∑ T ∈ R.powerset, credit r S R (b T) * w S := by
    refine le_trans ?_ (extend_credit S rfl hkr (hr S hs) b (w S))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T _
    split
    · exact le_rfl
    · simp only [mul_zero, le_refl]
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun R _ => cap_credit F g b w hg R)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [total_credit, w, le_refl]

end SCBounded

namespace SCBounded

/-- 逐项截断加权和，先乘二的 L 次方以便只做自然数运算。 -/
theorem cut_cost {h n : ℕ} (hh : h ≤ n) (L : ℕ) :
    2^L * (h * 2^(n-h)) ≤ L * (2^L * 2^(n-h)) + 2^n := by
  by_cases hL : h ≤ L
  · rw [mul_left_comm]
    exact (Nat.mul_le_mul_right _ hL).trans (Nat.le_add_right _ _)
  have hpow : (h-L) * 2^L ≤ 2^h := by
    refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := h-L)).le).trans ?_
    exact (Nat.pow_sub_mul_pow 2 (show L ≤ h by omega)).le
  have hmul := Nat.mul_le_mul_left (2^(n-h)) hpow
  rw [Nat.pow_sub_mul_pow 2 hh] at hmul
  calc
    _ = L * (2^L * 2^(n-h)) + 2^(n-h) * ((h-L) * 2^L) := by
      conv_lhs => arg 2; arg 1; rw [← Nat.add_sub_of_le (show L ≤ h by omega)]
      ring
    _ ≤ _ := Nat.add_le_add_left hmul _

end SCBounded

namespace SCBounded

variable {X : Type} [Fintype X] {k r m b : ℕ}

/-- 只用相邻二项式的比值，保留下界中随样本长度增长的因子。 -/
theorem eight_growth (n a : ℕ) (hn : 9 * (a+1) ≤ n) :
    2^(3*a) * n ≤ n.choose (a+1) := by
  induction a with
  | zero => simp only [mul_zero, pow_zero, one_mul, zero_add, Nat.choose_one_right, le_refl]
  | succ a ih =>
    have hh := ih (by omega)
    have hstep : 8 * n.choose (a+1) ≤ n.choose (a+1+1) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < a + 1 + 1 by omega)
      rw [Nat.choose_succ_right_eq, mul_comm 8, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    apply le_trans _ hstep
    rw [show 3*a.succ = 3 + 3*a by omega, pow_add, mul_assoc]
    exact Nat.mul_le_mul_left 8 hh

theorem length_ineq (hbudget : 3*k+b+7 ≤ 2*r) (hm : 10*(r+1) ≤ m) :
    2^(r+1) * ((2^b+2)*m+1+1) ≤ (m-k).choose (r-k) := by
  have hp : 1 ≤ 2^b := Nat.pow_pos (by decide)
  have h1 : (2^b+2)*m+1+1 ≤ 8 * 2^b * (m-k) := by
    have hi := Nat.mul_le_mul_left (2^b) (show k + k ≤ m by omega)
    rw [mul_add] at hi
    have hj := Nat.mul_le_mul_right m hp
    rw [one_mul] at hj
    rw [add_mul, mul_assoc, Nat.mul_sub_left_distrib]
    omega
  let a := r-k-1
  have ha : r-k = a+1 := by unfold a; omega
  have h2 : 2^(r+1) * (8 * 2^b) ≤ 2^(3*a) := by
    rw [show 8 = 2^(3:ℕ) by decide, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  rw [ha]
  exact (Nat.mul_le_mul_left _ h1).trans (by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ h2).trans (eight_growth _ _ (by omega)))

end SCBounded

namespace SCBounded

variable {X : Type} [Fintype X] {k r m b : ℕ}

private theorem split_cost {h n D L : ℕ} (hh : h ≤ n) (hn : n ≤ D) (hl : L ≤ D) :
    h * (2^(D-n) * 2^(n-h)) ≤ L * (2^(D-n) * 2^(n-h)) + 2^(D-L) := by
  rw [← pow_add, show D-n+(n-h) = D-h by omega]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^L)
  rw [mul_add, mul_left_comm (2^L) L, mul_comm (2^L) (2^(D-L)), Nat.pow_sub_mul_pow 2 hl]
  exact cut_cost (hh.trans hn) L

/-- 允许按样本分别指定衰减指数。一份样本若漏判，就会独自用完全部代价预算。 -/
theorem mixed_hit {H : Set (X → Bool)} (hw : Weighted H k)
    (F : Finset (Sample X)) (hf : ∀ S ∈ F, Realizes H S)
    (hkr : k ≤ r) (hr : ∀ S ∈ F, r ≤ S.card) (L : Sample X → ℕ) (D : ℕ)
    (hn : ∀ S ∈ F, (S.powersetCard r).card ≤ D) (hl : ∀ S ∈ F, L S ≤ D)
    (hamp : ∀ S ∈ F, 2^(r+1) * (L S+1) ≤ (S.card-k).choose (r-k))
    (hsum : (∑ S ∈ F, 2^(D-L S)) < 2^D) :
    ∃ g : Table X, ∀ S ∈ F, countHits g r S ≠ 0 := by
  let a (S : Sample X) := 2^(D-(S.powersetCard r).card)
  obtain ⟨g, hg⟩ := mixed_credit F a hkr hr (hw F hf)
  let w (S : Sample X) := a S * charge g r S
  have hcmp : 2^(r+1) * (∑ S ∈ F, (L S+1) * w S) ≤
      2^(r+1) * ∑ S ∈ F, countHits g r S * w S := by
    refine le_trans ?_ hg
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun S hs => by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (hamp S hs)
  have hmain := Nat.le_of_mul_le_mul_left hcmp (Nat.pow_pos (by decide : 0 < 2))
  have hu : (∑ S ∈ F, countHits g r S * w S) ≤
      ∑ S ∈ F, (L S * w S + 2^(D-L S)) := by
    exact Finset.sum_le_sum fun S hs => split_cost (hits_le g r S) (hn S hs) (hl S hs)
  have ha := hmain.trans hu
  simp only [add_mul, one_mul, Finset.sum_add_distrib] at ha
  have ht : (∑ S ∈ F, w S) < 2^D :=
    lt_of_le_of_lt (Nat.add_le_add_iff_left.mp ha) hsum
  refine ⟨g, fun S hs => ?_⟩
  by_contra hmiss
  have he : w S = 2^D := by
    unfold w a charge
    rw [hmiss, Nat.sub_zero, Nat.pow_sub_mul_pow 2 (hn S hs)]
  have hlt := lt_of_le_of_lt (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hs) ht
  exact lt_irrefl _ (he ▸ hlt : 2^D < 2^D)

private theorem geom_budget (N D : ℕ) (h : N ≤ D) :
    (∑ j ∈ Finset.range N, 2^(D-(j+1))) + 2^(D-N) = 2^D := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← two_mul,
        show 2 * 2^(D-(n+1)) = 2^(D-n) by
          conv_rhs => rw [show D-n = D-(n+1)+1 by omega, pow_succ, mul_comm]]
    exact ih (by omega)

omit [Fintype X] in
private theorem level_budget {N D : ℕ} (hD : (2^b+2)*N+1 ≤ D)
    (Y : Finset X) (hx : Y.card ≤ 2^(2^b))
    (F : Finset (Sample X)) (hf : ∀ S ∈ F, S.card ≤ N)
    (hy : ∀ S ∈ F, S ⊆ Y ×ˢ (Finset.univ : Finset Bool)) :
    (∑ S ∈ F, 2^(D-((2^b+2)*S.card+1))) < 2^D := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (N+1))
    (g := fun S : Sample X => S.card)
    (fun S hs => Finset.mem_range.mpr (Nat.lt_succ_of_le (hf S hs)))]
  have hsize (j : ℕ) (hj : j ∈ Finset.range (N+1)) :
      (∑ S ∈ F with S.card = j, 2^(D-((2^b+2)*S.card+1))) ≤ 2^(D-(j+1)) := by
    have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hq := Nat.mul_le_mul_left (2^b+2) hjN
    have hu : F.filter (fun S => S.card = j) ⊆
        (Y ×ˢ (Finset.univ : Finset Bool)).powersetCard j := by
      intro S hs
      exact Finset.mem_powersetCard.mpr ⟨hy S (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩
    have hc := Finset.card_le_card hu
    rw [Finset.card_powersetCard, Finset.card_product, Finset.card_univ, Fintype.card_bool] at hc
    have hp := (hc.trans (Nat.choose_le_pow _ _)).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 hx) j)
    rw [← pow_succ, ← pow_mul] at hp
    rw [Finset.sum_const_nat (m := 2^(D-((2^b+2)*j+1))) (fun S hs => by
      rw [(Finset.mem_filter.mp hs).2])]
    apply (Nat.mul_le_mul_right _ hp).trans
    rw [← pow_add]
    have hid : (2^b+2)*j = (2^b+1)*j+j := by ring
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hN : N+1 ≤ D := by rw [add_mul] at hD; omega
  have h := geom_budget (N+1) D hN
  have ht : 0 < 2^(D-(N+1)) := Nat.pow_pos (by decide)
  exact lt_of_le_of_lt (Finset.sum_le_sum hsize) (by omega)

theorem uniform_long {H : Set (X → Bool)} (hw : Weighted H k)
    (Y : Finset X) (hx : Y.card ≤ 2^(2^b)) (hbudget : 3*k+b+7 ≤ 2*r) :
    ∃ g : Table X, ∀ S : Sample X, Realizes H S →
      S ⊆ Y ×ˢ (Finset.univ : Finset Bool) → 10*(r+1) ≤ S.card → countHits g r S ≠ 0 := by
  let N := Fintype.card (X × Bool)
  let F := Finset.univ.filter (fun S : Sample X => Realizes H S ∧ S ⊆ Y ×ˢ (Finset.univ : Finset Bool) ∧
    10*(r+1) ≤ S.card)
  let D := 2^N + ((2^b+2)*N+1)
  let L (S : Sample X) := (2^b+2)*S.card+1
  have hN (S : Sample X) (_ : S ∈ F) : S.card ≤ N := Finset.card_le_univ S
  have hD : (2^b+2)*N+1 ≤ D := Nat.le_add_left _ _
  have hn (S : Sample X) (hs : S ∈ F) : (S.powersetCard r).card ≤ D := by
    rw [Finset.card_powersetCard]
    exact (Nat.choose_le_two_pow _ _).trans
      ((Nat.pow_le_pow_right (by decide) (hN S hs)).trans (Nat.le_add_right _ _))
  have hl (S : Sample X) (hs : S ∈ F) : L S ≤ D :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hN S hs)) _).trans hD
  have hm (S : Sample X) (hs : S ∈ F) := (Finset.mem_filter.mp hs).2.2.2
  have hamp (S : Sample X) (hs : S ∈ F) :
      2^(r+1) * (L S+1) ≤ (S.card-k).choose (r-k) := by
    apply le_trans _ (length_ineq (b := b) hbudget (hm S hs))
    unfold L
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨g, hg⟩ := mixed_hit hw F (fun S hs => (Finset.mem_filter.mp hs).2.1)
    (by omega : k ≤ r) (fun S hs => by have := hm S hs; omega)
    L D hn hl hamp (level_budget hD Y hx F hN (fun _ hs => (Finset.mem_filter.mp hs).2.2.1))
  exact ⟨g, fun S hs hY hlen => hg S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hY, hlen⟩)⟩

end SCBounded

namespace SCBounded

variable {X : Type} {k r b : ℕ}

theorem reduce_key {α β : Type} [DecidableEq β] (p : α → β) (S : Finset α) (U : Finset β)
    (hu : U ⊆ S.image p) :
    ∃ T ⊆ S, T.card ≤ U.card ∧ T.image p = U := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, le_rfl, Finset.image_empty _⟩
  | @insert u W huW ih =>
    obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp (hu (Finset.mem_insert_self _ _))
    obtain ⟨T, ht, hc, he⟩ := ih ((Finset.subset_insert _ _).trans hu)
    refine ⟨insert x T, Finset.insert_subset_iff.mpr ⟨hx, ht⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem huW]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hc _)
    · rw [Finset.image_insert, hpx, he]

/-- 消息中已有的标签总可以写回。 -/
noncomputable def patch (g : Table X) (T : Sample X) (x : X) : Bool :=
  if (x,true) ∈ T then true else if (x,false) ∈ T then false else g T x

theorem patch_self {H : Set (X → Bool)} (g : Table X) {S : Sample X}
    (hs : Realizes H S) : Fits (patch g S) S := by
  obtain ⟨h, _, hf⟩ := hs
  intro x y hy
  unfold patch
  split
  next hm => exact (hf x true hm).symm.trans (hf x y hy)
  next hn =>
    cases y with
    | false => exact ite_eq_left hy
    | true => exact (hn hy).elim

theorem patch_keep {g : Table X} {S T : Sample X} (ht : T ⊆ S) (hg : Fits (g T) S) :
    Fits (patch g T) S := by
  intro x y hy
  unfold patch
  split
  next h => exact (hg x true (ht h)).symm.trans (hg x y hy)
  next =>
    split
    next h => exact (hg x false (ht h)).symm.trans (hg x y hy)
    next => exact hg x y hy

/-- 长样本仅用长度 r，余下长度可供小样本传送自身。 -/
theorem solve_on [Fintype X] {H : Set (X → Bool)} (hw : Weighted H k)
    (Y : Finset X) (hx : Y.card ≤ 2^(2^b)) (hbudget : 3*k+b+7 ≤ 2*r) :
    ∃ g : Table X, ∀ S : Sample X, Realizes H S →
      S ⊆ Y ×ˢ (Finset.univ : Finset Bool) → Hit g (10*(r+1)) S := by
  obtain ⟨g, hg⟩ := uniform_long hw Y hx hbudget
  refine ⟨patch g, fun S hs hY => ?_⟩
  by_cases hsize : S.card ≤ 10*(r+1)
  · exact ⟨S, Finset.Subset.refl _, hsize, patch_self g hs⟩
  by_contra hn
  apply hg S hs hY (by omega)
  apply Finset.sum_eq_zero
  intro R hR
  obtain ⟨hr, hc⟩ := Finset.mem_powersetCard.mp hR
  exact ite_eq_right (fun hf => hn ⟨R, hr, by omega, patch_keep hr hf⟩)

noncomputable def project (p : X → X) (S : Sample X) : Sample X :=
  S.image (fun a => (p a.1, a.2))

theorem lift_hit (p : X → X) (g : Table X) (S : Sample X)
    (hh : Hit g r (project p S)) :
    Hit (fun T x => g (project p T) (p x)) r S := by
  obtain ⟨U, hu, hc, hf⟩ := hh
  obtain ⟨T, ht, hct, he⟩ := reduce_key (fun a : X × Bool => (p a.1, a.2)) S U hu
  refine ⟨T, ht, hct.trans hc, ?_⟩
  intro x y hy
  change project p T = U at he
  change g (project p T) (p x) = y
  rw [he]
  exact hf _ _ (Finset.mem_image.mpr ⟨(x,y), hy, rfl⟩)

/-- 每列换成同列代表点，然后从原样本选回相应的消息。 -/
theorem compressed_columns [Fintype X] {H : Set (X → Bool)} (hw : Weighted H k)
    (Y : Finset X) (hx : Y.card ≤ 2^(2^b)) (hbudget : 3*k+b+7 ≤ 2*r) (p : X → X)
    (hp : ∀ x, p x ∈ Y) (he : ∀ h ∈ H, ∀ x, h (p x) = h x) :
    ∃ g : Table X, ∀ S : Sample X, Realizes H S → Hit g (10*(r+1)) S := by
  obtain ⟨g, hg⟩ := solve_on hw Y hx hbudget
  refine ⟨fun T x => g (project p T) (p x), fun S hs => lift_hit p g S ?_⟩
  apply hg
  · obtain ⟨h, hH, hf⟩ := hs
    refine ⟨h, hH, ?_⟩
    intro x y hxy
    obtain ⟨⟨z,t⟩, hz, hz'⟩ := Finset.mem_image.mp hxy
    change (p z,t) = (x,y) at hz'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz'
    exact (he h hH _).trans (hf _ _ hz)
  · intro a ha
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_product.mpr ⟨hp _, Finset.mem_univ _⟩

end SCBounded

namespace SCBounded

variable {X : Type} [Fintype X] {H : Set (X → Bool)} {d k r b : ℕ}

def VC (G : Set (X → Bool)) (v : ℕ) : Prop :=
  ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ G, ∀ x ∈ D, h x = f x) → D.card ≤ v

noncomputable def column (G : Set (X → Bool)) (x : X) : Finset G :=
  Finset.univ.filter (fun h : G => h.val x = true)

noncomputable def columns (G : Set (X → Bool)) : Finset (Finset G) :=
  Finset.univ.image (column G)

theorem column_bit (x : X) (h : H) : h ∈ column H x ↔ h.val x = true := by
  rw [column, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- 若列能打散二的 d+1 次方行，则将各行编成比特串，反过来打散 d+1 列。 -/
theorem dual_bound (hv : VC H d) (U : Finset H) (hu : (columns H).Shatters U) :
    U.card < 2^(d+1) := by
  by_contra! hh
  have hc : Fintype.card (Fin (d+1) → Bool) ≤ Fintype.card U := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
    exact hh
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have hall (i : Fin (d+1)) :
      ∃ x : X, ∀ v : Fin (d+1) → Bool, (e v).val.val x = v i := by
    let T := U.filter (fun h => ∃ v, (e v).val = h ∧ v i = true)
    obtain ⟨W, hw, he⟩ := hu (Finset.filter_subset _ U : T ⊆ U)
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨x, fun v => Bool.eq_iff_iff.mpr ?_⟩
    rw [← column_bit]
    constructor
    · intro h
      have hmem := Finset.mem_inter.mpr ⟨(e v).property, h⟩
      rw [he] at hmem
      obtain ⟨w, hew, hw⟩ := (Finset.mem_filter.mp hmem).2
      have heq : w = v := e.injective (Subtype.ext hew)
      exact heq ▸ hw
    · intro h
      have hmem : (e v).val ∈ T :=
        Finset.mem_filter.mpr ⟨(e v).property, v, rfl, h⟩
      unfold T at hmem
      rw [← he] at hmem
      exact (Finset.mem_inter.mp hmem).2
  choose x hbit using hall
  have hin : Function.Injective x := by
    intro i j hij
    let v : Fin (d+1) → Bool := fun t => if t = i then true else false
    have h : v i = v j := (hbit i v).symm.trans (by rw [hij, hbit])
    by_contra hn
    simp only [v, ite_eq_left rfl, ite_eq_right (Ne.symm hn), Bool.true_eq_false] at h
  have hvc := hv (Finset.univ.image x) (by
    intro f
    let v := f ∘ x
    refine ⟨(e v).val.val, (e v).val.property, ?_⟩
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hbit i v)
  rw [Finset.card_image_of_injective _ hin, Finset.card_univ, Fintype.card_fin] at hvc
  omega

/-- 对偶族用打散集计数即可，无须枚举输入子集。 -/
theorem count_columns (hv : VC H d) (hh : Fintype.card H ≤ 2^(2^b)) :
    (columns H).card ≤ 2^(2^(b+d+2)) := by
  let a := 2^(d+1)
  let N := 2^(2^b)
  have ha : (columns H).shatterer ⊆
      (Finset.range a).biUnion (fun j => (Finset.univ : Finset H).powersetCard j) := by
    intro U hU
    exact Finset.mem_biUnion.mpr ⟨U.card,
      Finset.mem_range.mpr (dual_bound hv U (Finset.mem_shatterer.mp hU)),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  refine (Finset.card_le_card_shatterer _).trans ((Finset.card_le_card ha).trans
    (Finset.card_biUnion_le.trans ?_))
  have hp : 2 ≤ N := by
    unfold N
    exact Nat.le_trans (show 2 ≤ 2^(1:ℕ) by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_pos (by decide)))
  have hb : a ≤ N^a := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _)
  calc
    _ ≤ ∑ _j ∈ Finset.range a, N^a := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.card_powersetCard, Finset.card_univ]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hh j).trans
        (Nat.pow_le_pow_right (by omega : 0 < N) (Finset.mem_range.mp hj).le))
    _ = a * N^a := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range]
    _ ≤ N^a * N^a := Nat.mul_le_mul_right _ hb
    _ = 2^(2^(b+d+2)) := by
      unfold N a
      rw [← pow_add, ← pow_mul]
      congr 1
      rw [show b+d+2 = b+(d+1)+1 by omega, pow_succ, pow_add]
      ring

theorem class_hit (hv : VC H d) (hw : Weighted H k)
    (hh : Fintype.card H ≤ 2^(2^b)) (hbudget : 3*k+(b+d+2)+7 ≤ 2*r) :
    ∃ g : Table X, ∀ S : Sample X, Realizes H S → Hit g (10*(r+1)) S := by
  obtain ⟨Y, _, hc, he⟩ := reduce_key (column H) Finset.univ (columns H)
    (Finset.Subset.refl _)
  have hp (x : X) : ∃ y ∈ Y, column H y = column H x := by
    have h : column H x ∈ columns H := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [← he] at h
    exact Finset.mem_image.mp h
  choose p hpy hpc using hp
  refine compressed_columns hw Y (hc.trans (count_columns hv hh)) hbudget p hpy ?_
  intro h hh x
  apply Bool.eq_iff_iff.mpr
  change (⟨h,hh⟩ : H).val (p x) = true ↔ (⟨h,hh⟩ : H).val x = true
  rw [← column_bit, ← column_bit, hpc x]

end SCBounded
