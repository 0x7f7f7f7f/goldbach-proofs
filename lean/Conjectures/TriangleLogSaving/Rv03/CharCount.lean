import Conjectures.TriangleLogSaving.Rv03.CharPrime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace TriangleRv03.CharBound
open Finset
open scoped Classical

def favorable (H y τ : ℝ) (r : ℕ) :=
  |y| ≤ 800*H*|τ-y*Real.log r|

private lemma bad_gap {p q : ℕ} {H y τ : ℝ} (hy : y ≠ 0) (hH : 0 < H)
    (hp : ¬favorable H y τ p) (hq : ¬favorable H y τ q) :
    400*H*(Real.log q-Real.log p) ≤ 1 := by
  unfold favorable at hp hq
  have hd : |y| * (Real.log q-Real.log p) ≤ |τ-y*Real.log p|+|τ-y*Real.log q| := by
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans
    rw [← abs_mul,show y*(Real.log q-Real.log p) = (τ-y*Real.log p)-(τ-y*Real.log q) by ring]
    exact abs_sub _ _
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hy)
  linarith only [lt_of_not_ge hp,lt_of_not_ge hq,
    mul_le_mul_of_nonneg_left hd hH.le]

private lemma log_dist {p q K : ℕ} (hp : 0 < p) (hle : p ≤ q) (hk : q ≤ K) :
    (q:ℝ)-p ≤ K * (Real.log q - Real.log p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq : (0:ℝ) < q := by exact_mod_cast hp.trans_le hle
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hq hp')
  rw [inv_div,Real.log_div hq.ne' hp'.ne'] at h
  have ht : 0 ≤ Real.log q - Real.log p :=
    sub_nonneg.mpr (Real.log_le_log hp' (by exact_mod_cast hle))
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hk) ht)
  apply le_trans _ (mul_le_mul_of_nonneg_left h hq.le)
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hq.ne']

theorem half {K : ℕ} {y τ : ℝ} (hy : y ≠ 0) (hH : 0 < Real.log K)
    (hM : 64 ≤ (high K).card) (hK : (K:ℝ) ≤ 100*(high K).card*Real.log K) :
    (high K).card ≤ 2*((high K).filter (favorable (Real.log K) y τ)).card := by
  let P := favorable (Real.log K) y τ
  let bad := (high K).filter fun r => ¬ P r
  have hsplit : ((high K).filter P).card + bad.card = (high K).card :=
    card_filter_add_card_filter_not _
  change (high K).card ≤ 2*((high K).filter P).card
  rcases bad.eq_empty_or_nonempty with h|h
  · rw [h,card_empty] at hsplit
    omega
  let p := bad.min' h
  let q := bad.max' h
  have hp : p ∈ bad := min'_mem bad h
  have hq : q ∈ bad := max'_mem bad h
  have hp' := (mem_filter.mp (mem_filter.mp hp).1).2.pos
  have hq' := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
  have hpq : p ≤ q := le_max' bad p hp
  have hlog := bad_gap hy hH (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have hnn := sub_nonneg.mpr (Real.log_le_log
    (show (0:ℝ)<p by exact_mod_cast hp') (Nat.cast_le (α:=ℝ) |>.mpr hpq))
  have hspan := (log_dist hp' hpq hq').trans (mul_le_mul_of_nonneg_right hK hnn)
  have hl : 4 * (q:ℝ) ≤ (high K).card + 4*p := by
    linarith only [hspan,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) (high K).card)]
  have hl' : 4*q ≤ (high K).card + 4*p := by exact_mod_cast hl
  have hcard : bad.card ≤ (Icc p q).card := by
    apply card_le_card
    exact fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  rw [Nat.card_Icc] at hcard
  omega

/-- Split the retained coordinates into twelve blocks by grouping powers. -/
theorem grouped {s g : Finset ℕ} (hgs : g ⊆ s)
    (hs : 64 ≤ s.card) (hg : s.card ≤ 2*g.card) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hu : ∀ i ∈ s, f i ≤ 1)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hm : 48*d ≤ s.card * a)
    (hb : ∀ i ∈ g, f i ^ 6 * (1+a) ≤ 1) :
    (∏ i ∈ s, f i) * (1+d)^2 ≤ 1 := by
  let m := g.card/12
  have hm' : s.card ≤ 48*m := by unfold m;omega
  have hcast : (s.card:ℝ) ≤ 48*m := by exact_mod_cast hm'
  have hlo : 1+d ≤ (1+a)^m := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ a) m)
    linarith [mul_le_mul_of_nonneg_right hcast ha]
  have hp : (1+d)^12 ≤ (1+a)^g.card := by
    apply (pow_le_pow_left₀ (by positivity) hlo 12).trans
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.div_mul_le_self _ _)
  have hfg : (∏ i ∈ s, f i) ≤ ∏ i ∈ g, f i :=
    prod_le_prod_of_subset_of_le_one₀ hgs hf (fun i hi _ => hu i hi)
  have htotal : (∏ i ∈ g, f i)^6 * (1+a)^g.card ≤ 1 := by
    rw [←prod_pow,←prod_const,←prod_mul_distrib]
    exact prod_le_one₀ (fun i _ => by positivity) hb
  have hf0 := prod_nonneg hf
  apply (pow_le_one_iff_of_nonneg (mul_nonneg hf0 (sq_nonneg _)) (by decide : 6 ≠ 0)).mp
  rw [mul_pow,←pow_mul]
  exact (mul_le_mul (pow_le_pow_left₀ hf0 hfg _) hp (by positivity)
    (by positivity)).trans htotal

end TriangleRv03.CharBound
end
