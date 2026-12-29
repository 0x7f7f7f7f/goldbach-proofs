import Conjectures.TriangleLogSaving.Dg03.Core

namespace Dg03

open Finset
noncomputable section
variable {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ}

def hit (J : Finset ℕ) (p x : ℕ) (h : ℤ) : Prop :=
  0 ≤ (x:ℤ) + h*p ∧ ((x:ℤ) + h*p).toNat ∈ J

open scoped Classical in
def keep (N : ℕ) (J : Finset ℕ) (p : ℕ) (B : Finset ℤ) :=
  (X N).filter fun x => ∀ h ∈ B, hit J p x h

lemma hit_bounds (s : J ⊆ X N) {p x : ℕ} {h : ℤ} (e : hit J p x h) :
    1 ≤ (x:ℤ)+h*p ∧ (x:ℤ)+h*p ≤ N := by
  obtain ⟨a,b⟩ := e
  have t := mem_Icc.mp (s b)
  omega

set_option maxRecDepth 4096 in
lemma keep_card (u : Setup N J ν) (p : ℕ) (hp : 0 < p)
    (B : Finset ℤ) (hb : B.card ≤ R N ^ 4) :
    ((keep N J p B).card:ℝ) ≤ 2 * N * dens N ^ B.card := by
  classical
  by_cases ht : (keep N J p B).Nonempty
  · obtain ⟨x, hx⟩ := ht
    obtain ⟨hx, hk⟩ := mem_filter.mp hx
    have hx' := mem_Icc.mp hx
    let V := B.image (fun b => b * (p:ℤ))
    have hv : V.card = B.card := card_image_of_injective _ (fun b c e =>
      mul_right_cancel₀ (by exact_mod_cast hp.ne' : (p:ℤ) ≠ 0) e)
    have he (b : ℤ) (e : b ∈ V) : 1 ≤ (x:ℤ)+b ∧ (x:ℤ)+b ≤ N := by
      obtain ⟨c,hc,rfl⟩ := mem_image.mp e
      exact hit_bounds u.sub (hk c hc)
    have h := u.flat.2 V (hv.le.trans hb) (by
      intro b e
      obtain ⟨_,_⟩ := he b e
      rw [abs_le]; omega) (by
      intro b e c f
      have := he b e
      have := he c f
      omega) 1 N le_rfl
    rw [sum_int'] at h
    have hs : (∑ y ∈ X N, ∏ b ∈ V, ν (y+b)) ≤ 2 * N := by
      have hpw : (1:ℝ) ≤ (L N:ℝ)^(R N^5) := one_le_pow₀ (by linarith [u.l])
      linarith [le_abs_self ((∑ y ∈ X N, ∏ b ∈ V, ν (y+b)) - (N:ℝ)),
        div_le_self (Nat.cast_nonneg (α := ℝ) N) hpw]
    calc
      _ = ∑ _y ∈ keep N J p B, (1:ℝ) := by simp
      _ ≤ ∑ y ∈ keep N J p B, (∏ b ∈ V, ν (y+b)) * dens N ^ B.card := by
        refine sum_le_sum fun y hy => ?_
        have hh := (mem_filter.mp hy).2
        rw [← hv, ← prod_const, ← prod_mul_distrib]
        refine one_le_prod₀ ?_
        intro b e
        obtain ⟨c,hc,rfl⟩ := mem_image.mp e
        obtain ⟨h₀, h₁⟩ := hh c hc
        have ht := u.lower _ h₁
        rw [Int.toNat_of_nonneg h₀, mul_comm] at ht
        exact ht
      _ ≤ ∑ y ∈ X N, (∏ b ∈ V, ν (y+b)) * dens N ^ B.card := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ?_
        exact mul_nonneg (prod_nonneg fun _ _ => (u.flat.1 _).1) (pow_nonneg u.dp.le _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hs (pow_nonneg u.dp.le _)
  · rw [not_nonempty_iff_eq_empty.mp ht, card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (pow_nonneg u.dp.le _)

lemma keep_expansion (u : Setup N J ν) {p : ℕ} (hp : p ∈ primes J.card)
    (B : Finset ℤ) (g : ℕ → ℝ) :
    (∑ x ∈ keep N J p B, (m J p x:ℝ) * g x) =
      ∑ h ∈ hops N, ∑ x ∈ keep N J p (insert h B), g x := by
  classical
  have hmem (h : ℤ) : keep N J p (insert h B) =
      (keep N J p B).filter fun x => hit J p x h := by
    ext x
    simp only [keep, mem_filter, forall_mem_insert]
    tauto
  simp_rw [hmem, sum_filter (fun x => hit J p x _)]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have e := shift_sum u (mem_filter.mp hx).1 hp (fun _ => 1)
  rw [sum_const, nsmul_eq_mul, mul_one] at e
  rw [m, ← e, sum_mul]
  refine sum_congr rfl fun h _ => ?_
  simp [lift, hit, ite_mul]
  split <;> rename_i hh <;> simp [hh]

set_option maxRecDepth 4096 in
lemma Large.hs (u : Large N) :
    (K N:ℝ) + 3*(R N:ℝ) + (hops N).card * dens N ≤ (R N:ℝ)^104 := by
  have h := u.r
  have h₁ : (K N:ℝ) ≤ R N := by exact_mod_cast kR N
  have h₂ : ((hops N).card:ℝ) ≤ 3 * R N * (L N:ℝ)^2 := by
    rw [hops_card, W]
    push_cast
    have t : (1:ℝ) ≤ R N * (L N:ℝ)^2 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith [u.l]))
    linarith
  have h₃ : ((hops N).card:ℝ) * dens N ≤ 3 * (R N:ℝ)^101 := by
    apply (mul_le_mul_of_nonneg_right h₂ u.dp.le).trans
    rw [dens]
    have h₄ := u.lp
    exact le_of_eq (by field_simp <;> ring)
  have ha : (R N:ℝ) ≤ (R N:ℝ)^101 := le_self_pow₀ (by linarith) (by decide)
  have hb : 7 * (R N:ℝ)^101 ≤ (R N:ℝ)^104 := by
    rw [show (104:ℕ) = 3+101 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) h 3]) (by positivity)
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma keep_bound (u : Setup N J ν) {p : ℕ} (hp : p ∈ primes J.card) (t : ℕ)
    (B : Finset ℤ) (h : B.card + t ≤ 3 * R N) :
    (∑ x ∈ keep N J p B, ((m J p x:ℝ) + K N)^t) ≤
      2 * N * dens N ^ B.card * ((R N:ℝ)^104)^t := by
  classical
  induction t generalizing B with
  | zero =>
    simp only [pow_zero, mul_one, sum_const, nsmul_eq_mul, Nat.add_zero] at *
    refine keep_card u p (u.prime hp).2.2.pos B ?_
    have hr := u.r10
    exact h.trans (by
      rw [show 4 = 3+1 by rfl, pow_succ]
      exact Nat.mul_le_mul_right _ (by nlinarith [Nat.pow_le_pow_left hr 3]))
  | succ t ih =>
    let g (x : ℕ) := ((m J p x:ℝ)+K N)^t
    let Y := 2 * (N:ℝ) * dens N ^ B.card * ((R N:ℝ)^104)^t
    have hY : 0 ≤ Y := mul_nonneg (mul_nonneg (by positivity) (pow_nonneg u.dp.le _))
      (by positivity)
    have eh (b : ℤ) :
        (∑ x ∈ keep N J p (insert b B), g x) ≤
          (if b ∈ B then (1:ℝ) else 0)*Y + dens N * Y := by
      by_cases hb : b ∈ B
      · rw [insert_eq_of_mem hb, if_pos hb, one_mul]
        exact (ih B (by omega)).trans (le_add_of_nonneg_right (mul_nonneg u.dp.le hY))
      · have a := card_insert_of_notMem hb
        rw [if_neg hb, zero_mul, zero_add]
        apply (ih (insert b B) (by omega)).trans
        rw [a, pow_succ]
        unfold Y
        exact le_of_eq (by ring)
    have hb : ((B.card:ℝ) + (hops N).card * dens N + K N) ≤ (R N:ℝ)^104 := by
      have h' : (B.card:ℝ) ≤ 3 * R N := by exact_mod_cast (by omega : B.card ≤ 3 * R N)
      linarith [u.hs]
    calc
      _ = (∑ b ∈ hops N, ∑ x ∈ keep N J p (insert b B), g x) +
          K N * (∑ x ∈ keep N J p B, g x) := by
        rw [← keep_expansion u hp, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by rw [pow_succ', add_mul]
      _ ≤ (∑ b ∈ hops N, ((if b ∈ B then (1:ℝ) else 0)*Y + dens N * Y)) + K N * Y := by
        exact add_le_add (sum_le_sum fun b _ => eh b)
          (mul_le_mul_of_nonneg_left (ih B (by omega)) (by positivity))
      _ ≤ ((B.card:ℝ) + (hops N).card * dens N + K N) * Y := by
        rw [sum_add_distrib, ← sum_mul, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
          nsmul_eq_mul, mul_one]
        have hc : (((hops N).filter fun b => b ∈ B).card:ℝ) ≤ B.card :=
          Nat.cast_le.mpr (card_le_card fun _ he => (mem_filter.mp he).2)
        linarith [mul_le_mul_of_nonneg_right hc hY]
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right hb hY).trans
        dsimp [Y]
        rw [pow_succ]
        exact le_of_eq (by ring)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma class_moment (u : Setup N J ν) {p : ℕ} (hp : p ∈ primes J.card)
    {t : ℕ} (ht : t ≤ 2 * K N) :
    (∑ x ∈ J, ((m J p x:ℝ) + K N)^t) ≤ J.card * C N := by
  have hs : keep N J p {0} = J := by
    ext x
    simp [keep, hit]
    exact fun h => u.sub h
  have h := keep_bound u hp t {0} (by
    rw [card_singleton]
    have := kR N
    have := u.r10
    omega)
  rw [hs, card_singleton, pow_one] at h
  apply h.trans
  have hl := u.lp
  have hr := u.r
  have a : 2 * (N:ℝ) * dens N ≤ J.card * (R N:ℝ)^102 := by
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left u.Nbound (show (0:ℝ) ≤ 2 by norm_num)) u.dp.le).trans
    rw [dens]
    calc
      _ = J.card * (2 * (R N:ℝ)^101) := by field_simp <;> ring
      _ ≤ _ := by
        rw [pow_succ' (R N:ℝ) 101]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  apply (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ ((R N:ℝ)^104)^t)).trans
  rw [mul_assoc, ← pow_mul, ← pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (by have := u.k1; omega : 102 + 104*t ≤ 1000 * K N))
    (by positivity)

end
end Dg03
