import Conjectures.TriangleLogSaving.Rv01.CLowPrime

noncomputable section
namespace TriangleRv01.Low
open PrimeRows Finset Real
open scoped Classical
variable {c : Case}

lemma mem_prime {l p : ℕ} : l ∈ P p ↔ l.Prime ∧ l ≤ p := by
  simp only [P,mem_filter,mem_range,Nat.lt_succ_iff,and_comm]

lemma smooth_step {p : ℕ} (hp : p.Prime) (n : ℕ) :
    smooth p n = p ^ (n.factorization p) * smooth (p-1) n := by
  have h : P p = insert p (P (p-1)) := by
    ext l
    rw [mem_insert,mem_prime,mem_prime]
    constructor
    · intro hl
      by_cases he : l=p
      · exact Or.inl he
      · exact Or.inr ⟨hl.1,by omega⟩
    · rintro (rfl|hl)
      · exact ⟨hp,le_rfl⟩
      · exact ⟨hl.1,by omega⟩
  have hu : p ∉ P (p-1) := by rw [mem_prime]; have := hp.pos;omega
  rw [smooth,h,prod_insert hu]
  rfl

lemma sum_count {p : ℕ} : Fintype.card (Many.Pr p) ≤ p+1 := by
  rw [Fintype.card_coe]
  exact (Finset.card_filter_le _ _).trans_eq (card_range _)

namespace Room
variable (d : Room c)
include d

lemma log_smooth {n : ℕ} (hn : smooth c.p n = n) :
    Real.log n = (n.factorization c.p:ℝ)*Real.log c.p +
      Real.log (smooth (c.p-1) n) := by
  nth_rw 1 [← hn]
  rw [smooth_step d.legal.prime,Nat.cast_mul,Nat.cast_pow,
    Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr d.legal.prime.ne_zero))
      (Nat.cast_ne_zero.mpr (s_ne _ _)),Real.log_pow]

lemma kept {n : ℕ} (hn : smooth c.p n = n) (hk : c.keep n) : Real.log n ≤ 2*c.Z := by
  rw [d.log_smooth hn]
  linarith only [hk.1,hk.2]

lemma missed {n : ℕ} (hn : smooth c.p n = n) (hk : ¬c.keep n) : c.Z ≤ Real.log n := by
  rw [d.log_smooth hn]
  have h0 := Real.log_natCast_nonneg (smooth (c.p-1) n)
  have h1 := mul_nonneg (Nat.cast_nonneg (n.factorization c.p)) (Real.log_natCast_nonneg c.p)
  by_contra! hh
  exact hk ⟨by linarith,by linarith⟩

lemma H_large : 100 ≤ c.H := d.legal.time.log

lemma depth_prime : (depth c:ℝ) * Real.log c.p ≤ c.H := by
  refine (mul_le_mul d.depth_hi d.log_prime (Real.log_natCast_nonneg _) (d.b.p _).le).trans ?_
  have hu := d.b.mul_le (d.rich.num (by norm_num : (400:ℝ) ≤ 10^80)) d.log_hi
    (Real.log_nonneg d.H_one) (k:=2) le_rfl
  refine le_trans ?_ d.scale.ge
  exact d.b.mul_le le_rfl hu (by have := Real.log_nonneg d.H_one; positivity) (by decide)

lemma whole (a : Index c) : Real.log (Many.part a) ≤ c.H^402 := by
  rw [Many.part_log_sum]
  have h : ∀ l : Small c, ((a l).val:ℝ) * Real.log l.val ≤ c.H := by
    intro l
    refine le_trans (mul_le_mul ?_ ?_ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
      d.depth_prime
    · exact_mod_cast Nat.le_of_lt_succ (a l).isLt
    · exact Real.log_le_log (Nat.cast_pos.mpr (Many.prime l).pos)
        (Nat.cast_le.mpr (Many.upto l))
  refine (sum_le_sum fun l _ => h l).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hc : (Fintype.card (Small c):ℝ) ≤ c.H^400+1 := by
    exact (Nat.cast_le.mpr (sum_count (p:=c.p))).trans (by push_cast; linarith [d.legal.hi])
  refine (mul_le_mul_of_nonneg_right hc d.H_pos.le).trans ?_
  rw [show (402:ℕ) = 400+2 from rfl,pow_add]
  have hp := one_le_pow₀ (n:=400) d.H_one
  have h1 : c.H^400 + 1 ≤ c.H^400 * c.H := by nlinarith only [hp,d.H_large]
  simpa only [mul_assoc,sq] using mul_le_mul_of_nonneg_right h1 d.H_pos.le

end Room

lemma dyadic {R : ℝ} {n N : ℕ} (hn : 0 < n) (hR : 1 ≤ R) (h : Real.log n ≤ R)
    (hN : 4*R ≤ (N:ℝ)) : n + 1 < 2^N := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (n:ℝ)+1 ≤ 2*n := by linarith
  have hs : Real.log (n+1 : ℝ) ≤ Real.log 2 + Real.log n := by
    refine (Real.log_le_log (by positivity) hu).trans_eq ?_
    rw [Real.log_mul (by norm_num) (by positivity)]
  have h1 : (n:ℝ) + 1 < 2^N := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_pow]
    have he := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg N)
    linarith only [he,hN,hR,hs,h,Real.log_two_lt_d9]
  exact_mod_cast h1

namespace Room
variable (d : Room c)
include d

lemma part_short (a : Index c) (h : c.keep (Many.part a)) :
    Many.part a + 1 < 2 ^ depth c :=
  dyadic (Many.part_pos _) (by linarith [d.zlo])
    (d.kept (Many.smooth_part a) h) (by linarith [d.depth_lo])

lemma part_long (a : Index c) : Many.part a + 1 < 2 ^ outer c := by
  refine dyadic (Many.part_pos _) (one_le_pow₀ d.H_one) (d.whole a) (le_trans ?_ d.outer_lo)
  rw [show (403 : ℕ) = 402+1 from rfl,pow_succ c.H 402,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [d.H_large]) (pow_nonneg d.H_pos.le _)

end Room
end TriangleRv01.Low
