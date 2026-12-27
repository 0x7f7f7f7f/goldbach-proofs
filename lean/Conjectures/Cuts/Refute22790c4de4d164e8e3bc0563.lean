import Mathlib

/- Two disjoint probability measures on powers of two.
Their log supports reflect in one vertical line. After exponential
tilting, they reflect again up to one Gaussian tail at each end. -/

noncomputable section
namespace ZF
open Finset
open scoped Classical

def N (d : ℕ) : ℕ := 2 ^ (6*d+2)
def u (i : ℕ) : ℕ := 3*i+2
def v (d i : ℕ) : ℕ := 6*d-3*i
def w (d i : ℕ) : ℝ := Real.exp (Real.log 2 * (1 - (3*((i:ℝ)-d)+1)^2) / 6)
def tail (d : ℕ) : ℝ := Real.exp (- (d:ℝ)^2 * Real.log 2 / 2)
def delta (d : ℕ) : ℝ := 4 * ((2*d:ℕ) + (1:ℝ)) * ((N d:ℝ) * tail d)
def ok (L : ℕ) (a : ℕ → ℝ) : Prop :=
 (∀ n ∈ Finset.Icc 1 L, 0 ≤ a n) ∧ (∑ n ∈ Finset.Icc 1 L, a n) = 1
def data (L : ℕ) (a : ℕ → ℝ) (b y : ℝ) (j : ℕ) : ℂ :=
 ∑ n ∈ Finset.Icc 1 L, ∑ m ∈ Finset.Icc 1 L,
  let x := Real.log (n:ℝ) - Real.log (m:ℝ)
  let wt := a n*a m*Real.exp (b*(Real.log (n:ℝ)+Real.log (m:ℝ)))
  (wt:ℂ)*(x:ℂ)^j*Complex.exp (Complex.I*(y*x:ℝ))
def kernel (n m : ℕ) (a c b y : ℝ) : ℂ :=
  let x := Real.log (n:ℝ) - Real.log (m:ℝ)
  let wt := a*c*Real.exp (b*(Real.log (n:ℝ)+Real.log (m:ℝ)))
  (wt:ℂ)*Complex.exp (Complex.I*(y*x:ℝ))
def push (m : ℕ) (f : ℕ → ℕ) (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range m, if f i = n then q i else 0
end ZF
end

namespace ZF
open Finset

private theorem edgeSumBound (k : ℕ) (f : ℕ → ℂ) (B : ℝ)
    (h : ∀ i < k, ‖f i‖ ≤ B) :
    ‖∑ i ∈ range k, f i‖ ≤ (k : ℝ) * B := by
  calc
    _ ≤ ∑ _i ∈ range k, B := norm_sum_le_of_le _ (fun i hi => h i (mem_range.mp hi))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem edge (m : ℕ) (F G : ℕ → ℕ → ℂ) (B : ℝ) (hb : 0 ≤ B)
    (he : ∀ i < m, ∀ j < m, F (i+1) (j+1) = G j i)
    (hf : ∀ i < m+1, ‖F 0 i‖ ≤ B ∧ ‖F i 0‖ ≤ B)
    (hg : ∀ i < m+1, ‖G m i‖ ≤ B ∧ ‖G i m‖ ≤ B) :
    ‖(∑ i ∈ range (m+1), ∑ j ∈ range (m+1), F i j) -
     (∑ i ∈ range (m+1), ∑ j ∈ range (m+1), G i j)‖ ≤ 4 * ((m:ℝ)+1) * B := by
  have hmid : (∑ i ∈ range m, ∑ j ∈ range m, F (i+1) (j+1)) =
      ∑ i ∈ range m, ∑ j ∈ range m, G i j := by
    rw [sum_comm]
    exact sum_congr rfl fun j hj => sum_congr rfl fun i hi =>
      he i (mem_range.mp hi) j (mem_range.mp hj)
  have hF : (∑ i ∈ range m, ∑ j ∈ range (m+1), F (i+1) j) =
      (∑ i ∈ range m, ∑ j ∈ range m, F (i+1) (j+1)) +
       ∑ i ∈ range m, F (i+1) 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_range_succ' (F (i+1)) m
  have hG : (∑ i ∈ range m, ∑ j ∈ range (m+1), G i j) =
      (∑ i ∈ range m, ∑ j ∈ range m, G i j) + ∑ i ∈ range m, G i m := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_range_succ (G i) m
  rw [sum_range_succ' (fun i => ∑ j ∈ range (m+1), F i j) m,
      sum_range_succ (fun i => ∑ j ∈ range (m+1), G i j) m,
      hF, hG, hmid, add_assoc, add_assoc, add_sub_add_left_eq_sub]
  refine le_trans (norm_sub_le _ _) (le_trans
    (add_le_add (norm_add_le _ _) (norm_add_le _ _)) ?_)
  have f₁ := edgeSumBound m (fun i => F (i+1) 0) B (fun i hi =>
    (hf (i+1) (by omega)).2)
  have f₂ := edgeSumBound (m+1) (F 0) B (fun i hi => (hf i hi).1)
  have g₁ := edgeSumBound m (fun i => G i m) B (fun i hi => (hg i (by omega)).2)
  have g₂ := edgeSumBound (m+1) (G m) B (fun i hi => (hg i hi).1)
  refine le_trans (add_le_add (add_le_add f₁ f₂) (add_le_add g₁ g₂)) ?_
  push_cast
  linarith
end ZF

noncomputable section
namespace ZF

theorem w_pos (d i : ℕ) : 0 < w d i := Real.exp_pos _
theorem w_mid (d : ℕ) : w d d = 1 := by simp [w]

theorem w_le (d i : ℕ) : w d i ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  refine div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg (by norm_num)) ?_) (by norm_num)
  rcases le_or_gt d i with h|h
  · have h' : (d:ℝ) ≤ i := by exact_mod_cast h
    nlinarith [sq_nonneg ((i:ℝ)-d)]
  · have h' : (i:ℝ)+1 ≤ d := by exact_mod_cast h
    nlinarith [sq_nonneg ((i:ℝ)+1-d)]

theorem w_left (d : ℕ) : w d 0 ≤ tail d := by
  by_cases hd : d = 0
  · simp [hd, w, tail]
  apply Real.exp_le_exp.mpr
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  push_cast
  rw [mul_div_assoc, show -((d:ℝ)^2)*Real.log 2/2 = Real.log 2 * (-((d:ℝ)^2)/2) by ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((d:ℝ)-1)]) hp.le

theorem w_right (d : ℕ) : w d (2*d) ≤ tail d := by
  apply Real.exp_le_exp.mpr
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast
  rw [mul_div_assoc, show -((d:ℝ)^2)*Real.log 2/2 = Real.log 2 * (-((d:ℝ)^2)/2) by ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α:=ℝ) d]) hp.le

theorem w_shift (d i : ℕ) (hi : i < 2*d) :
    w d (i+1) * Real.exp ((1/2:ℝ) * ((u (i+1):ℝ) * Real.log 2)) =
    w d i * Real.exp ((1/2:ℝ) * ((v d i:ℝ) * Real.log 2)) := by
  rw [w, w, ← Real.exp_add, ← Real.exp_add, v, Nat.cast_sub (by omega), u]
  push_cast
  congr 1
  ring

end ZF
end

noncomputable section
namespace ZF

theorem bound_small (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∃ d : ℕ, C * (N d:ℝ)^A * delta d < 2 := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let K := |Real.log (4*C)|/L
  have hK : 0 ≤ K := div_nonneg (abs_nonneg _) hL.le
  obtain ⟨d,hd⟩ := exists_nat_gt (16*(A+2)+2*K)
  have hd1 : (1:ℝ) ≤ d := by linarith
  have hs : 0 < (N d : ℝ) := by unfold N; positivity
  have hs' : Real.log (N d : ℝ) = (6*(d:ℝ)+2)*L := by
    unfold N L
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  have ht : 0 < tail d := Real.exp_pos _
  have hm : ((2*d:ℕ):ℝ) + 1 ≤ N d := by
    have h : 2*d+1 ≤ 6*d+2 := by omega
    have hn : 6*d+2 < 2^(6*d+2) := Nat.lt_two_pow_self
    unfold N
    exact_mod_cast h.trans hn.le
  have hc : delta d ≤ 4 * (N d:ℝ) * ((N d:ℝ) * tail d) := by
    unfold delta
    gcongr
  refine ⟨d, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (by positivity)) ?_⟩
  rw [show C * (N d : ℝ)^A * (4 * (N d : ℝ) * ((N d:ℝ) * tail d)) =
       4*C * (N d : ℝ)^A * (N d : ℝ)^2 * tail d by ring]
  refine lt_trans ((Real.log_neg_iff (by positivity)).mp ?_) (by norm_num)
  rw [Real.log_mul (by positivity) ht.ne', Real.log_mul (by positivity) (by positivity),
       Real.log_mul (by positivity) (by positivity), Real.log_rpow hs,
       Real.log_pow, hs', tail, Real.log_exp]
  have hlog : Real.log (4*C) ≤ K * (d:ℝ) * L := by
    calc
      _ ≤ |Real.log (4*C)| := le_abs_self _
      _ = K*L := (div_mul_cancel₀ _ hL.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK hd1) hL.le
  have h' : K * (d:ℝ) + (6*(d:ℝ)+2)*(A+2) < (d:ℝ)^2 / 2 := by
    nlinarith [mul_lt_mul_of_pos_right hd (show 0 < (d:ℝ) by linarith),
      mul_nonneg (sub_nonneg.mpr hd1) (show 0 ≤ A+2 by linarith)]
  change Real.log (4*C) + A*((6*(d:ℝ)+2)*L) + (↑(2:ℕ):ℝ) * ((6*(d:ℝ)+2)*L) +
    -((d:ℝ)^2)*L/2 < 0
  push_cast
  linarith only [hlog, mul_lt_mul_of_pos_right h' hL]

end ZF
end

noncomputable section
namespace ZF
open Finset
open scoped Classical

variable {m L : ℕ} {f g : ℕ → ℕ} {q : ℕ → ℝ}

private theorem push_sum {R : Type*} [AddCommMonoid R]
    (hf : ∀ i < m, f i ∈ Icc 1 L) (q : ℕ → ℝ)
    (P : ℕ → ℝ → R) (h0 : ∀ n, P n 0 = 0)
    (hadd : ∀ n a c, P n (a+c) = P n a + P n c) :
    (∑ n ∈ Icc 1 L, P n (push m f q n)) = ∑ i ∈ range m, P (f i) (q i) := by
  have hr (n : ℕ) : P n (push m f q n) =
      ∑ i ∈ range m, if f i = n then P n (q i) else 0 := by
    let F : ℝ →+ R := { toFun := P n, map_zero' := h0 n, map_add' := hadd n }
    change F (∑ i ∈ range m, if f i = n then q i else 0) = _
    rw [map_sum]
    refine sum_congr rfl ?_
    intro i _
    by_cases h : f i = n
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
  simp_rw [hr]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  simp [hf i (mem_range.mp hi)]

theorem push_ok (hf : ∀ i < m, f i ∈ Icc 1 L) (hq : ∀ i < m, 0 ≤ q i)
    (hs : ∑ i ∈ range m, q i = 1) : ok L (push m f q) := by
  constructor
  · intro n _
    apply sum_nonneg
    intro i hi
    split
    · exact hq i (mem_range.mp hi)
    · exact le_rfl
  · exact (push_sum hf q (fun _ x => x) (fun _ => rfl) (fun _ _ _ => rfl)).trans hs

private theorem push_off {n : ℕ} (h : ∀ i < m, f i ≠ n) : push m f q n = 0 := by
  exact sum_eq_zero fun i hi => ite_eq_right (h i (mem_range.mp hi))

theorem push_l1 (ha : ok L (push m f q)) (hc : ok L (push m g q))
    (hd : ∀ i < m, ∀ j < m, f i ≠ g j) :
    (∑ n ∈ Icc 1 L, |push m f q n - push m g q n|) = 2 := by
  calc
    _ = ∑ n ∈ Icc 1 L, (push m f q n + push m g q n) := by
      refine sum_congr rfl ?_
      intro n hn
      by_cases ht : ∃ i < m, f i = n
      · obtain ⟨i,hi,rfl⟩ := ht
        have z : push m g q (f i) = 0 := push_off fun j hj => (hd i hi j hj).symm
        rw [z, sub_zero, add_zero, abs_of_nonneg (ha.1 _ hn)]
      · have z : push m f q n = 0 := push_off fun i hi he => ht ⟨i,hi,he⟩
        rw [z, zero_sub, zero_add, abs_neg, abs_of_nonneg (hc.1 _ hn)]
    _ = 2 := by rw [sum_add_distrib, ha.2, hc.2, one_add_one_eq_two]

theorem push_data (hf : ∀ i < m, f i ∈ Icc 1 L) (q : ℕ → ℝ) (b y : ℝ) :
    data L (push m f q) b y 0 =
    ∑ i ∈ range m, ∑ j ∈ range m, kernel (f i) (f j) (q i) (q j) b y := by
  simp only [data,pow_zero,mul_one]
  refine (push_sum hf q
    (fun n a => ∑ t ∈ Icc 1 L, kernel n t a (push m f q t) b y)
    (by simp [kernel]) (by intros; simp [kernel, add_mul, sum_add_distrib])).trans ?_
  exact sum_congr rfl fun i _ => push_sum hf q
    (fun t c => kernel (f i) t (q i) c b y) (by simp [kernel])
    (by intros; simp [kernel, mul_add, add_mul])

end ZF
end

noncomputable section
namespace ZF
open Finset
open scoped Classical

def coord (k : ℕ) := (k:ℝ) * Real.log 2
def left (i : ℕ) : ℕ := 2 ^ u i
def right (d i : ℕ) : ℕ := 2 ^ v d i

theorem N_two (d : ℕ) : 2 ≤ N d := by
  unfold N
  exact Nat.le_self_pow (by omega) _

theorem left_mem (d i : ℕ) (hi : i < 2*d+1) : left i ∈ Icc 1 (N d) := by
  unfold left N u
  exact mem_Icc.mpr ⟨Nat.succ_le_of_lt (pow_pos (by decide) _), Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem right_mem (d i : ℕ) (_hi : i < 2*d+1) : right d i ∈ Icc 1 (N d) := by
  unfold right N v
  exact mem_Icc.mpr ⟨Nat.succ_le_of_lt (pow_pos (by decide) _), Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem sep (d i j : ℕ) : left i ≠ right d j := by
  unfold left right u v
  intro h
  have := (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective h
  omega

theorem log_two_pow (e : ℕ) : Real.log (((2^e:ℕ):ℝ)) = coord e := by
  simp [coord, Real.log_pow]

theorem kernel_pow (e f : ℕ) (a c b y : ℝ) :
    kernel (2^e) (2^f) a c b y =
      (((a * Real.exp (b * coord e)) * (c * Real.exp (b * coord f)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (y * (coord e - coord f) : ℝ)) := by
  unfold kernel
  dsimp only
  rw [log_two_pow, log_two_pow, mul_add b, Real.exp_add]
  congr 2
  ring

theorem coord_diff (d i j r : ℕ) (hi : i < 2*d+1) (hj : j < 2*d+1) :
    coord (u (i+r)) - coord (u (j+r)) = coord (v d j) - coord (v d i) := by
  unfold coord u v
  rw [Nat.cast_sub (show 3*j ≤ 6*d by omega), Nat.cast_sub (show 3*i ≤ 6*d by omega)]
  push_cast
  ring

theorem kernel_eq (d i j r : ℕ) (hi : i < 2*d+1) (hj : j < 2*d+1)
    (q : ℕ → ℝ) (b y : ℝ)
    (ei : q (i+r) * Real.exp (b * coord (u (i+r))) = q i * Real.exp (b * coord (v d i)))
    (ej : q (j+r) * Real.exp (b * coord (u (j+r))) = q j * Real.exp (b * coord (v d j))) :
    kernel (left (i+r)) (left (j+r)) (q (i+r)) (q (j+r)) b y =
      kernel (right d j) (right d i) (q j) (q i) b y := by
  unfold left right
  rw [kernel_pow, kernel_pow, coord_diff d i j r hi hj, ei, ej, mul_comm (q i * _)]

theorem kernel_bound {n m L : ℕ} (hn : n ∈ Icc 1 L) (hm : m ∈ Icc 1 L)
    {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a * c ≤ t) (y : ℝ) :
    ‖kernel n m a c (1/2) y‖ ≤ (L:ℝ) * t := by
  obtain ⟨hnp, hnl⟩ := mem_Icc.mp hn
  obtain ⟨hmp, hml⟩ := mem_Icc.mp hm
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have lp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hn' := Real.log_le_log np (show (n:ℝ) ≤ L by exact_mod_cast hnl)
  have hm' := Real.log_le_log mp (show (m:ℝ) ≤ L by exact_mod_cast hml)
  have he : Real.exp (1 / 2 * (Real.log (n:ℝ) + Real.log (m:ℝ))) ≤ L := by
    exact (Real.exp_le_exp.mpr (show (1:ℝ) / 2 * (Real.log (n:ℝ) + Real.log (m:ℝ)) ≤ Real.log (L:ℝ) by linarith)).trans_eq (Real.exp_log lp)
  unfold kernel
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero, Real.exp_zero, mul_one, mul_comm (L:ℝ)]
  exact mul_le_mul hac he (Real.exp_pos _).le ((mul_nonneg ha hc).trans hac)

end ZF
end

noncomputable section
namespace ZF
open Finset
open scoped Classical

/-- The two exponent progressions are reflected. At the second observation
line the reflection matches after a shift by one, except for two ends. -/
theorem collision (d : ℕ) :
    ∃ a c, ok (N d) a ∧ ok (N d) c ∧
      (∑ n ∈ Icc 1 (N d), |a n - c n|) = 2 ∧
      ∀ y : ℝ, ∀ b ∈ ({0,1/2} : Finset ℝ),
        ‖data (N d) a b y 0 - data (N d) c b y 0‖ ≤ delta d := by
  let S := ∑ i ∈ range (2*d+1), w d i
  have hs : 1 ≤ S := by
    nth_rw 1 [← w_mid d]
    exact single_le_sum (f := w d) (fun i _ => (w_pos d i).le) (mem_range.mpr (by omega))
  have sp : 0 < S := lt_of_lt_of_le zero_lt_one hs
  let q := fun i => w d i / S
  have hq (i) : 0 ≤ q i := div_nonneg (w_pos d i).le sp.le
  have hqw (i) : q i ≤ w d i := div_le_self (w_pos d i).le hs
  have hq1 (i) : q i ≤ 1 := (hqw i).trans (w_le d i)
  have hsum : ∑ i ∈ range (2*d+1), q i = 1 := by
    unfold q
    rw [← Finset.sum_div]
    exact div_self sp.ne'
  have ha := push_ok (left_mem d) (fun i _ => hq i) hsum
  have hc := push_ok (right_mem d) (fun i _ => hq i) hsum
  refine ⟨_, _, ha, hc, push_l1 ha hc (fun i _ j _ => sep d i j), ?_⟩
  intro y b hb
  rw [push_data (left_mem d), push_data (right_mem d)]
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl
  · have eq : (∑ i ∈ range (2*d+1), ∑ j ∈ range (2*d+1),
          kernel (left i) (left j) (q i) (q j) 0 y) =
        (∑ i ∈ range (2*d+1), ∑ j ∈ range (2*d+1),
          kernel (right d i) (right d j) (q i) (q j) 0 y) := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
        kernel_eq d j i 0 (mem_range.mp hj) (mem_range.mp hi) q 0 y (by simp) (by simp)
    rw [eq, sub_self, norm_zero]
    unfold delta tail
    positivity
  · have eq (i : ℕ) (hi : i < 2*d) :
        q (i+1) * Real.exp (1/2 * coord (u (i+1))) =
        q i * Real.exp (1/2 * coord (v d i)) := by
      unfold q coord
      rw [div_mul_eq_mul_div (w d (i+1)), div_mul_eq_mul_div (w d i), w_shift d i hi]
    have ep (k i : ℕ) (h : w d k ≤ tail d) : q k * q i ≤ tail d :=
      (mul_le_of_le_one_right (hq k) (hq1 i)).trans ((hqw k).trans h)
    refine edge (2*d)
      (fun i j => kernel (left i) (left j) (q i) (q j) (1/2) y)
      (fun i j => kernel (right d i) (right d j) (q i) (q j) (1/2) y)
      ((N d:ℝ) * tail d) (by unfold tail; positivity) ?_ ?_ ?_
    · exact fun i hi j hj => kernel_eq d i j 1 (by omega) (by omega) q _ y (eq i hi) (eq j hj)
    · intro i hi
      have h := ep 0 i (w_left d)
      have m := left_mem d 0 (by omega)
      exact ⟨kernel_bound m (left_mem d i hi) (hq _) (hq _) h y,
        kernel_bound (left_mem d i hi) m (hq _) (hq _) ((mul_comm ..).trans_le h) y⟩
    · intro i hi
      have h := ep (2*d) i (w_right d)
      have m := right_mem d (2*d) (by omega)
      exact ⟨kernel_bound m (right_mem d i hi) (hq _) (hq _) h y,
        kernel_bound (right_mem d i hi) m (hq _) (hq _) ((mul_comm ..).trans_le h) y⟩
end ZF
end

theorem Conjectures.Cuts.Refute22790c4de4d164e8e3bc0563 : ¬ (open MeasureTheory in
open scoped Classical in
let ok := fun (N : ℕ) (a : ℕ → ℝ) =>
 (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) ∧ (∑ n ∈ Finset.Icc 1 N, a n) = 1
let data := fun (N : ℕ) (a : ℕ → ℝ) (b y : ℝ) (j : ℕ) =>
 ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
  let x := Real.log (n:ℝ) - Real.log (m:ℝ)
  let w := a n*a m*Real.exp (b*(Real.log (n:ℝ)+Real.log (m:ℝ)))
  (w:ℂ)*(x:ℂ)^j*Complex.exp (Complex.I*(y*x:ℝ))
∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
 ∀ a c, ok N a → ok N c → ∀ δ : ℝ, 0 < δ →
 (∀ y : ℝ, ∀ b ∈ ({0,1/2} : Finset ℝ),
   ‖data N a b y 0 - data N c b y 0‖ ≤ δ) →
 (∑ n ∈ Finset.Icc 1 N, |a n - c n|) ≤ C * (N:ℝ)^A * δ) := by
  classical
  rintro ⟨A, C, hA, hC, h⟩
  obtain ⟨d, hd⟩ := ZF.bound_small A C hA hC
  obtain ⟨a, c, ha, hc, hsep, he⟩ := ZF.collision d
  have hp : 0 < ZF.delta d := by unfold ZF.delta ZF.tail ZF.N; positivity
  have bad := h (ZF.N d) (ZF.N_two d) a c ha hc (ZF.delta d) hp he
  exact (not_lt_of_ge (hsep.symm.trans_le bad)) hd
