import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.SampleSpread
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.MetricFacts
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.LocalWave
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.SpectralLink
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.MarkTheory

section

/-! Polynomial thresholds from independent binary trials. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

namespace Trials

variable {t a d : ℝ}

def bit (b : Bool) : ℝ := if b then 1 else 0

def coin (t : ℝ) (b : Bool) : ℝ := if b then t else 1-t

theorem coin_pos (ht : t ∈ Set.Icc (0:ℝ) 1) (b : Bool) : 0 ≤ coin t b := by
  cases b
  · exact sub_nonneg.mpr ht.2
  · exact ht.1

theorem coin_sum (t : ℝ) : ∑ b, coin t b = 1 := by simp [coin]

theorem coin_bit (t : ℝ) : ∑ b, coin t b * bit b = t := by simp [coin,bit]

variable (I : Type) [Fintype I]

def test (a t : ℝ) :=
  ∑ v : I → Bool, if (Fintype.card I:ℝ)*a ≤ ∑ i, bit (v i)
    then ∏ i, coin t (v i) else 0

theorem total (t : ℝ) : ∑ v : I → Bool, ∏ i, coin t (v i) = 1 :=
  law_sum (fun _ => coin_sum t)

theorem test_range (a : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    test I a t ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun v _ => ite_nonneg (prod_nonneg fun i _ => coin_pos ht _) le_rfl
  rw [←total I t]
  apply sum_le_sum
  intro v _
  split
  · exact le_rfl
  exact prod_nonneg fun i _ => coin_pos ht _

theorem rare [Nonempty I] (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d) :
    (∑ v : I → Bool, if (Fintype.card I:ℝ)*d ≤
      |(∑ i, bit (v i)) - (Fintype.card I:ℝ)*t|
      then ∏ i, coin t (v i) else 0) ≤ tail d 1 (Fintype.card I) := by
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h := concentration (J := fun _ : I => Bool) (p := fun _ => coin t)
    (x := fun _ => bit) (r := fun _ => 1) (fun _ => coin_pos ht) (fun _ => coin_sum t)
    (fun _ => zero_le_one) (by intro i b; cases b <;> simp [bit]) hn
    (by simp) (mul_nonneg hn.le hd)
  simp only [coin_bit,sum_const,card_univ,nsmul_eq_mul] at h
  refine h.trans (le_of_eq ?_)
  unfold tail
  congr 2
  field_simp

theorem low [Nonempty I] (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d)
    (ha : t+d ≤ a) : test I a t ≤ tail d 1 (Fintype.card I) := by
  refine le_trans ?_ (rare I ht hd)
  apply sum_le_sum
  intro v _
  split
  · rename_i hv
    have h : (Fintype.card I:ℝ)*d ≤ |(∑ i, bit (v i)) - (Fintype.card I:ℝ)*t| := by
      refine le_trans ?_ (le_abs_self _)
      linarith only [hv,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]
    rw [ite_eq_left h]
  · exact ite_nonneg (prod_nonneg fun i _ => coin_pos ht _) le_rfl

theorem high [Nonempty I] (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d)
    (ha : a+d ≤ t) : 1 - test I a t ≤ tail d 1 (Fintype.card I) := by
  conv_lhs => rw [←total I t,test,←sum_sub_distrib]
  refine le_trans ?_ (rare I ht hd)
  apply sum_le_sum
  intro v _
  split
  · rw [sub_self]
    exact ite_nonneg (prod_nonneg fun i _ => coin_pos ht _) le_rfl
  · rename_i hv
    have h : (Fintype.card I:ℝ)*d ≤ |(∑ i, bit (v i)) - (Fintype.card I:ℝ)*t| := by
      refine le_trans ?_ (neg_le_abs _)
      linarith only [hv,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]
    rw [ite_eq_left h,sub_zero]

end Trials
end Cubic169.Fejer

end
end

section

/-! A slowly moving threshold separates the transition regions of adjacent tests. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

namespace Trials

variable {u x a d : ℝ} {R n : ℕ}

structure Good (u : ℝ) (R : ℕ) : Prop where
  pos : 0 < u
  small : u ≤ 1
  count : 0 < R
  fast : 2 * Real.exp (-(u^2/32)*R) ≤ u/2

theorem good_exists (hu : 0 < u) (hu' : u ≤ 1) : ∃ R : ℕ, Good u R := by
  obtain ⟨R,hR⟩ := exists_nat_gt (128/u^3)
  have hr : 0 < R := by exact_mod_cast (show (0:ℝ) < R from lt_trans (by positivity) hR)
  refine ⟨R,hu,hu',hr,?_⟩
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have hp := (div_lt_iff₀ (by positivity : 0 < u^3)).mp hR
  linarith only [hp,hu,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u^2/32*R)) hu.le]

def width (R n : ℕ) := R*n^6

def margin (u : ℝ) (n : ℕ) := u / (4*(n:ℝ)^2)

def target (a u : ℝ) (n : ℕ) := a+6*u+u/n

def stage (R n : ℕ) (u a x : ℝ) := test (Fin (width R n)) (target a u n) x

theorem margin_pos (hu : 0 < u) (hn : 0 < n) : 0 < margin u n := by
  unfold margin
  positivity

theorem margin_le (hu : 0 < u) (hn : 0 < n) : margin u n ≤ u := by
  have hx : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  exact div_le_self hu.le (by linarith : 1 ≤ 4*(n:ℝ)^2)

theorem margin_mono (hu : 0 < u) (hn : 0 < n) : margin u (n+1) ≤ margin u n := by
  unfold margin
  gcongr
  omega

theorem target_mono (hu : 0 < u) (hn : 0 < n) :
    target a u (n+1) + margin u (n+1) ≤ target a u n - margin u n := by
  refine le_trans (add_le_add le_rfl (margin_mono hu hn)) ?_
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold target margin
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hn' hu.le]

theorem target_bounds (hu : 0 < u) (hn : 0 < n) :
    a+6*u ≤ target a u n ∧ target a u n + margin u n ≤ a+8*u := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold target
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  linarith only [div_le_self hu.le hn',margin_le hu hn]

theorem Good.width_pos (h : Good u R) (hn : 0 < n) : 0 < width R n :=
  Nat.mul_pos h.count (pow_pos hn _)

theorem Good.shrink (h : Good u R) (hn : 0 < n) :
    2 * Real.exp ((-(u^2/32)*R)*n) ≤ u*(1/2)^n := by
  rw [mul_comm _ (n:ℝ),Real.exp_nat_mul]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
  have he : Real.exp (-(u^2/32)*R) ≤ 1/2 := by linarith [h.fast,h.small]
  rw [pow_succ' _ m,pow_succ' (1/2:ℝ) m,←mul_assoc,←mul_assoc,show u*(1/2)=u/2 by ring]
  exact mul_le_mul h.fast (pow_le_pow_left₀ (Real.exp_pos _).le he _)
    (by positivity) (by linarith [h.pos])

theorem Good.error (h : Good u R) (hn : 0 < n) :
    tail (margin u n) 1 (width R n) ≤ u*(1/2)^n := by
  refine le_trans ?_ (h.shrink hn)
  unfold tail
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  unfold margin width
  have hu := h.pos
  have hR := h.count
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  field_simp
  nlinarith only [hn']

theorem stage_range (R n : ℕ) (u a : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    stage R n u a x ∈ Set.Icc (0:ℝ) 1 := test_range _ _ hx

theorem Good.stage_low (h : Good u R) (hn : 0 < n) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hl : x + margin u n ≤ target a u n) : stage R n u a x ≤ u*(1/2)^n := by
  have : Nonempty (Fin (width R n)) := Fin.pos_iff_nonempty.mp (h.width_pos hn)
  refine (low (Fin (width R n)) hx (margin_pos h.pos hn).le hl).trans ?_
  rw [Fintype.card_fin]
  exact h.error hn

theorem Good.stage_high (h : Good u R) (hn : 0 < n) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hl : target a u n + margin u n ≤ x) : 1 - stage R n u a x ≤ u*(1/2)^n := by
  have : Nonempty (Fin (width R n)) := Fin.pos_iff_nonempty.mp (h.width_pos hn)
  refine (high (Fin (width R n)) hx (margin_pos h.pos hn).le hl).trans ?_
  rw [Fintype.card_fin]
  exact h.error hn

end Trials
end Cubic169.Fejer

end
end

section

/-! Nested threshold polynomials with an exponentially small leakage below the
threshold and a uniform polynomial approximation independent of the final degree. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

namespace Trials

variable {u x a : ℝ} {R m n : ℕ}

def smooth (R n : ℕ) (u a x : ℝ) := ∏ k ∈ range n, stage R (k+1) u a x

theorem smooth_zero (R : ℕ) (u a x : ℝ) : smooth R 0 u a x = 1 := prod_range_zero _

theorem smooth_succ (R n : ℕ) (u a x : ℝ) :
    smooth R (n+1) u a x = smooth R n u a x * stage R (n+1) u a x :=
  prod_range_succ _ _

theorem smooth_range (R n : ℕ) (u a : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    smooth R n u a x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun _ _ => (stage_range _ _ _ _ hx).1,
    prod_le_one₀ (fun _ _ => (stage_range _ _ _ _ hx).1) fun _ _ => (stage_range _ _ _ _ hx).2⟩

theorem smooth_le_stage (R : ℕ) (hn : 0 < n) (u a : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    smooth R n u a x ≤ stage R n u a x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [smooth_succ]
  exact mul_le_of_le_one_left (stage_range _ _ _ _ hx).1 (smooth_range _ _ _ _ hx).2

theorem Good.low_err (h : Good u R) (hn : 0 < n) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hl : x ≤ a+5*u) :
    smooth R n u a x ≤ 2*Real.exp (-(u^2/2)*R*(n:ℝ)^6) := by
  have : Nonempty (Fin (width R n)) := Fin.pos_iff_nonempty.mp (h.width_pos hn)
  have he : x+u ≤ target a u n := le_trans (by linarith) (target_bounds h.pos hn).1
  refine (smooth_le_stage R hn u a hx).trans ((low (Fin (width R n)) hx h.pos.le he).trans ?_)
  rw [Fintype.card_fin,tail,width,Nat.cast_mul,Nat.cast_pow,mul_one,mul_assoc]

theorem Good.high_err (h : Good u R) (n : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hl : a+8*u ≤ x) : 1 - smooth R n u a x ≤ u*(1-(1/2)^n) := by
  induction n with
  | zero => simp [smooth_zero]
  | succ n ih =>
    have he := h.stage_high (Nat.succ_pos n) hx ((target_bounds h.pos (Nat.succ_pos n)).2.trans hl)
    have hs := mul_le_of_le_one_left (sub_nonneg.mpr (stage_range R (n+1) u a hx).2)
      (smooth_range R n u a hx).2
    rw [smooth_succ]
    rw [pow_succ] at he ⊢
    linarith only [he,ih,hs]

theorem Good.high_success (h : Good u R) (n : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hl : a+8*u ≤ x) : 1-u ≤ smooth R n u a x := by
  have he := h.high_err n hx hl
  linarith only [he,mul_nonneg h.pos.le (show 0 ≤ (1/2:ℝ)^n by positivity)]

theorem Good.one_step (h : Good u R) (hn : 0 < n) (hx : x ∈ Set.Icc (0:ℝ) 1) (a : ℝ) :
    0 ≤ smooth R n u a x - smooth R (n+1) u a x ∧
    smooth R n u a x - smooth R (n+1) u a x ≤ u*(1/2)^n := by
  rw [smooth_succ,←mul_one_sub]
  have hw := smooth_range R n u a hx
  have hv := stage_range R (n+1) u a hx
  refine ⟨mul_nonneg hw.1 (sub_nonneg.mpr hv.2),?_⟩
  by_cases he : x + margin u n ≤ target a u n
  · exact (mul_le_of_le_one_right hw.1 (sub_le_self _ hv.1)).trans
      ((smooth_le_stage R hn u a hx).trans (h.stage_low hn hx he))
  have hh := h.stage_high (Nat.succ_pos n) hx
    ((target_mono (a := a) h.pos hn).trans (by linarith))
  refine (mul_le_of_le_one_left (sub_nonneg.mpr hv.2) hw.2).trans (hh.trans ?_)
  rw [pow_succ,←mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg h.pos.le (by positivity)) (by norm_num)

theorem Good.truncate (h : Good u R) (hm : 0 < m) (hmn : m ≤ n)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (a : ℝ) :
    |smooth R m u a x - smooth R n u a x| ≤ 2*u*(1/2)^m := by
  have hr : 0 ≤ smooth R m u a x - smooth R n u a x ∧
      smooth R m u a x - smooth R n u a x ≤ 2*u*((1/2)^m-(1/2)^n) := by
    induction n,hmn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      obtain ⟨hl,hu⟩ := h.one_step (hm.trans_le hn) hx a
      rw [pow_succ]
      constructor <;> linarith
  rw [abs_of_nonneg hr.1]
  exact hr.2.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
    (mul_nonneg (by norm_num) h.pos.le))

end Trials
end Cubic169.Fejer

end
end

section

/-! Giving priority to the largest successful test. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

namespace Trials

variable {x y x' y' : ℝ}

theorem abs_mul_diff (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y' ∈ Set.Icc (0:ℝ) 1) :
    |x*y - x'*y'| ≤ |x-x'| + |y-y'| := by
  rw [show x*y - x'*y' = (x-x')*y' + x*(y-y') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg hy.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy.2)
    (mul_le_of_le_one_left (abs_nonneg _) hx.2)

theorem prod_rangeI {I : Type} {b : I → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) (s : Finset I) :
    ∏ i ∈ s, b i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun i _ => (hb i).1,
    prod_le_one₀ (fun i _ => (hb i).1) fun i _ => (hb i).2⟩

theorem prod_diff {I : Type} {b c : I → ℝ} {r : ℝ}
    (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i, |b i-c i| ≤ r) (s : Finset I) :
    |(∏ i ∈ s, b i) - ∏ i ∈ s, c i| ≤ s.card*r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one, add_mul,one_mul,add_comm (_*r)]
    exact (abs_mul_diff (hb a) (prod_rangeI hc s)).trans (add_le_add (he a) ih)

variable {s : Finset ℕ} {i j : ℕ} {b c v : ℕ → ℝ} {r : ℝ}

def piece (s : Finset ℕ) (b : ℕ → ℝ) (i : ℕ) :=
  b i * ∏ j ∈ s with i < j, (1-b j)

theorem flip_range {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 1-x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

theorem piece_bounds (s : Finset ℕ) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    0 ≤ piece s b i ∧ piece s b i ≤ b i := by
  have hr := prod_rangeI (fun i => flip_range (hb i)) (s.filter (i < ·))
  exact ⟨mul_nonneg (hb i).1 hr.1,mul_le_of_le_one_right (hb i).1 hr.2⟩

theorem piece_diff (s : Finset ℕ) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r)
    (he : ∀ i, |b i-c i| ≤ r) (i : ℕ) :
    |piece s b i - piece s c i| ≤ (s.card + 1:ℝ)*r := by
  let t := s.filter (i < ·)
  have he' (j : ℕ) : |(1-b j)-(1-c j)| ≤ r := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact he j
  have ht := prod_diff (fun j => flip_range (hb j)) (fun j => flip_range (hc j)) he' t
  rw [add_mul,one_mul,add_comm]
  exact (abs_mul_diff (hb i) (prod_rangeI (fun j => flip_range (hc j)) t)).trans
    (add_le_add (he i) (ht.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_le _ _)) hr)))

theorem piece_sum_insert (v b : ℕ → ℝ) (hj : ∀ i ∈ s, i < j) :
    (∑ i ∈ insert j s, v i * piece (insert j s) b i) =
    v j * b j + (1-b j)*(∑ i ∈ s, v i * piece s b i) := by
  have hne : j ∉ s := fun h => lt_irrefl _ (hj _ h)
  have he : {i ∈ insert j s | j < i} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    rcases mem_insert.mp h with rfl | hs
    · exact lt_irrefl _ h'
    exact not_lt.mpr (hj _ hs).le h'
  rw [sum_insert hne,show piece (insert j s) b j = b j by rw [piece,he,prod_empty,mul_one],mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [piece,piece,filter_insert,ite_eq_left (hj _ hi),prod_insert
    (show j ∉ {k ∈ s | i < k} from fun h => hne (mem_filter.mp h).1)]
  ring

theorem piece_total (s : Finset ℕ) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :
    ∑ i ∈ s, piece s b i ≤ 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s hj ih =>
    have hh := piece_sum_insert (fun _ => 1) b hj
    simp only [one_mul] at hh
    rw [hh]
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr (hb j).2) ih]

theorem piece_gain (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ i, 0 ≤ v i) (hm : Monotone v) (hi : i ∈ s) :
    v i*b i ≤ ∑ j ∈ s, v j * piece s b j := by
  induction s using Finset.induction_on_max with
  | empty => simp at hi
  | insert j s hj ih =>
    rw [piece_sum_insert v b hj]
    rcases mem_insert.mp hi with h|h
    · subst j
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hb i).2) (sum_nonneg
        fun l _ => mul_nonneg (hv l) (piece_bounds s hb l).1))
    · have he := (mul_le_of_le_one_right (hv i) (hb i).2).trans (hm (hj _ h).le)
      linarith only [mul_le_mul_of_nonneg_right he (hb j).1,
        mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr (hb j).2)]

end Trials
end Cubic169.Fejer

end
end

section

/-! A partition subordinate to a finite ladder of positive levels. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

namespace Trials

variable {u x a h : ℝ} {i k R m n : ℕ}

def levels (u : ℝ) := Finset.Icc 1 ⌊1/u⌋₊

def height (u : ℝ) (i : ℕ) := (i:ℝ)*u

def band (R n : ℕ) (u x : ℝ) := piece (levels u) (fun j => smooth R n u (height u j) x)

theorem height_bounds (hu : 0 < u) (hi : i ∈ levels u) :
    u ≤ height u i ∧ height u i ≤ 1 := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  exact ⟨le_mul_of_one_le_left hu.le (by exact_mod_cast hl), (le_div_iff₀ hu).mp
    ((Nat.cast_le.mpr hr).trans (Nat.floor_le (by positivity)))⟩

theorem level_exists (hu : 0 < u) (hh : h ≤ 1) (hh' : 10*u < h) :
    ∃ i ∈ levels u, h-10*u ≤ height u i ∧ height u i ≤ h-9*u := by
  let i := ⌊(h-9*u)/u⌋₊
  have hq : 1 ≤ (h-9*u)/u := (le_div_iff₀ hu).mpr (by linarith)
  have hlo : 1 ≤ i := Nat.le_floor (by norm_num; exact hq)
  have hhi : i ≤ ⌊1/u⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hu.le)
  refine ⟨i,mem_Icc.mpr ⟨hlo,hhi⟩,?_,(le_div_iff₀ hu).mp (Nat.floor_le (by linarith))⟩
  have hl : h-9*u < (i+1:ℝ)*u := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one _)
  unfold height
  linarith

theorem band_bounds (R n : ℕ) (u : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    0 ≤ band R n u x i ∧ band R n u x i ≤ smooth R n u (height u i) x :=
  piece_bounds _ (fun _ => smooth_range _ _ _ _ hx) _

theorem band_range (R n : ℕ) (u : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    band R n u x i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(band_bounds _ _ _ hx i).1,(band_bounds _ _ _ hx i).2.trans (smooth_range _ _ _ _ hx).2⟩

theorem band_total (R n : ℕ) (u : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∑ i ∈ levels u, band R n u x i ≤ 1 :=
  piece_total _ (fun _ => smooth_range _ _ _ _ hx)

theorem Good.band_truncate (w : Good u R) (hm : 0 < m) (hmn : m ≤ n)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    |band R m u x i - band R n u x i| ≤ ((levels u).card + 1:ℝ)*(2*u*(1/2)^m) :=
  piece_diff _ (fun i => smooth_range _ _ _ _ hx) (fun i => smooth_range _ _ _ _ hx)
    (by have := w.pos; positivity) (fun _ => w.truncate hm hmn hx _) i

theorem Good.band_low (w : Good u R) (hn : 0 < n) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ha : |x-h| ≤ u) (hl : h ≤ height u i+4*u) :
    band R n u x i ≤ 2*Real.exp (-(u^2/2)*R*(n:ℝ)^6) :=
  (band_bounds _ _ _ hx i).2.trans (w.low_err hn hx (by linarith [(abs_le.mp ha).2]))

theorem Good.band_gain (w : Good u R) (n : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ha : |x-h| ≤ u) (hh : h ≤ 1) :
    h - 11*u ≤ ∑ i ∈ levels u, height u i * band R n u x i := by
  have hpos := w.pos
  have hv (j : ℕ) : 0 ≤ height u j := mul_nonneg (Nat.cast_nonneg j) hpos.le
  by_cases hl : 10*u < h
  · obtain ⟨i,hi,hlo,hhi⟩ := level_exists hpos hh hl
    have hm : Monotone (height u) := fun j k hjk =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hpos.le
    refine le_trans ?_ (piece_gain
      (b := fun i => smooth R n u (height u i) x)
      (fun _ => smooth_range _ _ _ _ hx) hv hm hi)
    have hs := w.high_success n hx
      (show height u i + 8*u ≤ x by linarith only [hhi,(abs_le.mp ha).1])
    exact le_trans (by linarith only [hlo,
      mul_le_of_le_one_left hpos.le (height_bounds hpos hi).2])
      (mul_le_mul_of_nonneg_left hs (hv i))
  exact le_trans (by linarith) (sum_nonneg fun j _ =>
    mul_nonneg (hv j) (band_bounds _ _ _ hx j).1)

def pad (k : ℕ) (x : ℝ) := ∑ j ∈ range k, (1-x)^j

theorem pad_bounds (k : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ pad k x ∧ pad k x ≤ k := by
  have hp := flip_range hx
  refine ⟨sum_nonneg fun i _ => pow_nonneg hp.1 _,?_⟩
  refine (sum_le_sum (s := range k) fun i _ => pow_le_one₀ hp.1 hp.2 (n := i)).trans ?_
  simp

theorem pad_identity (k : ℕ) (x : ℝ) : x * pad k x = 1 - (1-x)^k := by
  induction k with
  | zero => simp [pad]
  | succ k ih =>
    rw [show pad (k+1) x = pad k x + (1-x)^k from sum_range_succ _ _,mul_add,ih,pow_succ]
    ring

theorem pad_range (k : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) : x * pad k x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 (pad_bounds k hx).1,by
    rw [pad_identity]; exact sub_le_self _ (pow_nonneg (flip_range hx).1 _)⟩

theorem pad_exists (hu : 0 < u) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ ∀ x ∈ Set.Icc a 1, 1-u ≤ x * pad k x := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hu (show 1-a < 1 by linarith)
  refine ⟨k+1,Nat.succ_pos _,fun x hx => ?_⟩
  rw [pad_identity]
  apply sub_le_sub_left
  exact ((pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (sub_le_sub_left hx.1 _) _).trans
    (pow_le_pow_of_le_one (sub_nonneg.mpr ha') (by linarith) (Nat.le_succ k))).trans hk.le

end Trials
end Cubic169.Fejer

end
end

section

/-! A degree bound simultaneously controls support and the logarithm of the Fourier norm. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Edge
open scoped ComplexConjugate

variable {M N : ℕ} [NeZero N] {R B C : ℝ} {F : Freq N → ℂ}

theorem Tame.comp_conj (h : Tame M R B F) :
    Tame M R B (fun ξ => conj (F ξ)) := by
  refine ⟨(anorm_conj F).le.trans h.mass,?_⟩
  intro x hx
  rw [synth_conj] at hx
  have hh := h.loc (-x) (fun he => hx (by rw [he,map_zero]))
  simpa only [neg_neg] using hh.neg

theorem Tame.real (h : Tame M R B F) : Tame M R B (fun ξ => ((F ξ).re:ℂ)) := by
  have he : (fun ξ => ((F ξ).re:ℂ)) =
      ((2:ℂ)⁻¹) • (F + (fun ξ => conj (F ξ))) := by
    funext ξ
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    apply Complex.ext <;> norm_num
    ring
  rw [he]
  refine ((h.add h.comp_conj).scale _).mono le_rfl ?_
  rw [norm_inv,Complex.norm_ofNat]
  linarith

theorem Tame.imag (h : Tame M R B F) : Tame M R B (fun ξ => ((F ξ).im:ℂ)) := by
  have he : (fun ξ => ((F ξ).im:ℂ)) =
      (fun ξ => (((-Complex.I • F) ξ).re:ℂ)) := by
    funext ξ
    simp [Complex.mul_re]
  rw [he]
  have hr := (h.scale (-Complex.I)).real
  rwa [Cubic169.metric_neg,Complex.norm_I,one_mul] at hr

def TameReal (M : ℕ) (R B : ℝ) (f : Freq N → ℝ) : Prop :=
  Tame M (B*R) (Real.exp B) (fun ξ => (f ξ : ℂ))

variable {f g : Freq N → ℝ}

theorem TameReal.tame (h : TameReal M R B f) :
    Tame M (B*R) (Real.exp B) (fun ξ => (f ξ:ℂ)) := h

theorem TameReal.mono (h : TameReal M R B f) (hR : 0 ≤ R) (hc : B ≤ C) :
    TameReal M R C f :=
  h.tame.mono (mul_le_mul_of_nonneg_right hc hR) (Real.exp_le_exp.mpr hc)

theorem TameReal.cst (M : ℕ) (hR : 0 ≤ R) (hB : 0 ≤ B) (x : ℝ) (hx : |x| ≤ Real.exp B) :
    TameReal M R B (fun _ : Freq N => x) := by
  have he := Tame.one (M := M) (N := N)
  have hc := (he.scale (x:ℂ)).mono (C := Real.exp B) (mul_nonneg hB hR)
  simp only [Complex.norm_real,Real.norm_eq_abs,mul_one] at hc
  exact (by simpa only [TameReal,Pi.smul_def,Pi.one_def,smul_eq_mul,mul_one] using hc hx)

theorem TameReal.zero : TameReal M R B (fun _ : Freq N => 0) := by
  unfold TameReal
  simp only [Complex.ofReal_zero]
  exact (Tame.zero (M := M) (R := B*R) (N := N)).mono le_rfl (Real.exp_pos _).le

theorem TameReal.one : TameReal M R 0 (fun _ : Freq N => 1) := by
  simpa only [TameReal,zero_mul,Real.exp_zero,Complex.ofReal_one,Pi.one_def] using
    (Tame.one (M := M) (N := N))

theorem TameReal.mul (h : TameReal M R B f) (h' : TameReal M R C g) :
    TameReal M R (B+C) (fun ξ => f ξ * g ξ) := by
  simp only [TameReal,add_mul,Real.exp_add,Complex.ofReal_mul]
  exact h.tame.mul h'.tame

theorem TameReal.neg (h : TameReal M R B f) : TameReal M R B (fun ξ => -f ξ) := by
  have ho : ‖(1:ℂ)‖ = 1 := by simp
  simpa only [TameReal,Complex.ofReal_neg,Cubic169.metric_neg,ho,one_mul,Pi.smul_def,smul_eq_mul,
    neg_mul] using h.tame.scale (-1)

theorem TameReal.add (h : TameReal M R B f) (h' : TameReal M R B g) (hR : 0 ≤ R) :
    TameReal M R (B+1) (fun ξ => f ξ + g ξ) := by
  simp only [TameReal,Complex.ofReal_add]
  refine (h.tame.add h'.tame).mono (by linarith) ?_
  rw [Real.exp_add,←mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le

theorem TameReal.flip (h : TameReal M R B f) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    TameReal M R (B+1) (fun ξ => 1 - f ξ) := by
  simpa only [sub_eq_add_neg] using (TameReal.one.mono hR hB).add h.neg hR

theorem TameReal.prod {I : Type} (s : Finset I) {f : I → Freq N → ℝ}
    (h : ∀ i ∈ s, TameReal M R B (f i)) :
    TameReal M R (s.card*B) (fun ξ => ∏ i ∈ s, f i ξ) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,card_empty,Nat.cast_zero,zero_mul]; exact TameReal.one
  | insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,
      one_mul,add_comm (_*B) B]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem TameReal.pow (h : TameReal M R B f) (n : ℕ) :
    TameReal M R (n*B) (fun ξ => f ξ ^ n) := by
  simpa only [prod_const,card_range] using
    (TameReal.prod (range n) (f := fun _ => f) (fun _ _ => h))

theorem TameReal.sum {I : Type} (s : Finset I) {f : I → Freq N → ℝ}
    (h : ∀ i ∈ s, TameReal M R B (f i)) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hs : s.card ≤ Real.exp C) :
    TameReal M R (B+C) (fun ξ => ∑ i ∈ s, f i ξ) := by
  have he : (fun ξ => ((∑ i ∈ s, f i ξ) : ℂ)) =
      ∑ i ∈ s, (fun ξ => (f i ξ : ℂ)) := by
    funext ξ
    rw [Finset.sum_apply]
  unfold TameReal
  simp only [Complex.ofReal_sum]
  rw [he]
  refine (Tame.sum (c := fun _ => Real.exp B) s (fun i hi => (h i hi).tame)).mono
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hR) ?_
  rw [sum_const,nsmul_eq_mul,add_comm,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

end Cubic169.Fejer

end
end

section

/-! Exact support and Fourier-norm bounds for the smooth layer polynomials. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Edge Trials

variable {M N : ℕ} [NeZero N] {r B : ℝ} {f : Freq N → ℝ}

theorem TameReal.coin (h : TameReal M r B f) (hr : 0 ≤ r) (hB : 0 ≤ B) (b : Bool) :
    TameReal M r (B+1) (fun ξ => Trials.coin (f ξ) b) := by
  cases b
  · exact h.flip hr hB
  · exact h.mono hr (le_add_of_nonneg_right zero_le_one)

theorem TameReal.test (h : TameReal M r B f) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (I : Type) [Fintype I] (a : ℝ) :
    TameReal M r (Fintype.card I * (B+2)) (fun ξ => Trials.test I a (f ξ)) := by
  let p (v : I → Bool) (ξ : Freq N) :=
    if (Fintype.card I:ℝ)*a ≤ ∑ i, bit (v i) then ∏ i, Trials.coin (f ξ) (v i) else 0
  have hp (v : I → Bool) : TameReal M r (Fintype.card I * (B+1)) (p v) := by
    unfold p
    split
    · simpa only [card_univ] using TameReal.prod univ (f := fun i ξ => Trials.coin (f ξ) (v i))
        (fun _ _ => h.coin hr hB _)
    exact TameReal.zero
  have ht : ((univ : Finset (I → Bool)).card : ℝ) ≤ Real.exp (Fintype.card I) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
      show (Fintype.card I:ℝ) = Fintype.card I * (1:ℝ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  have hv := TameReal.sum univ (fun v _ => hp v) hr (Nat.cast_nonneg _) ht
  rwa [show Fintype.card I * (B+1) + Fintype.card I = Fintype.card I * (B+2) by ring] at hv

theorem TameReal.smooth (h : TameReal M r B f) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (R n : ℕ) (u a : ℝ) :
    TameReal M r ((R:ℝ)*(B+2)*(n:ℝ)^7) (fun ξ => Trials.smooth R n u a (f ξ)) := by
  have he (j : ℕ) (hj : j ∈ range n) : TameReal M r ((R:ℝ)*(B+2)*(n:ℝ)^6)
      (fun ξ => stage R (j+1) u a (f ξ)) := by
    have hx := h.test hr hB (Fin (Trials.width R (j+1))) (target a u (j+1))
    rw [Fintype.card_fin,Trials.width,Nat.cast_mul,Nat.cast_pow,mul_right_comm] at hx
    exact hx.mono hr (by gcongr; exact mem_range.mp hj)
  have hv := TameReal.prod (range n) (fun j hj => he j hj)
  rwa [card_range,show (n:ℝ)*(R*(B+2)*(n:ℝ)^6) = (R:ℝ)*(B+2)*(n:ℝ)^7 by ring] at hv

def bandCost (R n : ℕ) (u B : ℝ) :=
  ((levels u).card + 1 : ℝ) * ((R:ℝ)*(B+2)*(n:ℝ)^7+1)

theorem TameReal.band (h : TameReal M r B f) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (R n : ℕ) (u : ℝ) (i : ℕ) :
    TameReal M r (bandCost R n u B) (fun ξ => Trials.band R n u (f ξ) i) := by
  let s := (levels u).filter (i < ·)
  let D := (R:ℝ)*(B+2)*(n:ℝ)^7
  have hD : 0 ≤ D := by unfold D; positivity
  have hb (j : ℕ) := h.smooth hr hB R n u (height u j)
  have ha := TameReal.prod s (fun j _ => (hb j).flip hr hD)
  apply ((hb i).mul ha).mono hr
  change D + (s.card:ℝ)*(D+1) ≤ ((levels u).card+1:ℝ)*(D+1)
  rw [add_mul,one_mul,add_comm (_*_) (D+1)]
  exact add_le_add (le_add_of_nonneg_right zero_le_one)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity))

theorem TameReal.pad (h : TameReal M r B f) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (k : ℕ) : TameReal M r ((k:ℝ)*(B+2)) (fun ξ => Trials.pad k (f ξ)) := by
  have he (j) (hj : j ∈ range k) : TameReal M r ((k:ℝ)*(B+1)) (fun ξ => (1 - f ξ)^j) :=
    ((h.flip hr hB).pow j).mono hr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj).le) (by positivity))
  have hs : ((range k).card:ℝ) ≤ Real.exp (k:ℝ) := by
    rw [card_range]; linarith [Real.add_one_le_exp (k:ℝ)]
  have hv := TameReal.sum _ he hr (Nat.cast_nonneg k) hs
  rwa [show (k:ℝ)*(B+1)+k = (k:ℝ)*(B+2) by ring] at hv

end Cubic169.Fejer

end
end

section

/-! Uniform finite-dimensional approximation. The degree bound is uniform in
the number of labels and in the quotient group on which the multipliers act. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Edge

namespace Approx

abbrev Data := ℝ × Cycle.Vec
abbrev Point := ↥(Metric.closedBall (0:Data) 2)

structure Input {N : ℕ} [NeZero N] (r : ℝ) (v : Freq N → Point) : Prop where
  nonneg : 0 ≤ r
  first : Tame 1 r 1 (fun ξ => ((v ξ).val.1 : ℂ))
  rest : ∀ i, Tame 1 r 2 (fun ξ => (v ξ).val.2 i)

def Usable (f : C(Point,ℝ)) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ} [NeZero N] {r : ℝ} (v : Freq N → Point), Input r v →
    TameReal 1 r B (fun ξ => f (v ξ))

lemma usable_sum {f g : C(Point,ℝ)} (h : Usable f) (k : Usable g) : Usable (f+g) := by
  obtain ⟨B,hB,hf⟩ := h
  obtain ⟨C,hC,hg⟩ := k
  exact ⟨max B C + 1,by positivity,fun v hv =>
    ((hf v hv).mono hv.nonneg (le_max_left _ _)).add
      ((hg v hv).mono hv.nonneg (le_max_right _ _)) hv.nonneg⟩

def algebra : Subalgebra ℝ C(Point,ℝ) := by
  refine { carrier := {f | Usable f}, add_mem' := fun {_ _} h k => usable_sum h k, mul_mem' := ?_, algebraMap_mem' := ?_ }
  · rintro f g ⟨B,hB,hf⟩ ⟨C,hC,hg⟩
    exact ⟨B+C,add_nonneg hB hC,fun v hv => (hf v hv).mul (hg v hv)⟩
  · intro x
    refine ⟨|x|,abs_nonneg _,fun v hv => ?_⟩
    exact TameReal.cst 1 hv.nonneg (abs_nonneg x) x (by linarith [Real.add_one_le_exp |x|])

def first : C(Point,ℝ) := ⟨fun v => v.val.1,by fun_prop⟩

def second (i : Fin 7) : C(Point,ℝ) := ⟨fun v => (v.val.2 i).re,by fun_prop⟩

def third (i : Fin 7) : C(Point,ℝ) := ⟨fun v => (v.val.2 i).im,by fun_prop⟩

theorem first_mem : first ∈ algebra := by
  refine ⟨1,zero_le_one,fun v hv => ?_⟩
  exact hv.first.mono (by simp) (Real.one_le_exp zero_le_one)

theorem second_mem (i : Fin 7) : second i ∈ algebra := by
  refine ⟨1,zero_le_one,fun v hv => ?_⟩
  exact (hv.rest i).real.mono (by simp) (by linarith [Real.add_one_le_exp 1])

theorem third_mem (i : Fin 7) : third i ∈ algebra := by
  refine ⟨1,zero_le_one,fun v hv => ?_⟩
  exact (hv.rest i).imag.mono (by simp) (by linarith [Real.add_one_le_exp 1])

theorem separates : algebra.SeparatesPoints := by
  intro x y h
  by_contra hc
  have he (f : C(Point,ℝ)) (hf : f ∈ algebra) : f x = f y :=
    by_contra fun hn => hc ⟨f,⟨f,hf,rfl⟩,hn⟩
  apply h
  apply Subtype.ext
  refine Prod.ext (he first first_mem) ?_
  funext i
  exact Complex.ext (he _ (second_mem i)) (he _ (third_mem i))

theorem uniform {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) {f : Point → ℝ} (hf : Continuous f)
    (hr : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ} [NeZero N] {r : ℝ} (v : Freq N → Point), Input r v →
    ∃ p : Freq N → ℝ, TameReal 1 r B p ∧
      ∀ ξ, p ξ ∈ Set.Icc (0:ℝ) 1 ∧ |p ξ-f (v ξ)| ≤ u := by
  let F (x : Point) := (1-u/2)*f x + u/4
  have hF : Continuous F := by unfold F; fun_prop
  have : CompactSpace Point := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    algebra separates F hF (u/4) (by positivity)
  obtain ⟨B,hB,hw⟩ := (show Usable g.val from g.property)
  refine ⟨B,hB,fun v hv => ⟨fun ξ => g.val (v ξ),hw v hv,fun ξ => ?_⟩⟩
  dsimp only
  generalize v ξ = x
  have hl := hg x
  rw [Real.norm_eq_abs,abs_lt] at hl
  unfold F at hl
  obtain ⟨hx,hx'⟩ := hr x
  have h₁ := mul_nonneg hu.le hx
  have h₂ := mul_le_of_le_one_right hu.le hx'
  have h₃ := mul_nonneg (show 0 ≤ 1-u/2 by linarith) hx
  have h₄ := mul_le_of_le_one_right (show 0 ≤ 1-u/2 by linarith) hx'
  rw [Set.mem_Icc,abs_le]
  constructor <;> constructor <;> linarith

end Approx
end Cubic169.Fejer

end
end

section

/-! A bounded-complexity real multiplier approximating every permitted cost. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Edge

namespace Approx

def localCost (i : Fin 3) (p : Cycle.Vec) : ℝ :=
  if i = 0 then 0 else if i = 1 then ‖p 0‖ else Cycle.cost p

theorem local_cont (i : Fin 3) : Continuous (localCost i) := by
  unfold localCost
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact continuous_const
  by_cases hj : i = 1
  · simp only [ite_eq_right hi,ite_eq_left hj]
    fun_prop
  simpa only [ite_eq_right hi,ite_eq_right hj] using Cycle.cost_cont

def targetCost (η : ℝ) (i : Fin 3) (v : Point) :=
  (1-5*η) * min 1 (max (2 * Real.sqrt v.val.1) (localCost i v.val.2))

theorem target_cont (η : ℝ) (i : Fin 3) : Continuous (targetCost η i) := by
  have hc := local_cont i
  unfold targetCost
  fun_prop

theorem target_range {η : ℝ} (hη : regular η) (i : Fin 3) (v : Point) :
    targetCost η i v ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨mul_nonneg (sub_nonneg.mpr hη.2.le) (le_min zero_le_one
    (le_max_of_le_left (by positivity))),
    (mul_le_of_le_one_left (le_min zero_le_one
      (le_max_of_le_left (by positivity))) (by linarith [hη.1])).trans (min_le_left _ _)⟩

variable {L : Type} [Fintype L] {N : ℕ} [NeZero N]

theorem represent [Nonempty L] {c : (L → ℂ) → ℝ} (hc : Shape c) :
    ∃ (i : Fin 3) (f : Fin 7 → L), ∀ b : L → ℂ,
      c b = max (Cell.rms b) (localCost i (Budget.along f b)) := by
  rcases hc with ⟨a,rfl⟩ | ⟨f,rfl⟩ | rfl
  · exact ⟨1,fun _ => a,fun _ => rfl⟩
  · exact ⟨2,f,fun _ => rfl⟩
  obtain ⟨a⟩ := ‹Nonempty L›
  exact ⟨0,fun _ => a,fun b => (max_eq_left (Real.sqrt_nonneg _)).symm⟩

def energy (b : L → ℂ) := Cell.rms b ^ 2 / 4

theorem energy_range {b : L → ℂ} (hb : ∀ i, ‖b i‖ ≤ 2) :
    energy b ∈ Set.Icc (0:ℝ) 1 := by
  have hl := expect_nonneg (s := univ) (fun j _ => sq_nonneg ‖b j‖)
  have hu : (𝔼 j, ‖b j‖^2) ≤ 4 := by
    rcases (univ : Finset L).eq_empty_or_nonempty with he|he
    · simp [he]
    apply expect_le he
    intro j _
    nlinarith only [hb j,norm_nonneg (b j)]
  rw [energy,Cell.rms,Real.sq_sqrt hl]
  exact ⟨by positivity,by linarith⟩

theorem root_energy (b : L → ℂ) : 2 * Real.sqrt (energy b) = Cell.rms b := by
  have hn : 0 ≤ Cell.rms b := Real.sqrt_nonneg _
  rw [energy,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hn,
    show Real.sqrt 4 = 2 by norm_num]
  ring

def datum (f : Fin 7 → L) (b : L → ℂ) (hb : ∀ i, ‖b i‖ ≤ 2) : Point := by
  refine ⟨(energy b,Budget.along f b),?_⟩
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  apply max_le
  · rw [Real.norm_eq_abs,abs_of_nonneg (energy_range hb).1]
    exact (energy_range hb).2.trans (by norm_num)
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr fun j => hb _

variable {u η : ℝ}

theorem uniform_cost (hη : regular η) (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : Type} [Fintype L] [Nonempty L] {c : (L → ℂ) → ℝ},
      Shape c → ∀ {N : ℕ} [NeZero N] {r : ℝ}, 0 ≤ r → ∀ b : Freq N → L → ℂ,
      (∀ ξ i, ‖b ξ i‖ ≤ 2) → Tame 1 r 1 (fun ξ => (energy (b ξ):ℂ)) →
      (∀ i, Tame 1 r 2 (fun ξ => b ξ i)) →
      ∃ p : Freq N → ℝ, TameReal 1 r C p ∧
        ∀ ξ, p ξ ∈ Set.Icc (0:ℝ) 1 ∧ |p ξ-(1-5*η)*min 1 (c (b ξ))| ≤ u := by
  choose B hB h using fun i => uniform hu hu' (target_cont η i) (target_range hη i)
  refine ⟨∑ i, B i,sum_nonneg (fun i _ => hB i),?_⟩
  intro L _ _ c hc N _ r hr b hb hx hv
  obtain ⟨i,f,hf⟩ := represent hc
  let v (ξ : Freq N) := datum f (b ξ) (hb ξ)
  have hv' : Input r v := ⟨hr,hx,fun j => hv (f j)⟩
  obtain ⟨p,hp,he⟩ := h i v hv'
  refine ⟨p,hp.mono hr (single_le_sum (fun j _ => hB j) (mem_univ i)),fun ξ => ?_⟩
  rw [hf]
  have heq : targetCost η i (v ξ) =
      (1-5*η)*min 1 (max (Cell.rms (b ξ)) (localCost i (Budget.along f (b ξ)))) := by
    simp only [targetCost,v,datum,root_energy]
  rw [←heq]
  exact he ξ

end Approx
end Cubic169.Fejer

end
end

section

/-! The arithmetic inputs to the finite-dimensional approximation. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Edge
open scoped ComplexConjugate

variable {M N : ℕ} [NeZero N] {r B t η : ℝ} {F : Freq N → ℂ}

theorem Tame.pointwise (h : Tame M r B F) (ξ : Freq N) : ‖F ξ‖ ≤ B := by
  rw [←wave_synth F ξ,wave]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,AddChar.norm_apply,mul_one]
  exact h.mass

theorem Tame.expect {I : Type} [Fintype I] [Nonempty I] {f : I → Freq N → ℂ}
    (h : ∀ i, Tame M r B (f i)) : Tame M r B (fun ξ => 𝔼 i, f i ξ) := by
  have he : (fun ξ => 𝔼 i, f i ξ) = ((Fintype.card I:ℂ)⁻¹) • ∑ i, f i := by
    funext ξ
    rw [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,expect_eq_sum_div_card,card_univ,div_eq_mul_inv,
      mul_comm]
  rw [he]
  refine ((Tame.sum (c := fun _ => B) univ (fun i _ => h i)).scale _).mono le_rfl ?_
  rw [sum_const,card_univ,nsmul_eq_mul,norm_inv,Complex.norm_natCast]
  have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [inv_mul_cancel_left₀ hp.ne']

variable {L : Type} [Fintype L] [Nonempty L]

theorem Tame.energy {b : Freq N → L → ℂ} (hb : ∀ i, Tame M r 2 (fun ξ => b ξ i)) :
    Tame M (2*r) 1 (fun ξ => (Approx.energy (b ξ):ℂ)) := by
  let f (i : L) (ξ : Freq N) := b ξ i * conj (b ξ i)
  have he : (fun ξ => (Approx.energy (b ξ):ℂ)) =
      (4:ℂ)⁻¹ • (fun ξ => 𝔼 i, f i ξ) := by
    funext ξ
    rw [Approx.energy,Cell.rms,Real.sq_sqrt (expect_nonneg fun i _ => sq_nonneg _)]
    simp only [expect_eq_sum_div_card,f,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Pi.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
      Complex.ofReal_pow,Complex.ofReal_ofNat]
    ring
  rw [he,two_mul]
  have hm (i : L) : Tame M (r+r) (2*2) (f i) := (hb i).mul (hb i).comp_conj
  exact ((Tame.expect hm).scale _).mono le_rfl (by norm_num)

omit [NeZero N] in
theorem tiny_one (v : Triple) (hv : ‖v‖ ≤ r) : tiny 1 r (reduce N v) := by
  refine ⟨v,rfl,hv,?_⟩
  rw [←map_zero (Residue.res 1),Residue.res_eq]
  simp [Supply.congruent]

variable [CommGroup L] [DecidableEq L] {q : Expo →* L}

omit [Nonempty L] in
theorem Root.adjusted_tame (h : Root t) (hη : regular η) (hq : Function.Surjective q)
    (z : Triple) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (i : L),
      Tame 1 ((T:ℝ)^(1-2*η)) 2
        (fun ξ : Freq N => Cell.adjusted z (poolLabel q) (pool3 t η T) ξ i) := by
  filter_upwards [h.packet_balanced hη hq (by norm_num : (0:ℝ)<1),h.packet_pos hη hq,
    h.pool_short hη z] with T hrat hp ht N hn i
  let U := pool3 t η T
  let a := Cell.ratio (poolLabel q) U i
  have ha : |a| ≤ 2 := by
    have hx : |a-1| < 1 := hrat i
    rw [abs_lt] at hx
    rw [abs_le]
    constructor <;> linarith
  let s := Cell.packet (poolLabel q) U i
  let u (v : Triple) := reduce N (prod v z)
  have hs : s.Nonempty := card_pos.mp (hp i)
  have hu (v) (hv : v ∈ s) : tiny 1 ((T:ℝ)^(1-2*η)) (u v) := by
    obtain ⟨g,hg,rfl⟩ := mem_pool3.mp (mem_filter.mp hv).1
    exact tiny_one _ (ht g hg)
  have hv := Tame.average hs hu (β := fun _ => 1) (fun _ _ => by simp)
  have he : (fun ξ : Freq N => Cell.adjusted z (poolLabel q) U ξ i) =
      (a:ℂ) • circle s u (fun _ => 1) := by
    funext ξ
    simp only [Cell.adjusted,Cell.coeff,a,u,s,circle,one_mul,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact (hv.scale _).mono le_rfl (by rwa [Complex.norm_real,Real.norm_eq_abs,mul_one])


structure PolynomialInput (r B u : ℝ) (b p f : Freq N → ℝ) : Prop where
  radius : 0 ≤ r
  budget : 0 ≤ B
  amplitude : Tame 1 r 1 (fun ξ => (b ξ:ℂ))
  bound : ∀ ξ, b ξ ∈ Set.Icc (0:ℝ) 1
  level : TameReal 1 r B p
  range : ∀ ξ, p ξ ∈ Set.Icc (0:ℝ) 1
  accuracy : ∀ ξ, |p ξ-f ξ| ≤ u

def discounted {L : Type} (η : ℝ) (c : (L → ℂ) → ℝ) (b : L → ℂ) :=
  (1-5*η)*min 1 (c b)

/-- The same degree bound works for every choice of the arithmetic modulus. -/
theorem Root.polynomial_input (h : Root t) (hη : regular η) {u : ℝ} (hu : 0 < u)
    (hu' : u ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L : Type} [CommGroup L] [Fintype L] [DecidableEq L]
      (q : Expo →* L), Function.Surjective q → ∀ z : Triple,
      ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] {c : (L → ℂ) → ℝ}, Shape c →
      let b := Cell.adjusted (N := N) z (poolLabel q) (pool3 t η T)
      ∃ p : Freq N → ℝ, PolynomialInput (2*(T:ℝ)^(1-2*η)) B u
        (fun ξ => Approx.energy (b ξ)) p (fun ξ => discounted η c (b ξ)) := by
  obtain ⟨B,hB,hpoly⟩ := Approx.uniform_cost hη hu hu'
  refine ⟨B,hB,?_⟩
  intro L _ _ _ q hq z
  filter_upwards [h.adjusted_tame hη hq z] with T ht N hn c hc
  let b := Cell.adjusted (N := N) z (poolLabel q) (pool3 t η T)
  have hx (ξ : Freq N) (i : L) : ‖b ξ i‖ ≤ 2 := (ht N i).pointwise ξ
  have hr : 0 ≤ (T:ℝ)^(1-2*η) := by positivity
  have hv := Tame.energy (b := b) (ht N)
  obtain ⟨p,hp,hp'⟩ := hpoly hc (by positivity) b hx hv
    (fun i => (ht N i).mono (by linarith) le_rfl)
  exact ⟨p,by positivity,hB,hv,fun ξ => Approx.energy_range (hx ξ),
    hp,fun ξ => (hp' ξ).1,fun ξ => (hp' ξ).2⟩

end Cubic169.Fejer

end
end
