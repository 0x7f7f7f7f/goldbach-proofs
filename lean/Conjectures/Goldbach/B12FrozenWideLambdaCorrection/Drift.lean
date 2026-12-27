import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Target

open Finset
noncomputable section
namespace FWL

def mass (n q a y : ℕ) : ℝ :=
  ∑ b ∈ range q, |err q b y| * hit n q (a * b)

/-- Freeze the cutoff on integer blocks of length J, rounding a upwards. -/
def upper (n a : ℕ) := (a / J n + 1) * J n

theorem upper_close {n : ℕ} (h : Good n) (a : ℕ) :
    a < upper n a ∧ upper n a ≤ a + J n := by
  unfold upper
  refine ⟨(Nat.div_lt_iff_lt_mul h.jpos).mp (Nat.lt_succ_self _),?_⟩
  rw [add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem drift_size {n x a : ℕ} (h : Good n) (hx : x ≤ n) (ha : B n < a) :
    ((x / a - x / upper n a : ℕ) : ℝ) ≤ (n:ℝ) / M n / a + 1 := by
  have hau := (upper_close h a).1.le
  have hau' : (upper n a:ℝ) ≤ (a:ℝ) + J n := by exact_mod_cast (upper_close h a).2
  have ha0 : 0 < (a:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ha
  have hu0 : 0 < (upper n a:ℝ) := ha0.trans_le (Nat.cast_le.mpr hau)
  have hM := h.m_pos
  have hj : ((upper n a:ℝ)-a) * M n ≤ (upper n a:ℝ) :=
    (mul_le_mul_of_nonneg_right (show (upper n a:ℝ)-a ≤ J n by linarith only [hau']) hM.le).trans
      (h.j_m.trans (Nat.cast_le.mpr (ha.le.trans hau)))
  have h1 : (x:ℝ) / a - (x:ℝ) / upper n a ≤ (n:ℝ) / M n / a := by
    field_simp
    have hh := (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) x)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) hu0.le)
    linarith only [hh]
  have h2 : ((x / a:ℕ):ℝ) ≤ (x:ℝ) / a := Nat.cast_div_le
  rw [Nat.cast_sub (Nat.div_le_div_left hau (by exact_mod_cast ha0 : 0 < a))]
  linarith only [h1,h2,div_floor x (upper n a)]

theorem err_gap {q y z : ℕ} (hz : z ≤ y) (b : ℕ) :
    |err q b y| ≤ |err q b z| +
      (∑ k ∈ (Ioc z y).filter (fun k => k % q = b), Mang k) + ((y-z:ℕ):ℝ) / q.totient := by
  have hp : (Icc 1 z) ∪ (Ioc z y) = Icc 1 y := by
    ext k; simp only [mem_union,mem_Icc,mem_Ioc]; omega
  have hd : Disjoint (Icc 1 z) (Ioc z y) := by
    rw [disjoint_left]; simp only [mem_Icc,mem_Ioc]; omega
  let t := ∑ k ∈ (Ioc z y).filter (fun k => k % q = b), Mang k
  let c := if b.Coprime q then ((y-z:ℕ):ℝ) / q.totient else 0
  have he : err q b y = err q b z + t - c := by
    unfold err t c
    rw [← hp, filter_union, sum_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd),
      Nat.cast_sub hz]
    split_ifs <;> ring
  have ht : 0 ≤ t := sum_nonneg fun k _ => ArithmeticFunction.vonMangoldt_nonneg
  have hc : |c| ≤ ((y-z:ℕ):ℝ) / q.totient := by
    unfold c
    split_ifs
    · exact (abs_of_nonneg (by positivity)).le
    · rw [abs_zero]; positivity
  rw [he]
  exact (abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (abs_of_nonneg ht).le)) hc)

theorem coarse_drift {n q y z : ℕ} (h : Good n) (hq : 0 < q) (hy : y ≤ n)
    (hz : z ≤ y) (a : ℕ) :
    mass n q a y ≤ mass n q a z + L n * (∑ k ∈ Ioc z y, hit n q (a * k)) +
      ((y-z:ℕ):ℝ) / q.totient * (∑ b ∈ range q, hit n q (a * b)) := by
  let t := fun b => ∑ k ∈ (Ioc z y).filter (fun k => k % q = b), Mang k
  have ht : ∑ b ∈ range q, t b * hit n q (a * b) ≤ L n * ∑ k ∈ Ioc z y, hit n q (a * k) := by
    unfold t
    simp only [sum_filter,sum_mul,ite_mul,zero_mul,mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun k hk => ?_
    rw [sum_ite_eq, if_pos (mem_range.mpr (Nat.mod_lt k hq)),hit_mod]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (h.mang ((mem_Ioc.mp hk).2.trans hy))) (hit_nonneg _ _ _)
  unfold mass
  refine le_trans ?_ (add_le_add (add_le_add le_rfl ht) le_rfl)
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (err_gap hz b) (hit_nonneg _ _ _)

theorem drift_point {n q x a : ℕ} (h : Good n) (hq : 0 < q) (hqn : q ≤ n)
    (hx : x ≤ n) (ha : B n < a) :
    mass n q a (x/a) ≤ mass n q a (x / upper n a) +
      3 * L n ^ 2 * ((n:ℝ) / M n * ((a.gcd q:ℝ) / a) + 2 * q) := by
  let y := x / a
  let z := x / upper n a
  let t : ℝ := ((y-z:ℕ):ℝ)
  have hT := h.nonneg
  have hg : (1:ℝ) ≤ a.gcd q := by exact_mod_cast Nat.gcd_pos_of_pos_right a hq
  have hgq : (a.gcd q:ℝ) ≤ q := Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.gcd_dvd_right a q))
  have hz : z ≤ y := Nat.div_le_div_left (upper_close h a).1.le (Nat.zero_lt_of_lt ha)
  have hp : t * a.gcd q + q ≤ (n:ℝ) / M n * ((a.gcd q:ℝ) / a) + 2 * q := by
    have ht := mul_le_mul_of_nonneg_right (drift_size h hx ha) (Nat.cast_nonneg (α:=ℝ) (a.gcd q))
    rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc] at ht
    unfold t z y
    linarith only [ht,hgq]
  have h1 : L n * (∑ k ∈ Ioc z y, hit n q (a * k)) ≤ L n ^ 2 * (t * a.gcd q + q) := by
    rw [sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hit_interval n a z hq).trans ?_) hT
    exact mul_le_mul_of_nonneg_right (h.divs q hqn) (by positivity)
  have h2 : t / q.totient * (∑ b ∈ range q, hit n q (a * b)) ≤
      2 * L n ^ 2 * (t * a.gcd q + q) := by
    have ht : 0 ≤ t := by unfold t; positivity
    refine (mul_le_mul_of_nonneg_left (hit_row n a hq) (by positivity : 0 ≤ t / q.totient)).trans ?_
    have hphi : ((q:ℝ) / q.totient) * q.divisors.card ≤ L n ^ 2 := by
      rw [sq]
      exact mul_le_mul (h.phi hq hqn) (h.divs q hqn) (by positivity) hT
    calc
      _ = ((q:ℝ) / q.totient * q.divisors.card) * (t * ((a.gcd q:ℝ) + 1)) := by ring
      _ ≤ L n ^ 2 * (t * (2 * (a.gcd q:ℝ))) :=
        mul_le_mul hphi (mul_le_mul_of_nonneg_left (by linarith only [hg]) ht) (by positivity)
          (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (L n)) (Nat.cast_nonneg (α:=ℝ) q)]
  refine (coarse_drift h hq ((Nat.div_le_self x a).trans hx) hz a).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add h1 h2).trans ?_)
  rw [← add_mul]
  exact (show L n ^ 2 + 2 * L n ^ 2 = 3 * L n ^ 2 by ring) ▸
    mul_le_mul_of_nonneg_left hp (by positivity)

end FWL
