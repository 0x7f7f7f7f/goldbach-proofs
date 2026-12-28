import Mathlib

/-!
# Subpower growth for the divisor sums dividing the squared radical

Let R(n) be the product of the distinct primes dividing n, and T(n) its
divisor sum. We count all positive n with T(n) ∣ R(n)^2 and n/R(n) ≤ X.
The constant in Oε(X^ε) depends only on ε. No quotient is fixed.

For T(n) = R(n)^2 and n ≤ X, this improves the exponent 1/6+o(1)
of Broughan, Delbourgo and Zhou, Theorem 2, J. Number Theory 137
(2014), 50–66, doi 10.1016/j.jnt.2013.10.011. The proposed list of
two solutions of De Koninck's equation remains a separate question.

Background and attribution

* OEIS A078615 and A338790, OEIS Foundation and contributors
  (entry text CC BY-SA 4.0 where applicable).
* Broughan, De Koninck, Kátai and Luca, J. Integer Sequences 15
  (2012), section 5, Theorem 6, obtained a subpower bound in ordinary
  size for primitive equality solutions. They already considered
  T(d) ∣ R(d)^2 on unitary divisors. The present bound requires no
  primitivity and includes all strict divisibility cases as well.
* T. Yamada, On a problem of De Koninck, arXiv:1906.10001v3, section 3,
  for the orientation of the prime divisor graph.
* An independent reader of our preliminary power estimate suggested
  comparing logarithms on exceptional components of bounded size.
  We treat arbitrary finite systems and general singular matrices here.

Main results in this file

* LogRecover.uniform gives an integer code for each solution of a system
  of geometric sums and monomials with bounded degrees.
* DivisorNetwork.Balanced.layers bounds the product of all primes
  outside a bounded number of slots.
* WeightedCatalogue.count bounds any collection of distinct records.
* DivisorNetwork.subpower combines these estimates.

All proofs use Mathlib only.
-/

/-!
A finite record for integral solutions of a class of near-monomial equations.
The bound is uniform in the fixed integer factors on the right.
-/

open Finset

namespace LogRecover

variable {ι : Type*} [Fintype ι]

def dual (a : ι → ℕ) (b : ι → ι → ℕ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun w j := (∑ i, w i * (b i j : ℝ)) - w j * (a j : ℝ)
  map_add' u v := by
    ext j
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    ring
  map_smul' r v := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum]
    ring

variable (a : ι → ℕ) (b : ι → ι → ℕ)

noncomputable def gap (d x : ι → ℕ) (i : ι) : ℝ :=
  Real.log (d i) + (∑ j, (b i j : ℝ) * Real.log (x j)) - (a i : ℝ) * Real.log (x i)

def Fits (d x : ι → ℕ) : Prop :=
  ∀ i, 1 ≤ d i ∧ 2 ≤ x i ∧ 0 < gap a b d x i ∧ gap a b d x i ≤ 2 / (x i : ℝ)

theorem transport (d x : ι → ℕ) (v : ι → ℝ) :
    ∑ i, v i * gap a b d x i =
      ∑ i, (v i * Real.log (d i) + dual a b v i * Real.log (x i)) := by
  simp only [gap, dual, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, mul_add,
    sub_mul, mul_sum, sum_mul, sum_sub_distrib, sum_add_distrib, mul_assoc]
  rw [sum_comm (f := fun i j => v i * ((b i j : ℝ) * Real.log (x j)))]
  ring

theorem kernel_abs (v : ι → ℝ) (hv : dual a b v = 0) (j : ι) :
    0 ≤ dual a b (fun i => |v i|) j := by
  have hj := congrFun hv j
  change (∑ i, v i * (b i j : ℝ)) - v j * (a j : ℝ) = 0 at hj
  refine sub_nonneg.mpr ?_
  calc
    _ = |v j * (a j : ℝ)| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (a j) : (0:ℝ) ≤ _)]
    _ = |∑ i, v i * (b i j : ℝ)| := by rw [sub_eq_zero.mp hj]
    _ ≤ ∑ i, |v i * (b i j : ℝ)| := abs_sum_le_sum_abs _ _
    _ = _ := sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (b i j) : (0:ℝ) ≤ _)]

theorem separated (w : ι → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i (m : ℕ), 0 ≤ w i → 1 ≤ m →
      0 < w i * Real.log m → c ≤ w i * Real.log m := by
  classical
  let S := univ.filter fun i => 0 < w i
  by_cases hs : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := exists_min_image S w hs
    refine ⟨w j * Real.log 2, mul_pos (mem_filter.mp hj).2 (Real.log_pos (by norm_num)), ?_⟩
    intro i m hi hm hp
    have hw : 0 < w i := lt_of_le_of_ne hi (by
      intro hz
      rw [← hz, zero_mul] at hp
      exact lt_irrefl _ hp)
    have hm' : 2 ≤ m := by
      by_contra! lt
      have : m = 1 := by omega
      simp [this] at hp
    exact mul_le_mul (hmin _ (mem_filter.mpr ⟨mem_univ _,hw⟩))
      (Real.log_le_log (by norm_num) (by exact_mod_cast hm'))
      (Real.log_nonneg (by norm_num)) hi
  · refine ⟨1,one_pos,?_⟩
    intro i m hi _ hp
    have : w i = 0 := le_antisymm (le_of_not_gt fun h =>
      hs ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩) hi
    simp [this] at hp

theorem singular (v : ι → ℝ) (hv : dual a b v = 0) (hn : v ≠ 0) :
    ∃ N : ℕ, ∀ d x : ι → ℕ, Fits a b d x → ∃ i, x i ≤ N := by
  classical
  let w := fun i => |v i|
  let u := dual a b w
  have hw (i : ι) : 0 ≤ w i := abs_nonneg _
  have hu (i : ι) : 0 ≤ u i := kernel_abs a b v hv i
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨c,hc,hwc⟩ := separated w
  obtain ⟨r,hr,hur⟩ := separated u
  let T := ∑ j, w j
  have hc' := lt_min hc hr
  obtain ⟨N,hN⟩ := exists_nat_gt (T*2 / min c r)
  refine ⟨N,?_⟩
  intro d x h
  by_contra! hb
  have hx (j : ι) : (1:ℝ) ≤ x j := by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ (2:ℕ)) (h j).2.1)
  have hD (j : ι) : 0 ≤ w j * Real.log (d j) :=
    mul_nonneg (hw j) (Real.log_nonneg (by exact_mod_cast (h j).1))
  have hX (j : ι) : 0 ≤ u j * Real.log (x j) :=
    mul_nonneg (hu j) (Real.log_nonneg (hx j))
  have pos : 0 < ∑ j, w j * gap a b d x j :=
    sum_pos' (fun j _ => mul_nonneg (hw _) (h j).2.2.1.le)
      ⟨i,mem_univ _,mul_pos (abs_pos.mpr hi) (h i).2.2.1⟩
  have lower : min c r ≤ ∑ j, w j * gap a b d x j := by
    rw [transport] at pos ⊢
    obtain ⟨j,hj,hjp⟩ : ∃ j ∈ (univ : Finset ι),
        0 < w j * Real.log (d j) + u j * Real.log (x j) := by
      by_contra! hh
      exact pos.not_ge (sum_nonpos hh)
    refine le_trans ?_ (single_le_sum
      (f := fun k => w k * Real.log (d k) + u k * Real.log (x k))
      (fun k _ => add_nonneg (hD _) (hX _)) hj)
    change 0 < w j * Real.log (d j) + u j * Real.log (x j) at hjp
    by_cases hp : 0 < w j * Real.log (d j)
    · exact ((min_le_left c r).trans (hwc j _ (hw _) (h j).1 hp)).trans
        (le_add_of_nonneg_right (hX _))
    · exact ((min_le_right c r).trans (hur j _ (hu _) (by have := (h j).2.1; omega)
        (by linarith))).trans (le_add_of_nonneg_left (hD _))
  have hN' : 0 < (N:ℝ) + 1 := by positivity
  apply (not_lt_of_ge lower)
  calc
    _ ≤ ∑ j, w j * (2 / ((N:ℝ)+1)) := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((h j).2.2.2.trans
        (div_le_div_of_nonneg_left (by norm_num) hN' (by exact_mod_cast hb j))) (hw _)
    _ = T * 2 / ((N:ℝ)+1) := by rw [← sum_mul, ← mul_div_assoc]
    _ < min c r := (div_lt_iff₀ hN').mpr (by
      have h' := (div_lt_iff₀ hc').mp hN
      nlinarith)

theorem log_gap_bound {m n : ℕ} (hm : 0 < m) (hle : m ≤ n) {C : ℝ}
    (h : (m:ℝ) * (Real.log n - Real.log m) ≤ C) :
    (n:ℝ) - m ≤ Real.exp C := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h' : (m:ℝ) ≤ n := by exact_mod_cast hle
  have hn := hp.trans_le h'
  have hq : 0 ≤ ((n:ℝ)-m) / m := div_nonneg (sub_nonneg.mpr h') hp.le
  calc
    _ ≤ 1 + (m:ℝ)*(((n:ℝ)-m)/m) := by rw [mul_div_cancel₀ _ hp.ne']; linarith
    _ ≤ (1 + ((n:ℝ)-m)/m)^m := one_add_mul_le_pow (by linarith) m
    _ = Real.exp ((m:ℝ) * (Real.log n - Real.log m)) := by
      rw [show 1+((n:ℝ)-m)/m = n / (m:ℝ) by field_simp; ring,
          ← Real.log_div hn.ne' hp.ne', ← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr h

theorem comparison [DecidableEq ι] {i : ι} (v : ι → ℝ) (he : ∀ j, dual a b v j = if j = i then 1 else 0)
    {d x y : ι → ℕ} (hx : Fits a b d x) (hy : Fits a b d y)
    (lx : ∀ j, x i ≤ x j) (ly : ∀ j, x i ≤ y j) :
    (y i:ℝ) - (x i:ℝ) ≤ Real.exp (∑ j, |v j| * 2) := by
  have hi : 0 < x i := by have := (hx i).2.1; omega
  have hp : (0:ℝ) < x i := by exact_mod_cast hi
  have h (j : ι) :
      (x i:ℝ) * (v j * gap a b d y j - v j * gap a b d x j) ≤ |v j| * 2 := by
    have A : (x i:ℝ) * gap a b d x j ≤ 2 := by
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp ((hx j).2.2.2.trans
        (div_le_div_of_nonneg_left (by norm_num) hp (by exact_mod_cast lx j)))
    have B : (x i:ℝ) * gap a b d y j ≤ 2 := by
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp ((hy j).2.2.2.trans
        (div_le_div_of_nonneg_left (by norm_num) hp (by exact_mod_cast ly j)))
    have edge : |(x i:ℝ) * (gap a b d y j - gap a b d x j)| ≤ 2 := by
      rw [mul_sub]
      exact abs_le.mpr ⟨by linarith [mul_pos hp (hy j).2.2.1],
        by linarith [mul_pos hp (hx j).2.2.1]⟩
    rw [← mul_sub, mul_left_comm]
    exact (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left edge (abs_nonneg _))
  apply log_gap_bound hi (ly i)
  have iden (t : ι → ℕ) : (∑ j, v j * gap a b d t j) =
      ∑ j, v j * Real.log (d j) + Real.log (t i) := by
    rw [transport, sum_add_distrib]
    simp [he, ite_mul]
  have H := sum_le_sum (s := univ) fun j _ => h j
  rwa [← mul_sum,sum_sub_distrib,iden,iden,add_sub_add_left_eq_sub] at H

def Apart (N x y : ℕ) : Prop :=
  N < x ∧ N < y ∧ (x + N < y ∨ y + N < x)

theorem Apart.symm {N x y : ℕ} (h : Apart N x y) : Apart N y x :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem Apart.weaken {N M x y : ℕ} (h : Apart M x y) (le : N ≤ M) :
    Apart N x y := by unfold Apart at *; omega

/-- A fixed resolution rules out two solutions separated at every coordinate. -/
theorem pin [Nonempty ι] :
    ∃ N : ℕ, ∀ d x y : ι → ℕ, Fits a b d x → Fits a b d y →
      (∀ i, Apart N (x i) (y i)) → False := by
  classical
  by_cases hinj : Function.Injective (dual a b)
  · have sur := LinearMap.injective_iff_surjective.mp hinj
    choose v hv using fun i => sur (fun j => if j = i then (1:ℝ) else 0)
    obtain ⟨R,hR⟩ := Finite.exists_le (fun i => Real.exp (∑ j, |v i j| * 2))
    obtain ⟨N,hN⟩ := exists_nat_gt R
    have aux {d x y : ι → ℕ} (hx : Fits a b d x) (hy : Fits a b d y)
        (hs : ∀ i, Apart N (x i) (y i)) (i : ι)
        (lx : ∀ j, x i ≤ x j) (ly : ∀ j, x i ≤ y j) : False := by
      have hb := comparison a b (i := i) (v i) (congrFun (hv i)) hx hy lx ly
      have hp := lt_of_le_of_lt (hb.trans (hR i)) hN
      have lo : x i + N < y i := by
        have := ly i
        rcases (hs i).2.2 with h|h <;> omega
      have hcast : (x i:ℝ) + N < y i := by exact_mod_cast lo
      linarith
    refine ⟨N,?_⟩
    intro d x y hx hy hs
    obtain ⟨i,_,hmin⟩ := exists_min_image univ (fun i => min (x i) (y i)) univ_nonempty
    rcases le_total (x i) (y i) with h|h
    · simp only [min_eq_left h, mem_univ, true_implies, le_min_iff] at hmin
      exact aux hx hy hs i (fun j => (hmin j).1) (fun j => (hmin j).2)
    · simp only [min_eq_right h, mem_univ, true_implies, le_min_iff] at hmin
      exact aux hy hx (fun j => (hs j).symm) i (fun j => (hmin j).2) (fun j => (hmin j).1)
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨v,w,he,hne⟩ := hinj
    obtain ⟨N,hN⟩ := singular a b (v-w) (by rw [map_sub, he, sub_self])
      (sub_ne_zero.mpr hne)
    refine ⟨N,?_⟩
    intro d x y hx _ hs
    obtain ⟨i,hi⟩ := hN d x hx
    exact hi.not_gt (hs i).1

def mark (M x : ℕ) : Fin (M+2) × Fin (M+1) :=
  (⟨min x (M+1), by omega⟩, ⟨x % (M+1), Nat.mod_lt _ (by omega)⟩)

theorem mark_apart {M x y : ℕ} (hm : mark M x = mark M y) (hne : x ≠ y) :
    Apart M x y := by
  have hv : min x (M+1) = min y (M+1) := congrArg (fun s => s.1.val) hm
  have hr : x % (M+1) = y % (M+1) := congrArg (fun s => s.2.val) hm
  have h₁ := Nat.mod_add_div x (M+1)
  have h₂ := Nat.mod_add_div y (M+1)
  have hsep : x + M < y ∨ y + M < x := by
    rcases lt_trichotomy (x/(M+1)) (y/(M+1)) with h|h|h
    · have he := Nat.mul_le_mul_left (M+1) (show x/(M+1)+1 ≤ y/(M+1) from h)
      rw [mul_add, mul_one] at he
      omega
    · rw [h] at h₁
      omega
    · have he := Nat.mul_le_mul_left (M+1) (show y/(M+1)+1 ≤ x/(M+1) from h)
      rw [mul_add, mul_one] at he
      omega
  unfold Apart
  omega

end LogRecover

open Finset

namespace DivisorNetwork

/-- Finite sets store the support. No order on prime factors is presumed. -/
def geo (p a : ℕ) := ∑ j ∈ range (a+1), p^j
def rad (A : Finset ℕ) := ∏ p ∈ A, p
def total (e : ℕ → ℕ) (A : Finset ℕ) := ∏ p ∈ A, p ^ e p
def emitted (e : ℕ → ℕ) (A : Finset ℕ) := ∏ p ∈ A, geo p (e p)
def weight (e : ℕ → ℕ) (A : Finset ℕ) := ∏ p ∈ A, p ^ (e p - 1)
/-- The multiplier k records products arriving from a removed part
of the support. k = 1 corresponds to de Koninck's equation itself. -/
structure Balanced (e : ℕ → ℕ) (A : Finset ℕ) (k : ℕ) : Prop where
  prime : ∀ p ∈ A, Nat.Prime p
  pos : ∀ p ∈ A, 0 < e p
  law : k * emitted e A = (rad A)^2

theorem geo_zero (p : ℕ) : geo p 0 = 1 := by simp [geo]

theorem geo_succ (p a : ℕ) : geo p (a+1) = geo p a + p^(a+1) :=
  sum_range_succ _ _

theorem geo_one (p : ℕ) : geo p 1 = p+1 := by rw [geo_succ, geo_zero, pow_one, add_comm]

theorem geo_pos (p a : ℕ) : 0 < geo p a := by
  induction a with
  | zero => simp [geo_zero]
  | succ a h => rw [geo_succ]; omega

theorem le_geo (p a : ℕ) : p^a ≤ geo p a := by
  cases a with
  | zero => simp [geo_zero]
  | succ a => rw [geo_succ]; omega

theorem lt_geo (p : ℕ) {a : ℕ} (ha : 0 < a) : p^a < geo p a := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_eq_add_one,geo_succ]
  exact Nat.lt_add_of_pos_left (geo_pos p b)

variable {e : ℕ → ℕ} {A B : Finset ℕ} {k p : ℕ}

theorem rad_dvd (h : A ⊆ B) : rad A ∣ rad B :=
  prod_dvd_prod_of_subset _ _ _ h

theorem emit_dvd (e : ℕ → ℕ) (h : A ⊆ B) : emitted e A ∣ emitted e B :=
  prod_dvd_prod_of_subset _ _ _ h

theorem total_le (e : ℕ → ℕ) (A : Finset ℕ) : total e A ≤ emitted e A :=
  prod_le_prod fun p _ => le_geo p _

theorem reassemble (h : ∀ p ∈ A, 0 < e p) : rad A * weight e A = total e A := by
  unfold rad weight total
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [← pow_succ', Nat.sub_add_cancel (h p hp)]

theorem rad_sdiff (h : B ⊆ A) : rad (A \ B) * rad B = rad A :=
  prod_sdiff h

theorem weight_sdiff (e : ℕ → ℕ) (h : B ⊆ A) :
    weight e (A \ B) * weight e B = weight e A := prod_sdiff h

theorem value_rad_pos (h : ∀ p ∈ A, Nat.Prime p) : 0 < rad A :=
  prod_pos fun p hp => (h p hp).pos

theorem product_sigma {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, d) = emitted n.factorization n.primeFactors := by
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [mul_one, emitted, geo]

namespace Balanced

variable (h : Balanced e A k)
include h

theorem rp : 0 < rad A := value_rad_pos h.prime

end Balanced

end DivisorNetwork

open Finset DivisorNetwork

namespace LogRecover

variable {ι : Type*} [Fintype ι]

theorem geo_bound {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    p * geo p e ≤ (p+2)*p^e := by
  induction e with
  | zero => simp [geo_zero]
  | succ e ih =>
    rw [geo_succ,pow_succ]
    have h := Nat.mul_le_mul_right (p^e) hp
    linarith only [ih,h]

theorem geo_gap {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) :
    0 < Real.log (geo p a : ℝ) - a * Real.log p ∧
    Real.log (geo p a : ℝ) - a * Real.log p ≤ 2 / (p : ℝ) := by
  have h : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have h' : (p:ℝ)^a < geo p a := by exact_mod_cast lt_geo p ha
  have h'' : (0:ℝ) < geo p a := by exact_mod_cast geo_pos p a
  have hw : 0 < (p:ℝ)^a := by positivity
  have ht : (p:ℝ) * geo p a ≤ ((p:ℝ)+2) * p^a := by exact_mod_cast geo_bound hp a
  rw [← Real.log_pow]
  refine ⟨sub_pos.mpr (Real.log_lt_log hw h'),?_⟩
  rw [← Real.log_div h''.ne' hw.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos h'' hw)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hw]
  field_simp
  nlinarith

theorem geo_fits {a x d : ι → ℕ} {b : ι → ι → ℕ}
    (ha : ∀ i, 0 < a i) (hx : ∀ i, 2 ≤ x i)
    (he : ∀ i, geo (x i) (a i) = d i * ∏ j, x j ^ b i j) :
    Fits a b d x := by
  intro i
  have hp : 0 < d i * ∏ j, x j ^ b i j := by rw [← he]; exact geo_pos _ _
  have hd := Nat.pos_of_mul_pos_right hp
  have hlog : Real.log (geo (x i) (a i)) =
      Real.log (d i) + ∑ j, (b i j : ℝ) * Real.log (x j) := by
    rw [he,Nat.cast_mul,Real.log_mul (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left hp).ne'), Nat.cast_prod,
      Real.log_prod (by
        intro j _
        have hj : 0 < x j := by have := hx j; omega
        positivity)]
    simp only [Nat.cast_pow,Real.log_pow]
  refine ⟨hd,hx i,?_⟩
  unfold gap
  rw [← hlog]
  exact geo_gap (hx i) (ha i)

/-- Ones designate unused positions. Every used variable has a positive exponent. -/
def Rows (a : ι → ℕ) (b : ι → ι → ℕ) (d x : ι → ℕ) : Prop :=
  ∀ i, (x i = 1 ∧ a i = 0) ∨ (2 ≤ x i ∧ 0 < a i ∧
    geo (x i) (a i) = d i * ∏ j, x j ^ b i j)

theorem restrict_rows [DecidableEq ι] {a d x : ι → ℕ} {b : ι → ι → ℕ}
    (h : Rows a b d x) (S : Finset ι) (hs : ∀ i ∈ S, 0 < a i) :
    Fits (fun i : S => a i) (fun i j : S => b i j)
      (fun i : S => d i * ∏ j ∈ univ \ S, x j ^ b i j) (fun i : S => x i) := by
  have act (i : S) : 2 ≤ x i ∧ 0 < a i ∧
      geo (x i) (a i) = d i * ∏ j, x j ^ b i j :=
    (h i).resolve_left (fun hz => (hs i i.2).ne' hz.2)
  refine geo_fits (fun i => hs i i.2) (fun i => (act i).1) ?_
  intro i
  rw [(act i).2.2,prod_coe_sort S (fun j => x j ^ b i j),mul_assoc,
    prod_sdiff (subset_univ _)]

theorem row_separation (a : ι → ℕ) (b : ι → ι → ℕ) :
    ∃ N : ℕ, ∀ d x y : ι → ℕ, Rows a b d x → Rows a b d y →
      (∀ i, x i ≠ y i → Apart N (x i) (y i)) → x = y := by
  classical
  have one (S : Finset ι) : ∃ N : ℕ, S.Nonempty → ∀ d x y : S → ℕ,
      Fits (fun i : S => a i) (fun i j : S => b i j) d x →
      Fits (fun i : S => a i) (fun i j : S => b i j) d y →
      (∀ i, Apart N (x i) (y i)) → False := by
    by_cases hs : S.Nonempty
    · let _ : Nonempty S := hs.to_subtype
      obtain ⟨N,hN⟩ := pin (fun i : S => a i) (fun i j : S => b i j)
      exact ⟨N,fun _ => hN⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose N hN using one
  obtain ⟨M,hM⟩ := Finite.exists_le N
  refine ⟨M,?_⟩
  intro d x y hx hy hs
  by_contra hne
  let S := univ.filter fun i => x i ≠ y i
  have mem (i : ι) : i ∈ S ↔ x i ≠ y i := by simp [S]
  have hp : S.Nonempty := by
    by_contra h
    apply hne
    ext i
    by_contra hn
    exact h ⟨i,(mem i).mpr hn⟩
  have ha (i : ι) (hi : i ∈ S) : 0 < a i := by
    have ne := (mem i).mp hi
    rcases hx i with h|h
    · rcases hy i with h'|h'
      · exact (ne (h.1.trans h'.1.symm)).elim
      · exact h'.2.1
    · exact h.2.1
  have eq : (fun i : S => d i * ∏ j ∈ univ \ S, x j ^ b i j) =
      (fun i : S => d i * ∏ j ∈ univ \ S, y j ^ b i j) := by
    funext i
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hb : x j = y j := not_ne_iff.mp fun h => (mem_sdiff.mp hj).2 ((mem j).mpr h)
    rw [hb]
  have fx := restrict_rows hx S ha
  rw [eq] at fx
  exact hN S hp _ _ _ fx (restrict_rows hy S ha) fun i =>
    (hs i ((mem i).mp i.2)).weaken (hM S)

/-- Uniform over all row degrees and powers in fixed finite ranges, and over
all positive right-hand factors, however large. -/
theorem uniform (ι : Type*) [Fintype ι] (H B : ℕ) :
    ∃ M : ℕ, ∀ (a : ι → Fin (H+1)) (b : ι → ι → Fin (B+1)) (d x y : ι → ℕ),
      Rows (fun i => a i) (fun i j => b i j) d x →
      Rows (fun i => a i) (fun i j => b i j) d y →
      (∀ i, mark M (x i) = mark M (y i)) → x = y := by
  classical
  let Data := (ι → Fin (H+1)) × (ι → ι → Fin (B+1))
  choose N hN using fun z : Data =>
    row_separation (fun i => (z.1 i).val) (fun i j => (z.2 i j).val)
  obtain ⟨M,hM⟩ := Finite.exists_le N
  refine ⟨M,?_⟩
  intro a b d x y hx hy he
  exact hN (a,b) d x y hx hy fun i hi => (mark_apart (he i) hi).weaken (hM _)

end LogRecover

open Finset

namespace DivisorNetwork

variable {A B S J : Finset ℕ} {e : ℕ → ℕ} {p q k : ℕ}

theorem no_third (hA : ∀ p ∈ A, Nat.Prime p) (hq : q.Prime) : ¬ q^3 ∣ rad A ^ 2 := by
  have hc : Nat.Coprime q (rad (A.erase q)) := by
    refine Nat.Coprime.prod_right fun r hr => ?_
    exact (Nat.coprime_primes hq (hA r (mem_of_mem_erase hr))).mpr (mem_erase.mp hr).1.symm
  have hd : rad A ∣ q * rad (A.erase q) := by
    by_cases h : q ∈ A
    · unfold rad
      rw [mul_prod_erase _ (fun i => i) h]
    · rw [erase_eq_of_notMem h]
      exact dvd_mul_left _ _
  intro h
  have ht := h.trans (pow_dvd_pow_of_dvd hd 2)
  rw [mul_pow] at ht
  have hb := ((hc.pow_left 3).pow_right 2).dvd_of_dvd_mul_right ht
  exact (not_le_of_gt (pow_lt_pow_right₀ hq.one_lt (by norm_num : 2 < 3)))
    (Nat.le_of_dvd (pow_pos hq.pos _) hb)

theorem geo_two (p : ℕ) : geo p 2 = p^2+p+1 := by
  rw [geo_succ, geo_one]
  ring

/-- A square feeding a square forces a hit at 3. -/
theorem square_chain (hq : q.Prime) (hd : q ∣ geo p 2) :
    q = 3 ∨ 3 ∣ geo q 2 := by
  let _ : Fact (Nat.Prime q) := ⟨hq⟩
  rw [geo_two,← ZMod.natCast_eq_zero_iff] at hd
  push_cast at hd
  have h3 : (p : ZMod q)^3 = 1 := by
    linear_combination ((p : ZMod q) - 1) * hd
  by_cases hp : (p : ZMod q) = 1
  · left
    rw [hp] at hd
    have hzero : ((3:ℕ) : ZMod q) = 0 := by push_cast; linear_combination hd
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  right
  have hn : (p : ZMod q) ≠ 0 := by
    intro he; simp [he] at h3
  have horder := orderOf_eq_prime h3 hp
  have hdiv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  rw [horder] at hdiv
  rw [geo_two]
  obtain ⟨t,ht⟩ := hdiv
  have := hq.two_le
  rw [show q = 3*t+1 by omega]
  exact ⟨3*t^2+3*t+1,by ring⟩

def incoming (e : ℕ → ℕ) (A : Finset ℕ) (q : ℕ) :=
  A.filter fun p => q ∣ geo p (e p)

def near (e : ℕ → ℕ) (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {2,3} ∪ incoming e A 2 ∪ incoming e A 3
  | i+1 => near e A i ∪ (near e A i).biUnion (incoming e A)

def far (e : ℕ → ℕ) (A : Finset ℕ) (i : ℕ) := A \ near e A i
def heavy (e : ℕ → ℕ) (S : Finset ℕ) := S.filter fun p => 3 ≤ e p

theorem near_step (e : ℕ → ℕ) (A : Finset ℕ) (i : ℕ) :
    near e A i ⊆ near e A (i+1) := by rw [near]; exact subset_union_left

theorem far_step (e : ℕ → ℕ) (A : Finset ℕ) (i : ℕ) :
    far e A (i+1) ⊆ far e A i :=
  fun _ hp => mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,fun h =>
    (mem_sdiff.mp hp).2 (near_step e A i h)⟩

theorem far_sub (e : ℕ → ℕ) (A : Finset ℕ) (i : ℕ) : far e A i ⊆ A := sdiff_subset

theorem far_zero (e : ℕ → ℕ) (A : Finset ℕ) (i : ℕ) : far e A i ⊆ far e A 0 := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih => exact (far_step _ _ _).trans ih

namespace Balanced

variable (h : Balanced e A k)
include h

theorem emitted_dvd (hs : S ⊆ A) : emitted e S ∣ rad A ^ 2 := by
  rw [← h.law]
  exact (emit_dvd e hs).trans (dvd_mul_left _ _)

theorem arity (hq : q.Prime) : (incoming e A q).card ≤ 2 := by
  by_contra! h3
  apply no_third h.prime hq
  have hp : q^3 ∣ q^(incoming e A q).card := pow_dvd_pow _ h3
  apply hp.trans
  rw [← prod_const]
  exact (prod_dvd_prod_of_dvd _ _ fun _ ht => (mem_filter.mp ht).2).trans
    (h.emitted_dvd (filter_subset _ _))

theorem near_prime (i : ℕ) : ∀ q ∈ near e A i, Nat.Prime q := by
  induction i with
  | zero =>
    intro q hq
    simp only [near,mem_union,mem_insert,mem_singleton,incoming,mem_filter] at hq
    rcases hq with (((rfl|rfl)|⟨ht,-⟩)|⟨ht,-⟩)
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact h.prime _ ht
    · exact h.prime _ ht
  | succ i ih =>
    intro q hq
    rw [near] at hq
    rcases mem_union.mp hq with hv|hv
    · exact ih _ hv
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hv
    exact h.prime _ (mem_filter.mp hp).1

theorem near_size (i : ℕ) : (near e A i).card ≤ 6*3^i := by
  induction i with
  | zero =>
    rw [near]
    have hs : ({2,3} : Finset ℕ).card = 2 := by decide
    have hb := card_union_le ({2,3} : Finset ℕ) (incoming e A 2)
    exact (card_union_le _ _).trans (by
      have := h.arity Nat.prime_two
      have := h.arity Nat.prime_three
      omega)
  | succ i ih =>
    rw [near, pow_succ]
    have hb : ((near e A i).biUnion (incoming e A)).card ≤ (near e A i).card * 2 := by
      refine card_biUnion_le.trans ?_
      exact (sum_le_sum fun q hq => h.arity (h.near_prime i q hq)).trans
        (by rw [sum_const,smul_eq_mul])
    exact (card_union_le _ _).trans (by omega)

theorem far_lower {i : ℕ} (hp : p ∈ far e A i) : 2 ≤ e p := by
  obtain ⟨ha,hn⟩ := mem_sdiff.mp (far_zero _ _ _ hp)
  by_contra! lt
  have he : e p = 1 := by have := h.pos p ha; omega
  apply hn
  rw [near]
  apply mem_union.mpr
  left
  apply mem_union.mpr
  by_cases h₂ : p = 2
  · left; simp [h₂]
  right
  refine mem_filter.mpr ⟨ha,?_⟩
  rw [he,geo_one]
  obtain ⟨t,ht⟩ := (h.prime p ha).odd_of_ne_two h₂
  exact ⟨t+1,by omega⟩

omit h in
theorem far_pre {i : ℕ} (hp : p ∈ far e A (i+1)) (hq : q ∈ A)
    (hd : q ∣ geo p (e p)) : q ∈ far e A i := by
  refine mem_sdiff.mpr ⟨hq,fun hc => ?_⟩
  have hn := (mem_sdiff.mp hp).2
  rw [near] at hn
  exact hn (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨q,hc,
    mem_filter.mpr ⟨far_sub _ _ _ hp,hd⟩⟩)))

theorem far_two {i : ℕ} (hp : p ∈ far e A (i+1)) (he : e p = 2)
    (hq : q ∈ A) (hd : q ∣ geo p (e p)) : q ∈ heavy e (far e A i) := by
  have hq' := far_pre hp hq hd
  refine mem_filter.mpr ⟨hq',?_⟩
  by_contra! lt
  have ht : e q = 2 := by have := h.far_lower hq'; omega
  apply (mem_sdiff.mp (far_zero _ _ _ hq')).2
  rw [he] at hd
  rw [near]
  rcases square_chain (h.prime _ hq) hd with rfl|h₃
  · simp
  exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hq,by rwa [ht]⟩))

theorem local_bound (hs : S ⊆ A) (hj : J ⊆ A)
    (link : ∀ p ∈ S, ∀ q ∈ A, q ∣ geo p (e p) → q ∈ J) :
    emitted e S ≤ rad J ^ 2 := by
  have hc : (emitted e S).Coprime (rad (A \ J)) := by
    refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.symm ?_
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hq
    exact Nat.Coprime.prod_right fun p hp =>
      (h.prime q ha).coprime_iff_not_dvd.mpr fun hd => hn (link p hp q ha hd)
  have hd := h.emitted_dvd hs
  rw [← rad_sdiff hj,mul_pow] at hd
  have hjp := value_rad_pos (A := J) fun q hq => h.prime q (hj hq)
  exact Nat.le_of_dvd (pow_pos hjp _) ((hc.pow_right _).dvd_of_dvd_mul_left hd)

theorem far_bound (i : ℕ) :
    rad (far e A (i+1))^2 * rad (heavy e (far e A (i+1))) ≤ rad (far e A i)^2 := by
  refine le_trans ?_ (h.local_bound (far_sub e A (i+1)) (far_sub e A i)
    (fun _ hp _ hq => far_pre hp hq))
  refine le_trans ?_ (total_le e _)
  unfold rad heavy total
  rw [← prod_pow,prod_filter,← prod_mul_distrib]
  refine prod_le_prod fun p hp => ?_
  split
  · rw [← pow_succ]; exact pow_le_pow_right₀ (h.prime _ (far_sub _ _ _ hp)).pos (by omega)
  · rw [mul_one]
    exact pow_le_pow_right₀ (h.prime _ (far_sub _ _ _ hp)).pos (h.far_lower hp)

theorem far_heavy (i : ℕ) :
    rad (far e A (i+1)) ≤ rad (heavy e (far e A i)) ^ 2 := by
  let U := far e A (i+1)
  let V := heavy e (far e A i)
  have hj : V ⊆ A := (filter_subset _ _).trans (far_sub e A i)
  have hu : U ⊆ A := far_sub _ _ _
  have hs : heavy e U ⊆ U := filter_subset _ _
  have hb : rad (U \ heavy e U)^2 ≤ rad V^2 := by
    refine le_trans ?_ (h.local_bound (S := U \ heavy e U) (sdiff_subset.trans hu) hj ?_)
    · refine le_trans ?_ (total_le _ _)
      rw [rad,← prod_pow]
      exact prod_le_prod fun p hp => pow_le_pow_right₀ (h.prime _ (hu (mem_sdiff.mp hp).1)).pos
        (h.far_lower (mem_sdiff.mp hp).1)
    intro p hp q hq hd
    obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
    refine h.far_two hp' ?_ hq hd
    have hq' := h.far_lower hp'
    have : ¬3 ≤ e p := fun he => hn (mem_filter.mpr ⟨hp',he⟩)
    omega
  have ht : rad (U \ heavy e U) ≤ rad V := by nlinarith
  have hle : rad (heavy e U) ≤ rad V := Nat.le_of_dvd
    (value_rad_pos fun p hp => h.prime _ (hj hp))
    (rad_dvd (filter_subset_filter _ (far_step e A i)))
  rw [← rad_sdiff hs,sq]
  exact Nat.mul_le_mul ht hle

theorem far_decay (i : ℕ) :
    rad (far e A (i+2)) * rad (far e A (i+1))^4 ≤ rad (far e A i)^4 := by
  have ha := Nat.pow_le_pow_left (h.far_bound i) 2
  rw [mul_pow, ← pow_mul, ← pow_mul] at ha
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (h.far_heavy (i+1))).trans ha

theorem shrink (i : ℕ) :
    rad (far e A (i+1))^i * rad (far e A i)^4 ≤ rad (far e A 0)^4 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hle : rad (far e A (i+2)) ≤ rad (far e A (i+1)) :=
      Nat.le_of_dvd (value_rad_pos fun p hp => h.prime p (far_sub _ _ _ hp))
        (rad_dvd (far_step _ _ _))
    rw [pow_succ, mul_assoc]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hle _) (h.far_decay i)).trans ih

theorem spend {i : ℕ} (B : Finset ℕ) (hb : B ⊆ A)
    (he : ∀ p ∈ B, i < e p) : rad B ^ i ≤ weight e A := by
  have hpos : 0 < weight e (A \ B) := prod_pos fun p hp =>
    pow_pos (h.prime _ (mem_sdiff.mp hp).1).pos _
  rw [← weight_sdiff e hb]
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ hpos)
  rw [rad,← prod_pow]
  exact prod_le_prod fun p hp =>
    pow_le_pow_right₀ (h.prime _ (hb hp)).pos (show i ≤ e p - 1 by have := he p hp; omega)

theorem outside (K : ℕ) : rad (far e A (8*K+1)) ^ (2*K) ≤ weight e A := by
  have hr : rad (far e A 0) ≤ weight e A := by
    simpa using h.spend (i := 1) _ (far_sub e A 0) (fun _ hp => h.far_lower hp)
  have hp : 0 < rad (far e A (8*K)) :=
    value_rad_pos fun p hp => h.prime _ (far_sub _ _ _ hp)
  apply le_of_pow_le_pow_left₀ (n := 4) (by omega) (by norm_num)
  rw [← pow_mul,show 2*K*4 = 8*K by omega]
  exact (Nat.le_mul_of_pos_right _ (pow_pos hp 4)).trans
    ((h.shrink _).trans (Nat.pow_le_pow_left hr 4))

/-- A set of cheap primes and a bounded set of remaining slots, each of
bounded exponent. The multiplier k does not enter either bound. -/
theorem layers (K : ℕ) :
    ∃ E ⊆ A, rad E ^ K ≤ weight e A ∧
      (A \ E).card ≤ 6*3^(8*K+1) ∧ ∀ p ∈ A \ E, e p ≤ 2*K := by
  let F := far e A (8*K+1)
  let J := A.filter fun p => 2*K < e p
  have hj : J ⊆ A := filter_subset _ _
  have hf : F ⊆ A := far_sub _ _ _
  let E := F ∪ J
  have hs : A \ E ⊆ near e A (8*K+1) := by
    intro p hp
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hp
    by_contra hne
    exact hn (mem_union_left _ (mem_sdiff.mpr ⟨ha,hne⟩))
  refine ⟨E,union_subset hf hj,?_, (card_le_card hs).trans (h.near_size _),?_⟩
  · have hd : rad E ≤ rad F * rad J := by
      have hpos : 0 < rad (F ∩ J) := value_rad_pos fun _ hp => h.prime _ (hf (mem_inter.mp hp).1)
      rw [rad,rad,rad,← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ hpos
    have hw := h.spend (i := 2*K) J hj fun _ hp => (mem_filter.mp hp).2
    have hl := Nat.pow_le_pow_left hd (2*K)
    rw [mul_pow] at hl
    have hl' := hl.trans (Nat.mul_le_mul (h.outside K) hw)
    rw [mul_comm 2 K,pow_mul,← sq] at hl'
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Nat.zero_le _) hl'
  · intro p hp
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt fun hc => hn (mem_union_right _ (mem_filter.mpr ⟨ha,hc⟩))

end Balanced
end DivisorNetwork

/-!
Finite description by an unordered set and an ordered list.
The estimate does not assume an efficient decoder.
-/

open Finset

namespace CertificateMass

variable {α β : Type*}

theorem set_mass (s : Finset (Finset α)) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    {B : ℝ} (h : ∀ t : Finset α, (∑ i ∈ t, f i) ≤ B) :
    (∑ a ∈ s, ∏ i ∈ a, f i) ≤ Real.exp B := by
  classical
  let t := s.biUnion id
  have hs : s ⊆ t.powerset := by
    intro a ha
    exact mem_powerset.mpr (fun i hi => mem_biUnion.mpr ⟨a, ha, hi⟩)
  calc
    _ ≤ ∑ a ∈ t.powerset, ∏ i ∈ a, f i :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => prod_nonneg fun i _ => hf i
    _ = ∏ i ∈ t, (1 + f i) := (prod_one_add t).symm
    _ ≤ ∏ i ∈ t, Real.exp (f i) := prod_le_prod₀
      (fun i _ => add_nonneg zero_le_one (hf i))
      (fun i _ => by rw [add_comm]; exact Real.add_one_le_exp _)
    _ ≤ Real.exp B := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr (h t)

theorem pair_mass [DecidableEq α] [DecidableEq β] (s : Finset (α × β)) (f : α → ℝ) (g : β → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ z ∈ s, f z.1 * g z.2) ≤
      (∑ i ∈ s.image Prod.fst, f i) * (∑ j ∈ s.image Prod.snd, g j) := by
  classical
  have hs : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) :=
    fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  refine (sum_le_sum_of_subset_of_nonneg hs
    (f := fun z => f z.1 * g z.2) (fun _ _ _ => mul_nonneg (hf _) (hg _))).trans ?_
  rw [sum_product, sum_mul_sum]

end CertificateMass

open Finset CertificateMass

namespace WeightedCatalogue

abbrev Item (α : Type*) := (ℕ × ℕ) × α

variable {α β : Type*}

noncomputable def fee (δ : ℝ) (x : Item α) : ℝ :=
  ((x.1.1 : ℝ)^2)⁻¹ * ((2:ℝ)^(-δ))^x.1.2

theorem fee_nn (δ : ℝ) (x : Item α) : 0 ≤ fee δ x := by
  unfold fee
  positivity

theorem fee_bound (α : Type*) [Fintype α] (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ s : Finset (Item α), (∑ x ∈ s, fee δ x) ≤ B := by
  classical
  let f := fun p : ℕ => ((p:ℝ)^2)⁻¹
  let g := fun j : ℕ => ((2:ℝ)^(-δ))^j
  have hf : Summable f := Real.summable_nat_pow_inv.mpr (by norm_num)
  have hg : Summable g := summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have fn (p) : 0 ≤ f p := by unfold f; positivity
  have gn (j) : 0 ≤ g j := by unfold g; positivity
  refine ⟨((∑' p, f p) * (∑' j, g j)) * Fintype.card α,?_⟩
  intro s
  have h₁ := pair_mass s (fun z => f z.1 * g z.2) (fun _ => 1)
    (fun z => mul_nonneg (fn _) (gn _)) (fun _ => zero_le_one)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h₁
  have h₂ := pair_mass (s.image Prod.fst) f g fn gn
  refine h₁.trans (mul_le_mul (h₂.trans ?_) ?_ (by positivity) ?_)
  · exact mul_le_mul (hf.sum_le_tsum _ fun i _ => fn i) (hg.sum_le_tsum _ fun j _ => gn j)
      (sum_nonneg fun _ _ => gn _) (tsum_nonneg fn)
  · exact_mod_cast card_le_univ _
  · exact mul_nonneg (tsum_nonneg fn) (tsum_nonneg gn)

theorem catalogue (α β : Type*) [Fintype α] [Fintype β] (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset (Finset (Item α) × β),
      (∑ z ∈ s, ∏ x ∈ z.1, fee δ x) ≤ C := by
  classical
  obtain ⟨B,hB⟩ := fee_bound α δ hδ
  refine ⟨Real.exp B * (Fintype.card β + 1 : ℝ),by positivity,?_⟩
  intro s
  have h₁ := pair_mass s (fun t => ∏ x ∈ t, fee δ x) (fun _ => 1)
    (fun t => prod_nonneg fun _ _ => fee_nn _ _) (fun _ => zero_le_one)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h₁
  refine h₁.trans (mul_le_mul (set_mass _ _ (fee_nn _) hB) ?_ (by positivity)
    (Real.exp_pos _).le)
  exact (show ((s.image Prod.snd).card:ℝ) ≤ Fintype.card β by exact_mod_cast card_le_univ _).trans (le_add_of_nonneg_right zero_le_one)

def Valid (K X : ℕ) (s : Finset (Item α)) : Prop :=
  0 < (∏ p ∈ s, p.1.1) ∧ (∏ p ∈ s, p.1.1)^K ≤ X ∧ 2^(∑ p ∈ s, p.1.2) ≤ X

theorem pay (s : Finset (Item α)) {K X : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hK : 2 ≤ (K:ℝ)*δ) (hX : 0 < X) (h : Valid K X s) :
    1 ≤ (X:ℝ)^(δ+δ) * ∏ x ∈ s, fee δ x := by
  let P := ∏ p ∈ s, p.1.1
  let l := ∑ p ∈ s, p.1.2
  have hp : 0 < (P:ℝ) := by exact_mod_cast h.1
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have h₁ : (P:ℝ)^2 ≤ (X:ℝ)^δ := by
    have hr : 1 ≤ (P:ℝ) := by exact_mod_cast h.1
    have h₂ := Real.rpow_le_rpow_of_exponent_le hr hK
    rw [Real.rpow_natCast_mul hp.le,Real.rpow_two] at h₂
    exact h₂.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h.2.1) hδ.le)
  have h₃ : ((2:ℝ)^l)^δ ≤ (X:ℝ)^δ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast h.2.2) hδ.le
  have hf : (∏ x ∈ s, fee δ x) = ((P:ℝ)^2 * ((2:ℝ)^l)^δ)⁻¹ := by
    unfold fee P l
    rw [prod_mul_distrib,prod_inv_distrib,prod_pow,prod_pow_eq_pow_sum, Nat.cast_prod,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_pow,← Real.rpow_mul_natCast (by norm_num),
      mul_comm δ,Real.rpow_natCast_mul (by norm_num)]
    simp only [mul_inv_rev]
    ring
  rw [hf,← div_eq_mul_inv, one_le_div (by positivity), Real.rpow_add hx]
  exact mul_le_mul h₁ h₃ (by positivity) (by positivity)

theorem count (α β : Type*) [Fintype α] [Fintype β] {K : ℕ}
    (ε : ℝ) (he : 0 < ε) (hK : 2 ≤ (K:ℝ)*(ε/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X → ∀ s : Finset (Finset (Item α) × β),
      (∀ z ∈ s, Valid K X z.1) → (s.card:ℝ) ≤ C * (X:ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := catalogue α β (ε/2) (by positivity)
  refine ⟨C,hC,?_⟩
  intro X hX s hs
  calc
    _ = ∑ _z ∈ s, (1:ℝ) := by simp
    _ ≤ ∑ z ∈ s, (X:ℝ)^(ε/2+ε/2) * ∏ x ∈ z.1, fee (ε/2) x :=
      sum_le_sum fun z hz => pay _ (by positivity) hK hX (hs z hz)
    _ ≤ _ := by
      rw [← mul_sum,add_halves, mul_comm]
      exact mul_le_mul_of_nonneg_right (h s) (by positivity)

end WeightedCatalogue

open Finset

namespace DivisorNetwork

variable {A E : Finset ℕ} {e : ℕ → ℕ} {s k p q : ℕ}

theorem Balanced.row_div (h : Balanced e A k) (hp : p ∈ A) :
    geo p (e p) ∣ rad A ^ 2 :=
  (dvd_prod_of_mem (fun i => geo i (e i)) hp).trans (h.emitted_dvd Subset.rfl)

theorem Balanced.row_rebuild (h : Balanced e A k) (hp : p ∈ A) :
    geo p (e p) = ∏ q ∈ A, q ^ (geo p (e p)).factorization q := by
  have ht : (geo p (e p)).primeFactors ⊆ A := by
    intro q hq
    obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
    by_contra hn
    have hc : Nat.Coprime q (rad A) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hq' (h.prime _ hr)).mpr (fun he => hn (he.symm ▸ hr))
    exact hq'.coprime_iff_not_dvd.mp hc (hq'.dvd_of_dvd_pow (hd.trans (h.row_div hp)))
  refine (Nat.prod_primeFactors_pow_factorization (geo_pos p (e p)).ne').trans ?_
  refine prod_subset ht fun q _ hq => ?_
  have hz : (geo p (e p)).factorization q = 0 := by
    by_contra hn
    exact hq (Finsupp.mem_support_iff.mpr hn)
  rw [hz,pow_zero]

theorem Balanced.row_cap (h : Balanced e A k) (hp : p ∈ A) (q : ℕ) :
    (geo p (e p)).factorization q ≤ 2 := by
  by_cases hq : q.Prime
  · by_contra! high
    exact no_third h.prime hq (((hq.pow_dvd_iff_le_factorization
      (geo_pos _ _).ne').mpr high).trans (h.row_div hp))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    omega

/-- Put the remaining primes into a fixed number of slots, with ones as padding. -/
theorem slots (U : Finset ℕ) (h : U.card ≤ s) :
    ∃ x : Fin s → ℕ, (∀ i, x i = 1 ∨ x i ∈ U) ∧
      ∀ f : ℕ → ℕ, (∏ i, x i ^ f (x i)) = ∏ q ∈ U, q ^ f q := by
  classical
  let y : U ↪ Fin s := U.equivFin.toEmbedding.trans (Fin.castLEEmb h)
  let x : Fin s → ℕ := fun i => if h : ∃ p : U, y p = i then (Classical.choose h).val else 1
  have inv (p : U) : x (y p) = p.val := by
    have hp : ∃ r : U, y r = y p := ⟨p,rfl⟩
    rw [show x (y p) = (Classical.choose hp).val from dite_eq_left hp,
      y.injective (Classical.choose_spec hp)]
  refine ⟨x,?_,?_⟩
  · intro i
    unfold x
    split
    · exact Or.inr (Subtype.property _)
    · exact Or.inl rfl
  intro f
  calc
    _ = ∏ i ∈ univ.image y, x i ^ f (x i) := by
      refine (prod_subset (subset_univ _) ?_).symm
      intro i _ hi
      have hne : ¬∃ p : U, y p = i := by simpa only [mem_image,mem_univ,true_and] using hi
      rw [show x i = 1 from dite_eq_right hne, one_pow]
    _ = ∏ p : U, p.val ^ f p.val := by
      rw [prod_image y.injective.injOn]
      simp_rw [inv]
    _ = _ := prod_coe_sort U (fun q => q ^ f q)

open WeightedCatalogue

abbrev Colour (s : ℕ) := Fin s → Fin 3
abbrev Bag (s : ℕ) := Finset (Item (Colour s))

def put (e : ℕ → ℕ) (c : ℕ → Colour s) (p : ℕ) : Item (Colour s) :=
  ((p,e p-1),c p)

theorem put_inj (e : ℕ → ℕ) (c : ℕ → Colour s) : Function.Injective (put e c) :=
  fun _ _ h => congrArg (fun z => z.1.1) h

def bag (E : Finset ℕ) (e : ℕ → ℕ) (c : ℕ → Colour s) : Bag s :=
  E.image (put e c)

def outsideFactor (D : Bag s) (i : Fin s) :=
  ∏ z ∈ D, z.1.1 ^ (z.2 i).val

def outsideProduct (D : Bag s) :=
  ∏ z ∈ D, z.1.1 ^ (z.1.2+1)

theorem factor_eq (E : Finset ℕ) (e : ℕ → ℕ) (c : ℕ → Colour s) (i : Fin s) :
    outsideFactor (bag E e c) i = ∏ p ∈ E, p ^ (c p i).val := by
  rw [outsideFactor,bag,prod_image (put_inj e c).injOn]
  rfl

theorem product_eq (h : Balanced e A k) (he : E ⊆ A) (c : ℕ → Colour s) :
    outsideProduct (bag E e c) = total e E := by
  rw [outsideProduct,bag,prod_image (put_inj e c).injOn]
  refine prod_congr rfl fun p hp => ?_
  change p ^ (e p - 1 + 1) = p ^ e p
  rw [Nat.sub_add_cancel (h.pos p (he hp))]

theorem bag_bound (h : Balanced e A k) (he : E ⊆ A) (c : ℕ → Colour s)
    {K X : ℕ} (hb : rad E ^ K ≤ weight e A) (hw : weight e A ≤ X) :
    Valid K X (bag E e c) := by
  unfold Valid bag
  rw [prod_image (put_inj e c).injOn,sum_image (put_inj e c).injOn]
  refine ⟨value_rad_pos (A := E) (fun p hp => h.prime p (he hp)),hb.trans hw,?_⟩
  change 2^(∑ p ∈ E, (e p - 1)) ≤ X
  have ht : 0 < weight e (A \ E) := prod_pos fun p hp =>
    pow_pos (h.prime _ (mem_sdiff.mp hp).1).pos _
  refine le_trans ?_ hw
  rw [← weight_sdiff e he,← prod_pow_eq_pow_sum]
  exact (prod_le_prod fun p hp => Nat.pow_le_pow_left
    (h.prime p (he hp)).two_le _).trans (Nat.le_mul_of_pos_left _ ht)

end DivisorNetwork

open Finset WeightedCatalogue

namespace DivisorNetwork

variable {A E : Finset ℕ} {e : ℕ → ℕ} {s k H M K X : ℕ}

abbrev Pattern (s H M : ℕ) :=
  (Fin s → Fin (H+1)) × (Fin s → Fin s → Fin 3) × (Fin s → Fin (M+2) × Fin (M+1))

abbrev Record (s H M : ℕ) := Bag s × Pattern s H M

def Reads (r : Record s H M) (n : ℕ) : Prop :=
  ∃ x : Fin s → ℕ,
    LogRecover.Rows (fun i => (r.2.1 i).val) (fun i j => (r.2.2.1 i j).val)
      (outsideFactor r.1) x ∧
    (∀ i, LogRecover.mark M (x i) = r.2.2.2 i) ∧
    n = outsideProduct r.1 * ∏ i, x i ^ (r.2.1 i).val

theorem resolution (s H : ℕ) :
    ∃ M : ℕ, ∀ r : Record s H M, ∀ n m, Reads r n → Reads r m → n = m := by
  obtain ⟨M,hm⟩ := LogRecover.uniform (Fin s) H 2
  refine ⟨M,?_⟩
  intro r n m hn hm'
  obtain ⟨x,hx,fx,rfl⟩ := hn
  obtain ⟨y,hy,fy,rfl⟩ := hm'
  have heq := hm r.2.1 r.2.2.1 (outsideFactor r.1) x y hx hy
    fun i => (fx i).trans (fy i).symm
  rw [heq]

def clip (n H : ℕ) : Fin (H+1) := ⟨min n H,by omega⟩

theorem clip_val {n H : ℕ} (h : n ≤ H) : (clip n H).val = n := min_eq_left h

theorem fill (h : Balanced e A k) (he : E ⊆ A) (hc : (A \ E).card ≤ s)
    (ht : ∀ p ∈ A \ E, e p ≤ H)
    (h₁ : rad E ^ K ≤ weight e A) (h₂ : weight e A ≤ X) (M : ℕ) :
    ∃ r : Record s H M, Valid K X r.1 ∧ Reads r (total e A) := by
  classical
  obtain ⟨x,hx,evals⟩ := slots (A \ E) hc
  let a := fun i => clip (if x i = 1 then 0 else e (x i)) H
  let v := fun (i : Fin s) (p : ℕ) => (geo (x i) (e (x i))).factorization p
  let c := fun (p : ℕ) (i : Fin s) => clip (v i p) 2
  let b := fun (i j : Fin s) => c (x j) i
  let z := fun i => LogRecover.mark M (x i)
  let D := bag E e c
  have deg (i : Fin s) (hi : x i ∈ A \ E) : (a i).val = e (x i) := by
    have hn := (h.prime _ (mem_sdiff.mp hi).1).ne_one
    unfold a
    rw [ite_eq_right hn,clip_val (ht _ hi)]
  refine ⟨(D,a,b,z),bag_bound h he c h₁ h₂, x,?_,fun _ => rfl,?_⟩
  · intro i
    change x i = 1 ∧ (a i).val = 0 ∨
      2 ≤ x i ∧ 0 < (a i).val ∧ geo (x i) (a i).val =
        outsideFactor D i * ∏ j, x j ^ (b i j).val
    rcases hx i with hf|hf
    · left
      exact ⟨hf, by simp [a,hf,clip]⟩
    have ha := (mem_sdiff.mp hf).1
    have cv (p) : (c p i).val = v i p := clip_val (h.row_cap ha p)
    rw [deg i hf]
    refine Or.inr ⟨(h.prime _ ha).two_le,h.pos _ ha,?_⟩
    rw [factor_eq]
    simp only [b, cv]
    rw [evals (v i), mul_comm, prod_sdiff he]
    exact h.row_rebuild ha
  · change total e A = outsideProduct D * ∏ i, x i ^ (a i).val
    rw [product_eq h he,mul_comm]
    have ex : (∏ i, x i ^ (a i).val) = total e (A \ E) := by
      refine Eq.trans ?_ (evals e)
      refine prod_congr rfl fun i _ => ?_
      rcases hx i with hz|hz
      · simp [hz]
      · rw [deg i hz]
    rw [ex]
    exact (prod_sdiff (f := fun p => p ^ e p) he).symm

def Allowed (X n : ℕ) : Prop :=
  0 < n ∧ (∑ j ∈ n.divisors, j) ∣ rad n.primeFactors ^ 2 ∧
    n ≤ X * rad n.primeFactors

theorem encode (K M : ℕ) {n : ℕ} (h : Allowed X n) :
    ∃ r : Record (6*3^(8*K+1)) (2*K) M, Valid K X r.1 ∧ Reads r n := by
  obtain ⟨hn,⟨k,hk⟩,hb⟩ := h
  have ha : Balanced n.factorization n.primeFactors k := by
    refine ⟨fun _ hp => (Nat.mem_primeFactors.mp hp).1,?_,?_⟩
    · intro p hp
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (show p ∈ n.factorization.support from hp))
    · rw [← product_sigma hn.ne',mul_comm,hk]
  have ht : total n.factorization n.primeFactors = n :=
    (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hw : weight n.factorization n.primeFactors ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ ha.rp
    rwa [reassemble ha.pos,ht,mul_comm]
  obtain ⟨E,he,hb',hs,hd⟩ := ha.layers K
  have sol := fill ha he hs hd hb' hw M
  rwa [ht] at sol

/-- Subpower counting by n divided by its radical. The quotient of the
squared radical by the divisor sum is allowed to vary without restriction. -/
theorem subpower : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ X : ℕ, 0 < X → ∀ S : Finset ℕ,
        (∀ n ∈ S, 0 < n ∧
          let R := ∏ p ∈ n.primeFactors, p
          (∑ j ∈ n.divisors, j) ∣ R^2 ∧ n ≤ X*R) →
        (S.card : ℝ) ≤ C * (X : ℝ)^ε) := by
  classical
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (2/(ε/2))
  have hh : 2 ≤ (K:ℝ)*(ε/2) := ((div_lt_iff₀ (by positivity : 0 < ε/2)).mp hK).le
  let s := 6*3^(8*K+1)
  obtain ⟨M,hm⟩ := resolution s (2*K)
  obtain ⟨C,hC,lim⟩ := WeightedCatalogue.count (Colour s) (Pattern s (2*K) M) ε he hh
  refine ⟨C,hC,?_⟩
  intro X hX S h
  have make (n) (hn : n ∈ S) : ∃ r : Record s (2*K) M, Valid K X r.1 ∧ Reads r n :=
    encode K M (h n hn)
  choose f hf hg using make
  let g := fun n : S => f n n.property
  have hi : Set.InjOn g ↑(univ : Finset S) := by
    intro n _ m _ heq
    apply Subtype.ext
    have hn : Reads (g n) n := hg n n.property
    rw [heq] at hn
    exact hm _ _ _ hn (hg m m.property)
  have hl := lim X hX (univ.image g) (by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact hf i i.property)
  simpa only [card_image_of_injOn hi,card_univ,Fintype.card_coe] using hl

end DivisorNetwork

theorem Conjectures.Oeis.A078615Subpower : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ X : ℕ, 0 < X → ∀ S : Finset ℕ,
        (∀ n ∈ S, 0 < n ∧
          let R := ∏ p ∈ n.primeFactors, p
          (∑ j ∈ n.divisors, j) ∣ R^2 ∧ n ≤ X*R) →
        (S.card : ℝ) ≤ C * (X : ℝ)^ε) :=
  DivisorNetwork.subpower
