import Mathlib

open Finset Filter PowerSeries
open scoped Classical Topology BigOperators

noncomputable section
namespace KTPencil
abbrev PS := PowerSeries ℝ

def block (d : ℕ) : PS :=
  if d % 2 = 1 then 1 + X ^ d else (1 - X ^ d)⁻¹

def prodTo (L : ℕ → ℕ) (n : ℕ) : PS :=
  ∏ d ∈ Icc 1 n, if 3 ∣ d then 1 else (block d) ^ L d

def coef (L : ℕ → ℕ) (n : ℕ) : ℝ := coeff n (prodTo L n)

def nn (F : PS) : Prop := ∀ i, 0 ≤ coeff i F

variable {d n : ℕ} {F : PS} {x C : ℝ}

lemma recBlock (F : PS) (hd : 0 < d) :
    F * block d = F + (if d % 2 = 1 then F else F * block d) * X ^ d := by
  unfold block
  split_ifs
  · ring
  have hz : constantCoeff (1 - (X : PS)^d) ≠ 0 := by simp [hd.ne']
  have hx := PowerSeries.inv_mul_cancel _ hz
  linear_combination F * hx

lemma recCoeff (F : PS) (hd : 0 < d) (i : ℕ) :
    coeff i (F * block d) = coeff i F +
      if d ≤ i then coeff (i-d) (if d % 2 = 1 then F else F * block d) else 0 := by
  conv => lhs; rw [recBlock F hd, map_add,coeff_mul_X_pow']

lemma inc (hF : nn F) (hd : 0 < d) (i : ℕ) :
    coeff i F ≤ coeff i (F * block d) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [recCoeff _ hd]
    apply le_add_of_nonneg_right
    split_ifs with h h'
    · exact hF _
    · exact (hF _).trans (ih _ (by omega))
    · exact le_rfl

lemma copies (hF : nn F) (hd : 0 < d) (k i : ℕ) :
    coeff i F ≤ coeff i (F * block d ^ k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hh (j : ℕ) : 0 ≤ coeff j (F * block d ^ k) := by
      exact (hF _).trans (ih j)
    rw [pow_succ,←mul_assoc]
    exact (ih i).trans (inc hh hd i)

lemma copiesPlus (hF : nn F) (hd : 0 < d) (k : ℕ) :
    coeff d F + k * coeff 0 F ≤ coeff d (F * block d ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let G := F * block d ^ k
    have hg : nn G := fun i => (hF i).trans (copies hF hd k i)
    have h0 : coeff 0 F ≤ coeff 0 (if d % 2 = 1 then G else G * block d) := by
      split
      · exact copies hF hd k 0
      · exact (copies hF hd k 0).trans (inc hg hd 0)
    rw [pow_succ,←mul_assoc,recCoeff _ hd,if_pos le_rfl,Nat.sub_self,Nat.cast_succ]
    change _ ≤ coeff d G + _
    change _ ≤ coeff d G at ih
    linarith


variable {L : ℕ → ℕ}

lemma prodNext (L : ℕ → ℕ) (n : ℕ) :
    prodTo L (n+1) = prodTo L n * (if 3 ∣ n+1 then 1 else block (n+1) ^ L (n+1)) := by
  exact Finset.prod_Icc_succ_top (by omega : 1 ≤ n+1) _

lemma nonneg (L : ℕ → ℕ) (n : ℕ) : nn (prodTo L n) := by
  induction n with
  | zero =>
    intro i
    simp [prodTo,PowerSeries.coeff_one]
    split <;> simp
  | succ n ih =>
    rw [prodNext]
    split
    · rwa [mul_one]
    · exact fun i => (ih i).trans (copies ih (by omega) _ _)

lemma upwards (L : ℕ → ℕ) (i : ℕ) : Monotone fun n => coeff i (prodTo L n) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prodNext]
  split
  · simp
  exact copies (nonneg L n) (by omega) _ _

lemma lower (L : ℕ → ℕ) (hn : 0 < n) (hc : ¬3 ∣ n) : (L n : ℝ) ≤ coef L n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := copiesPlus (nonneg L m) hn (L (m+1))
  have h0 : 1 ≤ coeff 0 (prodTo L m) := by
    have h0 := upwards L 0 (Nat.zero_le m)
    simpa [prodTo] using h0
  rw [coef,prodNext,if_neg hc]
  apply le_trans _ h
  exact le_add_of_nonneg_of_le (nonneg L m _) (le_mul_of_one_le_right (by positivity) h0)

lemma pOne (hL : ∀ n, 0 < n → 0 < L n) :
    0 < coeff 1 (prodTo L 1) :=
  lt_of_lt_of_le (by exact_mod_cast hL 1 (by decide)) (lower L (by decide : 0 < 1) (by decide))

lemma pTwo (hL : ∀ n, 0 < n → 0 < L n) (i : ℕ) :
    0 < coeff i (prodTo L 1 * block 2) := by
  have hf := nonneg L 1
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : 2 ≤ i
    · rw [recCoeff _ (by decide : 0 < 2),if_pos h,if_neg (by decide : ¬2 % 2 = 1)]
      exact add_pos_of_nonneg_of_pos (hf _) (ih _ (by omega))
    apply lt_of_lt_of_le _ (inc hf (by decide) _)
    interval_cases i
    · have h0 := upwards L 0 (by decide : 0 ≤ 1)
      simpa [prodTo] using lt_of_lt_of_le (by simp [prodTo] : 0 < coeff 0 (prodTo L 0)) h0
    · exact pOne hL

def allowed (n : ℕ) := 2 ≤ n ∧ n % 3 ≠ 1
def wt (n : ℕ) : ℝ := if allowed n then ((n-1:ℕ) : ℝ) else 0

lemma coefPos (hL : ∀ n, 0 < n → 0 < L n) (hn : 2 ≤ n) :
    0 < coef L n := by
  refine lt_of_lt_of_le ?_ (upwards L n hn)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (hL 2 (by decide)).ne'
  have hh : nn (prodTo L 1 * block 2) :=
    fun i => (nonneg L 1 i).trans (inc (nonneg L 1) (by decide) i)
  have he : prodTo L 2 = prodTo L 1 * block 2 * block 2 ^ m := by
    rw [show 2 = 1+1 by rfl, prodNext,if_neg (by decide)]
    change prodTo L 1 * block 2 ^ L 2 = _
    rw [hm,pow_succ',mul_assoc]
  change 0 < coeff n (prodTo L 2)
  rw [he]
  exact (pTwo hL n).trans_le (copies hh (by decide) _ _)


def capped (x C : ℝ) (F : PS) := ∀ i, coeff i F * x^i ≤ C

lemma expBound {z : ℝ} (h0 : 0 ≤ z) (hz : z ≤ 1/2) (hc : 0 ≤ C) :
    C + C * Real.exp (2*z) * z ≤ C * Real.exp (2*z) := by
  have hh : 1 ≤ (1-z) * Real.exp (2*z) := calc
    1 ≤ (1-z) * (2*z+1) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hh hc]

lemma growCap (hd : 0 < d) (hx : 0 < x) (h1 : x ≤ 1/2) (hc : 0 ≤ C)
    (hh : capped x C F) : capped x (C * Real.exp (2*x^d)) (F * block d) := by
  have h0 : 0 ≤ x^d := by positivity
  have hu : x^d ≤ 1/2 := le_trans (pow_le_of_le_one hx.le (by linarith) hd.ne') h1
  have hc' : C ≤ C * Real.exp (2*x^d) :=
    le_mul_of_one_le_right hc (Real.one_le_exp (by positivity))
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [recCoeff F hd, add_mul]
    split_ifs with hid hp
    · apply le_trans _ (expBound h0 hu hc)
      refine add_le_add (hh i) ?_
      rw [show x^i = x^(i-d) * x^d by rw [← pow_add,Nat.sub_add_cancel hid],←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hh _).trans hc') h0
    · apply le_trans _ (expBound h0 hu hc)
      refine add_le_add (hh i) ?_
      rw [show x^i = x^(i-d) * x^d by rw [← pow_add,Nat.sub_add_cancel hid],←mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih _ (by omega)) h0
    · simpa only [zero_mul,add_zero] using (hh i).trans hc'

lemma multipleCap (hd : 0 < d) (hx : 0 < x) (h1 : x ≤ 1/2) (hc : 0 ≤ C)
    (hh : capped x C F) (k : ℕ) :
    capped x (C * Real.exp (2*k*x^d)) (F * block d ^ k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ,←mul_assoc,Nat.cast_succ,show 2*((k:ℝ)+1)*x^d = 2*k*x^d + 2*x^d by ring,
      Real.exp_add, ←mul_assoc]
    exact growCap hd hx h1 (by positivity) ih

lemma capAll (L : ℕ → ℕ) (hx : 0 < x) (h1 : x ≤ 1/2) (n : ℕ) :
    capped x (Real.exp (∑ i ∈ Icc 1 n, 2*(L i:ℝ)*x^i)) (prodTo L n) := by
  induction n with
  | zero =>
    intro i
    by_cases h : i = 0 <;> simp [h,prodTo,coeff_one]
  | succ n ih =>
    rw [prodNext,Finset.sum_Icc_succ_top (by omega), Real.exp_add]
    split
    · rw [mul_one]
      intro i
      exact (ih i).trans (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by positivity)))
    · exact multipleCap (by omega) hx h1 (Real.exp_pos _).le ih _


variable {R : ℝ}
def Asym (L : ℕ → ℕ) (R : ℝ) :=
  Tendsto (fun n : ℕ => (n:ℝ) * L n / R^n) atTop (𝓝 1)

lemma control (hR : 15 ≤ R) (has : Asym L R) (hx : 0 < x) (hxR : x < R⁻¹) :
    Summable fun n => 2 * (L n : ℝ) * x^n := by
  have hr : 0 < R := by linarith
  have hb := has.eventually_le_const (by norm_num : (1:ℝ) < 2)
  obtain ⟨k,hk⟩ := eventually_atTop.1 hb
  have hz : x*R < 1 := (lt_div_iff₀ hr).mp (by simpa only [one_div] using hxR : x < 1/R)
  have hs := (summable_geometric_of_lt_one (by positivity) hz).mul_left 4
  rw [← summable_nat_add_iff (k+1)]
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
    ((summable_nat_add_iff (k+1)).mpr hs)
  intro n
  set i := n + (k+1)
  have h : 1 ≤ (i:ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
  have h' := (div_le_iff₀ (by positivity : 0 < R^i)).mp (hk i (by omega))
  have hn : (L i:ℝ) ≤ 2 * R^i := le_trans (le_mul_of_one_le_left (by positivity) h) h'
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ x^i)]

lemma weightBounds (n : ℕ) : 0 ≤ wt n ∧ wt n ≤ (n:ℝ) := by
  unfold wt
  split
  · exact ⟨by positivity,by exact_mod_cast Nat.sub_le n 1⟩
  · exact ⟨le_rfl,by positivity⟩

lemma wSum (hx : 0 < x) (hu : x < 1) : Summable (fun n => wt n * x^n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=x) (by rwa [Real.norm_eq_abs, abs_of_pos hx])
  simp only [pow_one] at h
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (weightBounds n).1 (pow_nonneg hx.le _))
    (fun n => mul_le_mul_of_nonneg_right (weightBounds n).2 (pow_nonneg hx.le _)) h

lemma weighted (hR : 15 ≤ R) (has : Asym L R) (hx : 0 < x) (hxR : x < R⁻¹) :
    Summable (fun n => wt n * coef L n * x^n) := by
  have hr : 0 < R := by linarith
  obtain ⟨y,hxy,hyR⟩ := exists_between hxR
  have hy := hx.trans hxy
  let C := Real.exp (∑' n : ℕ, 2 * (L n:ℝ) * y^n)
  have hb : ∀ n, coef L n * y^n ≤ C := by
    intro n
    have hy' : y ≤ 1/2 := by
      apply hyR.le.trans
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact (capAll L hy hy' n n).trans (Real.exp_le_exp.mpr
      ((control hR has hy hyR).sum_le_tsum _ (fun i _ => by positivity)))
  have hg := (wSum (div_pos hx hy) ((div_lt_one hy).mpr hxy)).mul_right C
  refine Summable.of_nonneg_of_le ?_ ?_ hg
  · intro n
    exact mul_nonneg (mul_nonneg (weightBounds n).1 (nonneg L n n)) (pow_nonneg hx.le _)
  intro n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb n)
    (mul_nonneg (weightBounds n).1 (by positivity)))
  rw [div_pow]
  apply le_of_eq
  field_simp


variable {A : ℕ → ℝ} {r : ℝ}


def weight (A : ℕ → ℝ) (z : ℝ) (i : ℕ) := A i * z^i
def barrier (x y : ℝ) (n : ℕ) := (x⁻¹)^n + (y⁻¹)^n

lemma oneAt {y : ℝ} (hx : 0 < x) (hxy : x < y)
    (ha : ∀ n, 0 ≤ A n) (ha2 : 0 < A 2)
    (hp : HasSum (weight A x) 1) (hq : Summable (weight A y)) :
    1 < ∑' n, weight A y n := by
  rw [← hp.tsum_eq]
  apply Summable.tsum_lt_tsum (i:=2) _ _ hp.summable hq
  · intro n
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy.le n) (ha n)
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.le (by decide : 2 ≠ 0)) ha2

lemma tailRatio {y : ℝ} (hx : 0 < x) (hxy : x < y)
    (ha : ∀ n, 0 ≤ A n) (hp : Summable (weight A x)) (hq : Summable (weight A y)) (k : ℕ) :
    (∑' j, weight A x (j+k)) * y^k ≤ (∑' j, weight A y (j+k)) * x^k := by
  rw [←tsum_mul_right,←tsum_mul_right]
  refine Summable.tsum_le_tsum ?_ (((summable_nat_add_iff k).mpr hp).mul_right (y^k))
    (((summable_nat_add_iff k).mpr hq).mul_right (x^k))
  intro j
  simp only [weight,pow_add]
  have h : 0 < y := hx.trans hxy
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy.le j)
    (mul_nonneg (ha (j+k)) (by positivity : 0 ≤ x^k*y^k))
  nlinarith only [hh]

lemma translate {z : ℝ} (hz : 0 < z) (k : ℕ) :
    (∑ i ∈ range k, A i * (z⁻¹)^(k+1-i)) =
    (∑ i ∈ range k, weight A z i) / z^(k+1) := by
  rw [Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hki := mem_range.mp hi
  have hz' : z^(k+1) = z^i * z^(k+1-i) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
  unfold weight
  rw [inv_pow,hz']
  field_simp

lemma eventualBarrier {y : ℝ} (hx : 0 < x) (hxy : x < y)
    (ha : ∀ n, 0 ≤ A n) (ha2 : 0 < A 2)
    (hp : HasSum (weight A x) 1) (hq : Summable (weight A y)) :
    ∃ N : ℕ, ∀ k, N ≤ k →
      barrier x y (k+1) ≤ ∑ i ∈ range k, A i * barrier x y (k+1-i) := by
  have hy := hx.trans hxy
  have hs := oneAt hx hxy ha ha2 hp hq
  have ht := (tendsto_sum_nat_add (weight A y)).mul_const y
  have hu := (hq.hasSum.tendsto_sum_nat.sub_const 1).mul_const x
  have hh := eventually_atTop.mp (ht.eventually_lt hu
    (show (0:ℝ)*y < ((∑' n, weight A y n)-1)*x by
      rw [zero_mul]; exact mul_pos (sub_pos.mpr hs) hx))
  obtain ⟨N,hN⟩ := hh
  refine ⟨N,fun k hk => ?_⟩
  have h := tailRatio hx hxy ha hp.summable hq k
  have H := mul_le_mul_of_nonneg_right h hy.le
  have H' := mul_le_mul_of_nonneg_left (hN k hk).le (pow_nonneg hx.le k)
  have e := (hp.summable.sum_add_tsum_nat_add k).trans hp.tsum_eq
  rw [show (∑' j, weight A x (j+k)) = 1 - ∑ i ∈ range k, weight A x i by linarith] at H
  simp only [barrier,mul_add,sum_add_distrib]
  rw [translate hx,translate hy,inv_pow,inv_pow]
  field_simp
  simp only [pow_succ]
  nlinarith only [H,H']


def parts (n : ℕ) := (range (n+1)).filter allowed

def words (n : ℕ) : Finset (List ℕ) :=
  if n = 0 then {[]} else
  (parts n).biUnion fun i => (words (n - max 1 i)).image (List.cons i)
termination_by n
decreasing_by omega

lemma wordsAt (hn : 0 < n) : words n =
    (parts n).biUnion fun i => (words (n-i)).image (List.cons i) := by
  rw [words,if_neg hn.ne']
  apply biUnion_congr rfl
  intro i hi
  have hh : 2 ≤ i := (mem_filter.mp hi).2.1
  rw [max_eq_right (by omega : 1 ≤ i)]

lemma spec {l : List ℕ} (hl : l ∈ words n) :
    l.sum = n ∧ ∀ i ∈ l, allowed i := by
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases h : n = 0
    · rw [words, if_pos h,mem_singleton] at hl
      simp [hl,h]
    rw [wordsAt (by omega : 0 < n)] at hl
    obtain ⟨i,hi,him⟩ := mem_biUnion.mp hl
    obtain ⟨s,hs,rfl⟩ := mem_image.mp him
    obtain ⟨hi',hai⟩ := mem_filter.mp hi
    have hle := mem_range.mp hi'
    have hi2 := hai.1
    obtain ⟨he,hv⟩ := ih _ (by omega : n-i < n) hs
    exact ⟨by simp [he,Nat.add_sub_of_le (by omega : i ≤ n)],
      by simpa only [List.forall_mem_cons] using And.intro hai hv⟩

def mass (A : ℕ → ℝ) (n : ℕ) := ∑ l ∈ words n, (l.map A).prod

lemma massNonneg (ha : ∀ i, 0 ≤ A i) (n : ℕ) : 0 ≤ mass A n := by
  apply sum_nonneg
  intro l hl
  clear hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_nonneg (ha a) ih

lemma mass0 (A : ℕ → ℝ) : mass A 0 = 1 := by
  rw [mass,words,if_pos rfl]
  simp

lemma massStep (hn : 0 < n) :
    mass A n = ∑ i ∈ parts n, A i * mass A (n-i) := by
  rw [mass,wordsAt hn,Finset.sum_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image (by intro x _ y _ h;exact (List.cons.inj h).2)]
    simp [mass,mul_sum]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro l hl hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp hl
    obtain ⟨y,_,he⟩ := mem_image.mp hr
    exact hij (List.cons.inj he).1.symm

lemma massSingle (ha : ∀ i, 0 ≤ A i) {i : ℕ} (hi : allowed i) (hin : i ≤ n) :
    A i * mass A (n-i) ≤ mass A n := by
  rw [massStep (by have := hi.1;omega : 0 < n)]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (ha j) (massNonneg ha _))
    (mem_filter.mpr ⟨mem_range.mpr (by omega),hi⟩)

lemma massPos (ha : ∀ i, 0 ≤ A i) (h2 : 0 < A 2) (h3 : 0 < A 3) (hn : 2 ≤ n) :
    0 < mass A n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 3
    · subst n
      refine lt_of_lt_of_le (mul_pos h3 ?_) (massSingle ha (by unfold allowed; decide : allowed 3) le_rfl)
      simp [mass0]
    refine lt_of_lt_of_le (mul_pos h2 ?_) (massSingle ha (by unfold allowed; decide : allowed 2) hn)
    by_cases h' : n = 2
    · subst n; simp [mass0]
    exact ih (n-2) (by omega) (by omega)


lemma growth {y : ℝ} (hx : 0 < x) (hxy : x < y) (ha : ∀ n, 0 ≤ A n)
    (hz : ∀ n, ¬ allowed n → A n = 0) (ha2 : 0 < A 2) (ha3 : 0 < A 3)
    (hp : HasSum (weight A x) 1) (hq : Summable (weight A y)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, 2 ≤ n → c * (x⁻¹)^n ≤ mass A n := by
  obtain ⟨N,hN⟩ := eventualBarrier hx hxy ha ha2 hp hq
  have hy := hx.trans hxy
  have hb (n : ℕ) : 0 < barrier x y n := by unfold barrier;positivity
  let s := Icc 2 (N+2)
  let f := fun n => mass A n / barrier x y n
  obtain ⟨j,hj,hj'⟩ := exists_min_image s f ⟨2,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  let c := f j
  have hc : 0 < c := div_pos (massPos ha ha2 ha3 (mem_Icc.mp hj).1) (hb j)
  have main (n : ℕ) (hn : 2 ≤ n) : c * barrier x y n ≤ mass A n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hm : n ≤ N+2
      · exact (le_div_iff₀ (hb n)).mp (hj' n (mem_Icc.mpr ⟨hn,hm⟩))
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      refine (mul_le_mul_of_nonneg_left (hN k (by omega)) hc.le).trans ?_
      rw [massStep (by omega : 0 < k+1),mul_sum]
      apply le_trans (b:=∑ i ∈ (range k).filter allowed, A i * mass A (k+1-i))
      · rw [sum_filter]
        refine sum_le_sum fun i hi => ?_
        by_cases hi' : allowed i <;> simp only [hi',if_true,if_false]
        · have hit := hi'.1
          have hik := mem_range.mp hi
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (ih _ (by omega) (by omega)) (ha i)
        · simp [hz _ hi']
      · apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨hik,hallowed⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hik;omega),hallowed⟩
        · intro i _ _
          exact mul_nonneg (ha i) (massNonneg ha _)
  refine ⟨c,hc,fun n hn => le_trans ?_ (main n hn)⟩
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact le_add_of_nonneg_right (by positivity)

lemma prodW {l : List ℕ} (hl : ∀ i ∈ l, allowed i) :
    (l.map wt).prod = (((l.map (fun n => n-1)).prod : ℕ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at hl
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,Nat.cast_mul,ih hl.2]
    simp [wt,hl.1]

lemma prodWeighted (A : ℕ → ℝ) (l : List ℕ) :
    (l.map fun n => wt n * A n).prod = (l.map wt).prod * (l.map A).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.prod_cons,ih];ring

lemma prodPos (hL : ∀ n, 0 < n → 0 < L n) {l : List ℕ} (hl : ∀ i ∈ l, allowed i) :
    0 < (l.map (coef L)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at hl
    exact mul_pos (coefPos hL hl.1.1) (ih hl.2)

variable {b t g : ℕ} {B : Fin t → ℕ} {S : List ℕ → Finset (Fin t)}
lemma counts (hL : ∀ n, 0 < n → 0 < L n) (hb : 0 < b)
    (hd : ∀ x y, x ≠ y → Disjoint (S x) (S y))
    (hs : ∀ l ∈ words n,
      (l.map (fun j => j-1)).prod ≤ (S l).card ∧
      ∀ i ∈ S l, (b:ℝ) * 248^g * (l.map (coef L)).prod ≤ (B i:ℝ)) :
    mass wt n ≤ (((univ : Finset (Fin t)).filter (fun i => 0 < B i)).card : ℝ) ∧
      (b:ℝ) * mass (fun j => wt j * coef L j) n ≤ ∑ i, (B i:ℝ) := by
  have hdis : Set.PairwiseDisjoint (↑(words n)) S := fun i _ j _ => hd i j
  constructor
  · have hsub : (words n).biUnion S ⊆ univ.filter (fun i => 0 < B i) := by
      intro i hi
      obtain ⟨l,hl,hli⟩ := mem_biUnion.mp hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have hp := prodPos hL (spec hl).2
      have hi' : 0 < (B i:ℝ) := lt_of_lt_of_le (by positivity) ((hs l hl).2 i hli)
      exact_mod_cast hi'
    refine le_trans ?_ (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub))
    rw [card_biUnion hdis,Nat.cast_sum]
    exact sum_le_sum fun l hl => by
      rw [prodW (spec hl).2]
      exact_mod_cast (hs l hl).1
  · have hsub : (words n).biUnion S ⊆ univ := subset_univ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i => (B i:ℝ))
      hsub (by intros;positivity))
    rw [sum_biUnion hdis,mass,mul_sum]
    apply sum_le_sum
    intro l hl
    rw [prodWeighted,prodW (spec hl).2]
    have hp := prodPos hL (spec hl).2
    have hbound := sum_le_sum ((hs l hl).2)
    rw [sum_const,nsmul_eq_mul] at hbound
    apply le_trans _ hbound
    have hn : (((l.map (fun j => j-1)).prod:ℕ):ℝ) ≤ ((S l).card:ℝ) := by
      exact_mod_cast (hs l hl).1
    have hle : 1 ≤ (248:ℝ)^g := one_le_pow₀ (by norm_num)
    calc
      _ = (((l.map (fun j => j-1)).prod:ℕ):ℝ) * (b * 1 * (l.map (coef L)).prod) := by ring
      _ ≤ _ := by gcongr


lemma scaled {Q c a : ℝ} {m g : ℕ} (hQ : 0 < Q) (hgm : g ≤ m) (h : c ≤ a / Q^g) :
    c * Q^m ≤ a * Q^(m-g) := by
  rw [show Q^m = Q^g * Q^(m-g) from by rw [←pow_add,Nat.add_sub_of_le hgm],←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp h) (by positivity)


lemma lowBlock (k : ℕ) :
    coeff 0 (block 1 ^ k) = 1 ∧
    coeff 1 (block 1 ^ k) = (k:ℝ) ∧
    2 * coeff 2 (block 1 ^ k) = (k:ℝ) * (k-1:ℝ) ∧
    6 * coeff 3 (block 1 ^ k) = (k:ℝ) * (k-1:ℝ) * (k-2:ℝ) := by
  induction k with
  | zero => norm_num [PowerSeries.coeff_one]
  | succ k ih =>
    obtain ⟨h0,h1,h2,h3⟩ := ih
    rw [pow_succ]
    norm_num only [recCoeff _ (show 0 < 1 by decide), Nat.cast_succ,
      show ¬1 ≤ 0 by decide, show 1 ≤ 1 by decide, show 1 ≤ 2 by decide, show 1 ≤ 3 by decide,
      if_true,if_false, show 1 % 2 = 1 by decide, show 1-1=0 by decide, show 2-1=1 by decide,
      show 3-1=2 by decide,h0,h1, add_zero]
    all_goals repeat' first | constructor | linarith

lemma blockTwo (F : PS) (hF : nn F) (k i : ℕ) :
    coeff (i+2) F + k * coeff i F ≤ coeff (i+2) (F * block 2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := copies hF (show 0 < 2 by decide) (k+1) i
    rw [pow_succ, ← mul_assoc] at h
    rw [pow_succ, ← mul_assoc, recCoeff _ (show 0 < 2 by decide),
      if_pos (by omega), if_neg (by decide), Nat.add_sub_cancel, Nat.cast_succ]
    linarith

lemma lowCoef (h1 : L 1 = 248) (h2 : 3876 ≤ L 2) :
    34504 ≤ coef L 2 ∧ 3472744 ≤ coef L 3 := by
  have he : prodTo L 1 = block 1 ^ 248 := by
    rw [show 1 = 0+1 from rfl, prodNext]
    norm_num [prodTo, h1]
  obtain ⟨h0,h1',h2',h3'⟩ := lowBlock 248
  norm_num at h1' h2' h3'
  have h2r : (3876:ℝ) ≤ L 2 := by exact_mod_cast h2
  have hb (i : ℕ) := blockTwo _ (nonneg L 1) (L 2) i
  have he2 : prodTo L 2 = prodTo L 1 * block 2 ^ L 2 := by
    rw [show 2 = 1+1 from rfl, prodNext, if_neg (by decide)]
  have he3 : prodTo L 3 = prodTo L 2 := by
    rw [show 3 = 2+1 from rfl, prodNext, if_pos (by decide), mul_one]
  unfold coef
  rw [he3,he2]
  constructor
  · refine le_trans ?_ (hb 0)
    rw [he,h0]
    norm_num
    linarith
  · refine le_trans ?_ (hb 1)
    rw [he,h1']
    norm_num
    linarith


lemma large_rate {P : ℝ} (hp : 0 < P) (h1 : L 1 = 248) (h2 : 3876 ≤ L 2)
    (h : HasSum (fun n => wt n * coef L n / P^n) 1) : 248 < P := by
  obtain ⟨ha,hb⟩ := lowCoef h1 h2
  have hle := h.summable.sum_le_tsum ({2,3} : Finset ℕ)
    (fun i _ => div_nonneg (mul_nonneg (weightBounds i).1 (nonneg L i i)) (pow_nonneg hp.le _))
  change (∑ i ∈ ({2,3} : Finset ℕ), wt i * coef L i / P ^ i) ≤ ∑' i : ℕ, wt i * coef L i / P ^ i at hle
  rw [h.tsum_eq] at hle
  norm_num [wt,allowed] at hle
  by_contra! hc
  have hA : 34504 / (248:ℝ)^2 ≤ coef L 2 / P^2 := by gcongr
  have hB : (2 * 3472744) / (248:ℝ)^3 ≤ 2 * coef L 3 / P^3 := by gcongr
  linarith

lemma massRate {Q : ℝ} (hr : 0 < r) (hQ : r⁻¹ < Q) (ha : ∀ n, 0 ≤ A n)
    (hz : ∀ n, ¬ allowed n → A n = 0) (ha2 : 0 < A 2) (ha3 : 0 < A 3)
    (hs : ∀ x, 0 < x → x < r → Summable (fun n => A n * x^n))
    (hp : HasSum (fun n => A n / Q^n) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, 2 ≤ n → c * Q^n ≤ mass A n := by
  have hQ' := (inv_pos.mpr hr).trans hQ
  have hx : Q⁻¹ < r := by
    simpa only [one_div,inv_inv] using one_div_lt_one_div_of_lt (inv_pos.mpr hr) hQ
  obtain ⟨y,hxy,hyr⟩ := exists_between hx
  have hp' : HasSum (weight A Q⁻¹) 1 := by
    unfold weight
    simpa only [div_eq_mul_inv,inv_pow] using hp
  simpa only [inv_inv] using growth (inv_pos.mpr hQ') hxy ha hz ha2 ha3 hp'
    (hs y ((inv_pos.mpr hQ').trans hxy) hyr)


end KTPencil
end

open KTPencil
set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.FixedBundlePencilGrowth : (by
  classical
  exact
    ∀ (g : ℕ) (R : ℝ) (L : ℕ → ℕ),
      1 < g → 15 ≤ R → L 1 = 248 → 3876 ≤ L 2 → (∀ n : ℕ, 0 < n → 0 < L n) →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * (L n : ℝ) / R ^ n)
        Filter.atTop (nhds (1 : ℝ)) →
      let X := (PowerSeries.X : PowerSeries ℝ)
      let h := fun n : ℕ =>
        PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n, if 3 ∣ d then 1 else
          if d % 2 = 1 then (1 + X ^ d) ^ (L d) else ((1 - X ^ d)⁻¹) ^ (L d))
      let I := fun n : ℕ => 2 ≤ n ∧ n % 3 ≠ 1
      let w := fun n : ℕ => if I n then ((n - 1 : ℕ) : ℝ) else 0
      ∀ R₀ R₁ : ℝ, 1 < R₀ → R < R₁ →
        HasSum (fun n : ℕ => w n / R₀ ^ n) 1 →
        HasSum (fun n : ℕ => w n * h n / R₁ ^ n) 1 →
        248 < R₁ ∧
        ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 30 * (2 * g - 2) < m →
          ∀ (b t : ℕ) (B : Fin 3 → Fin t → ℕ) (S : List ℕ → Finset (Fin t)),
          0 < b → (∀ x y, x ≠ y → Disjoint (S x) (S y)) →
          (∀ x : List ℕ, x.sum = m - g → (∀ n ∈ x, I n) →
            x.head? = some 3 → 2 * (2 * g - 2) < x.length →
            (x.map (fun n => n - 1)).prod ≤ (S x).card ∧
            ∀ i ∈ S x, ∀ k : Fin 3, (b : ℝ) * 248 ^ g * (x.map h).prod ≤ (B k i : ℝ)) →
          ∀ k : Fin 3,
            c * R₀ ^ m ≤ (((Finset.univ : Finset (Fin t)).filter
              (fun i => 0 < B k i)).card : ℝ) ∧
            (b : ℝ) * c * R₁ ^ m ≤ ∑ i : Fin t, (B k i : ℝ)) := by
  classical
  intro g R L hg hR h1 h2 hL ht X h I w
  have hr : 0 < R := by linarith
  have hw : w = wt := by
    funext n
    by_cases hi : 2 ≤ n ∧ n % 3 ≠ 1 <;> simp [w,I,wt,allowed,hi]
  have hh : h = coef L := by
    funext n
    unfold h coef prodTo
    congr 1
    apply prod_congr rfl
    intro d hd
    unfold block
    dsimp only [X]
    split_ifs <;> rfl
  rw [hw,hh]
  intro Q P hQ hP hsq hsp
  have hw0 (n : ℕ) (hn : ¬allowed n) : wt n = 0 := if_neg hn
  have hw2 : 0 < wt 2 := by norm_num [wt,allowed]
  have hw3 : 0 < wt 3 := by norm_num [wt,allowed]
  obtain ⟨c,hc,hmQ⟩ := massRate (r:=1) (Q:=Q) (by norm_num) (by simpa using hQ)
    (fun i => (weightBounds i).1) hw0 hw2 hw3 (fun _ => wSum) hsq
  have hQ' : 0 < Q := by linarith
  let A := fun i => wt i * coef L i
  have hA (n : ℕ) : 0 ≤ A n := mul_nonneg (weightBounds n).1 (nonneg L n n)
  have hz (n : ℕ) (hn : ¬allowed n) : A n = 0 := by simp [A,hw0 n hn]
  have ha2 : 0 < A 2 := mul_pos hw2 (coefPos hL le_rfl)
  have ha3 : 0 < A 3 := mul_pos hw3 (coefPos hL (by decide))
  obtain ⟨a,ha,hmP⟩ := massRate (Q:=P) (inv_pos.mpr hr) (by simpa using hP)
    hA hz ha2 ha3 (fun _ => weighted hR ht) hsp
  have hP' := hr.trans hP
  let N := 2 * (2*g - 2) + 1
  let f := List.replicate N 3
  let j := g + f.sum
  let u := min (c/Q^j) (a/P^j)
  refine ⟨large_rate hP' h1 h2 hsp,u,by unfold u;positivity, j+2, ?_⟩
  intro m hm _ b t B S hb hd hs k
  let S' := fun l => S (f ++ l)
  have dis (x y : List ℕ) (hxy : x ≠ y) : Disjoint (S' x) (S' y) :=
    hd _ _ fun eq => hxy (List.append_cancel_left eq)
  have hf : 1 ≤ (f.map (fun n => n - 1)).prod := by
    simp only [f,List.map_replicate,List.prod_replicate]
    exact one_le_pow₀ (by norm_num)
  have hf' : 1 ≤ (f.map (coef L)).prod := by
    simp only [f,List.map_replicate,List.prod_replicate]
    exact one_le_pow₀ (by linarith [(lowCoef h1 h2).2])
  have req (l : List ℕ) (hl : l ∈ words (m-j)) :
      (l.map (fun n => n - 1)).prod ≤ (S' l).card ∧
      ∀ i ∈ S' l, (b : ℝ) * 248 ^ g * (l.map (coef L)).prod ≤ (B k i : ℝ) := by
    have hv := spec hl
    have sum : (f++l).sum = m-g := by
      rw [List.sum_append, hv.1]
      unfold j at *
      omega
    have good : ∀ n ∈ f++l, I n := by
      intro n hn
      rcases List.mem_append.mp hn with hn|hn
      · rw [(List.mem_replicate.mp hn).2]
        decide
      · exact hv.2 n hn
    have start : (f++l).head? = some 3 := by
      simp [f,N,List.replicate_succ]
    have length : 2 * (2 * g - 2) < (f++l).length := by
      simp [f,N]
      omega
    obtain ⟨hcard,hi⟩ := hs (f++l) sum good start length
    simp only [List.map_append,List.prod_append] at hcard hi
    constructor
    · exact le_trans (le_mul_of_one_le_left (Nat.zero_le _) hf) hcard
    · intro i hi'
      exact le_trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (prodPos hL hv.2).le hf') (by positivity)) (hi i hi' k)
  have hc' := counts (n:=m-j) (g:=g) (B:=B k) hL hb dis req
  have hmn : 2 ≤ m-j := by omega
  refine ⟨le_trans ?_ hc'.1,le_trans ?_ hc'.2⟩
  · exact (scaled hQ' (by omega : j ≤ m) (min_le_left _ _)).trans (hmQ _ hmn)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((scaled hP' (by omega : j ≤ m) (min_le_right _ _)).trans (hmP _ hmn)) (by positivity)
