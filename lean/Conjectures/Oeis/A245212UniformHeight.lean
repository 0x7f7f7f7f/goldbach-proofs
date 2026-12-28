import Mathlib

/-!
# Separation for products of local masses

Choose an empty interval of multiplicative scales and approximate two
products with common local denominators. The error is strictly below
the reciprocal of the new common denominator, so an integer relation
is preserved exactly. The second use allows a one-sided error.
-/

namespace ProductSeparation

open Finset
variable {ι : Type*} {S : Finset ι} {a c d m t : ℕ} {x y : ℝ}

theorem scales (T : Finset ℕ) (m b : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b) :
    ∃ t, m ≤ t ∧ t ≤ m ^ (b ^ T.card) ∧
      ∀ z ∈ T, z ≤ t ∨ t ^ b < z := by
  induction T using Finset.strongInductionOn generalizing m with
  | _ T ih =>
    by_cases ex : ∃ z ∈ T, m < z ∧ z ≤ m ^ b
    · obtain ⟨z, hz, -, uz⟩ := ex
      obtain ⟨t, ht, ut, gap⟩ :=
        ih (T.erase z) (erase_ssubset hz) (m ^ b) (one_le_pow₀ hm)
      refine ⟨t, (le_self_pow₀ hm (by omega)).trans ht, ut.trans ?_, fun j hj => ?_⟩
      · rw [← pow_mul, ← pow_succ', card_erase_add_one hz]
      · by_cases e : j = z
        · exact Or.inl (e ▸ uz.trans ht)
        · exact gap j (mem_erase.mpr ⟨e, hj⟩)
    · refine ⟨m, le_rfl, le_self_pow₀ hm (by have : 1 ≤ b^T.card := one_le_pow₀ hb; omega), fun j hj => ?_⟩
      exact or_iff_not_imp_left.mpr fun hj' =>
        lt_of_not_ge fun u => ex ⟨j, hj, lt_of_not_ge hj', u⟩

/-- A natural numerator on a prescribed denominator. -/
def Grid (d : ℕ) (x : ℝ) : Prop := ∃ k : ℕ, d * x = (k : ℝ)

lemma Grid.add (hx : Grid d x) (hy : Grid d y) : Grid d (x+y) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨i+j, by rw [mul_add, hi, hj, Nat.cast_add]⟩

lemma Grid.scale (hx : Grid d x) (a : ℕ) : Grid d (a*x) := by
  obtain ⟨i, hi⟩ := hx
  exact ⟨a*i, by rw [mul_left_comm, hi, Nat.cast_mul]⟩

lemma Grid.mul {b : ℕ} (hx : Grid d x) (hy : Grid b y) :
    Grid (d*b) (x*y) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨i*j, by rw [Nat.cast_mul, mul_mul_mul_comm, hi, hj, Nat.cast_mul]⟩

theorem grid_prod {D : ι → ℕ} {f : ι → ℝ} (h : ∀ i ∈ S, Grid (D i) (f i)) :
    Grid (∏ i ∈ S, D i) (∏ i ∈ S, f i) := by
  choose! g hg using (show ∀ i ∈ S, ∃ k : ℕ, (D i : ℝ) * f i = (k : ℝ) from h)
  refine ⟨∏ i ∈ S, g i, ?_⟩
  rw [Nat.cast_prod, ← prod_mul_distrib, Nat.cast_prod]
  exact prod_congr rfl hg

theorem Grid.rigid (hx : Grid d x) (hd : 0 < d) (h : (d : ℝ) * |x-c| < 1) :
    x = c := by
  obtain ⟨i, hi⟩ := hx
  rw [← abs_of_pos (show (0:ℝ) < d by positivity), ← abs_mul, mul_sub, hi,
    ← Nat.cast_mul] at h
  rw [abs_lt] at h
  have e : i = d*c := by
    rcases lt_trichotomy i (d*c) with hl|he|hg
    · have : (i : ℝ)+1 ≤ ((d*c : ℕ) : ℝ) := by exact_mod_cast hl
      linarith
    · exact he
    · have : ((d*c : ℕ) : ℝ)+1 ≤ i := by exact_mod_cast hg
      linarith
  rw [e, Nat.cast_mul] at hi
  exact mul_left_cancel₀ (by positivity : (d:ℝ) ≠ 0) hi

theorem Grid.divides {q : ℕ} (hx : Grid d x) (h : (q:ℝ)*x = c) : q ∣ d*c := by
  obtain ⟨v, hv⟩ := hx
  refine ⟨v, ?_⟩
  have h' : (d:ℝ)*c = (q:ℝ)*v := by rw [← h, mul_left_comm, hv]
  exact_mod_cast h'

theorem prod_error {f g : ι → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ S, |f i| ≤ 2 ∧ |g i| ≤ 2 ∧ |f i - g i| ≤ b) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ (S.card : ℝ) * 2 ^ S.card * b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add_one, pow_succ]
    obtain ⟨fi, -, ei⟩ := h i (mem_insert_self _ _)
    have hs := fun j (hj : j ∈ S) => h j (mem_insert_of_mem hj)
    have gs : |∏ j ∈ S, g j| ≤ (2:ℝ) ^ S.card := by
      rw [Finset.abs_prod, ← prod_const]
      exact prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j hj => (hs j hj).2.1)
    have key : f i * (∏ j ∈ S, f j) - g i * (∏ j ∈ S, g j) =
        f i * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j) + (f i - g i)*(∏ j ∈ S, g j) := by ring
    rw [key]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul fi (ih hs) (abs_nonneg _) (by norm_num))
      (mul_le_mul ei gs (abs_nonneg _) hb)).trans (by
        linarith [show 0 ≤ 2 ^ S.card * b by positivity])

/-- A local approximation with numerator resolution and controlled error. -/
structure Fits (t k d : ℕ) (x y : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ t ^ 3
  grid : Grid d y
  size : |x| ≤ 2
  approx : |y| ≤ 2
  error : |x-y| ≤ 2 / (t : ℝ) ^ (3*k+1)

def floorSize (a k : ℕ) := 8 * (a+1) * (k+1) * 2^k

lemma floorSize_ge (a k : ℕ) : a + 2 ≤ floorSize a k := by
  have : 1 ≤ 2^k := one_le_pow₀ (by decide)
  unfold floorSize
  calc
    _ ≤ 8*(a+1) := by omega
    _ ≤ _ := (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans
      (Nat.le_mul_of_pos_right _ this)

variable {D : ι → ℕ} {f g f' g' : ι → ℝ}

lemma den_bounds (h : ∀ i ∈ S, Fits t S.card (D i) (f i) (f' i)) :
    0 < ∏ i ∈ S, D i ∧ ∏ i ∈ S, D i ≤ t^(3*S.card) := by
  refine ⟨prod_pos fun i hi => (h i hi).pos, ?_⟩
  rw [pow_mul]
  exact prod_le_pow_card S D (t^3) fun i hi => (h i hi).small

lemma combined_bound (h0 : floorSize a S.card ≤ t) :
    (a + (1:ℝ)) * (S.card * 2 ^ S.card * (2 / (t:ℝ) ^ (3*S.card+1))) ≤
      1/(4*(t:ℝ)^(3*S.card)) := by
  have tt := (floorSize_ge a _).trans h0
  have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have bound : (8:ℝ) * (a+1) * (S.card+1) * 2^S.card ≤ t := by
    unfold floorSize at h0
    exact_mod_cast h0
  rw [pow_succ]
  field_simp
  nlinarith [show 0 ≤ ((a:ℝ)+1)*2^S.card by positivity]

theorem pin {z : ℝ} (h0 : floorSize a S.card ≤ t)
    (hf : ∀ i ∈ S, Fits t S.card (D i) (f i) (f' i)) (hg : Grid (∏ i ∈ S, D i) z)
    (h : |(a:ℝ)*(∏ i ∈ S, f i) + z - c| ≤
      1/(2*(t:ℝ)^(3*S.card))) : (a:ℝ)*(∏ i ∈ S, f' i) + z = c := by
  obtain ⟨dp, du⟩ := den_bounds hf
  have tp : (0:ℝ) < t := by
    have := (floorSize_ge a _).trans h0
    exact_mod_cast (show 0 < t by omega)
  have he := prod_error (S:=S) (b:=2/(t:ℝ)^(3*S.card+1)) (by positivity)
    (fun i hi => And.intro (hf i hi).size (And.intro (hf i hi).approx (hf i hi).error))
  have he' := (mul_le_mul_of_nonneg_left he (show 0 ≤ (a:ℝ)+1 by positivity)).trans
    (combined_bound h0)
  apply Grid.rigid (((grid_prod (fun i hi => (hf i hi).grid)).scale a).add hg) dp
  have e : |(a:ℝ)*(∏ i ∈ S, f' i) + z - c| < 1 / (t:ℝ)^(3*S.card) := by
    have Q : 0 < 1 / (t:ℝ)^(3*S.card) := by positivity
    rw [abs_le] at h
    apply abs_lt.mpr
    have e1 := le_abs_self ((∏ i ∈ S, f i) - ∏ i ∈ S, f' i)
    have e2 := neg_le_abs ((∏ i ∈ S, f i) - ∏ i ∈ S, f' i)
    rw [show 1/(4*(t:ℝ)^(3*S.card)) = 1/(t:ℝ)^(3*S.card)/4 by ring] at he'
    rw [show 1/(2*(t:ℝ)^(3*S.card)) = 1/(t:ℝ)^(3*S.card)/2 by ring] at h
    constructor <;> nlinarith
  rw [lt_div_iff₀ (by positivity)] at e
  have du' : ((∏ i ∈ S, D i : ℕ):ℝ) ≤ (t:ℝ)^(3*S.card) := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr du
  rw [mul_comm] at e
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right du' (abs_nonneg _)) e


theorem pin_two (h0 : floorSize a S.card ≤ t)
    (hf : ∀ i ∈ S, Fits t S.card (D i) (f i) (f' i))
    (hg : ∀ i ∈ S, Fits t S.card (D i) (g i) (g' i))
    (h : (a:ℝ)*(∏ i ∈ S, f i) + ∏ i ∈ S, g i = c) :
    (a:ℝ)*(∏ i ∈ S, f' i) + ∏ i ∈ S, g' i = c := by
  apply pin h0 hf (grid_prod fun i hi => (hg i hi).grid)
  rw [← h, add_sub_add_left_eq_sub, abs_sub_comm]
  have he := prod_error (S:=S) (b:=2/(t:ℝ)^(3*S.card+1)) (by positivity)
    (fun i hi => And.intro (hg i hi).size (And.intro (hg i hi).approx (hg i hi).error))
  refine he.trans ?_
  refine (le_mul_of_one_le_left (by positivity) (show 1 ≤ (a : ℝ) + 1 by simp)).trans ?_
  refine (combined_bound h0).trans ?_
  have tt := (floorSize_ge a _).trans h0
  have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- Repeated use of the same uniform growth envelope. -/
def rate (k : ℕ) := (3*k+1)^(2*k)

theorem pair_scales (S : Finset ℕ) (N : ℕ → ℕ) (hm : 1 ≤ m) :
    ∃ t, m ≤ t ∧ t ≤ m ^ rate S.card ∧
      ∀ p ∈ S, (p ≤ t ∨ t^(3*S.card+1) < p) ∧
        (p^(N p) ≤ t ∨ t^(3*S.card+1) < p^(N p)) := by
  let T := S ∪ S.image (fun p => p^(N p))
  obtain ⟨t, hl, hu, gap⟩ := scales T m (3*S.card+1) hm (by omega)
  have hc : T.card ≤ 2 * S.card := by
    unfold T
    refine (card_union_le _ _).trans ?_
    have := card_image_le (s:=S) (f:=fun p => p^(N p))
    omega
  refine ⟨t, hl, hu.trans (Nat.pow_le_pow_right hm (Nat.pow_le_pow_right (by omega) hc)),
    fun p hp => ⟨gap _ (mem_union_left _ hp), gap _ (mem_union_right _ ?_)⟩⟩
  exact mem_image.mpr ⟨p,hp,rfl⟩

end ProductSeparation


/-!
# Prime powers and two simultaneous truncations

N is one more than the exponent. At the natural point the local masses
are the two divisor sums divided by N times the prime power. At a large
power keep the full dependence on N, even when its exponential correction
is too small to detect. A large prime is replaced by its limiting factors.

The normalization of the unweighted case is used by Yi Yu, aiXiv
2612.02176. Here the two products are handled on a common grid.
-/

namespace DivisorSlope
open Finset ProductSeparation

noncomputable section

def wSum (p e : ℕ) := ∑ i ∈ range (e+1), (i+1)*p^i
def gSum (p e : ℕ) := ∑ i ∈ range (e+1), p^i

def roof (p : ℕ) : ℝ := p / ((p : ℝ)-1)
def eps (p N : ℕ) : ℝ := 1 / (p:ℝ)^N
def mid (p N : ℕ) : ℝ := roof p / N
def Y (p N : ℕ) := mid p N * (1 - eps p N)
def line (p : ℕ) (y : ℝ) := ((p:ℝ) - y) / (p-1)
def X (p N : ℕ) := line p (Y p N)
def clipped (p N : ℕ) := line p (mid p N)

variable {p N e k t : ℕ}

theorem weighted_sum (p e : ℕ) :
    (wSum p e : ℝ) * (p-1) + gSum p e = (e+1 : ℝ)*p^(e+1) := by
  unfold wSum gSum
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, sum_range_succ (fun i => p^i), Nat.cast_add, Nat.cast_add]
    push_cast at ih ⊢
    rw [pow_succ _ (e+1)]
    linear_combination ih

theorem natural_mass (hp : 2 ≤ p) (e : ℕ) :
    (((e+1)*p^e : ℕ) : ℝ) * X p (e+1) = wSum p e ∧
      (((e+1)*p^e : ℕ) : ℝ) * Y p (e+1) = gSum p e := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pm : (0:ℝ) < p-1 := by linarith
  have p0 : (0:ℝ) < p := by linarith
  have gy : (((e+1)*p^e : ℕ) : ℝ) * Y p (e+1) = gSum p e := by
    have h := geom_sum_mul (p : ℝ) (e+1)
    unfold Y mid roof eps gSum
    push_cast
    rw [pow_succ] at h ⊢
    field_simp
    linear_combination -h
  refine ⟨?_, gy⟩
  unfold X line
  rw [← mul_div_assoc, div_eq_iff pm.ne', mul_sub, gy]
  push_cast
  have h := weighted_sum p e
  rw [pow_succ] at h
  linear_combination -h

lemma roof_bounds (hp : 2 ≤ p) : 1 < roof p ∧ roof p ≤ 2 := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pm : (0:ℝ) < p-1 := by linarith
  unfold roof
  rw [lt_div_iff₀ pm, div_le_iff₀ pm]
  constructor <;> linarith

lemma eps_bounds (hp : 2 ≤ p) (hn : 2 ≤ N) :
    0 < eps p N ∧ eps p N < 1 / (p:ℝ) := by
  have pp : (1:ℝ) < p := by exact_mod_cast hp
  exact ⟨by unfold eps; positivity, one_div_lt_one_div_of_lt (by positivity)
    (by simpa only [pow_one] using pow_lt_pow_right₀ pp (show 1 < N from hn))⟩

lemma mid_bounds (hp : 2 ≤ p) (hn : 2 ≤ N) :
    0 < mid p N ∧ mid p N ≤ 1 := by
  obtain ⟨lo, hi⟩ := roof_bounds hp
  have nn : (2:ℝ) ≤ N := by exact_mod_cast hn
  unfold mid
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

lemma Y_bounds (hp : 2 ≤ p) (hn : 2 ≤ N) :
    1 / (N:ℝ) < Y p N ∧ Y p N < mid p N := by
  obtain ⟨lo, hi⟩ := eps_bounds hp hn
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have nn : (2:ℝ) ≤ N := by exact_mod_cast hn
  have mb := (mid_bounds hp hn).1
  unfold Y
  constructor
  · calc
      _ = mid p N * (1-1/(p:ℝ)) := by
        unfold mid roof
        have : (0:ℝ) < p-1 := by linarith
        field_simp
      _ < _ := mul_lt_mul_of_pos_left (by linarith) mb
  · exact mul_lt_of_lt_one_right mb (by linarith)

lemma line_bounds (hp : 2 ≤ p) {y : ℝ} (hy : 0 ≤ y) (uy : y ≤ 1) :
    1 ≤ line p y ∧ line p y ≤ roof p := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pm : (0:ℝ) < p-1 := by linarith
  unfold line roof
  rw [le_div_iff₀ pm, div_le_div_iff_of_pos_right pm]
  constructor <;> linarith

lemma X_bounds (hp : 2 ≤ p) (hn : 2 ≤ N) :
    1 < X p N ∧ X p N ≤ roof p := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pm : (0:ℝ) < p-1 := by linarith
  obtain ⟨l, h⟩ := Y_bounds hp hn
  have y := h.trans_le (mid_bounds hp hn).2
  exact ⟨(lt_div_iff₀ pm).mpr (by linarith), (line_bounds hp ((show (0:ℝ) ≤ 1/N by positivity).trans l.le) y.le).2⟩

lemma clip_eq (hp : 2 ≤ p) (hn : 2 ≤ N) :
    clipped p N = mid p N * ((N:ℝ) - 1 / (p-1 : ℝ)) := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have nn : (2:ℝ) ≤ N := by exact_mod_cast hn
  have pm : (0:ℝ) < p-1 := by linarith
  unfold clipped line mid roof
  field_simp

lemma deltaX (p N : ℕ) :
    X p N = clipped p N + mid p N * eps p N / (p-1 : ℝ) := by
  unfold X clipped line Y
  ring

lemma truncated_bounds (hp : 2 ≤ p) (hn : 2 ≤ N) :
    1 ≤ clipped p N ∧ clipped p N ≤ X p N ∧ X p N - clipped p N ≤ eps p N := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pm : (0:ℝ) < p-1 := by linarith
  obtain ⟨a,b⟩ := mid_bounds hp hn
  have e := (eps_bounds hp hn).1
  refine ⟨(line_bounds hp a.le b).1, ?_, ?_⟩
  · rw [deltaX]; exact le_add_of_nonneg_right (by positivity)
  rw [deltaX, add_sub_cancel_left, div_le_iff₀ pm]
  nlinarith

/-- The exponential and rational approximations switch at different scales. -/
def cut (t p N : ℕ) := p ≤ t ∧ t < p^N
instance (t p N : ℕ) : Decidable (cut t p N) := by unfold cut; infer_instance

def Xat (t p N : ℕ) := if p ≤ t then
    if t < p^N then clipped p N else X p N
  else 1

def Yat (t p N : ℕ) := if p ≤ t then
    if t < p^N then mid p N else Y p N
  else (1:ℝ) / N

def den (t p N : ℕ) := N * (if p ≤ t then
    if t < p^N then (p-1)^2 else p^(N-1)
  else 1)

def tick (t p N : ℕ) := if cut t p N then eps p N else 0

lemma cut_eq (hc : cut t p N) :
    Xat t p N = clipped p N ∧ Yat t p N = mid p N ∧
    den t p N = N*(p-1)^2 := by simp [Xat, Yat, den, hc.1, hc.2]

lemma kept_eq (hp : 2 ≤ p) (hn : 2 ≤ N) (hc : p^N ≤ t) :
    Xat t p N = X p N ∧ Yat t p N = Y p N ∧ den t p N = N*p^(N-1) := by
  have h : p ≤ t := (le_self_pow₀ (by omega) (by omega : N ≠ 0)).trans hc
  simp [Xat, Yat, den, h, not_lt.mpr hc]

lemma away_eq (hp : t < p) :
    Xat t p N = 1 ∧ Yat t p N = (1:ℝ)/N ∧ den t p N = N := by
  simp [Xat, Yat, den, not_le.mpr hp]

lemma three_states (p N t : ℕ) :
    t < p ∨ cut t p N ∨ p^N ≤ t := by
  unfold cut
  omega

lemma den_ok (hp : 2 ≤ p) (hn : 2 ≤ N) (ht : N ≤ t) :
    0 < den t p N ∧ den t p N ≤ t^3 := by
  have tq : 1 ≤ t := by omega
  obtain h|h|h := three_states p N t
  · rw [(away_eq (N:=N) h).2.2]
    exact ⟨by omega, ht.trans (le_self_pow₀ tq (by decide : (3:ℕ) ≠ 0))⟩
  · rw [(cut_eq h).2.2, show t^3=t*t^2 by ring]
    have pm : 0 < p-1 := by omega
    exact ⟨by positivity, Nat.mul_le_mul ht (Nat.pow_le_pow_left (by have := h.1; omega) 2)⟩
  · rw [(kept_eq hp hn h).2.2, show t^3=t*t^2 by ring]
    have u : p^(N-1) ≤ t := (Nat.pow_le_pow_right (by omega) (by omega : N-1 ≤ N)).trans h
    exact ⟨by positivity, Nat.mul_le_mul ht (u.trans (le_self_pow₀ tq (by decide)))⟩

lemma cut_grid (hp : 2 ≤ p) (hn : 2 ≤ N) (hc : cut t p N) :
    Grid (den t p N) (Xat t p N / p) ∧ Grid (den t p N) (Yat t p N / p) := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have nn : (2:ℝ) ≤ N := by exact_mod_cast hn
  have pm : (0:ℝ) < p-1 := by linarith
  have np : 1 ≤ N*(p-1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨hx,hy,hd⟩ := cut_eq hc
  rw [hx,hy,hd,clip_eq hp hn]
  unfold mid roof
  refine ⟨⟨N*(p-1)-1, ?_⟩, ⟨p-1, ?_⟩⟩
  · rw [Nat.cast_sub np]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    field_simp
  · push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    field_simp

lemma local_grid (hp : 2 ≤ p) (hn : 2 ≤ N) (t : ℕ) :
    Grid (den t p N) (Xat t p N) ∧ Grid (den t p N) (Yat t p N) := by
  obtain h|h|h := three_states p N t
  · obtain ⟨hx,hy,hd⟩ := away_eq (N:=N) h
    rw [hx,hy,hd]
    exact ⟨⟨N, by simp⟩, ⟨1, by field_simp; norm_num⟩⟩
  · obtain ⟨hu,hv⟩ := cut_grid hp hn h
    have np : (p:ℝ) ≠ 0 := by positivity
    simpa only [mul_div_cancel₀ _ np] using And.intro (hu.scale p) (hv.scale p)
  · obtain ⟨hx,hy,hd⟩ := kept_eq hp hn h
    rw [hx,hy,hd]
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    exact ⟨⟨_, (natural_mass hp e).1⟩, ⟨_, (natural_mass hp e).2⟩⟩

lemma sides (hp : 2 ≤ p) (hn : 2 ≤ N) (t : ℕ) :
    1 ≤ Xat t p N ∧ Xat t p N ≤ X p N ∧
      0 < Yat t p N ∧ Yat t p N ≤ 1 := by
  have xl := (X_bounds hp hn).1
  obtain ⟨yl,yh⟩ := Y_bounds hp hn
  obtain ⟨ml,mh⟩ := mid_bounds hp hn
  obtain h|h|h := three_states p N t
  · obtain ⟨hx,hy,-⟩ := away_eq (N:=N) h
    rw [hx, hy]
    exact ⟨le_rfl,xl.le,by positivity,yl.le.trans (yh.le.trans mh)⟩
  · obtain ⟨hx,hy,-⟩ := cut_eq h
    rw [hx,hy]
    exact ⟨(truncated_bounds hp hn).1,(truncated_bounds hp hn).2.1,ml,mh⟩
  · obtain ⟨hx,hy,-⟩ := kept_eq hp hn h
    rw [hx,hy]
    exact ⟨xl.le,le_rfl,lt_trans (by positivity) yl,yh.le.trans mh⟩

def Gap (t k p N : ℕ) := (p ≤ t ∨ t^(3*k+1) < p) ∧
    (p^N ≤ t ∨ t^(3*k+1) < p^N)

lemma roof_gap (hp : 2 ≤ p) : roof p - 1 ≤ 2/(p:ℝ) := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pm : (0:ℝ) < p-1 := by linarith
  unfold roof
  field_simp
  linarith

lemma local_error (hp : 2 ≤ p) (hn : 2 ≤ N) (ht : N ≤ t) (hg : Gap t k p N) :
    |X p N - Xat t p N| ≤ 2/(t:ℝ)^(3*k+1) ∧
      |Y p N - Yat t p N| ≤ 2/(t:ℝ)^(3*k+1) := by
  have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  obtain ⟨xl,xu⟩ := X_bounds hp hn
  obtain ⟨yl,yu⟩ := Y_bounds hp hn
  obtain h|h|h := three_states p N t
  · obtain ⟨hx,hy,-⟩ := away_eq (N:=N) h
    have lt : (t:ℝ)^(3*k+1) < p := by exact_mod_cast hg.1.resolve_left (not_le.mpr h)
    have h1 : roof p - 1 ≤ 2/(t:ℝ)^(3*k+1) :=
      (roof_gap hp).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) lt.le)
    rw [hx,hy,abs_of_pos (sub_pos.mpr xl),abs_of_pos (sub_pos.mpr yl)]
    refine ⟨(sub_le_sub xu (le_refl (1:ℝ))).trans h1, ?_⟩
    calc
      _ ≤ mid p N - 1/N := by linarith
      _ = (roof p-1)/N := (sub_div _ _ _).symm
      _ ≤ roof p-1 := div_le_self (sub_nonneg.mpr (roof_bounds hp).1.le)
        (by exact_mod_cast (show 1 ≤ N by omega))
      _ ≤ _ := h1
  · obtain ⟨hx,hy,-⟩ := cut_eq h
    have lt : (t:ℝ)^(3*k+1) < (p:ℝ)^N := by exact_mod_cast hg.2.resolve_left (not_le.mpr h.2)
    have h1 : eps p N ≤ 2/(t:ℝ)^(3*k+1) :=
      div_le_div₀ (by norm_num) (by norm_num) (by positivity) lt.le
    rw [hx,hy,abs_of_nonneg (sub_nonneg.mpr (truncated_bounds hp hn).2.1),
      abs_of_neg (sub_neg.mpr yu)]
    refine ⟨(truncated_bounds hp hn).2.2.trans h1, ?_⟩
    unfold Y
    nlinarith [(mid_bounds hp hn).2, (eps_bounds hp hn).1]
  · obtain ⟨hx,hy,-⟩ := kept_eq hp hn h
    rw [hx,hy,sub_self,sub_self,abs_zero]
    constructor <;> positivity

theorem fits (hp : 2 ≤ p) (hn : 2 ≤ N) (ht : N ≤ t) (hg : Gap t k p N) :
    Fits t k (den t p N) (X p N) (Xat t p N) ∧
    Fits t k (den t p N) (Y p N) (Yat t p N) := by
  obtain ⟨dp, du⟩ := den_ok hp hn ht
  obtain ⟨xa,xb,ya,yb⟩ := sides hp hn t
  have xu := (X_bounds hp hn).2.trans (roof_bounds hp).2
  obtain ⟨l,u⟩ := Y_bounds hp hn
  obtain ⟨eg,eh⟩ := local_error hp hn ht hg
  obtain ⟨a,b⟩ := local_grid hp hn t
  have mu := (mid_bounds hp hn).2
  have : (0:ℝ) ≤ 1/N := by positivity
  exact ⟨⟨dp,du,a,abs_le.mpr (by constructor <;> linarith),
    abs_le.mpr (by constructor <;> linarith),eg⟩,
    ⟨dp,du,b,abs_le.mpr (by constructor <;> linarith),
    abs_le.mpr (by constructor <;> linarith),eh⟩⟩

/-- At a distinguished prime use the upper endpoint in place of the
prime-power factor. This approximation too is from below. -/
def topAt (t p : ℕ) : ℝ := if p ≤ t then roof p else 1
def topDen (t p : ℕ) : ℕ := if p ≤ t then p-1 else 1

lemma top_fit (hp : 2 ≤ p) (ht : 2 ≤ t) (hg : Gap t k p N) :
    Fits t k (topDen t p) (roof p) (topAt t p) ∧
    0 ≤ topAt t p ∧ topAt t p ≤ roof p := by
  obtain ⟨l,u⟩ := roof_bounds hp
  have pr : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have a : |roof p| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
  have tt : t ≤ t^3 := le_self_pow₀ (by omega) (by decide)
  by_cases h : p ≤ t
  · rw [topDen, topAt, ite_eq_left h, ite_eq_left h]
    have e : Grid (p-1) (roof p) := by
      refine ⟨p, ?_⟩
      rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
      have d : (1:ℝ) < p := by exact_mod_cast hp
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr d.ne')
    exact ⟨⟨by omega, by omega,e,a,a,by rw [sub_self,abs_zero]; positivity⟩,by linarith,le_rfl⟩
  · rw [topDen, topAt, ite_eq_right h, ite_eq_right h]
    have v : (t:ℝ)^(3*k+1) < p := by exact_mod_cast hg.1.resolve_left h
    refine ⟨⟨by decide, by omega, ⟨1,by norm_num⟩,a,by norm_num, ?_⟩, by norm_num,l.le⟩
    rw [abs_of_pos (sub_pos.mpr l)]
    exact (roof_gap hp).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) v.le)

end
end DivisorSlope


/-!
# A tangent inequality with opposite perturbations

The positive response only needs the linear terms of a product expansion.
The other response is bounded by the finite union bound.
-/
namespace DivisorSlope
open Finset ProductSeparation
noncomputable section

section Product

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {f g h : ι → ℝ}

theorem prod_tangent (hg : ∀ i ∈ S, 0 ≤ g i) (hh : ∀ i ∈ S, 0 ≤ h i)
    (hf : ∀ i ∈ S, g i + h i ≤ f i) :
    (∏ i ∈ S, g i) + ∑ i ∈ S, h i * ∏ j ∈ S.erase i, g j ≤ ∏ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have old := fun j (hj : j ∈ S) => (mem_insert_of_mem hj : j ∈ insert i S)
    have a := hg i (mem_insert_self _ _)
    have b := hh i (mem_insert_self _ _)
    have c := hf i (mem_insert_self _ _)
    have gs := fun j (hj : j ∈ S) => hg j (old j hj)
    have hs := fun j (hj : j ∈ S) => hh j (old j hj)
    have fs := fun j (hj : j ∈ S) => hf j (old j hj)
    have key := ih gs hs fs
    have p : 0 ≤ ∏ j ∈ S, g j := prod_nonneg gs
    have q : 0 ≤ ∑ j ∈ S, h j * ∏ x ∈ S.erase j, g x :=
      sum_nonneg fun j hj => mul_nonneg (hs j hj)
        (prod_nonneg fun x hx => gs x (mem_of_mem_erase hx))
    rw [prod_insert hi, sum_insert hi, erase_insert hi, prod_insert hi]
    have pull : (∑ j ∈ S, h j * ∏ x ∈ (insert i S).erase j, g x) =
        g i * ∑ j ∈ S, h j * ∏ x ∈ S.erase j, g x := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have n : j ≠ i := by rintro rfl; contradiction
      rw [erase_insert_of_ne n.symm, prod_insert (notMem_mono (erase_subset _ _) hi), mul_left_comm]
    rw [pull]
    exact le_trans (by nlinarith [mul_nonneg b q])
      (mul_le_mul c key (add_nonneg p q) (by linarith))

theorem prod_loss (hh : ∀ i ∈ S, 0 ≤ h i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (h1 : ∀ i ∈ S, 1 - h i ≤ f i) :
    1 - ∑ i ∈ S, h i ≤ ∏ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have old := fun j (hj : j ∈ S) => (mem_insert_of_mem hj : j ∈ insert i S)
    have a := hh i (mem_insert_self _ _)
    have b := hf i (mem_insert_self _ _)
    have c := h1 i (mem_insert_self _ _)
    have hs := fun j (hj : j ∈ S) => hh j (old j hj)
    have fs := fun j (hj : j ∈ S) => hf j (old j hj)
    have key := ih hs fs fun j hj => h1 j (old j hj)
    rw [prod_insert hi, sum_insert hi]
    have y := sum_nonneg hs
    have p := prod_nonneg fs
    nlinarith [mul_le_mul_of_nonneg_right c p, mul_nonneg a y,
      mul_le_mul_of_nonneg_left key b]
end Product

variable {S : Finset ℕ} {p N t a c : ℕ}

def R (t p N : ℕ) := Xat t p N / Yat t p N

lemma ratio_cut (hp : 2 ≤ p) (hn : 2 ≤ N) (hc : cut t p N) :
    R t p N = (N:ℝ) - 1 / (p-1:ℝ) := by
  unfold R
  rw [(cut_eq hc).1,(cut_eq hc).2.1,clip_eq hp hn,mul_div_cancel_left₀ _ (mid_bounds hp hn).1.ne']

lemma ratio_lower (hp : 2 ≤ p) (hn : 2 ≤ N) (t : ℕ) :
    (N:ℝ) - 1 ≤ R t p N ∧
    (¬ cut t p N ∨ 2 < p → (N:ℝ) - 1 < R t p N) := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have nn : (2:ℝ) ≤ N := by exact_mod_cast hn
  have pm : (0:ℝ) < p-1 := by linarith
  have lm : (1:ℝ)/(p-1) ≤ 1 := (div_le_iff₀ pm).mpr (by linarith)
  obtain h|h|h := three_states p N t
  · obtain ⟨hx,hy,-⟩ := away_eq (N:=N) h
    simp only [R,hx,hy,one_div,inv_inv]
    exact ⟨by linarith,fun _ => by linarith⟩
  · rw [ratio_cut hp hn h]
    refine ⟨by linarith, fun v => ?_⟩
    have lp : (2:ℝ) < p := by exact_mod_cast v.resolve_left (not_not.mpr h)
    have : (1:ℝ)/(p-1) < 1 := (div_lt_iff₀ pm).mpr (by linarith)
    linarith
  · obtain ⟨hx,hy,-⟩ := kept_eq hp hn h
    have l := (Y_bounds hp hn).2
    have mp := (mid_bounds hp hn).1
    have yp := (sides hp hn t).2.2.1
    have b := (truncated_bounds hp hn).2.1
    rw [clip_eq hp hn] at b
    have key : (N:ℝ)-1 < R t p N := by
      rw [R,lt_div_iff₀ yp,hx,hy]
      nlinarith
    exact ⟨key.le,fun _ => key⟩

lemma local_change (hp : 2 ≤ p) (hn : 2 ≤ N) (t : ℕ) :
    0 ≤ tick t p N ∧
    R t p N + tick t p N / (p-1:ℝ) ≤ X p N / Yat t p N ∧
    0 ≤ Y p N / Yat t p N ∧ 1 - tick t p N ≤ Y p N / Yat t p N := by
  have e := (eps_bounds hp hn).1
  have yp := (sides hp hn t).2.2.1
  have y0 := lt_trans (by positivity) (Y_bounds hp hn).1
  by_cases h : cut t p N
  · rw [tick,ite_eq_left h]
    refine ⟨e.le, ?_, by positivity, ?_⟩
    · rw [R,(cut_eq h).1,(cut_eq h).2.1,deltaX,add_div,
        div_right_comm (mid p N * eps p N),mul_div_cancel_left₀ _ (mid_bounds hp hn).1.ne']
    · rw [(cut_eq h).2.1,Y,mul_div_cancel_left₀ _ (mid_bounds hp hn).1.ne']
  rw [tick,ite_eq_right h,zero_div,add_zero,sub_zero,R]
  refine ⟨le_rfl, div_le_div_of_nonneg_right (sides hp hn t).2.1 yp.le,by positivity,
    (one_le_div yp).mpr ?_⟩
  rcases three_states p N t with l|l|l
  · rw [(away_eq l).2.1]; exact (Y_bounds hp hn).1.le
  · contradiction
  · rw [(kept_eq hp hn l).2.1]

structure Data (S : Finset ℕ) (n : ℕ → ℕ) : Prop where
  prime : ∀ p ∈ S, p.Prime
  count : ∀ p ∈ S, 2 ≤ n p

def value (a : ℕ) (S : Finset ℕ) (x y : ℕ → ℝ) :=
  (a:ℝ) * (∏ p ∈ S, x p) + ∏ p ∈ S, y p

def balance (a c : ℕ) (S : Finset ℕ) (n : ℕ → ℕ) :=
  value a S (fun p => X p (n p)) (fun p => Y p (n p)) = c

def pinned (a c t : ℕ) (S : Finset ℕ) (n : ℕ → ℕ) :=
  value a S (fun p => Xat t p (n p)) (fun p => Yat t p (n p)) = c

def coeff (a t : ℕ) (S : Finset ℕ) (n : ℕ → ℕ) (p : ℕ) : ℝ :=
  (a:ℝ) * (∏ j ∈ S.erase p, R t j (n j)) / (p-1) - 1

variable {n : ℕ → ℕ}

lemma Data.lo (H : Data S n) (hp : p ∈ S) : 2 ≤ p := (H.prime p hp).two_le

lemma Data.loR (H : Data S n) (hp : p ∈ S) (t : ℕ) : 1 ≤ R t p (n p) := by
  have h : (2:ℝ) ≤ n p := by exact_mod_cast H.count p hp
  exact le_trans (by linarith) (ratio_lower (H.lo hp) (H.count p hp) t).1

theorem Data.pin (H : Data S n) (h : balance a c S n)
    (fl : floorSize a S.card ≤ t)
    (hn : ∀ p ∈ S, n p ≤ t) (g : ∀ p ∈ S, Gap t S.card p (n p)) :
    pinned a c t S n := by
  have hs := fun p hp => fits (H.lo hp) (H.count p hp) (hn p hp) (g p hp)
  exact pin_two fl (fun p hp => (hs p hp).1) (fun p hp => (hs p hp).2) h

/-- Adding back all the suppressed terms cannot have positive net
first-order response when the two evaluations are identical. -/
theorem Data.response (H : Data S n) (h : balance a c S n) (h' : pinned a c t S n) :
    ∑ p ∈ S, coeff a t S n p * tick t p (n p) ≤ 0 := by
  have w := fun p hp => local_change (H.lo hp) (H.count p hp) t
  have h1 := prod_tangent (S:=S) (f:=fun p => X p (n p) / Yat t p (n p))
    (g:=fun p => R t p (n p)) (h:=fun p => tick t p (n p) / (p-1:ℝ))
    (fun p hp => zero_le_one.trans (H.loR hp t))
    (fun p hp => div_nonneg (w p hp).1
      (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ p by have := H.lo hp; omega))))
    (fun p hp => (w p hp).2.1)
  have h2 := prod_loss (S:=S) (f:=fun p => Y p (n p) / Yat t p (n p))
    (h:=fun p => tick t p (n p)) (fun p hp => (w p hp).1)
    (fun p hp => (w p hp).2.2.1) (fun p hp => (w p hp).2.2.2)
  have hd : 0 < ∏ p ∈ S, Yat t p (n p) :=
    prod_pos fun p hp => (sides (H.lo hp) (H.count p hp) t).2.2.1
  have total := add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) a)) h2
  unfold R at total
  simp only [prod_div_distrib] at total
  unfold balance value at h
  unfold pinned value at h'
  rw [← mul_div_assoc, ← add_div, h, ← h', add_div, div_self hd.ne', mul_div_assoc] at total
  have clean : (∑ p ∈ S, coeff a t S n p * tick t p (n p)) =
      (a:ℝ) * (∑ i ∈ S, tick t i (n i) / (i-1:ℝ) *
        ((∏ j ∈ S.erase i, Xat t j (n j)) / ∏ j ∈ S.erase i, Yat t j (n j))) -
      ∑ p ∈ S, tick t p (n p) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold coeff R
    rw [prod_div_distrib]
    ring
  rw [clean]
  linarith

end
end DivisorSlope


/-!
# Which primes can lose a correction?

The largest truncated prime divides the common denominator times
the target. Smaller geometric denominators cannot supply it.
-/
namespace DivisorSlope
open Finset ProductSeparation
noncomputable section

variable {S : Finset ℕ} {p q t a c E : ℕ} {n : ℕ → ℕ}

lemma Data.sub (H : Data S n) {T : Finset ℕ} (sub : T ⊆ S) : Data T n :=
  ⟨fun i hi => H.prime i (sub hi), fun i hi => H.count i (sub hi)⟩

lemma Data.Xgrid (H : Data S n) (t : ℕ) :
    Grid (∏ i ∈ S, den t i (n i)) (∏ i ∈ S, Xat t i (n i)) :=
  grid_prod fun i hi => (local_grid (H.lo hi) (H.count i hi) t).1

lemma Data.Ygrid (H : Data S n) (t : ℕ) :
    Grid (∏ i ∈ S, den t i (n i)) (∏ i ∈ S, Yat t i (n i)) :=
  grid_prod fun i hi => (local_grid (H.lo hi) (H.count i hi) t).2

theorem Data.cut_dvd (H : Data S n) (h : pinned a c t S n)
    (hq : q ∈ S) (hc : cut t q (n q)) :
    q ∣ (∏ p ∈ S, den t p (n p)) * c := by
  have H' := H.sub (erase_subset q S)
  obtain ⟨gx,gy⟩ := cut_grid (H.lo hq) (H.count q hq) hc
  have g := ((gx.mul (H'.Xgrid t)).scale a).add (gy.mul (H'.Ygrid t))
  rw [← S.mul_prod_erase (fun p => den t p (n p)) hq]
  apply g.divides
  unfold pinned value at h
  rw [← S.mul_prod_erase (fun p => Xat t p (n p)) hq,
    ← S.mul_prod_erase (fun p => Yat t p (n p)) hq] at h
  have qp : (0:ℝ) < q := by have := H.lo hq; positivity
  rw [← h]
  field_simp

lemma Data.den_dvd (H : Data S n) (hp : p.Prime) (hc : 0 < c)
    (he : p ∣ (∏ i ∈ S, den t i (n i)) * c)
    (hm : ∀ i ∈ S, cut t i (n i) → i ≤ p) (hn : p ∈ S → cut t p (n p)) :
    p ≤ c ∨ ∃ i ∈ S, p ≤ n i := by
  obtain hh | hh := hp.dvd_mul.mp he
  · obtain ⟨i,hi,di⟩ := (hp.prime.dvd_finsetProd_iff _).mp hh
    have pi := H.lo hi
    have ni := H.count i hi
    right
    refine ⟨i,hi, Nat.le_of_dvd (by omega) ?_⟩
    rcases three_states i (n i) t with hl|hl|hl
    · rwa [(away_eq hl).2.2] at di
    · rw [(cut_eq hl).2.2] at di
      apply (hp.dvd_mul.mp di).resolve_right
      intro db
      have d := Nat.le_of_dvd (by omega : 0 < i-1) (hp.dvd_of_dvd_pow db)
      have := hm i hi hl
      omega
    · rw [(kept_eq pi ni hl).2.2] at di
      apply (hp.dvd_mul.mp di).resolve_right
      intro db
      have e := (Nat.prime_dvd_prime_iff_eq hp (H.prime i hi)).mp (hp.dvd_of_dvd_pow db)
      subst i
      exact not_lt.mpr hl (hn hi).2
  · exact Or.inl (Nat.le_of_dvd hc hh)

theorem Data.cut_le (H : Data S n) (h : pinned a c t S n) (hc : 0 < c)
    (ce : c ≤ E) (ne : ∀ i ∈ S, n i ≤ E)
    (hq : q ∈ S) (hcq : cut t q (n q)) : q ≤ E := by
  let T := S.filter fun i => cut t i (n i)
  have hmem : q ∈ T := mem_filter.mpr ⟨hq,hcq⟩
  have hT : T.Nonempty := ⟨q,hmem⟩
  let p := T.max' hT
  obtain ⟨hp,cutp⟩ := mem_filter.mp (show p ∈ T from max'_mem _ _)
  refine (T.le_max' q hmem).trans ?_
  obtain le|⟨i,hi,li⟩ := H.den_dvd (H.prime p hp) hc (H.cut_dvd h hp cutp)
    (fun i hi u => T.le_max' i (mem_filter.mpr ⟨hi,u⟩)) (fun _ => cutp)
  · exact le.trans ce
  · exact li.trans (ne i hi)

theorem Data.no_cut (H : Data S n) (h : balance a c S n) (h' : pinned a c t S n)
    (no : ∀ p ∈ S, ¬cut t p (n p)) (hq : q ∈ S) : q^(n q) ≤ t := by
  by_contra! bad
  have away : t < q := lt_of_not_ge fun le => no q hq ⟨le,bad⟩
  have ax : (∏ p ∈ S, Xat t p (n p)) ≤ ∏ p ∈ S, X p (n p) :=
    prod_le_prod₀ (fun p hp => zero_le_one.trans (sides (H.lo hp) (H.count p hp) t).1)
      (fun p hp => (sides (H.lo hp) (H.count p hp) t).2.1)
  have ay : (∏ p ∈ S, Yat t p (n p)) < ∏ p ∈ S, Y p (n p) := by
    refine prod_lt_prod₀ (fun p hp => (sides (H.lo hp) (H.count p hp) t).2.2.1)
      (fun p hp => ?_) ⟨q,hq,?_⟩
    · rcases three_states p (n p) t with l|l|l
      · rw [(away_eq l).2.1]
        exact (Y_bounds (H.lo hp) (H.count p hp)).1.le
      · exact (no p hp l).elim
      · rw [(kept_eq (H.lo hp) (H.count p hp) l).2.1]
    · rw [(away_eq away).2.1]
      exact (Y_bounds (H.lo hq) (H.count q hq)).1
  have asc := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ax
    (Nat.cast_nonneg (α:=ℝ) a)) ay
  unfold pinned value at h'
  unfold balance value at h
  exact asc.ne (h'.trans h.symm)

theorem Data.algorithm (H : Data S n) (h : balance a c S n)
    (fl : floorSize a S.card ≤ E) (ne : ∀ p ∈ S, n p ≤ E) :
    ∃ t, E ≤ t ∧ t ≤ E^rate S.card ∧ pinned a c t S n := by
  obtain ⟨t,l,u,g⟩ := pair_scales S n (m:=E)
    (by have := (floorSize_ge a _).trans fl; omega)
  exact ⟨t,l,u,H.pin h (fl.trans l) (fun p hp => (ne p hp).trans l) g⟩

theorem Data.bound_from_count (H : Data S n) (h : balance a c S n)
    (hc : 0 < c) (fl : floorSize a S.card ≤ E) (ce : c ≤ E)
    (ne : ∀ p ∈ S, n p ≤ E) (hq : q ∈ S) :
    q^(n q) ≤ (E^E)^rate S.card := by
  have lo := (floorSize_ge a _).trans fl
  have u : E ≤ E^E := le_self_pow₀ (by omega) (by omega)
  obtain ⟨t,l,r,h'⟩ := H.algorithm h (fl.trans u) (fun p hp => (ne p hp).trans u)
  apply le_trans _ r
  apply H.no_cut h h' _ hq
  intro p hp cp
  have m := H.cut_le h' hc ce ne hp cp
  exact not_lt.mpr (((Nat.pow_le_pow_left m _).trans
    (Nat.pow_le_pow_right (by omega : 0 < E) (ne p hp))).trans l) cp.2

lemma Data.erase_bound (H : Data S n) (ha : 1 ≤ a) (hp : p ∈ S) (ht : p ≠ q) (t : ℕ) :
    R t p (n p) ≤ (a:ℝ) * ∏ j ∈ S.erase q, R t j (n j) := by
  have pos := H.loR hp t
  have ac : (1:ℝ) ≤ a := by exact_mod_cast ha
  have m : p ∈ S.erase q := mem_erase.mpr ⟨ht,hp⟩
  rw [← mul_prod_erase _ _ m]
  have b : (1:ℝ) ≤ ∏ j ∈ (S.erase q).erase p, R t j (n j) :=
    one_le_prod₀ fun i hi => H.loR (mem_of_mem_erase (mem_of_mem_erase hi)) t
  exact (le_mul_of_one_le_right (zero_le_one.trans pos) b).trans
    (le_mul_of_one_le_left (by positivity) ac)

end
end DivisorSlope


/-!
# Separation by the largest exponent

If at least one exponential correction has been omitted, only the
prime of largest exponent can have nonpositive response. A second
omitted correction would outweigh the first, even in the worst case.
-/

namespace DivisorSlope
open Finset ProductSeparation
noncomputable section

variable {S : Finset ℕ} {n : ℕ → ℕ} {p q t a c E : ℕ}

lemma power_exchange (hq : 3 ≤ q) (he : q ≤ E) :
    (E:ℝ)^q ≤ (q:ℝ)^E := by
  have lq : (3:ℝ) ≤ q := by exact_mod_cast hq
  have le : (q:ℝ) ≤ E := by exact_mod_cast he
  have qp : (0:ℝ) < q := by linarith
  have ep := qp.trans_le le
  have hl : 1 ≤ Real.log q := by
    exact (by linarith [Real.log_three_gt_d9] : 1 ≤ Real.log 3).trans
      (Real.log_le_log (by norm_num) lq)
  have s := Real.log_le_sub_one_of_pos (show (0:ℝ) < E/q by positivity)
  rw [Real.log_div ep.ne' qp.ne', le_sub_iff_add_le, le_div_iff₀ qp] at s
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hl)]

lemma eps_exchange (hq : 3 ≤ q) (he : q ≤ E) (hp : 2 ≤ p) (pe : p ≤ E)
    {m : ℕ} (hm : m < q) : (E:ℝ)*eps q E ≤ eps p m := by
  have pp : (0:ℝ) < p := by positivity
  have qp : (0:ℝ) < q := by positivity
  have le : (p:ℝ) ≤ E := by exact_mod_cast pe
  have b : (E:ℝ)*(p:ℝ)^m ≤ (q:ℝ)^E := by
    calc
      _ ≤ (E:ℝ)*(E:ℝ)^m := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ pp.le le _) (by positivity)
      _ = (E:ℝ)^(m+1) := (pow_succ' _ _).symm
      _ ≤ (E:ℝ)^q := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ E by omega)) hm
      _ ≤ _ := power_exchange hq he
  unfold eps
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact b

lemma Data.R_gt (H : Data S n) (hp : p ∈ S) (ht : ¬ cut t p (n p) ∨ 2 < p) :
    (n p:ℝ)-1 < R t p (n p) :=
  (ratio_lower (H.lo hp) (H.count p hp) t).2 ht

lemma Data.positive_elsewhere (H : Data S n) (ha : 1 ≤ a) (hq : q ∈ S)
    (ht : ¬ cut t q (n q) ∨ 2 < q) (hp : p ∈ S) (pq : p ≠ q) (le : p ≤ n q) :
    0 < coeff a t S n p := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast H.lo hp
  have he : (p:ℝ) ≤ n q := by exact_mod_cast le
  have u := (H.R_gt hq ht).trans_le (H.erase_bound ha hq pq.symm t)
  rw [coeff, sub_pos, lt_div_iff₀ (by linarith)]
  linarith

lemma tick_pos (hp : 2 ≤ p) (hn : 2 ≤ n p) (ht : cut t p (n p)) :
    0 < tick t p (n p) := by
  rw [tick,ite_eq_left ht]
  exact (eps_bounds hp hn).1

lemma only_loss {T : Finset ℕ} {b : ℕ → ℝ} (qT : q ∈ T) (h : ∑ i ∈ T, b i ≤ 0)
    (hs : ∀ i ∈ T, i ≠ q → 0 ≤ b i) :
    b q ≤ 0 ∧ ∀ i ∈ T, i ≠ q → b i + b q ≤ 0 := by
  have hs' : ∀ i ∈ T.erase q, 0 ≤ b i :=
    fun i hi => hs i (mem_of_mem_erase hi) (mem_erase.mp hi).1
  rw [← T.sum_erase_add b qT] at h
  refine ⟨by linarith [sum_nonneg hs'], fun i hi ne => ?_⟩
  exact (add_le_add (single_le_sum hs' (mem_erase.mpr ⟨ne, hi⟩)) (le_refl (b q))).trans h

lemma Data.must_cut (H : Data S n) (ha : 1 ≤ a) (hq : q ∈ S)
    (h : balance a c S n) (h' : pinned a c t S n)
    (u : ∀ i ∈ S, cut t i (n i) → i ≤ n q) (ex : ∃ i ∈ S, cut t i (n i)) :
    cut t q (n q) := by
  by_contra hn
  have pos : ∀ i ∈ S, cut t i (n i) →
      0 < coeff a t S n i * tick t i (n i) := by
    intro i hi hci
    have ne : i ≠ q := by rintro rfl; contradiction
    exact mul_pos (H.positive_elsewhere ha hq (Or.inl hn) hi ne (u i hi hci))
      (tick_pos (H.lo hi) (H.count i hi) hci)
  apply not_lt.mpr (H.response h h')
  obtain ⟨i,hi,v⟩ := ex
  refine sum_pos' (fun j hj => ?_) ⟨i,hi,pos i hi v⟩
  by_cases e : cut t j (n j)
  · exact (pos j hj e).le
  · simp [tick,e]

lemma Data.loss_at (H : Data S n) (ha : 1 ≤ a) (hq : q ∈ S)
    (h : balance a c S n) (h' : pinned a c t S n)
    (u : ∀ i ∈ S, cut t i (n i) → i ≤ n q) :
    coeff a t S n q * tick t q (n q) ≤ 0 ∧ ∀ p ∈ S, p ≠ q →
      coeff a t S n p * tick t p (n p) + coeff a t S n q * tick t q (n q) ≤ 0 := by
  apply only_loss hq (H.response h h')
  intro i hi ne
  by_cases v : cut t i (n i)
  · apply mul_nonneg _ (tick_pos (H.lo hi) (H.count i hi) v).le
    have ip : (2:ℝ) ≤ i := by exact_mod_cast H.lo hi
    have le : (i:ℝ) ≤ n q := by exact_mod_cast u i hi v
    have ul := (ratio_lower (H.lo hq) (H.count q hq) t).1.trans
      (H.erase_bound ha hq ne.symm t)
    rw [coeff, sub_nonneg, le_div_iff₀ (by linarith)]
    linarith
  · simp [tick,v]

lemma Data.lb (H : Data S n) (ha : 1 ≤ a) (hq : q ∈ S) (t : ℕ) :
    1 / (q - 1 : ℝ) - 1 ≤ coeff a t S n q := by
  have qp : (2:ℝ) ≤ q := by exact_mod_cast H.lo hq
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have b : (1:ℝ) ≤ ∏ i ∈ S.erase q, R t i (n i) :=
    one_le_prod₀ fun i hi => H.loR (mem_of_mem_erase hi) t
  exact sub_le_sub (div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le a1 b)
    (by linarith)) le_rfl

/-- A single other omitted correction outweighs even the maximal loss. -/
lemma Data.positive_pair (H : Data S n) (ha : 1 ≤ a) (hq : q ∈ S) (cq : cut t q (n q))
    (hp : p ∈ S) (cp : cut t p (n p)) (ne : p ≠ q)
    (he : q ≤ n q) (le : p ≤ n q) :
    0 < coeff a t S n p * tick t p (n p) + coeff a t S n q * tick t q (n q) := by
  have qp : (2:ℝ) ≤ q := by exact_mod_cast H.lo hq
  have qa := H.lo hq
  have pp : (2:ℝ) ≤ p := by exact_mod_cast H.lo hp
  have pe : (p:ℝ) ≤ n q := by exact_mod_cast le
  have l := H.erase_bound ha hp ne t
  have tq := tick_pos (H.lo hq) (H.count q hq) cq
  have tp := tick_pos (H.lo hp) (H.count p hp) cp
  have lo := (ratio_lower (H.lo hq) (H.count q hq) t).1.trans
    (H.erase_bound ha hq ne.symm t)
  have a0 : 0 ≤ coeff a t S n p := by
    rw [coeff, sub_nonneg, le_div_iff₀ (by linarith)]
    linarith
  by_cases q3 : 3 ≤ q
  · have more := H.positive_elsewhere (t:=t) ha hq (Or.inr q3) hp ne le
    rcases le_or_gt 0 (coeff a t S n q) with easy|neg
    · exact add_pos_of_pos_of_nonneg (mul_pos more tp) (mul_nonneg easy tq.le)
    have sm : n p < q := by
      rw [coeff, sub_neg, div_lt_iff₀ (by linarith)] at neg
      have r := (ratio_lower (H.lo hp) (H.count p hp) t).1.trans l
      exact_mod_cast (by linarith : (n p:ℝ) < q)
    have lm : 1 - 1/(q-1:ℝ) ≤ coeff a t S n p * (n q - 1 : ℝ) := by
      have rise := H.erase_bound ha hq ne.symm t
      rw [ratio_cut (H.lo hq) (H.count q hq) cq] at rise
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (sub_le_sub pe (le_refl (1:ℝ))) a0)
      rw [coeff,sub_mul,div_mul_cancel₀ _ (by linarith : (p:ℝ)-1 ≠ 0)]
      linarith
    have cmp : (n q:ℝ) * tick t q (n q) ≤ tick t p (n p) := by
      rw [tick,tick,ite_eq_left cq,ite_eq_left cp]
      exact eps_exchange q3 he (H.lo hp) le sm
    have key : 0 < coeff a t S n p * n q + coeff a t S n q := by
      linarith [H.lb ha hq t]
    have z := mul_pos key tq
    nlinarith [mul_le_mul_of_nonneg_left cmp a0]
  · have qe : q = 2 := by omega
    have p2 : 2 < p := by have := H.lo hp; omega
    have l2 := (H.R_gt hp (Or.inr p2)).trans_le l
    have np : (2:ℝ) ≤ n p := by exact_mod_cast H.count p hp
    have b0 : 0 < coeff a t S n q := by
      rw [coeff,sub_pos,lt_div_iff₀ (by linarith)]
      have r : (q:ℝ) = 2 := by exact_mod_cast qe
      linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg a0 tp.le) (mul_pos b0 tq)

theorem Data.one_cut (H : Data S n) (ha : 1 ≤ a) (hq : q ∈ S)
    (h : balance a c S n) (h' : pinned a c t S n)
    (hc : 0 < c) (ce : c ≤ n q) (ne : ∀ i ∈ S, n i ≤ n q)
    (ex : ∃ i ∈ S, cut t i (n i)) :
    cut t q (n q) ∧ coeff a t S n q ≤ 0 ∧
      ∀ i ∈ S.erase q, ¬ cut t i (n i) := by
  have u := fun i (hi : i ∈ S) => H.cut_le h' hc ce ne hi
  have cq := H.must_cut ha hq h h' u ex
  obtain ⟨l, r⟩ := H.loss_at ha hq h h' u
  refine ⟨cq,nonpos_of_mul_nonpos_left l (tick_pos (H.lo hq) (H.count q hq) cq),?_⟩
  intro p hp cp
  obtain ⟨v,m⟩ := mem_erase.mp hp
  exact not_lt.mpr (r p m v) (H.positive_pair ha hq cq m cp v (u q hq cq) (u p m cp))

end
end DivisorSlope


/-!
# The only exact boundary family

A selected prime q with zero response would make the remaining
normalized divisor sum c/q. Removing q from the denominator forces
q to divide c, which leaves no other factors.
-/
namespace DivisorSlope
open Finset ProductSeparation
noncomputable section

variable {S : Finset ℕ} {n : ℕ → ℕ} {p q t a c : ℕ}

lemma strictY (hp : 2 ≤ p) (hn : 2 ≤ n p) (hc : ¬cut t p (n p)) :
    Yat t p (n p) < 1 := by
  rcases three_states p (n p) t with h|h|h
  · rw [(away_eq h).2.1]
    exact (div_lt_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast hn)
  · contradiction
  · rw [(kept_eq hp hn h).2.1]
    exact (Y_bounds hp hn).2.trans_le (mid_bounds hp hn).2

lemma Data.unit_case (H : Data S n) (ha : 1 ≤ a) (hq : q ∈ S)
    (hc : 0 < c) (r : coeff a t S n q ≤ 0)
    (single : ∀ i ∈ S.erase q, ¬cut t i (n i))
    (e : (q:ℝ)*(∏ i ∈ S.erase q, Yat t i (n i)) = c) :
    S = {q} := by
  have H' := H.sub (erase_subset q S)
  have qt : q ≤ c := by
    rcases H'.den_dvd (H.prime q hq) hc ((H'.Ygrid t).divides e)
      (fun i hi ct => (single i hi ct).elim)
      (fun hi => (notMem_erase _ _ hi).elim) with l|⟨i,hi,l⟩
    · exact l
    have ri := (H.R_gt (mem_of_mem_erase hi) (Or.inl (single i hi))).trans_le
      (H.erase_bound ha (mem_of_mem_erase hi) (mem_erase.mp hi).1 t)
    have qp : (2:ℝ) ≤ q := by exact_mod_cast H.lo hq
    rw [coeff,sub_nonpos,div_le_iff₀ (by linarith)] at r
    have : (q:ℝ) ≤ n i := by exact_mod_cast l
    linarith
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨hq,fun p hp => ?_⟩
  by_contra pq
  have lt : (∏ i ∈ S.erase q, Yat t i (n i)) < ∏ _i ∈ S.erase q, (1:ℝ) :=
    prod_lt_prod₀ (fun i hi => (sides (H'.lo hi) (H'.count i hi) t).2.2.1)
      (fun i hi => (strictY (H'.lo hi) (H'.count i hi) (single i hi)).le)
      ⟨p,mem_erase.mpr ⟨pq,hp⟩,strictY (H.lo hp) (H.count p hp)
        (single p (mem_erase.mpr ⟨pq,hp⟩))⟩
  simp only [prod_const_one] at lt
  have qp : (0:ℝ) < q := by exact_mod_cast (H.prime q hq).pos
  have qe : (q:ℝ) ≤ c := by exact_mod_cast qt
  exact not_le.mpr (mul_lt_of_lt_one_right qp lt) (qe.trans e.ge)

lemma residual_gap {A B z : ℝ} (hp : 2 ≤ p) (hn : 2 ≤ n p)
    (b : 0 < B) (bu : B ≤ 1) (al : 0 ≤ A) (le : A / B / (p-1 : ℝ) ≤ 1)
    (eq : A * clipped p (n p) + B * mid p (n p) = z) :
    0 ≤ z - A * roof p ∧ z - A * roof p ≤ 2/(n p:ℝ) ∧
    (z = A * roof p → (p:ℝ)*B = z ∧ A = ((p:ℝ)-1)*B) := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have nn : (2:ℝ) ≤ n p := by exact_mod_cast hn
  have pm : (0:ℝ) < p-1 := by linarith
  have d : A / (p-1:ℝ) ≤ B := by rwa [div_right_comm, div_le_one b] at le
  have m := (mid_bounds hp hn).1
  have b0 : 0 ≤ B - A / (p-1:ℝ) := sub_nonneg.mpr d
  have b1 : B - A / (p-1:ℝ) ≤ 1 :=
    (sub_le_self _ (div_nonneg al pm.le)).trans bu
  have eq' : z - A * roof p = (B - A / (p-1:ℝ)) * mid p (n p) := by
    rw [← eq]
    unfold clipped line roof
    ring
  refine ⟨by rw [eq']; positivity, ?_, fun e => ?_⟩
  · rw [eq']
    exact (mul_le_of_le_one_left m.le b1).trans
      (div_le_div_of_nonneg_right (roof_bounds hp).2 (by positivity))
  · rw [e, sub_self] at eq'
    have r := (div_eq_iff pm.ne').mp (sub_eq_zero.mp
      ((mul_eq_zero.mp eq'.symm).resolve_right m.ne')).symm
    rw [e, r]
    unfold roof
    constructor <;> field_simp

def corner (t q p N : ℕ) := if p = q then roof p else Xat t p N

theorem Data.corner_gap (H : Data S n) (ha : 1 ≤ a) (hq : q ∈ S)
    (h : pinned a c t S n) (hc : 0 < c) (cutq : cut t q (n q))
    (r : coeff a t S n q ≤ 0) (single : ∀ i ∈ S.erase q, ¬cut t i (n i))
    (non : S ≠ {a+1}) :
    0 < (c:ℝ) - a*(∏ p ∈ S, corner t q p (n p)) ∧
    (c:ℝ) - a*(∏ p ∈ S, corner t q p (n p)) ≤ 2/(n q:ℝ) := by
  let A := (a:ℝ) * ∏ p ∈ S.erase q, Xat t p (n p)
  let B := ∏ p ∈ S.erase q, Yat t p (n p)
  have H' := H.sub (erase_subset q S)
  have w := fun i (hi : i ∈ S.erase q) => sides (H'.lo hi) (H'.count i hi) t
  have al : 0 ≤ A := mul_nonneg (by positivity) (prod_nonneg
    fun i hi => zero_le_one.trans (w i hi).1)
  have bp : 0 < B := prod_pos fun i hi => (w i hi).2.2.1
  have bu : B ≤ 1 := by
    calc
      _ ≤ ∏ _i ∈ S.erase q, (1:ℝ) :=
        prod_le_prod₀ (fun i hi => (w i hi).2.2.1.le) (fun i hi => (w i hi).2.2.2)
      _ = 1 := prod_const_one
  have rl : A / B / (q-1 : ℝ) ≤ 1 := by
    unfold coeff R at r
    rw [prod_div_distrib, sub_nonpos, ← mul_div_assoc] at r
    exact r
  have eq : A * clipped q (n q) + B * mid q (n q) = c := by
    unfold pinned value at h
    rw [← S.prod_erase_mul (fun p => Xat t p (n p)) hq,
      ← S.prod_erase_mul (fun p => Yat t p (n p)) hq,(cut_eq cutq).1,(cut_eq cutq).2.1,
      ← mul_assoc] at h
    exact h
  have expr : (a:ℝ) * (∏ p ∈ S, corner t q p (n p)) = A * roof q := by
    rw [← S.prod_erase_mul (fun p => corner t q p (n p)) hq]
    have e : (∏ p ∈ S.erase q, corner t q p (n p)) =
        ∏ p ∈ S.erase q, Xat t p (n p) :=
      prod_congr rfl fun p hp => by simp [corner,(mem_erase.mp hp).1]
    rw [e,← mul_assoc,corner,ite_eq_left rfl]
  rw [expr]
  obtain ⟨lo,hi,eq0⟩ := residual_gap (H.lo hq) (H.count q hq) bp bu al rl eq
  refine ⟨lt_of_le_of_ne lo fun e => ?_,hi⟩
  obtain ⟨div,goal⟩ := eq0 (sub_eq_zero.mp e.symm)
  have set := H.unit_case ha hq hc r single div
  have em : S.erase q = ∅ := by rw [set]; simp
  simp [A,B,em] at goal
  have aq : a + 1 = q := by exact_mod_cast (by linarith : (a:ℝ) + 1 = q)
  exact non (by rw [aq,set])

def approxCorner (t q u p N : ℕ) :=
  if p = q then topAt u p else if p ≤ t then Xat u p N else (1 : ℝ)

def cornerDen (t q u p N : ℕ) :=
  if p = q then topDen u p else if p ≤ t then den u p N else 1

lemma minor_scale {N k u : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ N)
    (hu : 2 ≤ u) (gap : Gap u k p N)
    (short : p ≠ q → p ≤ t → p^N ≤ t ∧ N ≤ u) :
    Fits u k (cornerDen t q u p N) (corner t q p N) (approxCorner t q u p N) ∧
    0 ≤ approxCorner t q u p N ∧ approxCorner t q u p N ≤ corner t q p N := by
  unfold cornerDen corner approxCorner
  by_cases e : p = q
  · simp only [ite_eq_left e]
    exact top_fit hp hu gap
  simp only [ite_eq_right e]
  by_cases l : p ≤ t
  · obtain ⟨high,low⟩ := short e l
    rw [ite_eq_left l,ite_eq_left l,(kept_eq hp hn high).1]
    have w := sides hp hn u
    exact ⟨(fits hp hn low gap).1, zero_le_one.trans w.1,w.2.1⟩
  rw [ite_eq_right l,ite_eq_right l,(away_eq (lt_of_not_ge l)).1]
  have : 1 ≤ u^3 := one_le_pow₀ (by omega)
  exact ⟨⟨by decide,this,⟨1, by norm_num⟩,by norm_num,by norm_num,by simp; positivity⟩,
    by norm_num,le_rfl⟩

/-- Small-scale truncation, applied to the first mass alone. The
positive gap cannot be smaller than this second grid allows. -/
theorem Data.gap_bound (H : Data S n) {u : ℕ} (hu : floorSize a S.card ≤ u)
    (g : ∀ p ∈ S, Gap u S.card p (n p))
    (short : ∀ p ∈ S, p ≠ q → p ≤ t → p^(n p) ≤ t ∧ n p ≤ u)
    (lo : 0 < (c:ℝ) - a*(∏ p ∈ S, corner t q p (n p)))
    (hi : (c:ℝ) - a*(∏ p ∈ S, corner t q p (n p)) ≤ 2/(n q:ℝ))
    (hq : q ∈ S) : n q ≤ 4 * u^(3*S.card) := by
  have um : 2 ≤ u := by have := (floorSize_ge a _).trans hu; omega
  have up : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have w := fun p (hp : p ∈ S) => minor_scale (H.lo hp) (H.count p hp)
    um (g p hp) (short p hp)
  by_contra! bad
  have nb : (4:ℝ)*u^(3*S.card) < n q := by exact_mod_cast bad
  have n0 : (0:ℝ) < n q := by have := H.count q hq; positivity
  have gt : 2/(n q:ℝ) ≤ 1/(2*(u:ℝ)^(3*S.card)) := by
    rw [div_le_div_iff₀ n0 (by positivity)]
    linarith
  have exact' := ProductSeparation.pin (c:=c) (z:=0) hu (fun p hp => (w p hp).1)
    ⟨0,by simp⟩ (by rw [add_zero,abs_sub_comm,abs_of_pos lo]; exact hi.trans gt)
  rw [add_zero] at exact'
  have le := mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun p hp => (w p hp).2.1) (fun p hp => (w p hp).2.2))
    (Nat.cast_nonneg (α:=ℝ) a)
  exact (not_le.mpr (sub_pos.mp lo)) (exact'.symm.trans_le le)

end
end DivisorSlope


/-!
# Explicit height for an integral two-product sum

A first empty interval limits the exponents of all the retained prime
powers. If there is one truncated prime we use a second interval at a
much smaller scale to bound its exponent too. Every parameter is explicit.
-/
namespace DivisorSlope
open Finset ProductSeparation
noncomputable section

variable {S : Finset ℕ} {n : ℕ → ℕ} {p q E a c : ℕ}

def stretch (k : ℕ) := rate k * (3*k+1)
def base (a k E : ℕ) := max (floorSize a k) ((Nat.log 2 E + 1) * rate k)
def countBound (a k : ℕ) :=
  max (4 * (floorSize a k) ^ stretch k) (2 ^ (10 + 16 * (stretch k)^2))
def height (a k : ℕ) :=
  ((countBound a k ^ countBound a k)^rate k)^k

lemma rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

lemma rate_le (k : ℕ) : rate k ≤ stretch k :=
  Nat.le_mul_of_pos_right _ (by omega)

lemma floor_count (a k : ℕ) : floorSize a k ≤ countBound a k := by
  have u := floorSize_ge a k
  have v := (rate_pos k).trans_le (rate_le k)
  exact le_trans ((le_self_pow₀ (by omega) v.ne').trans
    (Nat.le_mul_of_pos_left _ (by omega))) (le_max_left _ _)

/-- A crude explicit log-power comparison, using the tangent to log at 4b. -/
lemma log_cap {j b : ℕ} (hb : 1 ≤ b)
    (h : 2^j ≤ 4*((j+1)*b)^b) : j+1 ≤ 10 + 16*b^2 := by
  have bp : (1:ℝ) ≤ b := by exact_mod_cast hb
  have jp : (0:ℝ) ≤ j := by positivity
  have l : (2:ℝ)^j ≤ 4*((j+1)*(b:ℝ))^b := by exact_mod_cast h
  have r := Real.log_le_log (by positivity) l
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at r
  have f : (j+1)*(b:ℝ) = ((j+1)/(4*(b:ℝ))) * (2*b)^2 := by field_simp; norm_num
  rw [f,Real.log_mul (by positivity) (by positivity), Real.log_pow] at r
  have u := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < (j+1)/(4*(b:ℝ)) by positivity)
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)] at u
  have v := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2*b by positivity)
  have w := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  norm_num at r
  have lb : (1:ℝ)/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have : (j:ℝ) + 1 ≤ 10 + 16*(b:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ b)]
  exact_mod_cast this

lemma close_bound {k : ℕ} (he : 0 < E)
    (h : E ≤ 4 * (base a k E) ^ stretch k) : E ≤ countBound a k := by
  unfold base at h
  rcases max_choice (floorSize a k) ((Nat.log 2 E + 1) * rate k) with s|s
  · rw [s] at h
    exact h.trans (le_max_left _ _)
  rw [s] at h
  have t := h.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left (Nat.log 2 E+1) (rate_le k)) (stretch k)))
  have hc := log_cap ((rate_pos k).trans_le (rate_le k)) ((Nat.pow_log_le_self 2 he.ne').trans t)
  exact le_trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) E).le.trans
    (Nat.pow_le_pow_right (by decide) hc)) (le_max_right _ _)

lemma kept_bound {k t : ℕ} (hp : 2 ≤ p)
    (hu : t ≤ E ^ rate k) (hc : p^q ≤ t) :
    q ≤ base a k E := by
  have h := (Nat.pow_le_pow_left hp _).trans (hc.trans hu)
  have u := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) E).le
    (rate k)
  rw [← pow_mul] at u
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans u)).trans
    (le_max_right _ _)

lemma Data.cost (H : Data S n) (h : balance a c S n) :
    0 < c ∧ c ≤ floorSize a S.card := by
  have e : (∏ p ∈ S, X p (n p)) ≤ ∏ _p ∈ S, (2:ℝ) := by
    apply prod_le_prod₀ (fun i hi => zero_le_one.trans ((X_bounds (H.lo hi) (H.count i hi)).1.le))
    exact fun i hi => (X_bounds (H.lo hi) (H.count i hi)).2.trans (roof_bounds (H.lo hi)).2
  have y0 : ∀ i ∈ S, 0 < Y i (n i) :=
    fun i hi => lt_trans (by have := H.count i hi; positivity) (Y_bounds (H.lo hi) (H.count i hi)).1
  have b : (∏ p ∈ S, Y p (n p)) ≤ ∏ _p ∈ S, (1:ℝ) := by
    apply prod_le_prod₀ fun i hi => (y0 i hi).le
    exact fun i hi => (Y_bounds (H.lo hi) (H.count i hi)).2.le.trans
      (mid_bounds (H.lo hi) (H.count i hi)).2
  rw [prod_const] at e
  rw [prod_const_one] at b
  unfold balance value at h
  have x0 := prod_pos (s:=S) (f:=fun p => X p (n p))
    fun p hp => zero_lt_one.trans (X_bounds (H.lo hp) (H.count p hp)).1
  have cp : (0:ℝ) < c := by rw [← h]; have := prod_pos y0; positivity
  have m : (c:ℝ) ≤ a*2^S.card + 1 := by nlinarith
  have cu : c ≤ a*2^S.card + 1 := by exact_mod_cast m
  refine ⟨by exact_mod_cast cp,cu.trans ?_⟩
  unfold floorSize
  have : 1 ≤ 2^S.card := one_le_pow₀ (by decide)
  nlinarith [Nat.mul_le_mul_right (2^S.card) (show a+1 ≤ 8*(a+1)*(S.card+1) by nlinarith)]

theorem Data.self_bound (H : Data S n) (h : balance a c S n) (ha : 1 ≤ a)
    (non : S ≠ {a+1}) (hq : q ∈ S) (ne : ∀ i ∈ S, n i ≤ n q)
    (fl : floorSize a S.card ≤ n q) :
    n q ≤ 4 * base a S.card (n q) ^ stretch S.card := by
  obtain ⟨cp,cs⟩ := H.cost h
  have ce := cs.trans fl
  obtain ⟨t,l,u,h'⟩ := H.algorithm h fl ne
  have low : floorSize a S.card ≤ base a S.card (n q) := le_max_left _ _
  have lo := (floorSize_ge a _).trans low
  by_cases ex : ∃ i ∈ S, cut t i (n i)
  · obtain ⟨cq,b,single⟩ := H.one_cut ha hq h h' cp ce ne ex
    obtain ⟨gl,gu⟩ := H.corner_gap ha hq h' cp cq b single non
    obtain ⟨v,vl,vu,g⟩ := pair_scales S n (m:=base a S.card (n q)) (by omega)
    have small : ∀ i ∈ S, i ≠ q → i ≤ t → i^(n i) ≤ t ∧ n i ≤ v := by
      intro i hi iq il
      have kee : i^(n i) ≤ t :=
        le_of_not_gt fun big => single i (mem_erase.mpr ⟨iq,hi⟩) ⟨il,big⟩
      exact ⟨kee,(kept_bound (H.lo hi) u kee).trans vl⟩
    refine (H.gap_bound (low.trans vl) g small gl gu hq).trans
      (Nat.mul_le_mul_left 4 ?_)
    rw [stretch,pow_mul _ (rate S.card)]
    exact (Nat.pow_le_pow_left vu _).trans
      (Nat.pow_le_pow_right (pow_pos (by omega : 0 < base a S.card (n q)) _) (Nat.le_succ _))
  · push Not at ex
    have r := H.no_cut h h' ex hq
    have one : 1 ≤ base a S.card (n q) := by omega
    have st := (rate_pos S.card).trans_le (rate_le S.card)
    exact (kept_bound (H.lo hq) u r).trans
      ((le_self_pow₀ one st.ne').trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem Data.count_bound (H : Data S n) (h : balance a c S n)
    (ha : 1 ≤ a) (non : S ≠ {a+1}) (hp : p ∈ S) :
    n p ≤ countBound a S.card := by
  obtain ⟨q,hq,ne⟩ := S.exists_max_image n ⟨p,hp⟩
  apply (ne p hp).trans
  rcases le_total (n q) (floorSize a S.card) with l|l
  · exact l.trans (floor_count a S.card)
  have := H.count q hq
  exact close_bound (by omega) (H.self_bound h ha non hq ne l)

theorem Data.height_bound (H : Data S n) (h : balance a c S n)
    (ha : 1 ≤ a) (non : S ≠ {a+1}) :
    ∏ p ∈ S, p^(n p-1) ≤ height a S.card := by
  obtain ⟨hc,cu⟩ := H.cost h
  apply prod_le_pow_card
  intro p hp
  have pos := (H.prime p hp).pos
  exact (Nat.pow_le_pow_right pos (Nat.sub_le (n p) 1)).trans
    (H.bound_from_count h hc (floor_count _ _) (cu.trans (floor_count _ _))
      (fun _ hi => H.count_bound h ha non hi) hp)

end
end DivisorSlope


/-!
# Integral quotients of weighted divisor sums

For a positive weight a, write H(n) for the sum of j tau(j) over all
positive divisors j of n. We bound positive inputs for which
(a H(n) + sigma(n)) / (n tau(n)) is integral, except powers of a+1.

The full-moment identity, its multiplicativity and its expansion by
prime support are reused from the local OeisAltTwo and OeisSupportSplit
developments for A245211. Here a=1 and quotient two is the equation
in A245212. The height estimate treats arbitrary integral quotients.
-/
namespace DivisorSlope
open Finset ProductSeparation
noncomputable section
variable {a c n p : ℕ}

def moment (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d * d.divisors.card

theorem moment_mul {m n : ℕ} (hc : m.Coprime n) :
    moment (m * n) = moment m * moment n := by
  unfold moment
  rw [hc.divisors_mul, sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    (x.val.1 * x.val.2) * (x.val.1 * x.val.2).divisors.card) = _
  rw [sum_attach (m.divisors ×ˢ n.divisors)
    (fun x => x.1 * x.2 * (x.1 * x.2).divisors.card), sum_product, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hde := hc.of_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)
  rw [hde.card_divisors_mul]
  ring

theorem moment_power (hp : p.Prime) (e : ℕ) : moment (p^e) = wSum p e := by
  unfold moment wSum
  rw [Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.divisors_prime_pow hp,card_map,card_range,mul_comm]

theorem moment_prod (hn : 0 < n) :
    moment n = ∏ p ∈ n.primeFactors, wSum p (n.factorization p) := by
  rw [Nat.multiplicative_factorization moment (fun _ _ => moment_mul) (by decide) hn.ne']
  exact prod_congr n.support_factorization fun _ hp =>
    moment_power (Nat.prime_of_mem_primeFactors hp) _

theorem sigma_prod (hn : 0 < n) :
    ArithmeticFunction.sigma 1 n = ∏ p ∈ n.primeFactors, gSum p (n.factorization p) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn.ne']
  apply prod_congr n.support_factorization
  intro p hp
  change ArithmeticFunction.sigma 1 (p^n.factorization p) = _
  rw [ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors_prime_pow (f:=fun x => x) (Nat.prime_of_mem_primeFactors hp)]
  rfl

def counts (n p : ℕ) := n.factorization p + 1

lemma instances (n : ℕ) : Data n.primeFactors (counts n) := by
  refine ⟨fun p hp => Nat.prime_of_mem_primeFactors hp,fun p hp => ?_⟩
  have hx : p ∈ n.factorization.support := n.support_factorization.symm ▸ hp
  have := Finsupp.mem_support_iff.mp hx
  unfold counts
  omega

lemma top_prod (hn : 0 < n) :
    n*n.divisors.card = ∏ p ∈ n.primeFactors, counts n p * p ^ n.factorization p := by
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn.ne',
    Nat.card_divisors hn.ne',mul_comm]
  rfl

theorem to_balance (hn : 0 < n) (h : a*moment n + ArithmeticFunction.sigma 1 n =
    n*n.divisors.card*c) : balance a c n.primeFactors (counts n) := by
  let w := fun p => counts n p * p ^ n.factorization p
  let d := n*n.divisors.card
  have pd : (0:ℝ) < d := by
    have t : 0 < n.divisors.card := card_pos.mpr ⟨n,Nat.mem_divisors_self n hn.ne'⟩
    unfold d
    positivity
  have hw : (d:ℝ) = ∏ p ∈ n.primeFactors, (w p:ℝ) := by
    unfold d
    rw [top_prod hn,Nat.cast_prod]
  have hx : (d:ℝ) * (∏ p ∈ n.primeFactors, X p (counts n p)) = moment n := by
    rw [hw,moment_prod hn,Nat.cast_prod,← prod_mul_distrib]
    exact prod_congr rfl fun p hp =>
      (natural_mass ((instances n).lo hp) (n.factorization p)).1
  have hy : (d:ℝ) * (∏ p ∈ n.primeFactors, Y p (counts n p)) =
      ArithmeticFunction.sigma 1 n := by
    rw [hw,sigma_prod hn,Nat.cast_prod,← prod_mul_distrib]
    exact prod_congr rfl fun p hp =>
      (natural_mass ((instances n).lo hp) (n.factorization p)).2
  unfold balance value
  apply mul_left_cancel₀ pd.ne'
  rw [mul_add,mul_left_comm,hx,hy]
  exact_mod_cast h

theorem integral_height (ha : 0 < a) (hn : 0 < n)
    (h : n*n.divisors.card ∣ a*moment n + ArithmeticFunction.sigma 1 n) :
    (∃ e : ℕ, n = (a+1)^e) ∨ n ≤ height a n.primeFactors.card := by
  obtain ⟨c,hc⟩ := h
  have fac := Nat.prod_primeFactors_pow_factorization hn.ne'
  by_cases eq : n.primeFactors = {a+1}
  · left
    rw [eq,prod_singleton] at fac
    exact ⟨_,fac⟩
  right
  apply fac.trans_le
  exact (instances n).height_bound (to_balance hn hc) ha eq

def growth (k : ℕ) := max (2 + (8*(k+1)*2^k + 1) * stretch k) (10 + 16 * stretch k ^ 2)
def degree (k : ℕ) := growth k + growth k + rate k + k

theorem exp_bnd (ha : 0 < a) (m : ℕ) : m ≤ (a+1)^m :=
  (Nat.lt_two_pow_self (n:=m)).le.trans (Nat.pow_le_pow_left (by omega) _)

lemma growth_bound (ha : 0 < a) (k : ℕ) : countBound a k ≤ (a+1)^growth k := by
  let b := 8*(k+1)*2^k
  have hf : floorSize a k ≤ (a+1)^(b+1) := by
    rw [pow_succ,show floorSize a k = b*(a+1) by unfold b floorSize; ring]
    exact Nat.mul_le_mul_right _ (exp_bnd ha b)
  have u : 4 ≤ (a+1)^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) _)
  apply max_le
  · have l := Nat.mul_le_mul u (Nat.pow_le_pow_left hf (stretch k))
    rw [← pow_mul,← pow_add] at l
    exact l.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · exact (Nat.pow_le_pow_left (by omega : 2 ≤ a+1) _).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

lemma height_exp (ha : 0 < a) (k : ℕ) : height a k ≤ 2 ^ ((a+1)^degree k) := by
  let b := countBound a k
  have u := growth_bound ha k
  have le : b * b * rate k * k ≤ (a+1)^degree k := by
    unfold degree
    rw [pow_add, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul u u) (exp_bnd ha _)) (exp_bnd ha _)
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  rw [pow_mul, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _) _) _

/-- The same exponent works for every positive weight and every quotient. -/
theorem integral_sums : (by
  classical
  exact
    ∀ k : ℕ, ∃ d : ℕ, ∀ a n : ℕ, 0 < a → 0 < n → n.primeFactors.card ≤ k →
      n * n.divisors.card ∣ a * (∑ j ∈ n.divisors, j * j.divisors.card) +
        ArithmeticFunction.sigma 1 n →
      (∃ e : ℕ, n = (a+1)^e) ∨ n ≤ 2 ^ ((a+1)^d)) := by
  intro k
  refine ⟨(range (k+1)).sup degree,?_⟩
  intro a n ha hn hk h
  refine (integral_height ha hn h).imp_right fun he => ?_
  have le : degree n.primeFactors.card ≤ (range (k+1)).sup degree :=
    le_sup (f:=degree) (mem_range.mpr (by omega))
  exact (he.trans (height_exp ha _)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) le))

end
end DivisorSlope


/-!
# The exact exceptional family

The prime power on the right always gives quotient a+1, even
at exponent zero. All sufficiently large inputs of bounded prime
support must have this form. One exponent works for all weights.
-/
namespace DivisorSlope
open Finset ProductSeparation
variable {a n : ℕ}

theorem family_eq (hp : (a+1).Prime) (e : ℕ) :
    a * moment ((a+1)^e) + ArithmeticFunction.sigma 1 ((a+1)^e) =
      (a+1)^e * ((a+1)^e).divisors.card * (a+1) := by
  have he : ArithmeticFunction.sigma 1 ((a+1)^e) = gSum (a+1) e := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_prime_pow (f:=fun x => x) hp]
    rfl
  rw [moment_power hp,he,Nat.divisors_prime_pow hp,card_map,card_range]
  have z := weighted_sum (a+1) e
  rw [Nat.cast_add_one, add_sub_cancel_right, pow_succ] at z
  rw [mul_comm (wSum (a+1) e : ℝ),← mul_assoc,mul_comm ((e:ℝ)+1)] at z
  exact_mod_cast z

def uniformDegree (k : ℕ) := (range (k+1)).sup degree

theorem large_iff {k : ℕ} (ha : 0 < a) (hk : n.primeFactors.card ≤ k)
    (hl : 2 ^ ((a+1)^uniformDegree k) < n) :
    n*n.divisors.card ∣ a*moment n + ArithmeticFunction.sigma 1 n ↔
      (a+1).Prime ∧ ∃ e : ℕ, n = (a+1)^e := by
  have hn : 0 < n := lt_trans (by positivity) hl
  constructor
  · rintro ⟨c,hc⟩
    have fac := Nat.prod_primeFactors_pow_factorization hn.ne'
    by_cases eq : n.primeFactors = {a+1}
    · have p := Nat.prime_of_mem_primeFactors
        (show a+1 ∈ n.primeFactors by rw [eq]; simp)
      rw [eq,prod_singleton] at fac
      exact ⟨p,_,fac⟩
    have hn' := fac.trans_le ((instances n).height_bound (to_balance hn hc) ha eq)
    have le : degree n.primeFactors.card ≤ uniformDegree k :=
      le_sup (f:=degree) (mem_range.mpr (by omega))
    exact absurd ((hn'.trans (height_exp ha _)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) le))) (not_le.mpr hl)
  · rintro ⟨hp,e,rfl⟩
    exact ⟨a+1,family_eq hp e⟩

theorem classification : (by
  classical
  exact
    ∀ k : ℕ, ∃ d : ℕ, ∀ a n : ℕ, 0 < a → n.primeFactors.card ≤ k → 2 ^ ((a+1)^d) < n →
      (n * n.divisors.card ∣ a * (∑ j ∈ n.divisors, j * j.divisors.card) +
        ArithmeticFunction.sigma 1 n ↔
        (a+1).Prime ∧ ∃ e : ℕ, n = (a+1)^e)) := by
  intro k
  exact ⟨uniformDegree k,fun _ _ ha hk hl => large_iff ha hk hl⟩

end DivisorSlope

theorem Conjectures.Oeis.A245212UniformHeight : (by
  classical
  exact
    ∀ k : ℕ, ∃ d : ℕ, ∀ a n : ℕ, 0 < a → n.primeFactors.card ≤ k → 2 ^ ((a+1)^d) < n →
      (n * n.divisors.card ∣ a * (∑ j ∈ n.divisors, j * j.divisors.card) +
        ArithmeticFunction.sigma 1 n ↔
        (a+1).Prime ∧ ∃ e : ℕ, n = (a+1)^e)) :=
  DivisorSlope.classification
