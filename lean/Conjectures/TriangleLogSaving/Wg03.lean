import Mathlib

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

def len (d : ℕ) := d*2^d
def freq (d : ℕ) := (d:ℝ)*⌈Real.sqrt d⌉₊
def height (d : ℕ) (b : ℕ → ℕ) (r : ℕ) :=
  2*π*((r:ℝ)+1)/d + (2*(b r:ℝ)-1)*π/(2*freq d)
def power (d : ℕ) (b : ℕ → ℕ) :=
  (∑ r ∈ range (len d), ∑ s ∈ range (len d),
    let u := height d b r - height d b s
    4*Real.cos (freq d*u)/(4+u^2))/((len d:ℝ)*d)
def bal (d : ℕ) (b : ℕ → ℕ) :=
  (∀ r < len d, b r ≤ 1) ∧ 2*(∑ r ∈ range (len d), b r) = len d
def cnt (d k : ℕ) (b w : ℕ → ℕ) :=
  ((range (len d + 1 - k)).filter fun r => ∀ s < k, b (r+s) = w s).card
def small (b : ℕ → ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d : ℕ, D ≤ d → |power d (b d)| < ε

def sign (b : ℕ → ℕ) (r : ℕ) := 1-2*(b r:ℝ)
def E (N : ℕ) (f : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, f i * f j * cos (((i:ℝ)-j)*t)
def C (N : ℕ) (f : ℕ → ℝ) (t : ℝ) := ∑ i ∈ range N, f i*cos (i*t)
def S (N : ℕ) (f : ℕ → ℝ) (t : ℝ) := ∑ i ∈ range N, f i*sin (i*t)
def W (d : ℕ) (t : ℝ) := exp (-(d:ℝ)/π*t)
def raw (d : ℕ) (f : ℕ → ℝ) :=
  (∫ t in (0:ℝ)..2*π, W d t * E (len d) f t) / (len d:ℝ)

lemma len_pos (hd : 1 ≤ d) : 0 < len d := by unfold len; positivity
lemma len_le (d : ℕ) : d ≤ len d := Nat.le_mul_of_pos_right _ (by positivity)
lemma sign_abs (hb : bal d b) (hi : i < len d) : |sign b i|=1 := by
  have h := hb.1 i hi
  rcases (show b i=0 ∨ b i=1 by omega) with h|h <;> norm_num [sign,h]
lemma sign_sq (hb : bal d b) (hi : i < len d) : (sign b i)^2=1 := by
  rw [←sq_abs,sign_abs hb hi];norm_num

lemma E_eq (N : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    E N f t = (C N f t)^2+(S N f t)^2 := by
  simp only [E,C,S,sq,sum_mul,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [sub_mul,cos_sub];ring

lemma E_pos (N : ℕ) (f : ℕ → ℝ) (t : ℝ) : 0 ≤ E N f t := by
  rw [E_eq];positivity

lemma E_cont (N : ℕ) (f : ℕ → ℝ) : Continuous (E N f) := by unfold E;fun_prop
lemma W_cont (d : ℕ) : Continuous (W d) := by unfold W;fun_prop
lemma W_pos (d : ℕ) (t : ℝ) : 0 < W d t := exp_pos _

lemma sin_period (i : ℕ) : sin (i*(2*π)) = 0 := by
  have h := sin_sq_add_cos_sq (i*(2*π))
  rw [cos_nat_mul_two_pi] at h
  nlinarith

lemma sin_diff (i j : ℕ) : sin (((i:ℝ)-j)*(2*π))=0 := by
  rw [sub_mul,sin_sub,sin_period,sin_period];ring
lemma cos_diff (i j : ℕ) : cos (((i:ℝ)-j)*(2*π))=1 := by
  rw [sub_mul,cos_sub,sin_period,sin_period,cos_nat_mul_two_pi,cos_nat_mul_two_pi];ring
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

lemma orth (i j : ℕ) :
    (∫ t in (0:ℝ)..2*π, cos (((i:ℝ)-j)*t)) = if i=j then 2*π else 0 := by
  split_ifs with h
  · simp [h]
  let a := (i:ℝ)-j
  have ha : a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => sin (a*t)/a)
    _ (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp [a,sin_diff]
  intro t _
  have hh := (((hasDerivAt_id' t).const_mul a).sin).div_const a
  convert hh using 1
  unfold a at *
  field_simp

lemma parseval (N : ℕ) (f : ℕ → ℝ) :
    (∫ t in (0:ℝ)..2*π, E N f t) = 2*π*∑ i ∈ range N, (f i)^2 := by
  unfold E
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _),mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul,orth,mul_ite,mul_zero]
  simp only [sum_ite_eq,ite_eq_left hi]
  ring

lemma parse_sign (hb : bal d b) :
    (∫ t in (0:ℝ)..2*π, E (len d) (sign b) t) = 2*π*len d := by
  rw [parseval,sum_congr rfl (fun i hi => sign_sq hb (mem_range.mp hi))]
  simp

def H (d : ℕ) (x : ℝ) := 1/(1+(π*x/d)^2)
def fac (d : ℕ) := π*(1-exp (-2*d))

lemma exp_cos (ha : 0 < a) (hc : cos (x*(2*π))=1) (hs : sin (x*(2*π))=0) :
    (∫ t in (0:ℝ)..2*π, exp (-a*t)*cos (x*t)) =
      a*(1-exp (-a*(2*π)))/(a^2+x^2) := by
  let F := fun t => exp (-a*t)*(-a*cos (x*t)+x*sin (x*t))/(a^2+x^2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=F) _
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · unfold F;simp only [hc,hs,mul_zero,sin_zero,cos_zero,exp_zero];ring
  intro t _
  have h := (hasDerivAt_id' t).const_mul x
  have hh := (((hasDerivAt_id' t).const_mul (-a)).exp.mul
    ((h.cos.const_mul (-a)).add (h.sin.const_mul x))).div_const (a^2+x^2)
  convert hh using 1
  rw [eq_div_iff (by positivity : a^2+x^2 ≠ 0)];simp only [Pi.add_apply];ring

lemma WH (hd : 1 ≤ d) (i j : ℕ) :
    (∫ t in (0:ℝ)..2*π, W d t * cos (((i:ℝ)-j)*t)) =
      fac d * H d ((i:ℝ)-j)/d := by
  unfold W
  simp only [neg_div]
  rw [exp_cos (by positivity) (cos_diff _ _) (sin_diff _ _),
    show -((d:ℝ)/π)*(2*π)= -2*d by field_simp]
  unfold fac H
  field_simp
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

lemma raw_eq (hd : 1 ≤ d) (f : ℕ → ℝ) :
    raw d f = fac d * ((∑ i ∈ range (len d), ∑ j ∈ range (len d),
      f i * f j * H d ((i:ℝ)-j))/((len d:ℝ)*d)) := by
  unfold raw E
  simp only [mul_sum,Finset.sum_div]
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by unfold W;fun_prop) _ _),
    Finset.sum_div]
  apply sum_congr rfl;intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by unfold W;fun_prop) _ _),
    Finset.sum_div]
  apply sum_congr rfl;intro j _
  simp_rw [mul_left_comm (W d _) (f i * f j)]
  rw [intervalIntegral.integral_const_mul,WH hd]
  ring

lemma raw_pos (d : ℕ) (f : ℕ → ℝ) : 0 ≤ raw d f := by
  refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) (fun t _ =>
    mul_nonneg (W_pos d t).le (E_pos _ _ t))) (by positivity)

lemma W_le (d : ℕ) (ht : 0 ≤ t) : W d t ≤ 1 := by
  rw [W,exp_le_one_iff,neg_div,neg_mul]
  exact neg_nonpos.mpr (by positivity)

lemma raw_one (hd : 1 ≤ d) : raw d (fun _ => 1) ≤ 2*π := by
  let f : ℕ → ℝ := fun _ => 1
  have h := parseval (len d) f
  simp only [f,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  have hp : 0 < (len d:ℝ) := by exact_mod_cast len_pos hd
  rw [raw,div_le_iff₀ hp,←h]
  apply intervalIntegral.integral_mono_on (by positivity)
    (((W_cont _).mul (E_cont _ _)).intervalIntegrable _ _) ((E_cont _ _).intervalIntegrable _ _)
  intro t ht
  exact mul_le_of_le_one_left (E_pos _ _ t) (W_le d ht.1)

lemma fac_range (hd : 1 ≤ d) : 1 ≤ fac d ∧ fac d ≤ 4 := by
  have he := exp_pos (-2*(d:ℝ))
  have hh : 2 ≤ exp (2*(d:ℝ)) := by
    linarith [add_one_le_exp (2*(d:ℝ)),show (1:ℝ) ≤ d by exact_mod_cast hd]
  have hu : exp (-2*(d:ℝ)) ≤ 1/2 := by rw [neg_mul,exp_neg];exact one_div_le_one_div_of_le (by norm_num) hh |>.trans_eq' (by simp)
  unfold fac
  constructor <;> nlinarith [pi_gt_three,pi_lt_four,pi_pos]

lemma kernel_delta (_hu : 0 ≤ u) (hu' : u ≤ 1) (h : |x-y| ≤ u) :
    |1/(1+x^2)-1/(1+y^2)| ≤ 3*u*(1/(1+y^2)) := by
  have hj : |y| ≤ |x|+u := by have hh := abs_add_le x (y-x);rw [add_sub_cancel,abs_sub_comm] at hh;linarith
  have h1 : |y^2-x^2| ≤ 3*u*(1+x^2) := by
    rw [sq_sub_sq,abs_mul,abs_sub_comm]
    have h2 : |y+x| ≤ 3*(1+x^2) := by
      linarith [abs_add_le y x,sq_nonneg (|x|-1),sq_abs x,sq_nonneg x]
    exact (mul_le_mul h2 h (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [div_sub_div _ _ (by positivity : 1+x^2 ≠ 0) (by positivity : 1+y^2 ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < (1+x^2)*(1+y^2)),div_le_iff₀ (by positivity)]
  convert h1 using 1
  · ring_nf
  field_simp
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

lemma freq_le (hd : 1 ≤ d) : (d:ℝ) ≤ freq d := by
  have h : 1 ≤ ⌈Real.sqrt d⌉₊ := Nat.ceil_pos.mpr (by positivity)
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast h)

lemma freq_pos (hd : 1 ≤ d) : 0 < freq d :=
  lt_of_lt_of_le (by positivity) (freq_le hd)

lemma cos_height (hd : 1 ≤ d) (hb : bal d b) (hi : i < len d) (hj : j < len d) :
    cos (freq d*(height d b i-height d b j)) = sign b i*sign b j := by
  let r := fun i : ℕ => (i+1)*⌈Real.sqrt d⌉₊
  have hh : ∀ i, freq d*height d b i = (r i:ℝ)*(2*π) + (2*(b i:ℝ)-1)*π/2 := by
    intro i
    have hp := freq_pos hd
    unfold height r
    push_cast
    rw [mul_add,show freq d*((2*(b i:ℝ)-1)*π/(2*freq d)) = (2*(b i:ℝ)-1)*π/2 by field_simp]
    unfold freq;field_simp
  rw [mul_sub,hh,hh,show (r i:ℝ)*(2*π)+(2*(b i:ℝ)-1)*π/2 -
      ((r j:ℝ)*(2*π)+(2*(b j:ℝ)-1)*π/2) =
      (((r i:ℝ)-r j)*(2*π))-((b j:ℝ)-b i)*π by ring,
    cos_sub,cos_diff,sin_diff]
  have hi' := hb.1 i hi
  have hj' := hb.1 j hj
  rcases (show b i=0 ∨ b i=1 by omega) with hi|hi <;>
    rcases (show b j=0 ∨ b j=1 by omega) with hj|hj <;>
    norm_num [sign,hi,hj]

lemma height_delta (hd : 1 ≤ d) (hb : bal d b) (hi : i < len d) (hj : j < len d) :
    |(height d b i-height d b j)/2-π*((i:ℝ)-j)/d| ≤ 2/(d:ℝ) := by
  have hp := freq_pos hd
  have h1 : |(b i:ℝ)-b j| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [show (b i:ℝ) ≤ 1 by exact_mod_cast hb.1 i hi,
      show (b j:ℝ) ≤ 1 by exact_mod_cast hb.1 j hj,
      Nat.cast_nonneg (α:=ℝ) (b i),Nat.cast_nonneg (α:=ℝ) (b j)]
  unfold height
  rw [show _ / 2-π*((i:ℝ)-j)/d = ((b i:ℝ)-b j)*π/(2*freq d) from by ring,
    abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by positivity : 0 < 2*freq d),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 pi_pos.le
  linarith [mul_le_mul_of_nonneg_right (show |(b i:ℝ)-b j| *π ≤ 4 by linarith [pi_lt_four])
    (Nat.cast_nonneg (α:=ℝ) d),freq_le hd]
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

lemma single_delta (hd : 2 ≤ d) (hb : bal d b) (hi : i < len d) (hj : j < len d) :
    |4*cos (freq d*(height d b i-height d b j))/(4+(height d b i-height d b j)^2) -
      sign b i * sign b j * H d ((i:ℝ)-j)| ≤
      3*(2/(d:ℝ))*H d ((i:ℝ)-j) := by
  have hd' : 1 ≤ d := by omega
  have h := kernel_delta (u:=2/(d:ℝ)) (by positivity)
    (by rw [div_le_iff₀ (by positivity),one_mul];exact_mod_cast hd)
    (height_delta hd' hb hi hj)
  rw [cos_height hd' hb hi hj,show 4*(sign b i*sign b j)/(4+(height d b i-height d b j)^2) =
    sign b i*sign b j * (1/(1+((height d b i-height d b j)/2)^2)) by
      field_simp;ring,←mul_sub,abs_mul,abs_mul,sign_abs hb hi,sign_abs hb hj,one_mul,one_mul]
  exact h

lemma power_raw (hd : 2 ≤ d) (hb : bal d b) :
    |fac d*power d b - raw d (sign b)| ≤ 48/(d:ℝ) := by
  have hp : 1 ≤ d := by omega
  have hf : 0 < fac d := by linarith [(fac_range hp).1]
  have hn := len_pos hp
  calc
    _ ≤ 3*(2/(d:ℝ))*raw d (fun _ => 1) := by
      rw [raw_eq hp,raw_eq hp,power,←mul_sub,abs_mul,abs_of_pos hf,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hf.le
      simp only [one_mul,←sub_div,abs_div,abs_of_pos (show 0 < (len d:ℝ)*d by positivity),
        ←mul_div_assoc,mul_sum,←sum_sub_distrib]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum;intro i hi
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum;intro j hj
      simpa only [←mul_div_assoc] using single_delta hd hb (mem_range.mp hi) (mem_range.mp hj)
    _ ≤ 3*(2/(d:ℝ))*8 := mul_le_mul_of_nonneg_left
      (by linarith [raw_one hp,pi_lt_four]) (by positivity)
    _ = _ := by ring

lemma power_up (hd : 2 ≤ d) (hb : bal d b) :
    |power d b| ≤ raw d (sign b)+48/(d:ℝ) := by
  have hf := (fac_range (d:=d) (by omega)).1
  have h := abs_le.mp (power_raw hd hb)
  rw [abs_le]
  have hh := raw_pos d (sign b)
  have h1 := show 0 ≤ 48/(d:ℝ) by positivity
  constructor <;> nlinarith

lemma raw_up (hd : 2 ≤ d) (hb : bal d b) :
    raw d (sign b) ≤ 4*|power d b|+48/(d:ℝ) := by
  have hf := fac_range (d:=d) (by omega)
  have h := abs_le.mp (power_raw hd hb)
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (power d b)) (show 0 ≤ fac d by linarith),
    mul_le_mul_of_nonneg_right hf.2 (abs_nonneg (power d b))]
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

def corr (N h : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range (N-h), f i * f (i+h)
def shiftE (N h : ℕ) (f : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, f i * f j * cos ((((i+h:ℕ):ℝ)-j)*t)

lemma shift_eq (N h : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    shiftE N h f t = cos (h*t) * E N f t := by
  suffices shiftE N h f t + shiftE N h f t = cos (h*t)*E N f t + cos (h*t)*E N f t by linarith
  nth_rw 1 [shiftE,sum_comm]
  simp only [shiftE,E,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  push_cast
  rw [show ((j:ℝ)+h-i)*t=h*t-((i:ℝ)-j)*t by ring,
      show ((i:ℝ)+h-j)*t=h*t+((i:ℝ)-j)*t by ring,cos_sub,cos_add]
  ring

lemma shifted_integral (N h : ℕ) (f : ℕ → ℝ) :
    (∫ t in (0:ℝ)..2*π, cos (h*t)*E N f t) = 2*π*corr N h f := by
  simp_rw [←shift_eq,shiftE]
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold corr
  rw [mul_sum]
  have he : (∑ i ∈ range (N-h), 2*π*(f i*f (i+h))) =
      ∑ i ∈ range N, if i+h < N then 2*π*(f i*f (i+h)) else 0 := by
    rw [←sum_filter]
    congr 1
    ext i;simp only [mem_filter,mem_range];omega
  rw [he]
  apply sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul,orth,mul_ite,mul_zero,sum_ite_eq,mem_range]
  split_ifs <;> ring
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

def word (k : ℕ) (b : ℕ → ℕ) (i j : ℕ) := if j<k then b (i+j) else 0
def trim (d k h : ℕ) (b : ℕ → ℕ) :=
  ∑ i ∈ range (len d+1-k), sign b i * sign b (i+h)

lemma trim_eq (d : ℕ) (hh : h < k) (b : ℕ → ℕ) (T : Finset (ℕ → ℕ))
    (ht : ∀ i ∈ range (len d+1-k), word k b i ∈ T)
    (ht' : ∀ w ∈ T, ∀ j, k ≤ j → w j = 0) :
    trim d k h b = ∑ w ∈ T, (cnt d k b w : ℝ)*(sign w 0*sign w h) := by
  unfold trim
  rw [←sum_fiberwise_of_maps_to ht]
  apply sum_congr rfl
  intro w hw
  have he : (range (len d+1-k)).filter (fun i => word k b i = w) =
      (range (len d+1-k)).filter (fun i => ∀ j < k, b (i+j) = w j) := by
    apply filter_congr; intro i _
    constructor
    · intro hi j hj
      simpa only [word,ite_eq_left hj] using congrFun hi j
    intro hi
    ext j;unfold word;split
    · exact hi j (by assumption)
    exact (ht' w hw j (by omega)).symm
  rw [he]
  calc
    _ = ∑ _i ∈ (range (len d+1-k)).filter (fun i => ∀ j < k, b (i+j) = w j),
        sign w 0 * sign w h := by
      apply sum_congr rfl;intro i hi
      have hc := (mem_filter.mp hi).2
      have h0 := hc 0 (by omega)
      rw [Nat.add_zero] at h0
      simp only [sign,h0,hc h hh]
    _ = _ := by rw [sum_const,nsmul_eq_mul];rfl

lemma trim_same (hh : h < k) (hc : ∀ w, cnt d k b w = cnt d k e w) :
    trim d k h b = trim d k h e := by
  let A := range (len d+1-k)
  let T := A.image (word k b) ∪ A.image (word k e)
  have ht : ∀ w ∈ T, ∀ j, k ≤ j → w j = 0 := by
    intro w hw j hj
    rcases mem_union.mp hw with h1|h1 <;> obtain ⟨i,-,rfl⟩ := mem_image.mp h1 <;>
      simp [word,not_lt.mpr hj]
  rw [trim_eq d hh b T (fun i hi => mem_union_left _ (mem_image_of_mem _ hi)) ht,
      trim_eq d hh e T (fun i hi => mem_union_right _ (mem_image_of_mem _ hi)) ht]
  simp_rw [hc]

lemma trim_diff (hh : h < k) (hb : bal d b) :
    |corr (len d) h (sign b) - trim d k h b| ≤ k := by
  let A := len d + 1 - k
  let B := len d - h - A
  have ha : len d - h = A+B := by unfold B A;omega
  unfold corr trim
  rw [ha,sum_range_add,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  have hB : B ≤ k := by unfold B A;omega
  calc
    _ ≤ ∑ _i ∈ range B, (1:ℝ) := by
      apply sum_le_sum;intro i hi
      rw [mem_range] at hi
      rw [abs_mul,sign_abs hb (by omega),sign_abs hb (by omega),one_mul]
    _ = B := by simp
    _ ≤ k := by exact_mod_cast hB
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

def F (m : ℕ) (t : ℝ) := E m (fun _ => 1) t / (m:ℝ)^2
def window (d m : ℕ) (b : ℕ → ℕ) :=
  (∫ t in (0:ℝ)..2*π, F m t * E (len d) (sign b) t) / (len d:ℝ)

lemma F_cont (m : ℕ) : Continuous (F m) := (E_cont m _).div_const _
lemma F_pos (m : ℕ) (t : ℝ) : 0 ≤ F m t := div_nonneg (E_pos _ _ _) (sq_nonneg _)

lemma window_eq (d m : ℕ) (b : ℕ → ℕ) :
    window d m b =
      (∑ i ∈ range m, ∑ j ∈ range m, 2*π*corr (len d) (i-j+(j-i)) (sign b))/(m:ℝ)^2/(len d:ℝ) := by
  unfold window F
  simp_rw [div_mul_eq_mul_div,intervalIntegral.integral_div]
  congr 2
  let g := E (len d) (sign b)
  have hg : Continuous g := E_cont _ _
  change (∫ t in (0:ℝ)..2*π, E m (fun _ => 1) t * g t) = _
  unfold E
  simp only [one_mul,sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply sum_congr rfl;intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply sum_congr rfl;intro j _
  have h : ∀ t : ℝ, cos (((i:ℝ)-j)*t) = cos (((i-j+(j-i):ℕ):ℝ)*t) := by
    intro t
    rcases le_total i j with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,←neg_sub (i:ℝ),neg_mul,cos_neg]
    rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  simp_rw [h]
  exact shifted_integral _ _ _

lemma window_close (hm : 1 ≤ m) (hk : m ≤ k) (hb : bal d b) (he : bal d e)
    (hc : ∀ w, cnt d k b w = cnt d k e w) :
    window d m e ≤ window d m b + 16*k/(len d:ℝ) := by
  rw [window_eq,window_eq,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_add' _ _ _ (by positivity : (m:ℝ)^2 ≠ 0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hi : (m:ℝ)^2*(16*k) = ∑ _i ∈ range m, ∑ _j ∈ range m, (16:ℝ)*k := by
    simp;ring
  rw [mul_comm (16*(k:ℝ)),hi,←sum_add_distrib]
  apply sum_le_sum;intro i hi'
  rw [←sum_add_distrib]
  apply sum_le_sum;intro j hj
  rw [mem_range] at hi' hj
  have h : i-j+(j-i) < k := by omega
  have hb' := (abs_le.mp (trim_diff h hb)).1
  have he' := (abs_le.mp (trim_diff h he)).2
  rw [trim_same h hc] at hb'
  have ht : corr (len d) (i-j+(j-i)) (sign e) ≤ corr (len d) (i-j+(j-i)) (sign b)+2*k := by
    linarith
  linarith [mul_le_mul_of_nonneg_left ht pi_pos.le,
    mul_le_mul_of_nonneg_right pi_lt_four.le (Nat.cast_nonneg (α:=ℝ) k)]
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

lemma E_mirror (N : ℕ) (f : ℕ → ℝ) (t : ℝ) : E N f (2*π-t) = E N f t := by
  unfold E
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [mul_sub,cos_sub,cos_diff,sin_diff];ring

lemma F_le (m : ℕ) (t : ℝ) : F m t ≤ 1 := by
  by_cases hm : m=0
  · simp [F,hm]
  rw [F,div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ ∑ _i ∈ range m, ∑ _j ∈ range m, (1:ℝ) := by
      apply sum_le_sum;intro i _
      apply sum_le_sum;intro j _
      simpa using cos_le_one (((i:ℝ)-j)*t)
    _ = _ := by simp [sq]

lemma F_near (hm : 1 ≤ m) (ht : 0 ≤ t) (ha : m*t ≤ 1) : 1/2 ≤ F m t := by
  rw [F,le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _i ∈ range m, ∑ _j ∈ range m, (1/2:ℝ) := by simp;ring
    _ ≤ _ := by
      apply sum_le_sum;intro i hi
      apply sum_le_sum;intro j hj
      have h1 : (i:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hi).le
      have h2 : (j:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le
      have h : |((i:ℝ)-j)*t| ≤ 1 := by
        rw [abs_mul,abs_of_nonneg ht]
        apply le_trans _ ha
        apply mul_le_mul_of_nonneg_right _ ht
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
      simp only [one_mul]
      have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hh
      linarith [one_sub_sq_div_two_le_cos (x:=((i:ℝ)-j)*t)]

lemma F_sin (m : ℕ) (t : ℝ) :
    E m (fun _ => 1) t * (sin (t/2))^2 ≤ 2 := by
  let f := fun _ : ℕ => (1:ℝ)
  let z := fun i : ℕ => (i:ℝ)*t-t/2
  have hc : 2*sin (t/2)*C m f t = sin (z m)-sin (z 0) := by
    rw [C,mul_sum,←sum_range_sub (fun i => sin (z i))]
    apply sum_congr rfl;intro i _
    unfold z f;push_cast;rw [sin_sub_sin]
    ring_nf
  have hs : 2*sin (t/2)*S m f t = cos (z 0)-cos (z m) := by
    rw [S,mul_sum,←neg_sub,←sum_range_sub (fun i => cos (z i)),←sum_neg_distrib]
    apply sum_congr rfl;intro i _
    unfold z f;push_cast;rw [cos_sub_cos]
    ring_nf
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (show |2*sin (t/2)*C m f t| ≤ 2 by
    rw [hc,abs_le];constructor <;> linarith [sin_le_one (z m),neg_one_le_sin (z m),
      sin_le_one (z 0),neg_one_le_sin (z 0)]) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (show |2*sin (t/2)*S m f t| ≤ 2 by
    rw [hs,abs_le];constructor <;> linarith [cos_le_one (z m),neg_one_le_cos (z m),
      cos_le_one (z 0),neg_one_le_cos (z 0)]) 2
  rw [sq_abs] at h1 h2
  change E m f t * _ ≤ _
  rw [E_eq];linarith
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

lemma F_far (hm : 1 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ π) :
    F m t * (m*t)^2 ≤ 32 := by
  have hs : t/4 ≤ sin (t/2) := by
    apply le_trans _ (mul_le_sin (x:=t/2) (by linarith) (by linarith))
    have h : 1/4 ≤ 1/π := one_div_le_one_div_of_le pi_pos pi_lt_four.le
    rw [show 2/π*(t/2)=1/π*t by ring]
    linarith [mul_le_mul_of_nonneg_right h ht]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2)
    (E_pos m (fun _ => 1) t)
  rw [F,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have he : E m (fun _ => 1) t * t^2 ≤ 32 := by linarith [F_sin m t]
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (m:ℝ))]

lemma W_F (hε : 0 < ε) (hm : 1 ≤ m) (hm' : 4*m ≤ ε*d) (ht : 0 ≤ t) :
    W d t ≤ 2*F m t + ε := by
  rcases le_or_gt (m*t) 1 with h|h
  · linarith [F_near hm ht h,W_le d ht]
  have ha : π ≤ ε*d*t := by linarith [mul_le_mul_of_nonneg_right hm' ht,pi_lt_four]
  have hb : 1 ≤ ε*((d:ℝ)/π*t) := by
    rw [div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ pi_pos]
    linarith
  have he : W d t ≤ ε := by
    rw [W,neg_div,neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp ((d:ℝ)/π*t)) hε.le]
  linarith [F_pos m t]

def big (ε c : ℝ) := exp (32/(ε*c))

lemma F_W_left (hε : 0 < ε) (hε' : ε ≤ 1) (hc : 0 < c)
    (hm : 1 ≤ m) (hm' : c*d ≤ m) (ht : 0 ≤ t) (ht' : t ≤ π) :
    F m t ≤ big ε c*W d t + ε := by
  rcases le_or_gt (ε*(m*t)) 32 with h|h
  · have he : (d:ℝ)/π*t ≤ 32/(ε*c) := by
      have ha : (d:ℝ)*t ≤ 32/(ε*c) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_right hm' (mul_nonneg hε.le ht)]
      apply le_trans _ ha
      exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by linarith [pi_gt_three])) ht
    have hh : 1 ≤ big ε c*W d t := by
      rw [big,W,←exp_add,one_le_exp_iff,neg_div,neg_mul];linarith
    linarith [F_le m t]
  have hh : 1 ≤ m*t := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ht]
  have hp : 0 < big ε c*W d t := mul_pos (exp_pos _) (W_pos _ _)
  have ha := F_far hm ht ht'
  have hw : F m t ≤ ε := by
    apply le_of_mul_le_mul_right _ (by nlinarith : 0 < (m*t)^2)
    nlinarith [mul_le_mul_of_nonneg_left (show m*t ≤ (m*t)^2 by nlinarith) hε.le]
  linarith

lemma F_W (hε : 0 < ε) (hε' : ε ≤ 1) (hc : 0 < c)
    (hm : 1 ≤ m) (hm' : c*d ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 2*π) :
    F m t ≤ big ε c*W d t + big ε c*W d (2*π-t) + ε := by
  have h {t : ℝ} := F_W_left (t:=t) hε hε' hc hm hm'
  have hp : 0 < big ε c := exp_pos _
  rcases le_total t π with hu|hu
  · linarith [h ht hu,mul_pos hp (W_pos d (2*π-t))]
  have ha := h (t:=2*π-t) (by linarith) (by linarith)
  rw [F,E_mirror,←F] at ha
  linarith [mul_pos hp (W_pos d t)]
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

def avg (N : ℕ) (f : ℕ → ℝ) (p : ℝ → ℝ) :=
  (∫ t in (0:ℝ)..2*π, p t * E N f t) / (N:ℝ)

variable {P Q : ℝ → ℝ}
lemma avg_mono (N : ℕ) (f : ℕ → ℝ) (hp : Continuous P) (hq : Continuous Q)
    (h : ∀ t, 0 ≤ t → t ≤ 2*π → P t ≤ Q t) : avg N f P ≤ avg N f Q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply intervalIntegral.integral_mono_on (by positivity)
    ((hp.mul (E_cont _ _)).intervalIntegrable _ _) ((hq.mul (E_cont _ _)).intervalIntegrable _ _)
  intro t ht
  exact mul_le_mul_of_nonneg_right (h t ht.1 ht.2) (E_pos _ _ _)

lemma avg_add (N : ℕ) (f : ℕ → ℝ) (hp : Continuous P) (hq : Continuous Q) :
    avg N f (fun t => P t+Q t) = avg N f P + avg N f Q := by
  unfold avg
  simp only [add_mul]
  rw [intervalIntegral.integral_add (f:=fun t => P t*E N f t) (g:=fun t => Q t*E N f t) ((hp.mul (E_cont _ _)).intervalIntegrable _ _)
    ((hq.mul (E_cont _ _)).intervalIntegrable _ _),add_div]

lemma avg_mul (N : ℕ) (f : ℕ → ℝ) (a : ℝ) (P : ℝ → ℝ) :
    avg N f (fun t => a*P t) = a*avg N f P := by
  unfold avg
  simp_rw [mul_assoc,intervalIntegral.integral_const_mul]
  ring

lemma avg_const (hd : 1 ≤ d) (hb : bal d b) (a : ℝ) :
    avg (len d) (sign b) (fun _ => a) = a*(2*π) := by
  rw [avg,intervalIntegral.integral_const_mul,parse_sign hb]
  have hn := len_pos hd
  field_simp

lemma avg_mirror (N : ℕ) (f : ℕ → ℝ) (P : ℝ → ℝ) :
    avg N f (fun t => P (2*π-t)) = avg N f P := by
  have he := intervalIntegral.integral_comp_sub_left (a:=0) (b:=2*π)
    (fun t => P t * E N f t) (2*π)
  simp only [sub_self,sub_zero,E_mirror] at he
  rw [avg,he];rfl

lemma raw_window (hd : 1 ≤ d) (hb : bal d b)
    (hε : 0 < ε) (hm : 1 ≤ m) (hm' : 4*m ≤ ε*d) :
    raw d (sign b) ≤ 2*window d m b + ε*(2*π) := by
  have h := avg_mono (len d) (sign b) (W_cont d) (Q:=fun t => 2*F m t+ε)
    ((continuous_const.mul (F_cont m)).add continuous_const) (fun _ ht _ => W_F hε hm hm' ht)
  rw [avg_add (P:=fun t => 2*F m t) _ _ (continuous_const.mul (F_cont m)) continuous_const,
    avg_mul,avg_const hd hb] at h
  exact h

lemma window_raw (hd : 1 ≤ d) (hb : bal d b) (hε : 0 < ε) (hε' : ε ≤ 1) (hc : 0 < c)
    (hm : 1 ≤ m) (hm' : c*d ≤ m) :
    window d m b ≤ 2*big ε c*raw d (sign b) + ε*(2*π) := by
  have h1 : Continuous (fun t => big ε c*W d t) := continuous_const.mul (W_cont d)
  have h2 : Continuous (fun t => big ε c*W d (2*π-t)) := h1.comp (continuous_const.sub continuous_id)
  have h3 : Continuous (fun t => big ε c*W d t + big ε c*W d (2*π-t)) := h1.add h2
  have h := avg_mono (len d) (sign b) (F_cont m) (Q:=fun t => big ε c*W d t + big ε c*W d (2*π-t)+ε) (h3.add continuous_const)
    (fun _ ht ht' => F_W hε hε' hc hm hm' ht ht')
  rw [avg_add _ _ h3 continuous_const,avg_add _ _ h1 h2,
    avg_mirror _ _ (fun t => big ε c*W d t),avg_mul,avg_const hd hb] at h
  rw [two_mul,add_mul];exact h
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

lemma edge (hd : 1 ≤ d) (hk : k ≤ d) : 16*k/(len d:ℝ) ≤ 48/(d:ℝ) := by
  have hp := len_pos hd
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hl : d ≤ 2^d := (Nat.lt_two_pow_self).le
  unfold len;rw [Nat.cast_mul]
  have hs : (k:ℝ) ≤ ((2^d:ℕ):ℝ) := by exact_mod_cast hk.trans hl
  nlinarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) d]

lemma transfer (hd : 2 ≤ d) (hb : bal d b) (he : bal d e) (hk : k ≤ d)
    (h : ∀ w, cnt d k b w = cnt d k e w)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hc : 0 < c) (hc1 : 2*c*d ≤ k)
    (hc2 : 8*c ≤ δ) (hc3 : 1 ≤ c*d) :
    |power d e| ≤ 4*big δ c*raw d (sign b)+24*δ+3*(48/d) := by
  let m := ⌊2*c*d⌋₊
  have hd' : 1 ≤ d := by omega
  have hm : c*d ≤ m := by unfold m;linarith [Nat.lt_floor_add_one (2*c*d)]
  have hm1 : 1 ≤ m := by exact_mod_cast (le_trans hc3 hm)
  have hm2 : (m:ℝ) ≤ 2*c*d := Nat.floor_le (by positivity)
  have hm3 : 4*(m:ℝ) ≤ δ*d := by linarith [mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg (α:=ℝ) d)]
  have hm4 : m ≤ k := by exact_mod_cast hm2.trans hc1
  linarith [power_up hd he,raw_window hd' he hδ hm1 hm3,window_close hm1 hm4 hb he h,
    window_raw hd' hb hδ hδ' hc hm1 hm,edge hd' hk,mul_lt_mul_of_pos_left pi_lt_four hδ]

lemma decay (hδ : 0 < δ) : ∀ᶠ d : ℕ in atTop, 48/(d:ℝ) < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (48/δ)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with d hd h1
  rw [div_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ hδ).mp (hn.trans_le (Nat.cast_le.mpr hd))]

lemma forward (K : ℕ → ℕ) (hk : ∀ d, 1 ≤ d → 1 ≤ K d ∧ K d ≤ d)
    (h : ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ d : ℕ, D ≤ d → c*d ≤ (K d:ℝ))
    (B V : ℕ → ℕ → ℕ) (hv : ∀ d, 1 ≤ d →
      bal d (B d) ∧ bal d (V d) ∧ ∀ w, cnt d (K d) (B d) w = cnt d (K d) (V d) w)
    (hb : small B) : small V := by
  obtain ⟨a,ha,D,hD⟩ := h
  intro ε hε
  let δ := min 1 (ε/100)
  have hδ : 0 < δ := by unfold δ;positivity
  let c := min (a/2) (δ/8)
  have hc : 0 < c := by unfold c;positivity
  have hp : 0 < big δ c := exp_pos _
  let η := δ/(big δ c)
  have hη : 0 < η := by unfold η;positivity
  obtain ⟨M,hM⟩ := hb η hη
  obtain ⟨L,hL⟩ := exists_nat_gt (1/c)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop M,eventually_ge_atTop L,
    eventually_ge_atTop 2,decay hδ,decay hη] with d hd hm hl hd2 h1 h2
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hB,hV,he⟩ := hv d hd1
  have hc1 : 2*c*d ≤ K d := by
    linarith [mul_le_mul_of_nonneg_right (show c ≤ a/2 from min_le_left _ _)
      (Nat.cast_nonneg (α:=ℝ) d),hD d hd]
  have hc2 : 8*c ≤ δ := by linarith [show c ≤ δ/8 from min_le_right _ _]
  have hc3 : 1 ≤ c*d := by linarith [(div_lt_iff₀ hc).mp (hL.trans_le (Nat.cast_le.mpr hl))]
  have hu := transfer hd2 hB hV (hk d hd1).2 he hδ (min_le_left _ _) hc hc1 hc2 hc3
  have hr : raw d (sign (B d)) < 5*η := by linarith [raw_up hd2 hB,hM d hm]
  have ht : big δ c * η = δ := by unfold η;field_simp
  linarith [mul_lt_mul_of_pos_left hr hp,show δ ≤ ε/100 from min_le_right _ _]
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

def part (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, f i
def pref (f : ℕ → ℝ) (n : ℕ) := part f (n+1)

lemma sign_total (hb : bal d b) : part (sign b) (len d) = 0 := by
  unfold part sign
  rw [sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one]
  have h := congrArg (Nat.cast (R:=ℝ)) hb.2
  push_cast at h;linarith

lemma abel (h : part f N = 0) (g : ℕ → ℝ) :
    (∑ i ∈ range N, f i*g i) = ∑ i ∈ range N, pref f i*(g i-g (i+1)) := by
  have he := sum_range_sub (fun i => part f i*g i) N
  rw [h,zero_mul,show part f 0=0 by simp [part],zero_mul,sub_zero] at he
  apply sub_eq_zero.mp
  rw [←sum_sub_distrib,←he]
  apply sum_congr rfl;intro i _
  have h1 : pref f i = part f i + f i := sum_range_succ _ _
  rw [h1,←show pref f i = part f (i+1) by rfl,h1]
  ring

lemma C_pref (h : part f N = 0) (t : ℝ) :
    C N f t = (1-cos t)*C N (pref f) t + sin t*S N (pref f) t := by
  unfold C S
  rw [abel h (fun i => cos (i*t)),mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  push_cast;rw [add_mul,one_mul,cos_add];ring

lemma S_pref (h : part f N = 0) (t : ℝ) :
    S N f t = (1-cos t)*S N (pref f) t - sin t*C N (pref f) t := by
  unfold C S
  rw [abel h (fun i => sin (i*t)),mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro i _
  push_cast;rw [add_mul,one_mul,sin_add];ring

lemma E_pref (h : part f N = 0) (t : ℝ) :
    E N f t = (2*sin (t/2))^2 * E N (pref f) t := by
  rw [E_eq,E_eq,C_pref h,S_pref h]
  have hs := sin_sq_eq_half_sub (t/2)
  rw [show 2*(t/2)=t by ring] at hs
  have ht := sin_sq_add_cos_sq t
  rw [mul_pow,hs]
  linarith [congrArg (fun z => z*(C N (pref f) t ^2+S N (pref f) t ^2)) ht]
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

lemma W_sin (hd : 1 ≤ d) (ht : 0 ≤ t) :
    W d t * (2*sin (t/2))^2 ≤ 64/(d:ℝ)^2 := by
  have h1 : |2*sin (t/2)| ≤ t := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := abs_sin_le_abs (x:=t/2)
    rw [abs_of_nonneg (by positivity : 0 ≤ t/2)] at h
    linarith
  let x := (d:ℝ)/π*t/2
  have ha : 0 ≤ x := by unfold x; positivity
  have h2 : (d:ℝ)*t ≤ 8*exp x := by
    have hx : d*t = 2*π*x := by unfold x;field_simp
    nlinarith [add_one_le_exp x,pi_lt_four]
  rw [W,show -(d:ℝ)/π*t = -(x+x) by unfold x;ring,exp_neg,exp_add,
    inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h1.trans (le_refl t)) 2
  rw [sq_abs] at hh
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (d:ℝ)),
    pow_le_pow_left₀ (by positivity) h2 2]

lemma raw_pref (hd : 1 ≤ d) (hf : part f (len d)=0)
    (ha : ∀ i < len d, |pref f i| ≤ a) :
    raw d f ≤ 512*(a/(d:ℝ))^2 := by
  have hn := len_pos hd
  have h := intervalIntegral.integral_mono_on (a:=0) (b:=2*π) (μ:=volume)
    (f:=fun t => W d t * E (len d) f t)
    (g:=fun t => (64/(d:ℝ)^2)*E (len d) (pref f) t) (by positivity)
    (((W_cont _).mul (E_cont _ _)).intervalIntegrable _ _)
    ((continuous_const.mul (E_cont _ _)).intervalIntegrable _ _) (by
      intro t ht;rw [E_pref hf,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (W_sin hd ht.1) (E_pos _ _ _))
  rw [intervalIntegral.integral_const_mul,parseval] at h
  have hi : (∑ i ∈ range (len d), pref f i ^ 2) ≤ (len d:ℝ)*a^2 := by
    rw [←nsmul_eq_mul,←card_range (len d),←sum_const,card_range]
    exact sum_le_sum fun i hi => by
      rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (ha i (mem_range.mp hi)) 2
  rw [raw,div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := h
    _ ≤ 64/(d:ℝ)^2*(2*4*((len d:ℝ)*a^2)) := by
      have hp := sum_nonneg (s:=range (len d)) (fun i _ => sq_nonneg (pref f i))
      gcongr;exact pi_lt_four.le
    _ = _ := by ring
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

def large (N : ℕ) (f : ℕ → ℝ) :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1/(N:ℝ) → (N:ℝ)^2/1024 ≤ C N (pref f) t
def floorVal := exp (-1) / (32*1024^2)
lemma floor_pos : 0 < floorVal := by unfold floorVal;positivity

lemma lower_weight (hd : 1 ≤ d) (ht : 1/(len d:ℝ)/2 ≤ t) (ht' : t ≤ 1/(len d:ℝ)) :
    exp (-1) ≤ W d t ∧ 1/(len d:ℝ)/4 ≤ 2*sin (t/2) := by
  have hn := len_pos hd
  have hp : 0 ≤ t := le_trans (by positivity) ht
  have hu : 1/(len d:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul];exact_mod_cast hn
  have hl : (d:ℝ) ≤ len d := by exact_mod_cast len_le d
  constructor
  · rw [W,exp_le_exp,neg_div,neg_mul,neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by linarith [pi_gt_three] : 1 ≤ π)) hp).trans
      (by linarith [(le_div_iff₀ (by positivity : (0:ℝ) < len d)).mp ht',
        mul_le_mul_of_nonneg_right hl hp])
  have hs : t/4 ≤ sin (t/2) := by
    apply le_trans _ (mul_le_sin (x:=t/2) (by linarith) (by linarith [pi_gt_three]))
    rw [show 2/π*(t/2) = 1/π*t by ring]
    linarith [mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le pi_pos pi_lt_four.le) hp]
  linarith

lemma lower_integrand (hd : 1 ≤ d) (hf : part f (len d)=0) (hl : large (len d) f)
    (ht : 1/(len d:ℝ)/2 ≤ t) (ht' : t ≤ 1/(len d:ℝ)) :
    2*floorVal*(len d:ℝ)^2 ≤ W d t * E (len d) f t := by
  have hn := len_pos hd
  obtain ⟨h1,h2⟩ := lower_weight hd ht ht'
  have h3 := hl t (le_trans (by positivity) ht) ht'
  rw [E_pref hf,E_eq]
  calc
    _ = exp (-1)*((1/(len d:ℝ)/4)^2*((len d:ℝ)^2/1024)^2) := by
      unfold floorVal;field_simp;ring
    _ ≤ _ := by
      have h4 := W_pos d t
      gcongr
      exact le_trans (pow_le_pow_left₀ (by positivity) h3 2) (le_add_of_nonneg_right (sq_nonneg _))

lemma raw_large (hd : 1 ≤ d) (hf : part f (len d)=0) (hl : large (len d) f) :
    floorVal ≤ raw d f := by
  have hn := len_pos hd
  let a := 1/(len d:ℝ)
  have hp : 0 < a := by unfold a;positivity
  have hu : a ≤ 1 := by unfold a;rw [div_le_iff₀ (by positivity),one_mul];exact_mod_cast hn
  have H : Continuous (fun t => W d t * E (len d) f t) := (W_cont _).mul (E_cont _ _)
  have h := intervalIntegral.integral_mono_interval (f:=fun t => W d t * E (len d) f t)
    (μ:=volume) (c:=0) (a:=a/2) (b:=a) (d:=2*π)
    (by linarith) (by linarith) (by linarith [pi_gt_three])
    (Eventually.of_forall (fun t => mul_nonneg (W_pos _ _).le (E_pos _ _ t)))
    (H.intervalIntegrable _ _)
  have h' := intervalIntegral.integral_mono_on (f:=fun _ => 2*floorVal*(len d:ℝ)^2)
    (g:=fun t => W d t * E (len d) f t) (μ:=volume) (by linarith : a/2 ≤ a)
    intervalIntegrable_const (H.intervalIntegrable _ _)
    (fun _ ht => lower_integrand hd hf hl ht.1 ht.2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h'
  rw [raw,le_div_iff₀ (by positivity)]
  apply le_trans _ (h'.trans h)
  unfold a; apply le_of_eq;field_simp;ring
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}

lemma large_of (hN : 0 < N) (hp : 8*p ≥ N) (hp' : 2*p ≤ N)
    (h : ∀ i < N, -(N:ℝ)/1024 ≤ pref f i)
    (h' : ∀ i ∈ Ico p (2*p), (N:ℝ)/32 ≤ pref f i) : large N f := by
  intro t ht ht'
  have hg : ∀ i < N, 1/2 ≤ cos (i*t) := by
    intro i hi
    have h1 : (i:ℝ)*t ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ N by exact_mod_cast hi.le) ht,
        (le_div_iff₀ (by positivity : (0:ℝ) < N)).mp ht']
    linarith [one_sub_sq_div_two_le_cos (x:=i*t),pow_le_pow_left₀ (by positivity) h1 2]
  have hs : Ico p (2*p) ⊆ range N := by
    intro i hi;rw [mem_Ico] at hi;rw [mem_range];omega
  let g := fun i => if i ∈ Ico p (2*p) then (N:ℝ)/64 else 0
  have hu : (∑ i ∈ range N, g i) = p*((N:ℝ)/64) := by
    unfold g
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,Nat.card_Ico,
      show 2*p-p = p by omega,nsmul_eq_mul]
  calc
    _ ≤ ∑ i ∈ range N, (g i - (N:ℝ)/1024) := by
      rw [sum_sub_distrib,hu,sum_const,card_range,nsmul_eq_mul]
      have hh : (N:ℝ) ≤ 8*p := by exact_mod_cast hp
      linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) N)]
    _ ≤ _ := by
      apply sum_le_sum;intro i hi
      rw [mem_range] at hi
      have h0 := Nat.cast_nonneg (α:=ℝ) N
      have ht'' := hg i hi
      unfold g;split_ifs with ho
      · nlinarith [h' i ho]
      have hu' := cos_le_one (i*t)
      nlinarith [mul_nonneg (show 0 ≤ pref f i + N/1024 by linarith [h i hi]) (by linarith : 0 ≤ cos (i*t))]

def A (m : ℕ) := 4*m
def core (m M : ℕ) := A m*(2*M)
def bonus (v : Bool) (M j : ℕ) : Prop := if v then j<M else j % 2=0
def cut (m : ℕ) (b : Prop) := if b then 3*m else m
def series (m M r : ℕ) (v : Bool) (i : ℕ) :=
  if i < core m M then
    if i  %  A m < cut m (bonus v M (i / A m)) then 0 else 1
  else if i < core m M + r then 0 else 1

lemma series_le (m M r : ℕ) (v : Bool) (i : ℕ) : series m M r v i ≤ 1 := by
  unfold series;split_ifs <;> omega

lemma A_pos (hm : 0 < m) : 0 < A m := by unfold A;omega

lemma series_at {M : ℕ} (hm : 0 < m) (hj : j < 2*M) (hi : i < A m) (r : ℕ) (v : Bool) :
    series m M r v (A m*j+i) = if i < cut m (bonus v M j) then 0 else 1 := by
  have hp := A_pos hm
  have hh : A m*j+i < core m M := by
    have h := Nat.mul_le_mul_left (A m) (show j+1 ≤ 2*M by omega)
    rw [Nat.mul_succ] at h
    unfold core;omega
  rw [series,ite_eq_left hh,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,add_comm,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hi,zero_add]
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}
variable {M : ℕ} {V : Bool}

lemma sign_part_add (f : ℕ → ℝ) (i j : ℕ) :
    part f (i+j)=part f i+∑ l ∈ range j, f (i+l) := sum_range_add _ _ _

lemma part_error (b : ℕ → ℕ) (hb : ∀ i, b i ≤ 1) (i j : ℕ) :
    |part (sign b) (i+j) - part (sign b) i| ≤ j := by
  rw [sign_part_add,add_sub_cancel_left]
  have h : ∀ x : ℕ, |sign b x| = 1 := by
    intro x;have hu := hb x
    rcases (show b x=0 ∨ b x=1 by omega) with hh|hh <;> norm_num [sign,hh]
  apply (abs_sum_le_sum_abs _ _).trans
  simp [h]

lemma run_total (b : ℕ → ℕ) (hl : l ≤ n)
    (hb : ∀ i < n, b (j+i) = if i<l then 0 else 1) :
    part (sign b) (j+n) = part (sign b) j + (2*(l:ℝ)-n) := by
  rw [sign_part_add]
  congr 1
  calc
    _ = ∑ i ∈ range n, ((if i<l then (2:ℝ) else 0)-1) := by
      apply sum_congr rfl;intro i hi;rw [sign,hb i (mem_range.mp hi)]
      split_ifs <;> norm_num
    _ = _ := by
      have hh : (range n).filter (fun i => i<l) = range l := by
        ext i;simp only [mem_filter,mem_range];omega
      rw [sum_sub_distrib,←sum_filter,hh,sum_const,sum_const,card_range,card_range,
        nsmul_eq_mul,nsmul_eq_mul]
      ring

lemma block_delta (hm : 0 < m) (hj : j < 2*M) (r : ℕ) (V : Bool) :
    part (sign (series m M r V)) (A m*(j+1)) =
      part (sign (series m M r V)) (A m*j) +
        (if bonus V M j then 2*(m:ℝ) else -2*(m:ℝ)) := by
  have hl : cut m (bonus V M j) ≤ A m := by unfold A cut;split <;> omega
  rw [Nat.mul_succ,run_total _ hl (fun i hi => series_at hm hj hi r V)]
  unfold A cut; split_ifs <;> push_cast <;> ring

lemma block_false (hm : 0 < m) (hj : j ≤ 2*M) (r : ℕ) :
    part (sign (series m M r false)) (A m*j) = if j % 2=0 then 0 else 2*(m:ℝ) := by
  induction j with
  | zero => simp [part]
  | succ j ih =>
    rw [block_delta hm (by omega) r false,ih (by omega)]
    simp only [bonus,Bool.false_eq_true,ite_false]
    split_ifs <;> first | omega | ring

lemma block_true (hm : 0 < m) (hj : j ≤ 2*M) (r : ℕ) :
    part (sign (series m M r true)) (A m*j) =
      if j ≤ M then 2*(m:ℝ)*j else 2*(m:ℝ)*(2*M-(j:ℝ)) := by
  induction j with
  | zero => simp [part]
  | succ j ih =>
    rw [block_delta hm (by omega) r true,ih (by omega)]
    simp only [bonus,ite_true]
    push_cast
    rcases lt_trichotomy j M with hh|hh|hh
    · rw [ite_eq_left hh.le,ite_eq_left hh,ite_eq_left (by omega : j+1 ≤ M)]
      ring
    · subst j;simp;ring
    rw [ite_eq_right (not_le.mpr hh),ite_eq_right (by omega : ¬j<M),
      ite_eq_right (by omega : ¬j+1 ≤ M)]
    ring
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}
variable {M : ℕ} {V : Bool}

structure Good (d m M r : ℕ) : Prop where
  hm : 0 < m
  hlen : 65536*m ≤ len d
  hr : 4*m ≤ r
  hr' : r < 8*m
  he : len d = core m M + 2*r

lemma good_some (hd : 65536 ≤ d) (hm : 0 < m) (hm' : m ≤ d) : ∃ M r, Good d m M r := by
  have hl : 65536*m ≤ len d := by
    have hp : 65536 ≤ 2^d := hd.trans (Nat.lt_two_pow_self.le)
    unfold len;rw [Nat.mul_comm];exact Nat.mul_le_mul hm' hp
  have he : 2 ∣ len d := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega : d ≠ 0)) _
  obtain ⟨s,hs⟩ := he
  let u := s-4*m
  let M := u/(4*m)
  let r := 4*m + u % (4*m)
  have hu : u % (4*m)+4*m*M = u := Nat.mod_add_div _ _
  have hr : u % (4*m)<4*m := Nat.mod_lt _ (by omega)
  refine ⟨M,r,hm,hl,by unfold r;omega,by unfold r;omega,?_⟩
  rw [core,A,show 4*m*(2*M)=2*(4*m*M) by ring]
  unfold r;unfold u at *;omega

lemma core_zero (hm : 0 < m) (M r : ℕ) (V : Bool) :
    part (sign (series m M r V)) (core m M) = 0 := by
  unfold core
  cases V
  · rw [block_false hm le_rfl];simp
  rw [block_true hm le_rfl]
  split_ifs with h
  · rw [show M=0 by omega];norm_num
  push_cast;ring

lemma series_bal (h : Good d m M r) (V : Bool) : bal d (series m M r V) := by
  refine ⟨fun i _ => series_le _ _ _ _ i,?_⟩
  have ht : part (sign (series m M r V)) (len d) = 0 := by
    rw [h.he,run_total _ (l:=r) (by omega : r ≤ 2*r),core_zero h.hm]
    · push_cast;ring
    intro i _
    simp only [series,ite_eq_right (by omega : ¬core m M+i<core m M),Nat.add_lt_add_iff_left]
  unfold part sign at ht
  rw [sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at ht
  exact_mod_cast (sub_eq_zero.mp ht).symm

lemma part_near (h : Good d m M r) (hi : i ≤ len d) (V : Bool) :
    ∃ j ≤ 2*M, A m*j ≤ i ∧ i ≤ A m*j+16*m ∧
      |part (sign (series m M r V)) i-part (sign (series m M r V)) (A m*j)| ≤ 16*m := by
  have hp := A_pos h.hm
  obtain ⟨j,hj,ha,hb⟩ : ∃ j ≤ 2*M, A m*j ≤ i ∧ i ≤ A m*j+16*m := by
    rcases le_total i (core m M) with hh|hh
    · have ht := Nat.mod_lt i hp
      have hm := Nat.mod_add_div i (A m)
      refine ⟨i/A m,?_,by omega,?_⟩
      · exact (Nat.le_of_mul_le_mul_left ((Nat.mul_div_le i (A m)).trans hh) hp)
      have hu : A m ≤ 16*m := by unfold A;omega
      omega
    refine ⟨2*M,le_rfl,hh,?_⟩
    change i ≤ core m M+16*m
    have h1 := h.he;have h2 := h.hr';omega
  refine ⟨j,hj,ha,hb,?_⟩
  have he := part_error _ (series_le m M r V) (A m*j) (i-A m*j)
  rw [Nat.add_sub_of_le ha] at he
  exact he.trans (by exact_mod_cast (by omega : i-A m*j ≤ 16*m))
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}
variable {M : ℕ} {V : Bool}

lemma series_small (h : Good d m M r) (hi : i < len d) :
    |pref (sign (series m M r false)) i| ≤ 18*(m:ℝ) := by
  obtain ⟨j,hj,-,-,hh⟩ := part_near h (show i+1 ≤ len d by omega) false
  rw [block_false h.hm hj,abs_le] at hh
  rw [pref,abs_le]
  split_ifs at hh <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m]

lemma series_large (h : Good d m M r) : large (len d) (sign (series m M r true)) := by
  let p := 2*m*M
  have he : len d = 4*p+2*r := by
    rw [h.he];unfold p core A;ring
  have hl := h.hlen
  have hr := h.hr'
  have hm := h.hm
  have hc : (65536:ℝ)*m ≤ len d := by exact_mod_cast hl
  have hN : (0:ℝ) ≤ len d := Nat.cast_nonneg _
  apply large_of (p:=p) (by omega) (by omega) (by omega)
  · intro i hi
    obtain ⟨j,hj,-,-,hh⟩ := part_near h (show i+1 ≤ len d by omega) true
    rw [block_true h.hm hj,abs_le] at hh
    unfold pref
    have hj' : (j:ℝ) ≤ 2*M := by exact_mod_cast hj
    split_ifs at hh
    · linarith [show (0:ℝ) ≤ 2*m*j by positivity]
    linarith [mul_nonneg (show (0:ℝ) ≤ 2*m by positivity) (sub_nonneg.mpr hj')]
  intro i hi
  rw [mem_Ico] at hi
  obtain ⟨j,hj,ha,hb,hh⟩ := part_near h (show i+1 ≤ len d by omega) true
  have hj' : j ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (A_pos hm)
    have he' : A m*M=2*p := by unfold A p;ring
    omega
  rw [block_true h.hm hj,ite_eq_left hj',abs_le] at hh
  have ha' : (len d:ℝ) ≤ 8*(4*m*j+16*m) := by
    exact_mod_cast (show len d ≤ 8*(4*m*j+16*m) by unfold A at hb;omega)
  unfold pref
  linarith

lemma series_bounds (hd : 2 ≤ d) (h : Good d m M r) :
    |power d (series m M r false)| ≤ 512*(18*m/(d:ℝ))^2+48/d ∧
    floorVal ≤ 4*|power d (series m M r true)|+48/d := by
  have hd' : 1 ≤ d := by omega
  constructor
  · exact (power_up hd (series_bal h false)).trans
      (add_le_add_left (raw_pref hd' (sign_total (series_bal h false))
        (fun _ hi => series_small h hi)) _)
  exact (raw_large hd' (sign_total (series_bal h true)) (series_large h)).trans
    (raw_up hd (series_bal h true))
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}
variable {M : ℕ} {V : Bool}

def localBit (m : ℕ) (p : Prop) (l : ℕ) :=
  if l < A m then if l < cut m p then 0 else 1 else 0

lemma read_bit (h : Good d m M r) (hj : j < 2*M) (hi : i < A m) (hs : s < m) :
    series m M r V (A m*j+i+s) = localBit m (bonus V M j) (i+s) := by
  rw [Nat.add_assoc,localBit]
  split_ifs with hh hcut
  · exact (series_at h.hm hj hh _ _).trans (ite_eq_left hcut)
  · exact (series_at h.hm hj hh _ _).trans (ite_eq_right hcut)
  let u := i+s-A m
  have hu : u < m := by unfold u;omega
  have he : A m*j+(i+s)=A m*(j+1)+u := by rw [Nat.mul_succ];unfold u;omega
  rw [he]
  rcases lt_or_eq_of_le (show j+1 ≤ 2*M by omega) with h1|h1
  · rw [series_at h.hm h1 (show u < A m by unfold A;omega)]
    have ha : u < cut m (bonus V M (j+1)) := by unfold cut;split <;> omega
    rw [ite_eq_left ha]
  rw [h1]
  change series m M r V (core m M + u) = _
  have hr := h.hr
  unfold series
  split_ifs <;> omega

def see (m : ℕ) (w b : ℕ → ℕ) (i : ℕ) := if ∀ s < m, b (i+s) = w s then 1 else 0
def blockSee (m : ℕ) (w : ℕ → ℕ) (p : Prop) := ∑ i ∈ range (A m), see m w (localBit m p) i

lemma see_block (h : Good d m M r) (hj : j < 2*M) (w : ℕ → ℕ) (V : Bool) :
    (∑ i ∈ range (A m), see m w (series m M r V) (A m*j+i)) = blockSee m w (bonus V M j) := by
  apply sum_congr rfl
  intro i hi
  unfold see
  have he : (∀ s < m, series m M r V (A m*j+i+s) = w s) ↔
      (∀ s < m, localBit m (bonus V M j) (i+s) = w s) := by
    constructor
    · intro hf s hs;rw [←read_bit (V:=V) h hj (mem_range.mp hi) hs,hf s hs]
    intro hf s hs;rw [read_bit h hj (mem_range.mp hi) hs,hf s hs]
  simp only [he]

lemma counts_blocks (f : ℕ → ℕ) (n l : ℕ) :
    (∑ i ∈ range (l*n), f i) = ∑ j ∈ range n, ∑ i ∈ range l, f (l*j+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

lemma block_count (M : ℕ) (f : Prop → ℕ) :
    (∑ j ∈ range (2*M), f (bonus false M j)) =
    ∑ j ∈ range (2*M), f (bonus true M j) := by
  have he : 2*M=M+M := by omega
  rw [counts_blocks _ M 2]
  conv => rhs;arg 1;rw [he]
  rw [sum_range_add,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have h1 : bonus false M (2*j+0) := by simp [bonus]
  have h2 : ¬bonus false M (2*j+1) := by simp [bonus]
  have h3 : bonus true M j := by simp [bonus,hj]
  have h4 : ¬bonus true M (M+j) := by simp [bonus]
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  rw [eq_true h1,eq_false h2,eq_true h3,eq_false h4]
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}
variable {M : ℕ} {V : Bool}

lemma series_cnt (h : Good d m M r) (w : ℕ → ℕ) :
    cnt d m (series m M r false) w = cnt d m (series m M r true) w := by
  have hc : ∀ b : ℕ → ℕ, cnt d m b w = ∑ i ∈ range (len d+1-m), see m w b i := by
    intro b
    unfold cnt see
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  have he : ∀ V : Bool, (∑ i ∈ range (core m M), see m w (series m M r V) i) =
      ∑ j ∈ range (2*M), blockSee m w (bonus V M j) := by
    intro V
    rw [core,counts_blocks]
    apply sum_congr rfl
    intro j hj
    exact see_block h (mem_range.mp hj) w V
  have hl : len d+1-m = core m M + (2*r+1-m) := by have hr := h.hr;rw [h.he];omega
  rw [hc,hc,hl,sum_range_add,sum_range_add,he,he,block_count]
  congr 1
  apply sum_congr rfl;intro i _
  unfold see
  have h1 : ∀ j : ℕ, series m M r false (core m M+i+j) =
      series m M r true (core m M+i+j) := by
    intro j;unfold series
    rw [ite_eq_right (by omega : ¬core m M+i+j < core m M),ite_eq_right
      (by omega : ¬core m M+i+j < core m M)]
  simp_rw [h1]

lemma bal_exists (hd : 1 ≤ d) : ∃ b, bal d b := by
  have he : 2 ∣ len d := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega : d ≠ 0)) _
  obtain ⟨s,hs⟩ := he
  let b : ℕ → ℕ := fun i => if i<s then 1 else 0
  refine ⟨b,fun i _ => by unfold b;split <;> omega,?_⟩
  have ht : (range (len d)).filter (fun i => i<s) = range s := by
    ext i;simp only [mem_filter,mem_range];omega
  unfold b
  rw [←sum_filter,ht,sum_const,card_range,smul_eq_mul,mul_one]
  exact hs.symm

def recLow (K : ℕ → ℕ) (d : ℕ) :=
  ∀ i, 1 ≤ i → i ≤ d → (K d:ℝ)/d ≤ (K i:ℝ)/i
def scale (K : ℕ → ℕ) (d : ℕ) := if recLow K d then K d else 1
def fails (K : ℕ → ℕ) :=
  ∀ a : ℝ, 0 < a → ∃ d : ℕ, 1 ≤ d ∧ (K d:ℝ)/d < a

lemma records (K : ℕ → ℕ) (hk : ∀ d, 1 ≤ d → 1 ≤ K d ∧ K d ≤ d)
    (hf : fails K) (N : ℕ) : ∃ d ≥ N, recLow K d := by
  have h := hf (1/((N:ℝ)+1)) (by positivity)
  let d := Nat.find h
  obtain ⟨hd,hd'⟩ : 1 ≤ d ∧ (K d:ℝ)/d < 1/((N:ℝ)+1) := Nat.find_spec h
  refine ⟨d,?_,?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hd'
    have hh : (1:ℝ) ≤ K d := by exact_mod_cast (hk d hd).1
    exact_mod_cast (show (N:ℝ) ≤ d by nlinarith [Nat.cast_nonneg (α:=ℝ) N])
  intro i hi hid
  rcases lt_or_eq_of_le hid with hi'|rfl
  · by_contra! hh
    exact Nat.find_min h hi' ⟨hi,hh.trans hd'⟩
  exact le_rfl
end Word
end

noncomputable section
namespace Word
open Real Finset MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a c t u v x y ε δ w : ℝ}
variable {f g : ℕ → ℝ} {b e : ℕ → ℕ}
variable {M : ℕ} {V : Bool}

variable {K : ℕ → ℕ}

lemma scale_vanish (hf : fails K) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (scale K d:ℝ)/d < ε := by
  obtain ⟨i,hi,hi'⟩ := hf ε hε
  filter_upwards [eventually_ge_atTop i,decay hε] with d hd hh
  unfold scale
  split_ifs with h
  · exact (h i hi hd).trans_lt hi'
  rw [Nat.cast_one]
  exact (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)).trans_lt hh

def Pair (K : ℕ → ℕ) (d : ℕ) (b e : ℕ → ℕ) :=
  (1 ≤ d → bal d b ∧ bal d e ∧ ∀ w, cnt d (K d) b w = cnt d (K d) e w) ∧
  (65536 ≤ d → |power d b| ≤ 512*(18*scale K d/(d:ℝ))^2+48/d ∧
    (recLow K d → floorVal ≤ 4*|power d e|+48/d))

lemma pick_pair (hk : ∀ d, 1 ≤ d → 1 ≤ K d ∧ K d ≤ d) (d : ℕ) :
    ∃ b e, Pair K d b e := by
  by_cases hd : 65536 ≤ d
  · have h1 : 1 ≤ d := by omega
    have hm : 0 < scale K d ∧ scale K d ≤ d := by
      unfold scale;split_ifs
      · exact hk d h1
      exact ⟨by norm_num,h1⟩
    obtain ⟨M,r,h⟩ := good_some hd hm.1 hm.2
    let b := series (scale K d) M r false
    let e := series (scale K d) M r true
    have hu := series_bounds (by omega : 2 ≤ d) h
    by_cases hs : recLow K d
    · have ht : K d = scale K d := by rw [scale,ite_eq_left hs]
      refine ⟨b,e,fun _ => ⟨series_bal h false,series_bal h true,?_⟩,fun _ => ⟨hu.1,fun _ => hu.2⟩⟩
      intro w
      rw [ht]
      exact series_cnt h w
    exact ⟨b,b,fun _ => ⟨series_bal h false,series_bal h false,fun _ => rfl⟩,
      fun _ => ⟨hu.1,fun h' => (hs h').elim⟩⟩
  by_cases h1 : 1 ≤ d
  · obtain ⟨b,hb⟩ := bal_exists h1
    exact ⟨b,b,fun _ => ⟨hb,hb,fun _ => rfl⟩,fun h => (hd h).elim⟩
  exact ⟨fun _ => 0,fun _ => 0,fun h => (h1 h).elim,fun h => (hd h).elim⟩

lemma picked_small (hf : fails K) (B V : ℕ → ℕ → ℕ) (hh : ∀ d, Pair K d (B d) (V d)) :
    small B := by
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 65536,scale_vanish hf (by positivity : 0 < ε/1000000),
    scale_vanish hf zero_lt_one,decay (by positivity : 0 < ε/2)] with d hd h1 h2 h3
  have hp : 0 ≤ (scale K d:ℝ)/d := by positivity
  have hu := ((hh d).2 hd).1
  rw [mul_div_assoc] at hu
  linarith [show ((scale K d:ℝ)/d)^2 ≤ (scale K d:ℝ)/d by nlinarith]

lemma backward (K : ℕ → ℕ) (hk : ∀ d, 1 ≤ d → 1 ≤ K d ∧ K d ≤ d)
    (h : ∀ B V : ℕ → ℕ → ℕ, (∀ d : ℕ, 1 ≤ d →
      bal d (B d) ∧ bal d (V d) ∧ ∀ w, cnt d (K d) (B d) w = cnt d (K d) (V d) w) →
      small B → small V) :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ d : ℕ, D ≤ d → c*d ≤ (K d:ℝ) := by
  by_contra! hh
  have hf : fails K := by
    intro a ha
    obtain ⟨d,hd,ht⟩ := hh a ha 1
    exact ⟨d,hd,(div_lt_iff₀ (by positivity)).mpr ht⟩
  choose B V hp using pick_pair hk
  have hv := h B V (fun d => (hp d).1) (picked_small hf B V hp)
  have h0 := floor_pos
  obtain ⟨M,hM⟩ := hv (floorVal/8) (by positivity)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (decay (by positivity : 0 < floorVal/2))
  obtain ⟨d,hd,hrec⟩ := records K hk hf (65536+M+L)
  linarith [((hp d).2 (by omega)).2 hrec,hL d (by omega),hM d (by omega)]
end Word
end


theorem Conjectures.TriangleLogSaving.Wg03 : (open scoped Classical in
let n := fun d : ℕ => d*2^d
let Ω := fun d : ℕ => (d:ℝ)*⌈Real.sqrt d⌉₊
let y := fun (d : ℕ) (b : ℕ → ℕ) (r : ℕ) =>
  2*Real.pi*((r:ℝ)+1)/d + (2*(b r:ℝ)-1)*Real.pi/(2*Ω d)
let P := fun (d : ℕ) (b : ℕ → ℕ) =>
  (∑ r ∈ Finset.range (n d), ∑ s ∈ Finset.range (n d),
    let u := y d b r - y d b s
    4*Real.cos (Ω d*u)/(4+u^2))/((n d:ℝ)*d)
let bal := fun (d : ℕ) (b : ℕ → ℕ) =>
  (∀ r < n d, b r ≤ 1) ∧ 2*(∑ r ∈ Finset.range (n d), b r) = n d
let count := fun (d k : ℕ) (b w : ℕ → ℕ) =>
  ((Finset.range (n d + 1 - k)).filter fun r => ∀ s < k, b (r+s) = w s).card
let small := fun b : ℕ → ℕ → ℕ =>
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d : ℕ, D ≤ d → |P d (b d)| < ε
∀ k : ℕ → ℕ, (∀ d : ℕ, 1 ≤ d → 1 ≤ k d ∧ k d ≤ d) →
 ((∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ d : ℕ, D ≤ d → c*d ≤ (k d:ℝ)) ↔
 (∀ b v : ℕ → ℕ → ℕ, (∀ d : ℕ, 1 ≤ d →
   bal d (b d) ∧ bal d (v d) ∧ ∀ w : ℕ → ℕ, count d (k d) (b d) w = count d (k d) (v d) w) →
   small b → small v))) := by
  intro _ _ _ _ _ _ _ K hk
  exact ⟨Word.forward K hk, Word.backward K hk⟩

