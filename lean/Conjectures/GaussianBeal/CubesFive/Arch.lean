import Conjectures.GaussianBeal.CubesFive.Finite
import Mathlib.Analysis.InnerProductSpace.Basic
open SquareProfile (cost)
noncomputable section
namespace CubesFive.Data
open Real SeventeenThreeHighMaster
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber

variable (s : Data)
variable {i w : ℂ}


lemma magY (hi : i^2 = -1) (hw : hex.Root w) :
    ‖s.Y (embG i hi) w‖ = exp (s.level true) := by
  have he : 0 < ‖s.Y (embG i hi) w‖ :=
    norm_pos_iff.mpr (s.Y_ne _ hw (embG_ne_zero _ hi s.hd0))
  have hp : 0 < (gN (s.d^s.r) : ℝ) := by
    exact_mod_cast (gN_pos_iff.mpr (pow_ne_zero s.r s.hd0))
  have hd : 0 < ‖hex.det w‖ := norm_pos_iff.mpr (det_ne hw)
  have hh : ‖hex.det w‖^2 = 3 := by rw [← norm_pow,det_sq hw]; norm_num
  have hl : 2 * log ‖hex.det w‖ = log 3 := by
    conv => rhs; rw [← hh, log_pow]
    norm_num
  apply log_injOn_pos (Set.mem_Ioi.mpr he) (Set.mem_Ioi.mpr (exp_pos _))
  rw [log_exp,s.Y_eq,norm_div,embG_complex_norm,norm_mul,norm_pow,norm_pow]
  have h3 : ‖(3:ℂ)‖ = 3 := by norm_num
  rw [h3,log_div (by positivity) (by positivity),log_sqrt hp.le,
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  simp only [level,↓reduceIte]
  linear_combination -(s.k:ℝ)/2 * hl

lemma magXZ (hi : i^2 = -1) (hw : hex.Root w) :
    ‖s.X (embG i hi) w‖ * ‖s.Z (embG i hi) w‖ = (exp (s.level false))^2 := by
  have hp : 0 < (gN (s.e^s.r):ℝ) := by
    exact_mod_cast (gN_pos_iff.mpr (pow_ne_zero s.r s.he0))
  rw [← norm_mul,s.XZ _ hw,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    embG_complex_norm]
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_sqrt hp.le,log_pow,log_exp]
  norm_num [level]
  ring

private lemma identity {r : ℂ} (hr : 1-r^2 ≠ 0) :
    cost (mark r) = (log 2 + log (1+‖r‖^2) - log ‖1-r^2‖)/2 := by
  have h : 1-r^2=(1-r)*(1+r) := by ring
  obtain ⟨hm,hp⟩ := mul_ne_zero_iff.mp (show (1-r)*(1+r)≠0 by rwa [← h])
  have hm' := norm_ne_zero_iff.mpr hm
  have hp' := norm_ne_zero_iff.mpr hp
  have hs := parallelogram_law_with_norm ℝ (1:ℂ) r
  rw [norm_one,one_pow] at hs
  have ha : (1+‖mark r‖^2)/‖mark r‖=2*(1+‖r‖^2)/‖1-r^2‖ := by
    rw [mark,norm_div,h,norm_mul]
    field_simp
    linear_combination hs
  have hz : ‖mark r‖ ≠ 0 := norm_ne_zero_iff.mpr (div_ne_zero hp hm)
  rw [cost,← log_div (by positivity) hz,ha,log_div (by positivity)
    (norm_ne_zero_iff.mpr hr),log_mul (by norm_num) (by positivity)]

private lemma left_over {x y r : ℂ} {n : ℕ} (hy : y ≠ 0) (h : x ≠ y)
    (hr : r^n=x/y) : 1-r^n ≠ 0 ∧ log ‖1-r^n‖ = log ‖x-y‖ - log ‖y‖ := by
  have eq : 1-r^n=-(x-y)/y := by rw [hr]; field_simp; ring
  rw [eq,norm_div,norm_neg,log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    (norm_ne_zero_iff.mpr hy)]
  exact ⟨div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h)) hy,rfl⟩

private lemma quadratic {x y r : ℂ} (hy : y ≠ 0) (h : x ≠ y)
    (hr : r^2=x/y) :
    cost (mark r) = (log 2+log (‖x‖+‖y‖)-log ‖x-y‖)/2 := by
  obtain ⟨hn,hl⟩ := left_over hy h hr
  have hp := norm_pos_iff.mpr hy
  have he : 1+‖r‖^2=(‖x‖+‖y‖)/‖y‖ := by
    rw [← norm_pow,hr,norm_div]
    field_simp
    ring
  rw [identity hn,hl,he,log_div (by positivity) hp.ne']
  ring

set_option maxHeartbeats 800000 in
private lemma quartic {x y r : ℂ} (hi : i^2 = -1) (hy : y ≠ 0) (h : x ≠ y)
    (hr : r^4=x/y) :
    cost (i*mark r)+cost (i*mark (i*r)) =
      log 2+log (√‖x‖+√‖y‖)-log ‖x-y‖/2 := by
  obtain ⟨hn,hl⟩ := left_over hy h hr
  have hp := norm_pos_iff.mpr hy
  have hi' : ‖i‖ = 1 := by
    have he : ‖i‖^2 = 1 := by rw [← norm_pow,hi,norm_neg,norm_one]
    nlinarith [norm_nonneg i]
  have twist (z : ℂ) : cost (i*z)=cost z := by rw [cost,cost,norm_mul,hi',one_mul]
  have he : 1+‖r‖^2=(√‖x‖+√‖y‖)/√‖y‖ := by
    have hr' : ‖r‖^2=√‖x‖/√‖y‖ := by
      rw [← sqrt_div (norm_nonneg x),← norm_div,← hr,norm_pow,
        show (4:ℕ) = 2*2 by decide,pow_mul,sqrt_sq (by positivity)]
    rw [hr']
    field_simp
    ring
  have hf : 1-r^4=(1-r^2)*(1-(i*r)^2) := by rw [mul_pow,hi]; ring
  rw [hf] at hn hl
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  rw [norm_mul,log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)] at hl
  rw [twist,twist,identity ha,identity hb,norm_mul,hi',one_mul,he,
    log_div (by positivity) (by positivity),log_sqrt hp.le]
  linarith only [hl]

private lemma log_pair {X Z H y T : ℝ} (hx : 0 < X) (hz : 0 < Z) (hh : 0 < H)
    (hy : 0 < y) (ht : 0 < T) (hp : X*Z = H^2) (hs : X+Z ≤ H*T) :
    2*log (X+Z) ≤ 2*log H + log (T^2) ∧
    log (H*y+X) + log (H*y+Z) ≤ 2*log H + log (y^2+1+y*T) := by
  constructor
  · have he := log_le_log (by positivity) hs
    rw [log_mul hh.ne' ht.ne'] at he
    rw [log_pow]
    norm_num
    linarith only [he]
  have h : (H*y+X)*(H*y+Z) ≤ H^2*(y^2+1+y*T) := by
    linear_combination H*y*hs + hp
  have he := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at he
  norm_num at he
  exact he

def ratio := exp (s.level true-s.level false)

set_option maxHeartbeats 1250000 in
private lemma moduli (hi : i^2 = -1) (hw : hex.Root w) :
    let X := ‖s.X (embG i hi) w‖
    let Z := ‖s.Z (embG i hi) w‖
    let Y := ‖s.Y (embG i hi) w‖
    let y := s.ratio
    log Y = s.level true ∧ log X+log Z = 2*s.level false ∧
    (2*log (X+Z) ≤ 2*s.level false + log (y^2+4) ∧
     log (Y+X)+log (Y+Z) ≤ 2*s.level false + log (y^2+1+y*√(y^2+4))) ∧
    (2*log (√X+√Z) ≤ s.level false + log (√(y^2+4)+2) ∧
     log (√Y+√X)+log (√Y+√Z) ≤ s.level false + log (y+1+√y*√(√(y^2+4)+2))) := by
  dsimp only
  let f := embG i hi
  let X := ‖s.X f w‖
  let Z := ‖s.Z f w‖
  let H := exp (s.level false)
  let y := s.ratio
  obtain ⟨hx',hz'⟩ := s.XZ_ne f hw (embG_ne_zero _ _ s.he0)
  have hx : 0 < X := norm_pos_iff.mpr hx'
  have hz : 0 < Z := norm_pos_iff.mpr hz'
  have hh : 0 < H := exp_pos _
  have hy : 0 < y := exp_pos _
  have hY : ‖s.Y f w‖ = H*y := by
    unfold f H y ratio
    rw [s.magY hi hw,← exp_add]
    congr 1
    ring
  have hp : X*Z=H^2 := s.magXZ hi hw
  have hs : X+Z ≤ H*√(y^2+4) := by
    have ht : |X-Z| ≤ H*y := by
      rw [← hY]
      have h := abs_norm_sub_norm_le (s.X f w) (-s.Z f w)
      rw [norm_neg,sub_neg_eq_add,show s.X f w + s.Z f w = s.Y f w by unfold Data.Z; ring] at h
      exact h
    have h : (X+Z)^2 ≤ (H*√(y^2+4))^2 := by
      rw [mul_pow,sq_sqrt (by positivity)]
      have he := sq_le_sq.mpr (ht.trans (le_abs_self _))
      linear_combination he + 4*hp
    exact le_of_sq_le_sq h (by positivity)
  have hp' : √X*√Z = (√H)^2 := by
    rw [← sqrt_mul hx.le,hp,sqrt_sq hh.le,sq_sqrt hh.le]
  have hs' : √X+√Z ≤ √H*√(√(y^2+4)+2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [add_sq,mul_pow,sq_sqrt hx.le,sq_sqrt hz.le,sq_sqrt hh.le,sq_sqrt (by positivity)]
    rw [sq_sqrt hh.le] at hp'
    linear_combination hs + 2*hp'
  have h0 := log_pair (T:=√(y^2+4)) hx hz hh hy (by positivity) hp hs
  have h1 := log_pair (T:=√(√(y^2+4)+2)) (sqrt_pos_of_pos hx) (sqrt_pos_of_pos hz) (sqrt_pos_of_pos hh)
    (sqrt_pos_of_pos hy) (by positivity) hp' hs'
  have hH : log H = s.level false := log_exp _
  have ht : log X+log Z = 2*s.level false := by
    rw [← log_mul hx.ne' hz.ne',hp,log_pow,hH]
    norm_num
  rw [hH,sq_sqrt (by positivity)] at h0
  rw [log_sqrt hh.le,hH,show 2*(s.level false/2)=s.level false by ring,
    sq_sqrt (by positivity : 0 ≤ √(y^2+4)+2),sq_sqrt hy.le] at h1
  refine ⟨by rw [s.magY hi hw,log_exp],ht,?_,?_⟩
  · rw [show ‖s.Y (embG i hi) w‖=H*y from hY]
    exact h0
  rw [show ‖s.Y (embG i hi) w‖=H*y from hY,sqrt_mul hh.le]
  exact h1

def cap2 (b : Bool) :=
  log 2/2 + if b then (s.level false - s.level true)/2 + log (s.ratio^2+4)/4
    else log (s.ratio^2+1+s.ratio*√(s.ratio^2+4))/4

def cap4 (b : Bool) :=
  log 2/2 + if b then (s.level false - s.level true)/4 + log (√(s.ratio^2+4)+2)/4
    else log (s.ratio+1+√s.ratio*√(√(s.ratio^2+4)+2))/4

private lemma Z_flip (f : GaussianInt →+* ℂ) (w : ℂ) :
    s.Z f (-w-1) = (-1:ℂ)^s.k * s.X f w := by
  rw [Z,s.Y_flip,s.X_flip,Z]
  ring

private lemma diff_t (f : GaussianInt →+* ℂ) (w : ℂ) :
    s.X f w - -s.Z f w = s.Y f w := by unfold Z; ring

private lemma diff_f (f : GaussianInt →+* ℂ) (w : ℂ) :
    s.Y f w - s.Z f w = s.X f w := by unfold Z; ring

private lemma twice (hi : i^2 = -1) (hw : hex.Root w) (b : Bool) (r t : ℂ)
    (hr : r^2=s.lhs b (embG i hi) w / s.rhs b (embG i hi) w)
    (ht : t^2=s.lhs b (embG i hi) (-w-1) / s.rhs b (embG i hi) (-w-1)) :
    cost (mark r)+cost (mark t) ≤ 2*s.cap2 b := by
  have h := s.incident b _ hw (embG_ne_zero i hi s.hd0) (embG_ne_zero i hi s.he0)
  have hf := s.incident b _ (spin_root hw false) (embG_ne_zero i hi s.hd0) (embG_ne_zero i hi s.he0)
  simp only [spin,Bool.false_eq_true,↓reduceIte] at hf
  rw [quadratic h.2.1 h.2.2 hr,quadratic hf.2.1 hf.2.2 ht]
  obtain ⟨hy,hp,⟨h1,h2⟩,_⟩ := s.moduli hi hw
  cases b <;> simp only [lhs,rhs,cap2,Bool.false_eq_true,↓reduceIte,s.diff_t,
    s.diff_f] <;> simp only [s.Y_flip,s.X_flip,s.Z_flip,norm_mul,norm_neg,norm_pow,norm_one,one_pow,one_mul]
  · linarith only [h2,hp]
  rw [add_comm ‖s.Z (embG i hi) w‖ ‖s.X (embG i hi) w‖]
  linarith only [h1,hy]

private lemma fourfold (hi : i^2 = -1) (hw : hex.Root w) (b : Bool) (r t : ℂ)
    (hr : r^4=s.lhs b (embG i hi) w / s.rhs b (embG i hi) w)
    (ht : t^4=s.lhs b (embG i hi) (-w-1) / s.rhs b (embG i hi) (-w-1)) :
    (cost (i*mark r)+cost (i*mark (i*r)))+
      (cost (i*mark t)+cost (i*mark (i*t))) ≤ 4*s.cap4 b := by
  have h := s.incident b _ hw (embG_ne_zero i hi s.hd0) (embG_ne_zero i hi s.he0)
  have hf := s.incident b _ (spin_root hw false) (embG_ne_zero i hi s.hd0) (embG_ne_zero i hi s.he0)
  simp only [spin,Bool.false_eq_true,↓reduceIte] at hf
  rw [quartic hi h.2.1 h.2.2 hr,quartic hi hf.2.1 hf.2.2 ht]
  obtain ⟨hy,hp,_,h1,h2⟩ := s.moduli hi hw
  cases b <;> simp only [lhs,rhs,cap4,Bool.false_eq_true,↓reduceIte,s.diff_t,
    s.diff_f] <;> simp only [s.Y_flip,s.X_flip,s.Z_flip,norm_mul,norm_neg,norm_pow,norm_one,one_pow,one_mul]
  · linarith only [h2,hp]
  rw [add_comm (√‖s.Z (embG i hi) w‖) (√‖s.X (embG i hi) w‖)]
  linarith only [h1,hy]

lemma arch2 (hi : i^2 = -1) (hw : hex.Root w) (b : Bool) (x : Ix → ℂ)
    (hx : ∀ j, (x j)^2=s.A b hi w j / s.B b hi w j) :
    ∑ j, cost (mark (x j)) ≤ 4*s.cap2 b := by
  have h (t : Bool) := s.twice (turn_sq hi t) hw b (x (t,true)) (x (t,false))
    (hx (t,true)) (hx (t,false))
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  linarith only [h true,h false]

lemma arch4 (hi : i^2 = -1) (hw : hex.Root w) (b : Bool) (x : Ix → ℂ)
    (hx : ∀ j, (x j)^4=s.A b hi w j / s.B b hi w j) :
    ∑ j, cost (mark4 i x j) ≤ 8*s.cap4 b := by
  have h (t : Bool) := s.fourfold (turn_sq hi t) hw b (x (t,true)) (x (t,false))
    (hx (t,true)) (hx (t,false))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,mark4,Bool.false_eq_true,↓reduceIte]
  linarith only [h true,h false]

end CubesFive.Data
