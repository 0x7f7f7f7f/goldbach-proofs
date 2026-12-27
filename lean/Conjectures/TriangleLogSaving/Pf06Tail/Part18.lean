import Conjectures.TriangleLogSaving.Pf06Tail.Part17
import Conjectures.TriangleLogSaving.Pf06Tail.Part15

namespace GoldbachResearchTail.PF06
open Filter Real
noncomputable section

def Lifted (X k : ℕ) : Prop :=
  10 * k * log (log X) ≤ 19 * log X * log (log (log X))

def orderLimit (L F : ℝ) := ⌊L * log F / F⌋₊

structure Altitude (L F : ℝ) : Prop where
  high : 1000000000000 ≤ F
  positive : 1 ≤ log F
  short : log F ≤ F/100
  roomy : 100000 * F ≤ L
  exact_log : log L = F

theorem altitude_eventually : ∀ᶠ X : ℕ in atTop, Altitude (log X) (log (log X)) := by
  have t : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have g : Tendsto (fun X : ℕ => log (log X)) atTop atTop := Real.tendsto_log_atTop.comp t
  have a := Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/100000)
  have b := Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [t.eventually (eventually_ge_atTop 2),g.eventually (eventually_ge_atTop 1000000000000),
    (Real.tendsto_log_atTop.comp g).eventually (eventually_ge_atTop 1),t.eventually a,g.eventually b]
    with X l h p u v
  change 1 ≤ log (log (log X)) at p
  have l' : 0 ≤ log X := by linarith
  have f' : 0 ≤ log (log X) := by linarith
  have p' : 0 ≤ log (log (log X)) := by linarith
  simp only [id_eq,Real.norm_of_nonneg l',Real.norm_of_nonneg f',Real.norm_of_nonneg p'] at u v
  exact ⟨h,p,by linarith,by linarith,rfl⟩

theorem Altitude.fp {L F : ℝ} (u : Altitude L F) : 0 < F := by linarith [u.high]

theorem Altitude.lp {L F : ℝ} (u : Altitude L F) : 0 < L := by linarith [u.roomy,u.fp]

theorem Altitude.ord {L F : ℝ} (u : Altitude L F) :
    100 ≤ (orderLimit L F : ℝ) ∧ L ≤ 2*(orderLimit L F : ℝ)*F ∧
      (orderLimit L F : ℝ) * F ≤ L*log F ∧ L*log F < ((orderLimit L F : ℝ)+1)*F := by
  have p := u.fp
  have a : L*log F < ((orderLimit L F : ℝ)+1)*F :=
    (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have b : (orderLimit L F : ℝ) * F ≤ L*log F :=
    (le_div_iff₀ p).mp (Nat.floor_le (by have := u.lp; have := u.positive; positivity))
  have c : L ≤ L*log F := le_mul_of_one_le_right u.lp.le u.positive
  have d : 100 ≤ (orderLimit L F : ℝ) := by
    apply le_of_mul_le_mul_right _ p
    linarith [u.roomy]
  exact ⟨d,by linarith [u.roomy],b,a⟩

theorem Altitude.depth_mul {L F : ℝ} (u : Altitude L F) :
    log (levelBound F) * F ≤ L/2000 := by
  have p := u.fp
  have upper : (cutheight F:ℝ) ≤ 7*F := by
    unfold cutheight
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*F),u.high]
  have t : log (cutoff F) ≤ exp (3*F/4) := by
    have q : 0 < (cutoff F : ℝ) := by exact_mod_cast cutoff_pos F
    exact (Real.log_le_iff_le_exp q).mpr (Nat.floor_le (exp_pos _).le)
  have r : 14000 * F^2 * exp (3*F/4) ≤ L := by
    apply (Real.log_le_log_iff (by positivity) u.lp).mp
    rw [Real.log_mul (by positivity) (exp_pos _).ne',Real.log_exp,u.exact_log,
      Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    push_cast
    linarith [u.high,u.short,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<14000)]
  rw [levelBound,Nat.cast_pow,Real.log_pow]
  have b := mul_le_mul upper t (Real.log_natCast_nonneg _) (by positivity : 0 ≤ 7 * F)
  linarith [mul_le_mul_of_nonneg_right b p.le]

theorem Altitude.depth {L F : ℝ} (u : Altitude L F) :
    log (levelBound F) ≤ (orderLimit L F:ℝ) / 1000 := by
  apply le_of_mul_le_mul_right _ u.fp
  linarith [u.depth_mul,u.ord.2.1]

theorem Altitude.limits {L F : ℝ} {k : ℕ} (u : Altitude L F)
    (hk : 10*k*F ≤ 19*L*log F) :
    (k:ℝ) ≤ L ∧ (∀ j : ℕ, 2*20*j ≤ (20+1)*k → j ≤ orderLimit L F) ∧
    (2:ℝ)^k * (levelBound F:ℝ)^6 ≤ ((2:ℝ)^(orderLimit L F))^2 := by
  let m := orderLimit L F
  have p := u.fp
  have h : 10 * (k:ℝ) ≤ 19*((m:ℝ)+1) := by
    apply le_of_mul_le_mul_right _ p
    linarith [u.ord.2.2.2]
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ p
    nlinarith [mul_le_mul_of_nonneg_left u.short u.lp.le,u.lp]
  · intro j hj
    apply Nat.le_floor
    apply (le_div_iff₀ p).mpr
    have t : 40*(j:ℝ) ≤ 21*k := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_right t p.le,Nat.cast_nonneg (α := ℝ) k]
  · have d : 0 < levelBound F := pow_pos (cutoff_pos F) _
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_pow,Real.log_pow]
    push_cast
    have a : 100 ≤ (m:ℝ) := u.ord.1
    have b : log (levelBound F) ≤ (m:ℝ)/1000 := u.depth
    have e : (k:ℝ) + (m:ℝ)/20 ≤ 2 * (m:ℝ) := by linarith
    change _ ≤ 2*((m:ℝ)*log 2)
    nlinarith [mul_le_mul_of_nonneg_right e (Real.log_pos (by norm_num : (1:ℝ)<2)).le,
      Real.log_two_gt_d9]

theorem Altitude.valid {X k : ℕ} {F : ℝ} (u : Altitude (log X) F)
    (hx : 0 < X) (hk : (k:ℝ) ≤ log X) :
    Valid X k ∧ Tame F (testPrimes k 8) ∧ cutoff F ≤ X := by
  have fp := u.fp
  have lp := u.lp
  let y := ⌈2 * log X * F⌉₊
  have a : 2 * log X * F ≤ y := Nat.le_ceil _
  have b : (y:ℝ) ≤ 3 * log X * F := by
    have t : (y:ℝ) < 2 * log X * F + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [u.roomy,u.high]
  have c : 7 ≤ y := by exact_mod_cast (show (7:ℝ) ≤ y by nlinarith [u.roomy,u.high])
  have yp : 1 < (y:ℝ) := by exact_mod_cast (show 1 < y by omega)
  have d := Real.log_le_log (by linarith) b
  rw [Real.log_mul (by positivity) fp.ne',Real.log_mul (by norm_num) lp.ne',u.exact_log] at d
  have ee : log y ≤ F + log F + 5 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have e := ee.trans (log_ceiling (by linarith [u.high]))
  have ub := (Real.log_le_iff_le_exp (by linarith : 0 < (y:ℝ))).mp ee
  have yx : y ≤ X := by
    have v : (y:ℝ) ≤ X :=
      (Real.log_le_log_iff (by linarith) (by positivity)).mp (by linarith [u.roomy])
    exact_mod_cast v
  have pi := (Chebyshev.psi_ge_of_seven_le c).trans (Chebyshev.psi_le_primeCounting_mul_log y)
  have ky : Valid y k := by
    have t : (k:ℝ)*log y ≤ (y:ℝ)*log 2 := by
      nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) k),
        mul_le_mul_of_nonneg_right hk fp.le,Real.log_two_gt_d9]
    apply valid_count
    exact_mod_cast le_of_mul_le_mul_right (t.trans pi) (Real.log_pos yp)
  refine ⟨fun j h => (ky j h).trans yx,?_,?_⟩
  · intro p h
    obtain ⟨hp,ht,lo⟩ := test_info (dvd_refl 8) ky h
    exact ⟨hp,ht,(Nat.cast_le.mpr lo).trans ub⟩
  · have t : exp (3*F/4) ≤ log X :=
      (Real.exp_le_exp.mpr (by linarith : 3*F/4 ≤ F)).trans (by rw [← u.exact_log,Real.exp_log lp])
    have v : (cutoff F:ℝ) ≤ X :=
      (Nat.floor_le (exp_pos (exp (3*F/4))).le).trans
        ((Real.exp_le_exp.mpr t).trans (Real.exp_log (by positivity : 0 < (X:ℝ))).le)
    exact_mod_cast v

theorem Altitude.budget {X : ℕ} {F : ℝ} (u : Altitude (log X) F) :
    256 * log X * (((↑(20:ℕ):ℝ)+1) * (6 * (blockMain X F)^2)) ≤ (size X : ℝ)^2 := by
  have p : (256:ℝ) * 21 * 6 * 260^2 ≤ exp (F/5) := by
    linarith [u.high,Real.add_one_le_exp (F/5)]
  have e : log X * (exp (-(3*F/5)))^2 = exp (-(F/5)) := by
    calc
      _ = exp F * exp (-(3*F/5)) * exp (-(3*F/5)) := by
        rw [← u.exact_log,Real.exp_log u.lp]; ring
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have v := mul_le_mul_of_nonneg_right p (exp_pos (-(F/5))).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,← e] at v
  unfold blockMain
  push_cast
  linarith [mul_le_mul_of_nonneg_right v (sq_nonneg (size X : ℝ))]

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Real Filter
noncomputable section

def allowance (G : ℝ) := G - 2*log G - 32

def Flexible (X k : ℕ) : Prop :=
  k * log (log X) * log 2 ≤ 2 * log X * allowance (log (log (log X)))

def reserve (L F G : ℝ) := ⌊L/(20*F*G)⌋₊
def chunk (L F G : ℝ) := ⌊L*(G-1)/(F*G)⌋₊
def stage (L F G : ℝ) := ⌊L*(allowance G+2)/(F*log 2)⌋₊

structure Height (L F G : ℝ) : Prop extends Altitude L F where
  next_log : log F = G
  large : 10000 ≤ G
  slow : log G ≤ G/100
  square : 1000000000000000 * G^2 ≤ F
  fourth : 100000 * F^4 ≤ L

theorem height_eventually : ∀ᶠ X : ℕ in atTop, Height (log X) (log (log X)) (log (log (log X))) := by
  have t : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tf : Tendsto (fun X : ℕ => log (log X)) atTop atTop := Real.tendsto_log_atTop.comp t
  have tg : Tendsto (fun X : ℕ => log (log (log X))) atTop atTop := Real.tendsto_log_atTop.comp tf
  have a := Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/100)
  have b := (isLittleO_log_rpow_rpow_atTop (↑(2:ℕ)) (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/1000000000000000)
  have c := (isLittleO_log_rpow_rpow_atTop (↑(4:ℕ)) (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/100000)
  filter_upwards [altitude_eventually,tg.eventually (eventually_ge_atTop 10000),
    tg.eventually a,tf.eventually b,t.eventually c] with X u g sa sb sc
  let L := log X
  let F := log L
  let G := log F
  change 10000 ≤ G at g
  have pl : 0 < L := u.lp
  have pf : 0 < F := u.fp
  have pg : 0 < G := by linarith
  change ‖log G‖ ≤ 1/100 * ‖G‖ at sa
  change ‖G^(↑(2:ℕ):ℝ)‖ ≤ 1/1000000000000000 * ‖F^(1:ℝ)‖ at sb
  change ‖F^(↑(4:ℕ):ℝ)‖ ≤ 1/100000 * ‖L^(1:ℝ)‖ at sc
  rw [Real.norm_of_nonneg pg.le] at sa
  rw [Real.rpow_natCast,Real.rpow_one,Real.norm_of_nonneg pf.le,Real.norm_of_nonneg (sq_nonneg _)] at sb
  rw [Real.rpow_natCast,Real.rpow_one,Real.norm_of_nonneg pl.le,Real.norm_of_nonneg (by positivity)] at sc
  exact ⟨u,rfl,g,by change log G ≤ G/100; linarith [Real.le_norm_self (log G)],
    by change 1000000000000000 * G^2 ≤ F; linarith,by change 100000 * F^4 ≤ L; linarith⟩

namespace Height
variable {L F G : ℝ} (u : Height L F G)
include u

theorem gp : 0 < G := by linarith [u.large]

theorem slack : 1 ≤ allowance G ∧ allowance G ≤ G-32 := by
  unfold allowance
  have h := Real.log_nonneg (by linarith [u.large] : 1 ≤ G)
  constructor <;> linarith [u.large,u.slow]

theorem gf : G ≤ F := by linarith [u.next_log,u.short,u.high]

theorem thick : 100000 * F * G ≤ L := by
  have l : F^2 ≤ F^4 := by
    exact pow_le_pow_right₀ (by linarith [u.high]) (by decide)
  nlinarith [u.fourth,mul_le_mul_of_nonneg_left u.gf u.fp.le]

theorem reserve_range :
    L/25 ≤ (reserve L F G:ℝ)*F*G ∧ (reserve L F G:ℝ)*F*G ≤ L/20 := by
  have f := u.fp
  have g := u.gp
  have a : L < ((reserve L F G:ℝ)+1)*(20*F*G) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have b : (reserve L F G:ℝ)*(20*F*G) ≤ L :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by have := u.lp; positivity))
  constructor <;> linarith [u.thick]

theorem chunk_range :
    L*(G-2) ≤ (chunk L F G:ℝ)*F*G ∧ (chunk L F G:ℝ)*F*G ≤ L*(G-1) := by
  have f := u.fp
  have g := u.gp
  have gp : 0 < G-1 := by linarith [u.large]
  have a : L*(G-1) < ((chunk L F G:ℝ)+1)*(F*G) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have b : (chunk L F G:ℝ)*(F*G) ≤ L*(G-1) :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by have := u.lp; positivity))
  constructor <;> linarith [u.thick, u.lp]

theorem stage_range :
    (stage L F G:ℝ)*F*log 2 ≤ L*(allowance G+2) ∧
    L*(allowance G+1) ≤ (stage L F G:ℝ)*F*log 2 := by
  have f := u.fp
  have p : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have g : 0 < allowance G := by linarith [u.slack.1]
  have a : L*(allowance G+2) < ((stage L F G:ℝ)+1)*(F*log 2) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have b : (stage L F G:ℝ)*(F*log 2) ≤ L*(allowance G+2) :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by have := u.lp; positivity))
  constructor <;> nlinarith [u.roomy,Real.log_two_lt_d9]

end Height

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Real
noncomputable section

namespace Height
variable {L F G : ℝ} (u : Height L F G)
include u

theorem steps_log {s : ℕ} (hs : (s-1)*chunk L F G ≤ stage L F G) :
    s * log 2 ≤ allowance G + 6 := by
  have p : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have f := u.fp
  have g := u.gp
  have q : 0 < G-2 := by linarith [u.large]
  have h : (s:ℝ)*chunk L F G ≤ (stage L F G:ℝ)+chunk L F G := by
    have t := Nat.mul_le_mul_right (chunk L F G) (show s ≤ s-1+1 by omega)
    rw [add_mul,one_mul] at t
    exact_mod_cast (show s*chunk L F G ≤ stage L F G + chunk L F G by omega)
  by_cases a : 1 ≤ (s:ℝ)
  · have t : ((s:ℝ)-1) * (G-2)*log 2 ≤ (allowance G+2)*G := by
      apply le_of_mul_le_mul_right _ u.lp
      have v := mul_le_mul_of_nonneg_left u.chunk_range.1 (by positivity : 0 ≤ ((s:ℝ)-1)*log 2)
      have w := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ F*G*log 2)
      have z := mul_le_mul_of_nonneg_right u.stage_range.1 g.le
      linarith
    apply le_of_mul_le_mul_right _ q
    nlinarith [u.slack.2,u.large,Real.log_two_lt_d9]
  · nlinarith [u.slack.1,Real.log_two_lt_d9]

theorem steps_exp {s : ℕ} (hs : (s-1)*chunk L F G ≤ stage L F G) :
    (2:ℝ)^s * (1000000 * G^2) ≤ F := by
  have f := u.fp
  have g := u.gp
  have b : (2:ℝ)^s * (2^20 * G^2) ≤ F := by
    apply (Real.log_le_log_iff (by positivity) f).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,u.next_log]
    push_cast
    have v := u.steps_log hs
    unfold allowance at v
    linarith [Real.log_two_lt_d9]
  exact le_trans (by gcongr; norm_num) b

theorem stage_cost : cost F (stage L F G) * F ≤ 2*L*G := by
  have a : 2*F + log 96 ≤ 3*F := by
    linarith [u.high,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<96)]
  have b : 3*F^2 ≤ L := by
    have h : F^2 ≤ F^4 := pow_le_pow_right₀ (by linarith [u.high]) (by decide)
    linarith [u.fourth,u.lp]
  have v := mul_le_mul_of_nonneg_left u.slack.2 u.lp.le
  have w := mul_le_mul_of_nonneg_right a u.fp.le
  unfold cost
  linarith [u.stage_range.1,u.lp,mul_pos u.lp u.gp]

theorem flexible_steps {s : ℕ} (hs : (s-1)*chunk L F G ≤ stage L F G) :
    (s : ℝ) ≤ F ∧ (2:ℝ)^s ≤ F ∧
      (2:ℝ)^s * cost F (stage L F G) ≤ (reserve L F G:ℝ)*F/40 := by
  have p := u.steps_exp hs
  have f := u.fp
  have g := u.gp
  have t : (2:ℝ)^s ≤ F := le_trans (le_mul_of_one_le_right (by positivity)
    (by nlinarith [u.large] : 1 ≤ 1000000 * G^2)) p
  refine ⟨?_,t,?_⟩
  · have i : (s:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
    exact i.trans t
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < F*G)
    have a := mul_le_mul_of_nonneg_left u.stage_cost (by positivity : 0 ≤ (2:ℝ)^s*G)
    have b := mul_le_mul_of_nonneg_left p u.lp.le
    have c := mul_le_mul_of_nonneg_right u.reserve_range.1 f.le
    linarith [mul_pos u.lp f]

end Height

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Filter Real
noncomputable section

theorem lifted_error {X k m : ℕ} {F : ℝ} (u : Altitude (log X) F)
    (hn : (X:ℝ) ≤ 8 * size X * log X)
    (hcost : (2:ℝ)^k * (levelBound F:ℝ)^6 ≤ ((2:ℝ)^m)^2) :
    (2:ℝ)^k * (sieveError X F m)^2 ≤ (blockMain X F)^2 := by
  have lp := u.lp
  have v : (2:ℝ)^m * (104 * noise X F m) ≤ blockMain X F := calc
    _ ≤ 2 * X / (log X)^2 := by
      have a := err_eq (k := m) lp
      rw [err,u.exact_log] at a
      apply (le_div_iff₀ (by positivity)).mpr
      unfold noise
      linarith [Nat.cast_nonneg (α := ℝ) X]
    _ ≤ 16 * size X / log X := by
      rw [div_le_div_iff₀ (by positivity) lp]
      linarith [mul_le_mul_of_nonneg_right hn lp.le]
    _ = 16 * size X * exp (-F) := by rw [Real.exp_neg,← u.exact_log,Real.exp_log lp,div_eq_mul_inv]
    _ ≤ _ := by
      unfold blockMain
      exact mul_le_mul (by gcongr; norm_num) (Real.exp_le_exp.mpr (by linarith [u.fp]))
        (exp_pos _).le (by positivity)
  calc
    _ = (2^k * (levelBound F:ℝ)^6) * (104 * noise X F m)^2 := by unfold sieveError; ring
    _ ≤ ((2:ℝ)^m)^2 * (104 * noise X F m)^2 :=
      mul_le_mul_of_nonneg_right hcost (sq_nonneg _)
    _ = ((2:ℝ)^m * (104 * noise X F m))^2 := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by unfold noise; positivity) v 2

theorem lifted_full : ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧
    ∀ k : ℕ, Lifted X k → gap X k = quota X := by
  filter_upwards [eventually_quota,eventually_size,altitude_eventually,auxiliary_eventually,
    expanded_full,room_eventually] with X q s u z old room
  refine ⟨q.1,?_⟩
  intro k hk
  let L := log X
  let F := log L
  let m := orderLimit L F
  have fp := u.fp
  have lp := u.lp
  have jp := u.positive
  have hl : 16 ≤ log X := by linarith [u.roomy,u.high]
  obtain ⟨hx,_,hn,_⟩ := s
  by_cases hk0 : 0 < k
  · obtain ⟨kl,limit,hcost⟩ := u.limits (k := k) hk
    obtain ⟨valid,tame,high⟩ := u.valid (by omega) kl
    obtain ⟨P,aux⟩ := z k hk0 kl
    have e : Expanded X m := u.ord.2.2.1
    obtain ⟨a,b,h⟩ := room m e
    exact full_of_auxiliary (by omega) hl hn (by omega) q.2 hk0 valid tame h aux high limit
      (lifted_error u hn hcost) u.budget
  · apply old.2 k
    rw [show k = 0 by omega,Expanded,Nat.cast_zero,zero_mul]
    exact mul_nonneg lp.le (by linarith)

theorem lifted_lower : ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∀ k : ℕ, Lifted X k →
    ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
      rawAgree R S k ∧ ∃ z ∈ cuts X, |count R z - count S z| = (quota X : ℝ) := by
  filter_upwards [eventually_quota,lifted_full] with X h t
  refine ⟨h.1,?_⟩
  intro k hk
  obtain ⟨R,hR,S,hS,eq,z,hz,e⟩ := (maximum_spec primeTable (primes X) (cuts X) k
    (m := quota X) (by change quota X ≤ size X; omega) (cuts_ne X)).1
  exact ⟨R,hR,S,hS,(raw_iff _ _ _).mpr eq,z,hz,e.trans (congrArg Nat.cast (t.2 k hk))⟩

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Real Filter
noncomputable section

namespace Height
variable {L F G : ℝ} (u : Height L F G)
include u

theorem room_bounds :
    40 ≤ (reserve L F G:ℝ) * F ∧
    (reserve L F G:ℝ) * F ≤ L/20 ∧
    ((reserve L F G:ℝ) + chunk L F G) * (F+log F+5) ≤ L ∧
    0 < chunk L F G := by
  let a := reserve L F G
  let b := chunk L F G
  have f := u.fp
  have g := u.gp
  have l := u.lp
  have a1 : L/25 ≤ (a:ℝ) * F * G := u.reserve_range.1
  have a2 : (a:ℝ) * F * G ≤ L/20 := u.reserve_range.2
  have b1 : L*(G-2) ≤ (b:ℝ)*F*G := u.chunk_range.1
  have b2 : (b:ℝ)*F*G ≤ L*(G-1) := u.chunk_range.2
  refine ⟨?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ g
    nlinarith [u.thick,u.high]
  · have c : 1 ≤ G := by linarith [u.large]
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ (a:ℝ)*F) c).trans a2
  · have s : ((a:ℝ)+b)*F ≤ L := by
      apply le_of_mul_le_mul_right _ g
      linarith
    have t : (G+5)*G ≤ F/2 := by nlinarith [u.square,u.large]
    rw [u.next_log]
    apply le_of_mul_le_mul_right _ g
    linarith [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (a:ℝ)+b)]
  · have z : 0 < (b:ℝ)*F*G := (mul_pos l (by linarith [u.large] : 0 < G-2)).trans_le b1
    change 0 < b
    by_contra! he
    rw [show b = 0 by omega,Nat.cast_zero] at z
    simp at z

theorem reserve_lower : exp (F/2) ≤ (reserve L F G:ℝ) := by
  have f := u.fp
  have g := u.gp
  have l := u.lp
  have t : 25*F*G ≤ Real.sqrt L := by
    have v : 25*F*G ≤ 25*F^2 := by nlinarith [u.gf]
    apply v.trans
    have c := Real.sq_sqrt l.le
    nlinarith [u.fourth,Real.sqrt_nonneg L,pow_nonneg f.le 4]
  have e : exp (F/2) = Real.sqrt L := by
    rw [← u.exact_log,Real.sqrt_eq_rpow,Real.rpow_def_of_pos l]
    congr 1
    ring
  rw [e]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < F * G)
  nlinarith [mul_le_mul_of_nonneg_left t (Real.sqrt_nonneg L),Real.sq_sqrt l.le,
    u.reserve_range.1]

theorem room :
    Room L F (reserve L F G) (chunk L F G) (stage L F G) := by
  obtain ⟨a,b,c,d⟩ := u.room_bounds
  refine ⟨by linarith [u.roomy,u.high],by linarith [u.high],?_,u.reserve_lower,a,b,c,d,
    fun _ s => u.flexible_steps s⟩
  have f := u.fp
  apply (Real.log_le_log_iff (by positivity) (exp_pos _)).mp
  rw [Real.log_mul (by norm_num) f.ne',Real.log_exp]
  linarith [u.short,u.high,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]

theorem limits {k : ℕ} (hk : (k:ℝ)*F*log 2 ≤ 2*L*allowance G) :
    (k:ℝ) ≤ L ∧
    (∀ j : ℕ, 2*⌈G⌉₊*j ≤ (⌈G⌉₊+1)*k → j ≤ stage L F G) ∧
    (2:ℝ)^k * (levelBound F:ℝ)^6 ≤ ((2:ℝ)^stage L F G)^2 := by
  have p : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have f := u.fp
  have g := u.gp
  have l := u.lp
  have cc : G ≤ (⌈G⌉₊:ℝ) := Nat.le_ceil _
  have hp : 0 < (⌈G⌉₊:ℝ) := g.trans_le cc
  refine ⟨?_,?_,?_⟩
  · have h : 2 * allowance G ≤ F * log 2 := by
      nlinarith [u.slack.2,u.short,u.next_log,Real.log_two_gt_d9]
    apply le_of_mul_le_mul_right _ (mul_pos f p)
    linarith [mul_le_mul_of_nonneg_left h l.le]
  · intro j hj
    have t : 2*(⌈G⌉₊:ℝ)*j ≤ ((⌈G⌉₊:ℝ)+1)*k := by exact_mod_cast hj
    apply Nat.le_floor
    apply (le_div_iff₀ (mul_pos f p)).mpr
    apply le_of_mul_le_mul_left _ hp
    have v : ((⌈G⌉₊:ℝ)+1)*allowance G ≤ (⌈G⌉₊:ℝ)*(allowance G+2) := by
      nlinarith [u.slack.2]
    linarith [mul_le_mul_of_nonneg_left v l.le,
      mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (⌈G⌉₊:ℝ)+1),
      mul_le_mul_of_nonneg_right t (mul_pos f p).le]
  · have d : 0 < levelBound F := pow_pos (cutoff_pos F) _
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_pow,Real.log_pow]
    push_cast
    apply le_of_mul_le_mul_right _ f
    linarith [u.depth_mul,u.stage_range.2]

theorem budget (n : ℕ) :
    256 * L * (((⌈G⌉₊:ℝ)+1) * (6 * (260 * (n:ℝ) * exp (-(3*F/5)))^2)) ≤ (n : ℝ)^2 := by
  have p : (256:ℝ) * ((⌈G⌉₊:ℝ)+1) * 6 * 260^2 ≤ exp (F/5) := by
    nlinarith [u.square,u.large,Nat.ceil_lt_add_one u.gp.le,Real.add_one_le_exp (F/5)]
  have e : L * (exp (-(3*F/5)))^2 = exp (-(F/5)) := by
    calc
      _ = exp F * exp (-(3*F/5)) * exp (-(3*F/5)) := by
        rw [← u.exact_log,Real.exp_log u.lp]; ring
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have v := mul_le_mul_of_nonneg_right p (exp_pos (-(F/5))).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,← e] at v
  linarith [mul_le_mul_of_nonneg_right v (sq_nonneg (n : ℝ))]

end Height

theorem flexible_full : ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧
    ∀ k : ℕ, Flexible X k → gap X k = quota X := by
  filter_upwards [eventually_quota,eventually_size,height_eventually,auxiliary_eventually,
    expanded_full] with X q s u z old
  refine ⟨q.1,?_⟩
  intro k hk
  have hl : 16 ≤ log X := by linarith [u.roomy,u.high]
  obtain ⟨hx,_,hn,_⟩ := s
  by_cases hk0 : 0 < k
  · obtain ⟨kl,limit,hcost⟩ := u.limits (k := k) hk
    obtain ⟨valid,tame,high⟩ := u.valid (by omega) kl
    obtain ⟨P,aux⟩ := z k hk0 kl
    exact full_of_auxiliary (by omega) hl hn (by omega) q.2 hk0 valid tame u.room aux high limit
      (lifted_error u.toAltitude hn hcost) (u.budget (size X))
  · apply old.2 k
    rw [show k = 0 by omega,Expanded,Nat.cast_zero,zero_mul]
    exact mul_nonneg u.lp.le u.gp.le

theorem flexible_lower : ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∀ k : ℕ, Flexible X k →
    ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
      rawAgree R S k ∧ ∃ z ∈ cuts X, |count R z - count S z| = (quota X : ℝ) := by
  filter_upwards [eventually_quota,flexible_full] with X h t
  refine ⟨h.1,?_⟩
  intro k hk
  obtain ⟨R,hR,S,hS,eq,z,hz,e⟩ := (maximum_spec primeTable (primes X) (cuts X) k
    (m := quota X) (by change quota X ≤ size X; omega) (cuts_ne X)).1
  exact ⟨R,hR,S,hS,(raw_iff _ _ _).mpr eq,z,hz,e.trans (congrArg Nat.cast (t.2 k hk))⟩

theorem allowance_eventually {c : ℝ} (hc : c < 2 / log 2) :
    ∀ᶠ G : ℝ in atTop, c * G * log 2 ≤ 2 * allowance G := by
  have p : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have d := (lt_div_iff₀ p).mp hc
  have a := Real.isLittleO_log_id_atTop.bound (by linarith : 0 < (2-c*log 2)/8)
  have t : Tendsto (fun G : ℝ => (2-c*log 2)*G) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith)
  filter_upwards [a,eventually_ge_atTop 1,t.eventually (eventually_ge_atTop 128)] with G h u v
  simp only [id_eq,Real.norm_of_nonneg (Real.log_nonneg u),Real.norm_of_nonneg
    (show 0 ≤ G by linarith)] at h
  change 128 ≤ (2-c*log 2)*G at v
  unfold allowance
  linarith

theorem scaled_lower {c : ℝ} (hc : c < 2 / log 2) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧
      ∀ k : ℕ, k * log (log X) ≤ c * log X * log (log (log X)) →
        ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
          rawAgree R S k ∧ ∃ z ∈ cuts X, |count R z - count S z| = (quota X : ℝ) := by
  have t : Tendsto (fun X : ℕ => log (log (log X))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [flexible_lower,t.eventually (allowance_eventually hc)] with X h v
  refine ⟨h.1,?_⟩
  intro k hk
  apply h.2 k
  unfold Flexible
  have a := mul_le_mul_of_nonneg_left v (Real.log_natCast_nonneg X)
  have b := mul_le_mul_of_nonneg_right hk (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  linarith

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset Real Filter
open scoped symmDiff
noncomputable section

theorem delta_estimate {X a b m : ℕ} {F V : ℝ} {T U W : Finset ℕ}
    (h : Schedule (log X) F a b m V) (ht : Tame F T) (hx : 0 < X)
    (s : U ⊆ T) (t : W ⊆ T) (limit : U.card + W.card ≤ m) :
    |∑ x ∈ range X, signal (shifted 0) (U ∆ W) x| ≤
      X * inverseProduct (U ∆ W) + 50 * (exp (-V) * X) := by
  have d := symmDiff_subset_union (s := U) (t := W)
  have sub := d.trans (union_subset s t)
  have l := (card_le_card d).trans ((card_union_le U W).trans limit)
  have p := prefix_approx h (ht.subset sub) hx l 0 (show X ≤ 2*X by omega)
  have e : inverseProduct (U ∆ W) = (PF.modP (U ∆ W) : ℝ)⁻¹ := by
    rw [inverseProduct,prod_inv_distrib,PF.modP,Nat.cast_prod]
  rw [e,← div_eq_mul_inv]
  have g := abs_sub_abs_le_abs_sub (∑ x ∈ range X, signal (shifted 0) (U ∆ W) x)
    ((X:ℝ) / PF.modP (U ∆ W))
  rw [abs_of_nonneg (by positivity : 0 ≤ (X:ℝ) / PF.modP (U ∆ W))] at g
  linarith

theorem single_pattern {X a b m h r : ℕ} {F V : ℝ} {T A : Finset ℕ}
    (u : Schedule (log X) F a b m V) (ht : Tame F T) (hx : 0 < X)
    (large : ∀ p ∈ T, T.card ≤ p) (hp : 0 < h) (hr : 0 < r)
    (hk : 2*h*r ≤ T.card) (hm : 2*r ≤ m) (budget : 50 * (h:ℝ)^r ≤ exp V)
    (ha : A ⊆ range X)
    (same : ∀ x ∈ A, ∀ y ∈ A, label (shifted 0) T x = label (shifted 0) T y) :
    (A.card:ℝ) * (h:ℝ)^r ≤ 4 * X := by
  rcases A.eq_empty_or_nonempty with e|⟨y,hy⟩
  · simp [e]
  obtain ⟨H,c,sub⟩ := amp_family hp hr hk
  have e : (H.card:ℝ) * (50 * (exp (-V) * X)) ≤ X := by
    rw [c,Nat.cast_pow,Real.exp_neg]
    have v := (mul_inv_le_iff₀ (Real.exp_pos V)).mpr (show 50 * (h:ℝ)^r ≤ 1 * exp V by
      simpa using budget)
    linarith [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) X)]
  have v := amplifier_bound (shifted_binary 0 T) (fun U hu => (sub U hu).1)
    large (by rw [c]; positivity) ha (fun x z => same x z y hy) e
    (fun U hu W hw => delta_estimate u ht hx (sub U hu).1 (sub W hw).1
      (by rw [(sub U hu).2,(sub W hw).2]; omega))
  rw [c,Nat.cast_pow] at v
  exact v

theorem few_patterns {X a b m h r k : ℕ} {F V : ℝ} {T A : Finset ℕ}
    (u : Schedule (log X) F a b m V) (ht : Tame F T) (hx : 0 < X)
    (large : ∀ p ∈ T, T.card ≤ p) (hp : 0 < h) (hr : 0 < r)
    (hk : 2*h*r ≤ T.card) (hm : 2*r ≤ m) (budget : 50 * (h:ℝ)^r ≤ exp V)
    (ha : A ⊆ range X) (sub : T ⊆ testPrimes k 8) (same : SameColumn k A) :
    (A.card:ℝ) * (h:ℝ)^r ≤ 16 * X := by
  have e : A.card = ∑ t ∈ range 4, (A.filter fun x => x % 4 = t).card :=
    card_eq_sum_card_fiberwise (f := fun x => x % 4)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [e,Nat.cast_sum,sum_mul]
  apply le_trans (b := ∑ _t ∈ range 4, (4:ℝ) * X)
  · refine sum_le_sum fun t _ => single_pattern u ht hx large hp hr hk hm budget
      ((filter_subset _ _).trans ha) ?_
    intro x hx y hy
    obtain ⟨i,a⟩ := mem_filter.mp hx
    obtain ⟨j,b⟩ := mem_filter.mp hy
    exact symbol_label sub (same.1 x i) (same.1 y j) (a.trans b.symm) (same.2 x i y j)
  · rw [sum_const,card_range,nsmul_eq_mul]
    norm_num
    linarith

def late (j : ℕ) := (Ico j (2*j)).image primeCol

theorem late_spec {j k : ℕ} (hj : 3 ≤ j) (hk : 2*j ≤ k) :
    (late j).card = j ∧ late j ⊆ testPrimes k 8 ∧ ∀ p ∈ late j, (late j).card ≤ p := by
  have e : (late j).card = j := by
    rw [late,card_image_of_injective _ (show Function.Injective primeCol from
      Nat.nth_injective Nat.infinite_setOfPred_prime),
      Nat.card_Ico]
    omega
  have big (i : ℕ) (hi : i ∈ Ico j (2*j)) : j ≤ primeCol i :=
    (mem_Ico.mp hi).1.trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le i)
  refine ⟨e,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have g := big i hi
    have d : ¬primeCol i ∣ 8 := by
      intro hd
      have dv := (show (primeCol i).Prime from Nat.prime_nth_prime _).dvd_of_dvd_pow
        (n := 3) (show primeCol i ∣ 2^3 from hd)
      have l := Nat.le_of_dvd (by decide : 0 < 2) dv
      omega
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr ((mem_Ico.mp hi).2.trans_le hk),rfl⟩,d⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    rw [e]
    exact big i hi

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Real Filter
noncomputable section

def headroom (G : ℝ) := G - 3 * log G - 40
def degree (L F G : ℝ) := ⌊L * headroom G / (2 * F * log 2)⌋₊
def fan (F G : ℝ) := ⌊F / (100*G)⌋₊
def breadth (L : ℝ) := ⌊L / 8⌋₊
def precision (L F G : ℝ) := 2 * L * G^2 / F
def profit (L F G : ℝ) := L * (headroom G - 1)^2 / (2 * F * log 2)

namespace Height
variable {L F G : ℝ} (u : Height L F G)
include u

theorem headroom_range : 2 ≤ headroom G ∧ headroom G ≤ G - 40 := by
  unfold headroom
  have h := Real.log_nonneg (by linarith [u.large] : 1 ≤ G)
  constructor <;> linarith [u.slow,u.large]

theorem degree_range :
    L * (headroom G - 1) ≤ (degree L F G:ℝ) * (2 * F * log 2) ∧
    (degree L F G:ℝ) * (2 * F * log 2) ≤ L * headroom G := by
  have l := u.lp
  have f := u.fp
  have h : 0 < headroom G := by linarith [u.headroom_range.1]
  have p : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have v : L * headroom G < ((degree L F G:ℝ)+1) * (2 * F * log 2) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  exact ⟨by nlinarith [u.roomy,Real.log_two_lt_d9],
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))⟩

theorem degree_pos : 0 < degree L F G := by
  have e := (mul_pos u.lp (by linarith [u.headroom_range.1] : 0 < headroom G-1)).trans_le
    u.degree_range.1
  by_contra! g
  rw [show degree L F G = 0 by omega,Nat.cast_zero,zero_mul] at e
  exact lt_irrefl _ e

theorem degree_size : (degree L F G:ℝ)*F ≤ L * G := by
  have v : 1 ≤ 2 * log 2 := by linarith [Real.log_two_gt_d9]
  have f := u.fp
  have h := le_mul_of_one_le_right (by positivity : 0 ≤ (degree L F G:ℝ) * F) v
  linarith [u.degree_range.2,mul_le_mul_of_nonneg_left u.headroom_range.2 u.lp.le,u.lp]

theorem fan_range : F ≤ (fan F G:ℝ) * (200 * G) ∧ (fan F G:ℝ) * (100 * G) ≤ F := by
  have g := u.gp
  have f := u.fp
  have v : F < ((fan F G:ℝ)+1) * (100 * G) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  exact ⟨by nlinarith [u.large,u.square],
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (div_nonneg f.le (by positivity)))⟩

theorem fan_pos : 0 < fan F G := by
  have e := u.fp.trans_le u.fan_range.1
  by_contra! g
  rw [show fan F G = 0 by omega,Nat.cast_zero,zero_mul] at e
  exact lt_irrefl _ e

theorem fan_log : headroom G - 1 ≤ log (fan F G) ∧ log (fan F G) ≤ G := by
  have h : (0:ℝ) < fan F G := by exact_mod_cast u.fan_pos
  have g := u.gp
  have v := Real.log_le_log u.fp u.fan_range.1
  rw [Real.log_mul h.ne' (by positivity),Real.log_mul (by norm_num) g.ne',u.next_log] at v
  have q := Real.log_le_log (by norm_num : (0:ℝ)<200) (show (200:ℝ) ≤ 2^8 by norm_num)
  rw [Real.log_pow] at q
  push_cast at q
  constructor
  · unfold headroom
    linarith [Real.log_two_lt_d9, Real.log_nonneg (by linarith [u.large] : 1 ≤ G)]
  · apply le_trans _ u.next_log.le
    apply Real.log_le_log h
    nlinarith [u.fan_range.2,u.large]

theorem breadth_range :
    L / 10 ≤ (breadth L:ℝ) ∧ (breadth L:ℝ)*8 ≤ L := by
  have t : L/8 < (breadth L:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨by linarith [u.roomy,u.high], (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mp
    (Nat.floor_le (by have := u.lp; positivity))⟩

theorem amp_space : 3 ≤ breadth L ∧ 2 * fan F G * degree L F G ≤ breadth L := by
  have h : (3:ℝ) ≤ breadth L := by linarith [u.breadth_range.1,u.roomy,u.high]
  refine ⟨by exact_mod_cast h,?_⟩
  have v := mul_le_mul_of_nonneg_left u.degree_size (Nat.cast_nonneg (α := ℝ) (fan F G))
  have t := mul_le_mul_of_nonneg_left u.fan_range.2 u.lp.le
  have s : (2:ℝ) * fan F G * degree L F G ≤ breadth L := by
    apply le_of_mul_le_mul_right _ u.fp
    linarith [mul_le_mul_of_nonneg_right u.breadth_range.1 u.fp.le, mul_pos u.lp u.fp]
  exact_mod_cast s

end Height
end
end GoldbachResearchTail.PF06
