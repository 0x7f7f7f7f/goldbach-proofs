import Conjectures.TriangleLogSaving.Pf06Wide.Part11
import Conjectures.TriangleLogSaving.Pf06Wide.Part04
import Mathlib.NumberTheory.LSeries.WeakPNT

namespace GoldbachResearchWide.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

structure Plan (δ κ : ℝ) where
  a : ℕ
  J : ℕ
  d : ℝ
  q : ℝ
  α : ℝ
  size : a+J ≤ a^2
  many : 0 < J
  level : 0 < d
  ratio : 0 < q
  slack : α < 1
  density : q*d/J < δ*d^2
  budget : q*d/J*((a+J:ℕ):ℝ)^2 < 2*κ

theorem choose_grid {b m : ℝ} (p : 0 < b) (u : b < m) :
    ∃ a J : ℕ, a+J ≤ a^2 ∧ 0 < J ∧ b*((a+J:ℕ):ℝ) < m*J := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b/(m-b))
  have v := sub_pos.mpr u
  have e : 0 < n := by exact_mod_cast ((div_pos p v).trans hn : (0:ℝ) < n)
  refine ⟨n+1,(n+1)*n,by nlinarith,by positivity,?_⟩
  push_cast
  linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ v).mp hn)
    (show 0 < (n:ℝ)+1 by positivity)]

theorem plan_rate {δ κ c : ℝ} (hδ : 0 < δ)
    (hk : exp (2*c-2)/(2*δ) < κ) :
    ∃ P : Plan δ κ, c < log (P.q * exp P.α) := by
  let m := √(2*δ*κ)
  have p : 0 < κ := lt_trans (by positivity) hk
  have v : exp (c-1) < m := by
    apply (Real.lt_sqrt (exp_pos _).le).mpr
    rw [sq,← exp_add,show c-1 + (c-1) = 2*c-2 by ring]
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*δ)).mp hk]
  obtain ⟨b,w,t⟩ := exists_between v
  obtain ⟨q,r,s⟩ := exists_between w
  have u := (exp_pos _).trans r
  have z := u.trans s
  obtain ⟨a,J,f,g,i⟩ := choose_grid z t
  let d := b/((J:ℝ)*δ)
  have j : 0 < (J:ℝ) := by exact_mod_cast g
  have dp : 0 < d := by unfold d; positivity
  have e : c-log q < 1 := by
    have x := log_lt_log (exp_pos _) r
    rw [log_exp] at x
    linarith
  obtain ⟨α,lo,hi⟩ := exists_between e
  have gain : c < log (q * exp α) := by
    rw [log_mul u.ne' (exp_pos _).ne',log_exp]
    linarith
  refine ⟨⟨a,J,d,q,α,f,g,dp,u,hi,?_,?_⟩,gain⟩
  · apply lt_of_lt_of_eq (b := b*d/J)
    · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right s dp) j
    · unfold d
      field_simp
  · let blockIndex := ((a+J:ℕ):ℝ)
    have y : q*b*blockIndex^2 < 2*κ*((J:ℝ)^2*δ) := calc
      _ ≤ (b*blockIndex)^2 := by
        rw [mul_pow,sq b]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s.le z.le) (sq_nonneg _)
      _ < (m*J)^2 := pow_lt_pow_left₀ i (by positivity) (by decide)
      _ = _ := by rw [mul_pow,show m^2 = 2*δ*κ from Real.sq_sqrt (by positivity)];ring
    change q*d/J*blockIndex^2 < _
    rw [show q*d/J*blockIndex^2 = q*b*blockIndex^2 / ((J:ℝ)^2*δ) by unfold d; field_simp]
    exact (div_lt_iff₀ (by positivity)).mpr y

theorem plan_exists {δ κ : ℝ} (hδ : 0 < δ) (hk : exp (-2)/(2*δ) < κ) :
    ∃ P : Plan δ κ, 0 < log (P.q * exp P.α) :=
  plan_rate hδ (c := 0) (by simpa using hk)

variable {δ κ : ℝ}

theorem Plan.upper (P : Plan δ κ) : 0 < P.a+P.J :=
  (Nat.zero_le _).trans_lt (Nat.lt_add_of_pos_right P.many)

theorem Plan.enough (P : Plan δ κ) (e : Density δ) :
    ∀ᶠ X : ℕ in atTop, Enough P.a (height P.d X) (length P.a P.J P.d P.q X) P.J := by
  have v := (length_ratio P.a P.many P.level P.ratio).mul (max_log P.level P.upper)
  rw [mul_one] at v
  have w := ((height_ratio P.level).pow 2).const_mul δ
  obtain ⟨y,hy⟩ := eventually_atTop.1 e
  filter_upwards [good_logs,(height_top P.level).eventually (eventually_ge_atTop (max 2 y)),
    v.eventually_lt w P.density] with X h u z
  refine enough_of_prime P.size (le_trans (le_max_left _ _) u) ?_
    (fun t ht => hy t ((le_max_right _ _).trans (u.trans ht)))
  have f := h.2.2
  have l := h.2.1
  field_simp at z
  exact z.le.trans_eq (mul_comm _ _)

theorem Plan.columns (P : Plan δ κ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, κ*(L X)^2 ≤ k*F X →
      offset P.a (length P.a P.J P.d P.q X) P.J ≤ k := by
  have w := (length_ratio P.a P.many P.level P.ratio).mul_const (((P.a+P.J:ℕ):ℝ)^2)
  filter_upwards [good_logs,w.eventually (gt_mem_nhds P.budget)] with X h t
  intro k hk
  have l := h.2.1
  have f := h.2.2
  let u := length P.a P.J P.d P.q X
  have b : 2*(offset P.a u P.J:ℝ) ≤ ((P.a+P.J:ℕ):ℝ)^2 * u := by
    exact_mod_cast offset_le P.size u
  change (u:ℝ)*F X/L X^2 * ((P.a+P.J:ℕ):ℝ)^2 < _ at t
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at t
  have c : (offset P.a u P.J:ℝ)* F X ≤ k*F X := by
    linarith only [mul_le_mul_of_nonneg_right b f.le,hk,t]
  exact_mod_cast le_of_mul_le_mul_right c f

theorem Plan.within (P : Plan δ κ) :
    ∀ᶠ X : ℕ in atTop, ((P.a+P.J)*height P.d X)^2 ≤ X := by
  have v := (max_log P.level P.upper).mul F_small
  rw [mul_zero] at v
  filter_upwards [good_logs,(height_top P.level).eventually (eventually_ge_atTop 1),
    v.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with X h m z
  have p := P.upper
  have u := h.2.1
  have f := h.2.2
  have q : 0 < X := by linarith [h.1]
  have w : 0 < height P.d X := m
  rw [div_mul_div_cancel₀ f.ne',div_lt_iff₀ u] at z
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_mul,← log_le_log_iff (by positivity) (by positivity),
    log_pow,Nat.cast_ofNat]
  exact le_of_lt (by change _ < L X; linarith)

theorem order_bounds (a : ℕ) {J : ℕ} {d : ℝ} (hj : 0 < J) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, span a J d X ^ order a J d X ≤ X ∧
      L X ≤ ((order a J d X:ℝ)+1) * log (span a J d X) := by
  filter_upwards [good_logs,span_pos a hj hd] with X h v
  have p := h.2.1
  have q : 0 < X := by linarith [h.1]
  have u := v.2
  refine ⟨?_,((div_lt_iff₀ u).mp (Nat.lt_floor_add_one _)).le⟩
  have y := (le_div_iff₀ u).mp (Nat.floor_le (div_nonneg p.le u.le))
  have s := zero_lt_one.trans v.1
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,← log_le_log_iff (by positivity) (by positivity),log_pow]
  exact y

end
end GoldbachResearchWide.PF06.Strata

namespace GoldbachResearchWide.PF06
open Finset Filter
noncomputable section

theorem radix_bounds {X Z : ℕ} (hp : 1 < Z) (hx : 0 < X) (hu : 2*Z^3 ≤ X) :
    let r := Nat.log Z X + 1
    4 ≤ r ∧ X < Z^r ∧ Z^r ≤ X*Z ∧ 2*(Z^3)^r ≤ X^4 ∧
    (Real.log X ≤ r * Real.log Z ∧ (r : ℝ) * Real.log Z ≤ 4/3 * Real.log X) := by
  let r := Nat.log Z X + 1
  have low : X < Z^r := Nat.lt_pow_succ_log_self hp _
  have up : Z^r ≤ X*Z := by
    rw [show r = Nat.log Z X + 1 from rfl, pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hx.ne')
  have l : 4 ≤ r := by
    by_contra! h
    have t := Nat.pow_le_pow_right (show 0 < Z by omega) (show r ≤ 3 by omega)
    omega
  have top : 2*(Z^3)^r ≤ X^4 := calc
    _ = 2*(Z^r)^3 := by rw [← pow_mul,mul_comm 3, pow_mul]
    _ ≤ 2*(X*Z)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ = (2*Z^3)*X^3 := by ring
    _ ≤ X*X^3 := Nat.mul_le_mul_right _ hu
    _ = _ := by ring
  have l' : (X : ℝ) < (Z : ℝ)^r := by exact_mod_cast low
  have u' : (Z : ℝ)^r ≤ (X : ℝ)*Z := by exact_mod_cast up
  have v' : (Z : ℝ)^3 ≤ X := by exact_mod_cast (show Z^3 ≤ X by omega)
  have zp : 0 < Z := by omega
  have a := Real.log_lt_log (by positivity) l'
  have b := Real.log_le_log (by positivity) u'
  have c := Real.log_le_log (by positivity) v'
  rw [Real.log_pow] at a
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)] at b
  rw [Real.log_pow] at c
  norm_num at c
  exact ⟨l,low,up,top,a.le,by linarith⟩

theorem many_columns {X Z r : ℕ} (hz : 2 ≤ Z) (hs : 32 * Real.log X ≤ (Z : ℝ))
    (hr : (r : ℝ) * Real.log Z ≤ 4/3 * Real.log X) :
    4*Z^2*r ≤ (Z^3).primeCounting := by
  have y : 7 ≤ Z^3 := by
    have t := Nat.pow_le_pow_left hz 3
    omega
  have p : 0 < Real.log (Z^3 : ℕ) := Real.log_pos (by exact_mod_cast (show 1 < Z^3 by omega))
  have t := (Chebyshev.psi_ge_of_seven_le y).trans (Chebyshev.psi_le_primeCounting_mul_log _)
  have v : ((4*Z^2*r : ℕ) : ℝ) * Real.log (Z^3 : ℕ) ≤ ((Z^3 : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
    norm_num
    have u : 12 * r * Real.log Z ≤ (Z : ℝ) * Real.log 2 := by
      nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) Z]
    nlinarith [mul_le_mul_of_nonneg_left u (sq_nonneg (Z : ℝ))]
  exact_mod_cast le_of_mul_le_mul_right (v.trans t) p

theorem radix_sieve {X Z k : ℕ} (hx : 2 ≤ X) (hz : 2 ≤ Z) (hev : 2 ∣ Z)
    (hs : 32 * Real.log X ≤ (Z : ℝ)) (hu : 2*Z^3 ≤ X)
    (hk : 4*Z^2*(Nat.log Z X + 1) ≤ k) :
    capacity X k * 2^(Nat.log Z X + 1) ≤ 4*X*Z := by
  let r := Nat.log Z X + 1
  obtain ⟨hr,low,up,top,_,e⟩ := radix_bounds hz (show 0 < X by omega) hu
  change 4*Z^2*r ≤ k at hk
  let h := 2*Z^2
  let b := Z/2
  have ev : 2*b = Z := Nat.mul_div_cancel' hev
  have f : h*b = Z^3 := by
    unfold h
    calc
      _ = Z^2*(2*b) := by ring
      _ = _ := by rw [ev]; ring
  have g : 2*h*r = 4*Z^2*r := by unfold h; ring
  have vol : 16*X^2 ≤ h^r := calc
    _ ≤ 2^r*(Z^r)^2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hr) (Nat.pow_le_pow_left low.le _)
    _ = h^r := by unfold h; rw [mul_pow,← pow_mul,mul_comm r,pow_mul]
  have a : capacity X k ≤ 4*b^r :=
    capacity_products hx (by unfold h; positivity) (by unfold b; omega) (by omega)
      (g.le.trans hk) (by rw [g,f]; exact many_columns hz hs e)
      (by rw [f]; omega) (by rw [f]; exact top) vol
  apply (Nat.mul_le_mul_right (2^r) a).trans
  rw [mul_assoc,← mul_pow,mul_comm b,ev, mul_assoc 4 X]
  exact Nat.mul_le_mul_left _ up

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset Filter
noncomputable section

def radix (X : ℕ) := 32 * ⌈Real.log X⌉₊

theorem radix_size {X : ℕ} (hl : 2 ≤ Real.log X) :
    2 ≤ radix X ∧ 2 ∣ radix X ∧ 32 * Real.log X ≤ (radix X : ℝ) ∧
      (radix X : ℝ) ≤ 64 * Real.log X := by
  have a := Nat.le_ceil (Real.log X)
  have b := Nat.ceil_lt_add_one (show 0 ≤ Real.log X by linarith)
  have c : 2 ≤ ⌈Real.log X⌉₊ := by
    exact_mod_cast (show (2 : ℝ) ≤ ⌈Real.log X⌉₊ by linarith)
  unfold radix
  push_cast
  exact ⟨by omega, by omega, by linarith, by linarith⟩

theorem radix_log_sq (A : ℕ) : ∀ᶠ X : ℕ in atTop,
    (A : ℝ) * (Real.log (radix X))^2 ≤ Real.log X * Real.log 2 := by
  let f (X : ℕ) := 64 * Real.log X
  have tf : Tendsto f atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  let c := 16 * ((A : ℝ)+1)
  have pc : 0 < c := by unfold c; positivity
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).bound
    (show 0 < 1/c by positivity)
  filter_upwards [eventually_size, tf.eventually small] with X h hs
  have hl := h.2.1
  obtain ⟨hz,_,_,hu⟩ := radix_size hl
  have zp : 0 < (radix X : ℝ) := by exact_mod_cast (show 0 < radix X by omega)
  have u := Real.log_le_log zp hu
  change ‖Real.log (f X)‖ ≤ 1/c * ‖(f X)^(1/2 : ℝ)‖ at hs
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div,
    inv_mul_eq_div] at hs
  have v : Real.log (radix X) * c ≤ Real.sqrt (f X) :=
    (le_div_iff₀ pc).mp ((u.trans (Real.le_norm_self _)).trans hs)
  have w := pow_le_pow_left₀ (mul_nonneg (Real.log_natCast_nonneg _) pc.le) v 2
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ f X by unfold f; linarith)] at w
  have coef : (A : ℝ) * 128 ≤ c^2 := by unfold c; nlinarith
  unfold f at w
  nlinarith [mul_le_mul_of_nonneg_right coef (sq_nonneg (Real.log (radix X))),
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show 0 ≤ Real.log X by linarith)]

theorem radix_fits : ∀ᶠ X : ℕ in atTop, 2 * (radix X)^3 ≤ X := by
  filter_upwards [eventually_size,radix_log_sq 4] with X h hs
  have hl := h.2.1
  obtain ⟨hz,_,hlz,_⟩ := radix_size hl
  have zp : 0 < (radix X : ℝ) := by linarith
  have lz : 1 ≤ Real.log (radix X) := by
    have a := Real.log_le_log (by norm_num : (0 : ℝ) < 2^2)
      (show (2 : ℝ)^2 ≤ radix X by linarith)
    rw [Real.log_pow] at a
    norm_num at a
    linarith [Real.log_two_gt_d9]
  have e : (radix X : ℝ)^4 ≤ X := by
    apply (Real.log_le_log_iff (by positivity) (by have := h.1; positivity)).mp
    rw [Real.log_pow]
    norm_num at hs ⊢
    nlinarith [Real.log_two_lt_d9]
  have e' : (radix X)^4 ≤ X := by exact_mod_cast e
  rw [show 4 = 3+1 by rfl, pow_succ'] at e'
  exact (Nat.mul_le_mul_right _ hz).trans e'

def Wide (X k : ℕ) : Prop :=
  32768 * (Real.log X)^3 ≤ k * Real.log (Real.log X)

theorem wide_enough {X k : ℕ} (hx : 0 < X) (hl : 2 ≤ Real.log X)
    (hu : 2*(radix X)^3 ≤ X) (hw : Wide X k) :
    4*(radix X)^2*(Nat.log (radix X) X + 1) ≤ k := by
  let Z := radix X
  let r := Nat.log Z X + 1
  have lp : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
  obtain ⟨hz,_,a,b⟩ := radix_size hl
  have h1 : (r : ℝ) * Real.log (Real.log X) ≤ 2 * Real.log X := by
    have v := Real.log_le_log (show 0 < Real.log X by linarith)
      (show Real.log X ≤ (Z : ℝ) by unfold Z; linarith)
    have s : (r : ℝ) * Real.log Z ≤ 4/3 * Real.log X :=
      (radix_bounds hz hx hu).2.2.2.2.2
    exact (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg r)).trans (s.trans (by linarith))
  have t : ((4*Z^2*r : ℕ) : ℝ) * Real.log (Real.log X) ≤ 32768 * (Real.log X)^3 := calc
    _ = 4 * (Z : ℝ)^2 * ((r : ℝ) * Real.log (Real.log X)) := by push_cast; ring
    _ ≤ 4 * (64*Real.log X)^2 * (2*Real.log X) := by
      have hp := Real.log_natCast_nonneg X
      gcongr
    _ = _ := by ring
  exact_mod_cast le_of_mul_le_mul_right (t.trans hw) lp

theorem eventually_radix_bound : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Wide X k →
    capacity X k * 2^(Nat.log (radix X) X + 1) ≤ 4*X*radix X := by
  filter_upwards [eventually_size,radix_fits] with X h hu
  obtain ⟨hx,hl,_⟩ := h
  obtain ⟨hz,e,a,_⟩ := radix_size hl
  exact fun _ hw => radix_sieve (by omega) hz e a hu (wide_enough (by omega) hl hu hw)

theorem radix_power (A : ℕ) : ∀ᶠ X : ℕ in atTop,
    (radix X)^A ≤ 2^(Nat.log (radix X) X + 1) := by
  filter_upwards [eventually_size,radix_fits,radix_log_sq A] with X h hu hs
  obtain ⟨hx,hl,_⟩ := h
  have hz := (radix_size hl).1
  let r := Nat.log (radix X) X + 1
  have t : Real.log X ≤ (r : ℝ) * Real.log (radix X) :=
    (radix_bounds hz (show 0 < X by omega) hu).2.2.2.2.1
  have e : (radix X : ℝ)^A ≤ (2 : ℝ)^r := by
    have lz : 0 < Real.log (radix X) := Real.log_pos (by exact_mod_cast hz)
    have zp : 0 < radix X := by omega
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    apply le_of_mul_le_mul_right _ lz
    linarith [mul_le_mul_of_nonneg_right t (Real.log_pos (by norm_num : (1 : ℝ)<2)).le]
  exact_mod_cast e

theorem eventually_log_saving (A : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Wide X k →
    (capacity X k : ℝ) * (Real.log X)^A ≤ 4*X := by
  filter_upwards [eventually_size,eventually_radix_bound,radix_power (A+1)] with X h u s
  intro k hk
  obtain ⟨hz,_,e,_⟩ := radix_size h.2.1
  have a := (Nat.mul_le_mul_left (capacity X k) s).trans (u k hk)
  rw [pow_succ,← mul_assoc] at a
  have t : (capacity X k : ℝ) * (radix X : ℝ)^A ≤ 4*X := by
    exact_mod_cast Nat.le_of_mul_le_mul_right a (by omega)
  refine le_trans ?_ t
  have g := Real.log_natCast_nonneg X
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g (by linarith) _) (Nat.cast_nonneg _)

theorem eventually_quota_lower : ∀ᶠ X : ℕ in atTop,
    (X : ℝ) ≤ 16 * (quota X : ℝ) * (Real.log X)^2 := by
  filter_upwards [eventually_size,eventually_quota] with X h t
  obtain ⟨_,hl,hn,_⟩ := h
  have lp : 0 < Real.log X := by linarith
  have p : (1 : ℝ) ≤ quota X := by exact_mod_cast t.1
  have u : (size X : ℝ) / Real.log X < (quota X : ℝ) + 1 := Nat.lt_floor_add_one _
  have v := (div_lt_iff₀ lp).mp (u.trans_le (by linarith : (quota X : ℝ)+1 ≤ 2*quota X))
  nlinarith [mul_lt_mul_of_pos_right v lp]

theorem wide_upper_weighted (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Wide X k →
      (capacity X k : ℝ) * (Real.log X)^A < ε * quota X := by
  have grow : Tendsto (fun X : ℕ => ε * Real.log X) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop he
  filter_upwards [eventually_size,eventually_quota,eventually_quota_lower,
    eventually_log_saving (A+3),grow.eventually (eventually_gt_atTop 64)] with X h t q u r
  intro k hk
  have lp : 0 < Real.log X := by linarith [h.2.1]
  have mp : 0 < (quota X : ℝ) := by exact_mod_cast t.1
  have v := u k hk
  rw [pow_add] at v
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (Real.log X)^3)
  have g := mul_lt_mul_of_pos_right r (mul_pos mp (pow_pos lp 2))
  linarith

theorem wide_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∀ k : ℕ, Wide X k →
      ∀ R ∈ (primes X).powersetCard (quota X), ∀ S ∈ (primes X).powersetCard (quota X),
        rawAgree R S k → ∀ z ∈ cuts X, |count R z - count S z| < ε * quota X := by
  filter_upwards [eventually_quota,wide_upper_weighted 0 he] with X h u
  refine ⟨h.1,?_⟩
  intro k hk R hR S hS hag z hz
  have a := u k hk
  rw [pow_zero,mul_one] at a
  have v : gap X k ≤ capacity X k := by rw [gap_eq h.2]; exact min_le_right _ _
  exact lt_of_le_of_lt (gap_le hR hS ((raw_iff _ _ _).mp hag) hz)
    (lt_of_le_of_lt (Nat.cast_le.mpr v) a)

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

variable {δ κ c : ℝ}

theorem Plan.rate_limit (P : Plan δ κ) :
    Tendsto (fun X => (((order P.a P.J P.d X:ℝ)*P.J)*log (P.q*exp P.α) -
      log (span P.a P.J P.d X)) * F X / L X) atTop (𝓝 (log (P.q*exp P.α))) := by
  have e := ((order_ratio P.a P.many P.level).mul_const (P.J:ℝ)).mul_const (log (P.q*exp P.α))
  have v := (span_ratio P.a P.J P.level).mul F_square_small
  have w := e.sub v
  have j : (0:ℝ) < P.J := by exact_mod_cast P.many
  rw [one_div,inv_mul_cancel₀ j.ne',one_mul,mul_zero,sub_zero] at w
  refine w.congr' ?_
  filter_upwards [good_logs] with X h
  have l := h.2.1
  have f := h.2.2
  field_simp

theorem Plan.volume (P : Plan δ κ) (hc : c < log (P.q*exp P.α)) :
    ∀ᶠ X : ℕ in atTop, X * exp (c*L X/F X) ≤
      (span P.a P.J P.d X:ℝ)^order P.a P.J P.d X *
        (P.q*exp P.α)^(order P.a P.J P.d X * P.J) := by
  filter_upwards [P.rate_limit.eventually (lt_mem_nhds hc),order_bounds P.a P.many P.level,
    good_logs,span_pos P.a P.many P.level] with X h u w s
  have z : 0 < X := by linarith [w.1]
  have v := zero_lt_one.trans s.1
  have p := P.ratio
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_mul,show log X = L X from rfl]
  rw [lt_div_iff₀ w.2.1] at h
  rw [← div_lt_iff₀ w.2.2] at h
  linarith only [h,u.2]

def Eligible (κ : ℝ) (X k : ℕ) : Prop := κ*(log X)^2 ≤ k*log (log X)

theorem rate_of_plan (hp : Gaussian.Reciprocity) (e : Density δ)
    (P : Plan δ κ) (ch : c < log (P.q*exp P.α)) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      (capacity X k:ℝ) * exp (c*L X/F X) ≤ Gaussian.constant*X := by
  have u := order_top P.a P.many P.level
  filter_upwards [good_logs,P.columns,P.enough e,P.within,order_bounds P.a P.many P.level,
    u.eventually (factorial_bound P.slack),u.eventually (eventually_gt_atTop 0),
    P.volume ch] with X h cols enough within spanBounds fac ro vol
  intro k hk
  have z := strata_bound hp h.1 P.many within (cols k hk) enough ro spanBounds.1 fac P.ratio
    (Nat.le_ceil _)
  have p : 0 < (X:ℝ) := by exact_mod_cast (by linarith [h.1] : 0 < X)
  apply le_of_mul_le_mul_right _ p
  calc
    _ = (capacity X k:ℝ) * (X * exp (c*L X/F X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left vol (Nat.cast_nonneg _)
    _ ≤ Gaussian.constant * (X:ℝ)^2 := z
    _ = _ := by ring

theorem rate_of_density (hp : Gaussian.Reciprocity) (hδ : 0 < δ) (e : Density δ)
    (hk : exp (2*c-2)/(2*δ) < κ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      (capacity X k:ℝ) * exp (c*log X/log (log X)) ≤ Gaussian.constant*X := by
  obtain ⟨P,ch⟩ := plan_rate hδ hk
  exact rate_of_plan hp e P ch

theorem dominates_power (hc : 0 < c) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, (log X)^A ≤ exp (c*L X/F X) := by
  have v := F_square_small.const_mul (A:ℝ)
  rw [mul_zero] at v
  filter_upwards [good_logs,v.eventually (gt_mem_nhds hc)] with X h e
  have l := h.2.1
  have f := h.2.2
  rw [← mul_div_assoc,div_lt_iff₀ l] at e
  change (L X)^A ≤ _
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp,le_div_iff₀ f]
  change (A:ℝ)*F X*F X ≤ _
  linarith

theorem weighted_of_rate {B : ℝ} (hc : 0 < c) (hb : 0 < B)
    (h : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      (capacity X k:ℝ) * exp (c*L X/F X) ≤ B*X) (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      (capacity X k:ℝ) * (log X)^A < ε * quota X := by
  filter_upwards [h,dominates_power hc (A+3),good_logs,eventually_quota,eventually_quota_lower,
    (L_top.const_mul_atTop he).eventually (eventually_gt_atTop (16*B))] with X g e l m q t
  intro k hk
  have p : 0 < log X := l.2.1
  have z : 0 < (quota X:ℝ) := by exact_mod_cast m.1
  have u := (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) (capacity X k))).trans
    ((g k hk).trans (mul_le_mul_of_nonneg_left q hb.le))
  rw [pow_add] at u
  change 16*B < ε*log X at t
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (log X)^3 by positivity)
  linarith only [u,mul_lt_mul_of_pos_right t (mul_pos z (pow_pos p 2))]

theorem weighted_of_density (hp : Gaussian.Reciprocity) (hδ : 0 < δ) (e : Density δ)
    (hk : exp (-2)/(2*δ) < κ) (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      (capacity X k:ℝ) * (log X)^A < ε * quota X := by
  obtain ⟨P,hP⟩ := plan_exists hδ hk
  have u := half_pos hP
  exact weighted_of_rate u Gaussian.constant_pos
    (rate_of_plan hp e P (half_lt_self hP)) A he

end
end GoldbachResearchWide.PF06.Strata

namespace GoldbachResearchWide.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

theorem prime_limit :
    Tendsto (fun X : ℕ => (X.primeCounting:ℝ) * log X / X) atTop (𝓝 1) := by
  have v := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (q := 1) (a := 1) (by decide)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def,Nat.floor_natCast,Nat.ModEq,Nat.mod_one,and_true,
    Nat.totient_one,Nat.cast_one,inv_one,← Nat.primesLE_eq_filter_Ioc_zero,
    Nat.primesLE_card_eq_primeCounting] using v

theorem prime_lower {δ : ℝ} (h : δ < 1) : Density δ := by
  filter_upwards [prime_limit.eventually (lt_mem_nhds h),eventually_gt_atTop 0] with X t u
  exact ((lt_div_iff₀ (by positivity : (0:ℝ) < X)).mp t).le

theorem prime_upper {δ : ℝ} (h : 1 < δ) :
    ∀ᶠ X : ℕ in atTop, (X.primeCounting:ℝ)*log X ≤ δ*X := by
  filter_upwards [prime_limit.eventually (gt_mem_nhds h),eventually_gt_atTop 0] with X t u
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < X)).mp t).le

theorem column_rank (j : ℕ) : (primeCol j).primeCounting = j+1 :=
  Nat.count_nth_succ (fun f => (Nat.infinite_setOfPred_prime f).elim)

theorem column_top : Tendsto primeCol atTop atTop :=
  tendsto_atTop_mono (fun j => (Nat.le_add_right j 2).trans (Nat.add_two_le_nth_prime j)) tendsto_id

theorem choose_density {v κ : ℝ} (h : v/2 < κ) (p : 0 < v) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ v/(2*δ) < κ := by
  have u : 0 < κ := by linarith
  have a : v/(2*κ)<1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨δ,d,g⟩ := exists_between a
  have z := (div_pos p (show 0 < 2*κ by positivity)).trans d
  exact ⟨δ,z,g,(div_lt_iff₀ (by positivity)).mpr (by
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*κ)).mp d])⟩

def gainRate (κ : ℝ) := 1 + log (2*κ)/2

theorem below_rate {κ c : ℝ} (p : 0 < κ) (h : c < gainRate κ) :
    exp (2*c-2)/2 < κ := by
  rw [div_lt_iff₀ (by norm_num),mul_comm κ,← Real.lt_log_iff_exp_lt (by positivity)]
  unfold gainRate at h
  linarith

theorem rate_of_pnt (hp : Gaussian.Reciprocity) {κ c : ℝ} (p : 0 < κ)
    (h : c < gainRate κ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      (capacity X k:ℝ) * exp (c*log X/log (log X)) ≤ Gaussian.constant*X := by
  obtain ⟨_,u,v,w⟩ := choose_density (below_rate p h) (exp_pos _)
  exact rate_of_density hp u (prime_lower v) w

theorem weighted_of_pnt (hp : Gaussian.Reciprocity) {κ : ℝ} (p : exp (-2)/2 < κ)
    (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      (capacity X k:ℝ) * (log X)^A < ε * quota X := by
  obtain ⟨_,u,v,w⟩ := choose_density p (exp_pos _)
  exact weighted_of_density hp u (prime_lower v) w A he

end
end GoldbachResearchWide.PF06.Strata

namespace GoldbachResearchWide.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

def masks (X k : ℕ) := (range k).powerset.filter fun u => atom u ≤ X^2
def volume (X k : ℕ) := (masks X k).card
def sumPrime (k : ℕ) (s : ℝ) := ∑ i ∈ range k, (primeCol i:ℝ)^(-s)

theorem atom_pos (u : Finset ℕ) : 0 < atom u := Nat.pos_of_ne_zero (atom_squarefree u).ne_zero

theorem volume_pos {X : ℕ} (p : 0 < X) (k : ℕ) : 0 < volume X k := by
  have v : 1 ≤ X^2 := pow_pos p _
  exact card_pos.mpr ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [atom] using v⟩⟩

theorem volume_mono (X : ℕ) {k j : ℕ} (h : k ≤ j) : volume X k ≤ volume X j :=
  card_le_card (filter_subset_filter _ (powerset_mono.mpr (range_mono h)))

theorem all_columns (hp : Gaussian.Reciprocity) {X k : ℕ} (hx : 2 ≤ X) (ok : Valid X k) :
    (capacity X k:ℝ) * volume X k ≤ Gaussian.constant * (X:ℝ)^2 :=
  family_bound hp hx le_rfl ok fun _ hu =>
    ⟨mem_powerset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩

theorem atom_power (u : Finset ℕ) (s : ℝ) :
    (atom u:ℝ)^s = ∏ i ∈ u, (primeCol i:ℝ)^s := by
  induction u using Finset.induction_on with
  | empty => simp [atom]
  | @insert i t h ih =>
    rw [show atom (insert i t) = primeCol i * atom t from prod_insert h,
      Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),ih,prod_insert h]

theorem rankin {X : ℕ} (hx : 0 < X) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    log (volume X k) ≤ 2*s*L X + sumPrime k s := by
  have v := volume_pos hx k
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have p : 0 < (X:ℝ) := by exact_mod_cast hx
  let W (u : Finset ℕ) := ∏ i ∈ u, (primeCol i:ℝ)^(-s)
  have one (u : Finset ℕ) (hu : u ∈ masks X k) : 1 ≤ exp (2*s*L X) * W u := by
    have a := atom_pos u
    have b : (atom u:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast (mem_filter.mp hu).2
    rw [show W u = (atom u:ℝ)^(-s) from (atom_power _ _).symm,Real.rpow_neg (by positivity),
      ← div_eq_mul_inv,one_le_div (by positivity)]
    apply (Real.rpow_le_rpow (by positivity) b hs).trans_eq
    rw [Real.rpow_def_of_pos (by positivity),Real.log_pow,L]
    push_cast
    ring_nf
  calc
    _ = ∑ _u ∈ masks X k, (1:ℝ) := by simp [volume]
    _ ≤ ∑ u ∈ masks X k, exp (2*s*L X)*W u := sum_le_sum one
    _ ≤ ∑ u ∈ (range k).powerset, exp (2*s*L X)*W u :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold W; positivity)
    _ ≤ _ := by
      rw [exp_add,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      unfold W sumPrime
      rw [← prod_one_add,Real.exp_sum]
      exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
        rw [add_comm]; exact add_one_le_exp _

theorem power_step {s : ℝ} (p : 0 ≤ s) (h : s < 1) (i : ℕ) :
    (1-s)*((i:ℝ)+1)^(-s) ≤ ((i:ℝ)+1)^(1-s) - (i:ℝ)^(1-s) := by
  have u := sub_pos.mpr h
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x^(1-s))
    (fun x => (1-s)*x^((1-s)-1)) (show (i:ℝ) < (i:ℝ)+1 by linarith)
    (Real.continuous_rpow_const u.le).continuousOn
    (fun x h => Real.hasDerivAt_rpow_const (.inl ((Nat.cast_nonneg i).trans_lt h.1).ne'))
  rw [show (i:ℝ)+1-i = 1 by ring,div_one,show (1-s)-1 = -s by ring] at e
  exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    ((Nat.cast_nonneg _).trans_lt hz.1) hz.2.le (neg_nonpos.mpr p)) u.le) e.le

theorem power_sum {s : ℝ} (p : 0 ≤ s) (h : s < 1) (n : ℕ) :
    ∑ i ∈ range n, ((i:ℝ)+1)^(-s) ≤ (n:ℝ)^(1-s)/(1-s) := by
  rw [le_div_iff₀ (sub_pos.mpr h),mul_comm,Finset.mul_sum]
  apply (sum_le_sum (s := range n) (fun i _ => power_step p h i)).trans_eq
  have t := sum_range_sub (fun i : ℕ => (i:ℝ)^(1-s)) n
  simpa only [Nat.cast_zero,Nat.cast_succ,Real.zero_rpow (sub_pos.mpr h).ne',sub_zero] using t

theorem column_floor (i : ℕ) : (i:ℝ)+1 ≤ primeCol i := by
  have w := Nat.add_two_le_nth_prime i
  exact_mod_cast (show i+1 ≤ primeCol i by unfold primeCol; omega)

theorem sumPrime_split {s C U : ℝ} (p : 0 ≤ s) (h : s < 1) (v : 0 < C) (w : 0 ≤ U)
    (k : ℕ) (a : ∀ i < k, (i:ℝ)+1 ≤ U ∨ C*((i:ℝ)+1) ≤ primeCol i) :
    sumPrime k s ≤ (U^(1-s) + C^(-s)*(k:ℝ)^(1-s))/(1-s) := by
  let b := ⌊U⌋₊
  let f (i : ℕ) := ((i:ℝ)+1)^(-s)
  have ef : (∑ i ∈ range k, if i < b then f i else 0) ≤ U^(1-s)/(1-s) := by
    rw [← sum_filter]
    have sub : (range k).filter (fun i => i < b) ⊆ range b :=
      fun _ hi => mem_range.mpr (mem_filter.mp hi).2
    apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold f; positivity)).trans
    exact (power_sum p h b).trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le w) (sub_nonneg.mpr h.le))
      (sub_nonneg.mpr h.le))
  have bnd (i : ℕ) (hi : i ∈ range k) :
      (primeCol i:ℝ)^(-s) ≤ (if i < b then f i else 0) + C^(-s)*f i := by
    rcases a i (mem_range.mp hi) with t|t
    · have g : i < b := Nat.le_floor (by rw [Nat.cast_succ];exact t)
      rw [ite_eq_left g]
      exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_nonpos (by positivity) (column_floor _)
        (neg_nonpos.mpr p)) (by unfold f; positivity)
    · apply le_add_of_nonneg_of_le (by unfold f; split <;> positivity)
      rw [show C^(-s)*f i = (C*((i:ℝ)+1))^(-s) from
        (Real.mul_rpow v.le (by positivity)).symm]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) t (neg_nonpos.mpr p)
  apply (sum_le_sum bnd).trans
  rw [sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
  exact add_le_add ef (mul_le_mul_of_nonneg_left (power_sum p h k) (by positivity))

theorem sumPrime_simple {s : ℝ} (p : 0 ≤ s) (h : s < 1) (k : ℕ) :
    sumPrime k s ≤ (k:ℝ)^(1-s)/(1-s) := by
  apply le_trans _ (power_sum p h k)
  exact sum_le_sum fun i _ => Real.rpow_le_rpow_of_nonpos (by positivity) (column_floor i)
    (neg_nonpos.mpr p)

end
end GoldbachResearchWide.PF06.Strata
