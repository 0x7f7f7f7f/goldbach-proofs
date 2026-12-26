import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Characters
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassGrid

section

/-! Nonnegative integer enclosures for the two projected costs. -/
open CentralRamp.Explicit.MassCheck
open Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Explicit.PriceGrid

structure Triple where
  v : ℕ
  t : ℕ
  phi : ℕ

def localStep (p : ℕ) (z : Triple) : Triple :=
  ⟨(p-3)*z.v, (p-3)*z.t + (p-2)*logHi p*z.v, (p-1)*z.phi⟩

def triple : ℕ → ℕ → Triple
  | 0, _ => ⟨1,0,1⟩
  | k+1, n =>
    if n = 1 then ⟨1,0,1⟩ else
    let p := smallFactor n
    let d := n / p
    if d % p = 0 then ⟨0,0,1⟩ else localStep p (triple k d)

def ceilV (n : ℕ) : ℕ :=
  if n % 2 = 0 then 0 else
  let z := triple 19 n
  1000000*z.v / z.phi + 1

def ceilT (n : ℕ) : ℕ :=
  if n % 2 = 0 then 0 else
  let z := triple 19 n
  z.t / z.phi + 1

theorem step_valid {p d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hc : p.Coprime d) (hd : 1 ≤ d) (z : Triple)
    (hφ : z.phi = d.totient) (hv : (z.v:ℝ) = vFactor d)
    (ht : 1000000 * tFactor d ≤ z.t) :
    (localStep p z).phi = (p*d).totient ∧
    ((localStep p z).v:ℝ) = vFactor (p*d) ∧
    1000000 * tFactor (p*d) ≤ (localStep p z).t := by
  obtain ⟨a,b⟩ := factors_mul hp hc hd
  have hlog := mul_le_mul_of_nonneg_right (log_bounds hp.one_le).2
    (Nat.cast_nonneg (α := ℝ) z.v)
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp3
  simp only [localStep,a,b,Nat.totient_mul hc,Nat.totient_prime hp,hφ,
    Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp3,Nat.cast_sub hp.two_le]
  push_cast
  rw [← hv]
  have h0 : 0 ≤ (p:ℝ)-3 := by linarith
  have h1 : 0 ≤ (p:ℝ)-2 := by linarith
  have hl := mul_le_mul_of_nonneg_left hlog h1
  unfold L at hl
  refine ⟨by trivial,by trivial,?_⟩
  linarith only [hl, mul_le_mul_of_nonneg_left ht h0]

theorem triple_valid (k n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 1048576) (hk : n < 2^(k+1))
    (hs : Squarefree n) (ho : ¬ 2 ∣ n) :
    (triple k n).phi = n.totient ∧ ((triple k n).v:ℝ) = vFactor n ∧
    1000000 * tFactor n ≤ (triple k n).t := by
  induction k generalizing n with
  | zero =>
    have h : n = 1 := by omega
    simp [h,triple,factors_one.1,factors_one.2]
  | succ k ih =>
    by_cases h1 : n = 1
    · simp [h1,triple,factors_one.1,factors_one.2]
    let p := smallFactor n
    let d := n/p
    have hfac : p = n.minFac := smallFactor_eq (by omega) hu
    have hp : p.Prime := by rw [hfac]; exact Nat.minFac_prime h1
    have hdvd : p ∣ n := by rw [hfac]; exact Nat.minFac_dvd n
    have hpd : p*d = n := Nat.mul_div_cancel' hdvd
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      have hpne : p ≠ 2 := fun h => ho (h ▸ hdvd)
      omega
    have hd1 : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
    have hdu : d ≤ 1048576 := (Nat.div_le_self n p).trans hu
    have hdk : d < 2^(k+1) := by
      have hle : 2*d ≤ n := (Nat.mul_le_mul_right d hp.two_le).trans_eq hpd
      rw [pow_succ] at hk
      omega
    have hdvd' : d ∣ n := ⟨p, ((Nat.mul_comm d p).trans hpd).symm⟩
    have hc := Nat.coprime_of_squarefree_mul (show Squarefree (p*d) by rwa [hpd])
    obtain ⟨hφ,hv,ht⟩ := ih d hd1 hdu hdk (hs.squarefree_of_dvd hdvd')
      (fun h => ho (h.trans hdvd'))
    have hz : d % p ≠ 0 := mt Nat.dvd_of_mod_eq_zero (hp.coprime_iff_not_dvd.mp hc)
    have heq : triple (k+1) n = localStep p (triple k d) := by
      rw [triple,ite_eq_right h1]
      exact ite_eq_right hz
    have h := step_valid hp hp3 hc hd1 (triple k d) hφ hv ht
    rw [hpd] at h
    rw [heq]
    exact h

theorem div_upper (a b : ℕ) (hb : 0 < b) :
    (a:ℝ)/b ≤ ((a/b+1:ℕ):ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast (show a ≤ (a/b+1)*b by
    have hlt := Nat.mod_lt a hb
    have he := Nat.mod_add_div a b
    rw [add_mul,one_mul,mul_comm]
    omega)

theorem ceil_bounds {n : ℕ} (hn : 1 ≤ n) (hu : n < 1048576)
    (hs : Squarefree n) (ho : ¬ 2 ∣ n) :
    1000000 * (vFactor n / n.totient) ≤ ceilV n ∧
    1000000 * (tFactor n / n.totient) ≤ ceilT n := by
  obtain ⟨hφ,hv,ht⟩ := triple_valid 19 n hn hu.le hu hs ho
  have h : n % 2 ≠ 0 := mt Nat.dvd_of_mod_eq_zero ho
  have hp := Nat.totient_pos.mpr hn
  simp only [ceilV,ceilT,ite_eq_right h,hφ]
  rw [← hv,← mul_div_assoc,← mul_div_assoc]
  constructor
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      div_upper (1000000*(triple 19 n).v) n.totient hp
  · exact (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)).trans (div_upper _ _ hp)

end CentralRamp.Explicit.PriceGrid

end

section

/-! Certify both projected coefficients on a continuum of scales.
The only numerical data passed between adjacent blocks are upper
affine functions of the logarithm. -/

open Finset Conjectures.Goldbach.GmUnsmoothPsiApAux
open CentralRamp.Explicit.MassCheck

namespace CentralRamp.Explicit.PriceGrid

abbrev Code := ℕ × ℕ
abbrev State := Code × Code

def extend (f : ℕ → ℕ) (a w : ℕ) (s : Code) : Code :=
  let p := blockSum f a w
  (s.1 + p, s.2 + p*logLo a)

def step (a w : ℕ) (s : State) : State := (extend ceilV a w s.1, extend ceilT a w s.2)

def passed (a b : ℕ) (s : State) : Prop :=
  b ≤ 512 ∨
    s.1.1 * logHi b ≤ s.1.2 + 253000000000*a ∧
    s.2.1 * logHi b + 253000*1590000*a ≤ s.2.2 + 253000*a*logLo a

instance (a b : ℕ) (s : State) : Decidable (passed a b s) := by unfold passed; infer_instance

def check (w : ℕ) (out : State) : ℕ → ℕ → State → Bool
  | 0, _, s => decide (s = out)
  | n+1, a, s =>
    let z := step a w s
    decide (passed a (a+w) z) && check w out n (a+w) z

noncomputable section

def line (s : Code) (y : ℝ) := (s.1:ℝ)*L y - s.2

def prefixCost (f : ℕ → ℕ) (a : ℕ) (y : ℝ) :=
  ∑ d ∈ Ico 1 a, (f d:ℝ)*max 0 (L y - L d)

def globalCost (f : ℕ → ℕ) (y : ℝ) :=
  ∑ d ∈ Icc 1 ⌊y⌋₊, (f d:ℝ)*(L y - L d)

def Tracks (f : ℕ → ℕ) (s : Code) (a : ℕ) : Prop :=
  ∀ y : ℝ, (a:ℝ) ≤ y → prefixCost f a y ≤ line s y

structure Covered (a : ℕ) (s : State) : Prop where
  start : 1 ≤ a
  v : Tracks ceilV s.1 a
  t : Tracks ceilT s.2 a
  bound : ∀ y : ℝ, 512 ≤ y → y < a →
    globalCost ceilV y ≤ 253000000000*y ∧
    globalCost ceilT y ≤ 253000*y*(L y-1590000)

theorem initial : Covered 1 ((0,0),(0,0)) := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · simp [Tracks,prefixCost,line]
  · simp [Tracks,prefixCost,line]
  · intro y hy hu
    norm_num at hu
    linarith

theorem upper_mono (f : ℕ → ℕ) {y : ℝ} {n : ℕ} (hy : 1 ≤ y)
    (hu : y < (n:ℝ)) : globalCost f y ≤ prefixCost f n n := by
  have hp := zero_lt_one.trans_le hy
  have hsub : Icc 1 ⌊y⌋₊ ⊆ Ico 1 n := by
    intro d hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    exact mem_Ico.mpr ⟨h1,h2.trans_lt ((Nat.floor_lt hp.le).mpr hu)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun d =>
    (f d:ℝ)*max 0 (L n - L d)) hsub (fun _ _ _ => by positivity))
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (sub_le_sub (L_mono hp hu.le) le_rfl).trans (le_max_right _ _)

theorem Tracks.advance {a : ℕ} {s : Code} {f : ℕ → ℕ} (h : Tracks f s a)
    (ha : 1 ≤ a) (w : ℕ) : Tracks f (extend f a w s) (a+w) := by
  intro y hy
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hu := (Nat.cast_le.mpr (show a ≤ a+w by omega)).trans hy
  have hlow := (log_bounds ha).1.trans (L_mono ha' hu)
  have hb : ∑ d ∈ Ico a (a+w), (f d:ℝ) * max 0 (L y - L d) ≤
      (blockSum f a w:ℝ)*(L y - logLo a) := by
    rw [blockSum_eq,Nat.cast_sum,sum_mul]
    refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hd' := (mem_Ico.mp hd).1
    have hl := (log_bounds ha).1.trans (L_mono ha' (Nat.cast_le.mpr hd'))
    exact max_le (sub_nonneg.mpr hlow) (sub_le_sub_left hl _)
  rw [prefixCost, ← sum_Ico_consecutive _ ha (by omega : a ≤ a+w)]
  refine (add_le_add (h y hu) hb).trans_eq ?_
  simp only [line, extend, Nat.cast_add, Nat.cast_mul]
  ring

theorem line_upper (s : Code) {n : ℕ} (hn : 1 ≤ n) :
    line s n ≤ s.1 * (logHi n:ℝ) - s.2 :=
  sub_le_sub (mul_le_mul_of_nonneg_left (log_bounds hn).2 (Nat.cast_nonneg _)) le_rfl

theorem Covered.advance {a w : ℕ} {s : State} (h : Covered a s)
    (hp : passed a (a+w) (step a w s)) : Covered (a+w) (step a w s) := by
  have ha := h.start
  have hu : 1 ≤ a+w := by omega
  have hv := h.v.advance ha w
  have ht := h.t.advance ha w
  refine ⟨hu,hv,ht,?_⟩
  intro y hy he
  rcases lt_or_ge y (a:ℝ) with hlo | hlo
  · exact h.bound y hy hlo
  rcases hp with hsmall | ⟨hs₁,hs₂⟩
  · have h' : ((a+w:ℕ):ℝ) ≤ 512 := by exact_mod_cast hsmall
    linarith
  let z := step a w s
  have hc₁ : (z.1.1:ℝ)*logHi (a+w) ≤ z.1.2 + 253000000000*(a:ℝ) := by exact_mod_cast hs₁
  have hc₂ : (z.2.1:ℝ)*logHi (a+w) + 253000*1590000*(a:ℝ) ≤
      z.2.2 + 253000*(a:ℝ)*logLo a := by exact_mod_cast hs₂
  have hn : 1 ≤ y := by linarith
  have h1 : prefixCost ceilV (a+w) (a+w:ℕ) ≤ line z.1 (a+w:ℕ) := hv _ le_rfl
  have h2 : prefixCost ceilT (a+w) (a+w:ℕ) ≤ line z.2 (a+w:ℕ) := ht _ le_rfl
  have hm := (log_bounds ha).1.trans (L_mono (by exact_mod_cast ha) hlo)
  have hl : 1590000 ≤ L y := by
    have h4 := (log_bounds (a := 512) (by decide)).1
    have hl' : 1590000 ≤ logLo 512 := by decide +kernel
    have hc : (512:ℝ) = ((512:ℕ):ℝ) := by norm_num
    exact (show (1590000:ℝ) ≤ logLo 512 by exact_mod_cast hl').trans
      (h4.trans (L_mono (by norm_num) (by rwa [← hc])))
  constructor
  · linarith only [upper_mono ceilV hn he,h1,line_upper z.1 hu,hc₁,hlo]
  · have hg := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hl)
    have h3 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg a)
    linarith only [upper_mono ceilT hn he,h2,line_upper z.2 hu,hc₂,hg,h3]

theorem Covered.scan {a w n : ℕ} {s out : State} (h : Covered a s)
    (hv : check w out n a s = true) : Covered (a+w*n) out := by
  induction n generalizing a s with
  | zero =>
    simp only [check,decide_eq_true_eq] at hv
    subst out
    simpa using h
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [Nat.mul_succ,show a+(w*n+w) = a+w+w*n by omega]
    exact ih (h.advance hv.1) hv.2

end
end CentralRamp.Explicit.PriceGrid

end

section

/-! Price enclosure from a pair of integer upper sums. -/
open Finset CentralRamp.Explicit.MassCheck

namespace CentralRamp.Explicit.PriceGrid
noncomputable section

theorem scaled {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : 1 ≤ y) (hu : y < 1048576) :
    1000000000000 * prices y a b ≤ a*globalCost ceilT y + b*globalCost ceilV y := by
  rw [prices,sum_filter,globalCost,globalCost,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  have hdy := (Nat.le_floor_iff (zero_le_one.trans hy)).mp hd2
  have hlt : d < 1048576 := by exact_mod_cast hdy.trans_lt hu
  have h0 : (0:ℝ) < d := by exact_mod_cast hd1
  have hl := sub_nonneg.mpr (Real.log_le_log h0 hdy)
  have hL := sub_nonneg.mpr (L_mono h0 hdy)
  split
  next hs =>
    obtain ⟨hv,ht⟩ := ceil_bounds hd1 hlt hs.2 hs.1
    rw [add_div,mul_div_assoc,mul_div_assoc]
    unfold L
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht ha) hl,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hb) hl]
  next =>
    rw [mul_zero]
    positivity

theorem Covered.prices_sharp {n : ℕ} {s : State} {a b y : ℝ}
    (h : Covered n s) (hn : n ≤ 1048576)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 512 ≤ y) (hu : y < n) :
    prices y a b ≤ 0.253*y*(a*(Real.log y - 1.59) + b) := by
  have hi : y < 1048576 := hu.trans_le (by exact_mod_cast hn)
  obtain ⟨hv, ht⟩ := h.bound y hy hu
  unfold L at ht
  linarith only [scaled ha hb (by linarith only [hy]) hi,
    mul_le_mul_of_nonneg_left ht ha, mul_le_mul_of_nonneg_left hv hb]

end
end CentralRamp.Explicit.PriceGrid

end

section

/-! Directed enclosures at the three constant cutoff values. All
rounding errors are on the upper side, including nonsquarefree rows. -/

open Finset Conjectures.Goldbach.GmUnsmoothPsiApAux
open CentralRamp.Explicit.MassCheck

namespace CentralRamp.Explicit.PriceGrid

def bill (f : ℕ → ℕ) (n : ℕ) :=
  blockSum (fun d => f d * (logHi n - logLo d)) 1 n

theorem bill_upper (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) : globalCost f n ≤ bill f n := by
  have e : Ico 1 (1+n) = Icc 1 n := by
    ext d
    simp only [mem_Ico,mem_Icc]
    omega
  rw [globalCost,Nat.floor_natCast,bill,blockSum_eq,e,Nat.cast_sum]
  refine sum_le_sum fun d hd => ?_
  have hd1 := (mem_Icc.mp hd).1
  have hl := (log_bounds hd1).1.trans (L_mono (by exact_mod_cast hd1)
    (Nat.cast_le.mpr (mem_Icc.mp hd).2))
  have hh := (log_bounds hn).2
  have hu : logLo d ≤ logHi n := by exact_mod_cast hl.trans hh
  rw [Nat.cast_mul,Nat.cast_sub hu]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hh (log_bounds hd1).1) (Nat.cast_nonneg _)

theorem fixed_price {n t v l : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 1 ≤ n) (hu : n < 1048576) (ht : bill ceilT n ≤ t) (hv : bill ceilV n ≤ v)
    (hl : logHi n ≤ l) :
    1000000000000 * prices n a b ≤ a*t + b*v ∧ 1000000 * Real.log n ≤ l := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh' : (n:ℝ) < 1048576 := by exact_mod_cast hu
  refine ⟨(scaled ha hb hh hh').trans ?_,(log_bounds hn).2.trans (Nat.cast_le.mpr hl)⟩
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((bill_upper _ hn).trans (Nat.cast_le.mpr ht)) ha)
    (mul_le_mul_of_nonneg_left ((bill_upper _ hn).trans (Nat.cast_le.mpr hv)) hb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem three_fixed :
    (prices 100 0.29925 1.27663 + Real.log 100*0.06458) +
      (prices 250 0.29925 1.07016 + Real.log 250*0.06926) +
      (prices 600 0.29925 0.86427 + Real.log 600*0.07861) ≤ 544 ∧
    (1/250:ℝ)^2/2*Real.log 100 + (1/125:ℝ)^2/2*Real.log 250 +
      (2/125:ℝ)^2/2*Real.log 600 ≤ 0.00104 := by
  have a := fixed_price (n := 100) (t := 75471747841101) (v := 25493672180500)
    (l := 4605178) (a := 0.29925) (b := 1.27663) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b := fixed_price (n := 250) (t := 245885677216120) (v := 63195142612444)
    (l := 5521469) (a := 0.29925) (b := 1.07016) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c := fixed_price (n := 600) (t := 720775360502744) (v := 150908285695733)
    (l := 6396941) (a := 0.29925) (b := 0.86427) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at a b c
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

end CentralRamp.Explicit.PriceGrid

end

section

/-! An exact upper bound on both spectral sums. Each `check` reduces
in the kernel and verifies every real scale between the given endpoints. -/

namespace CentralRamp.Explicit.PriceGrid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at512 : Covered 512 ((129314420,677857106188328),(728761601,3951510551427990)) := by
  have h : check 1 ((129314420,677857106188328),(728761601,3951510551427990)) 511 1 ((0,0),(0,0)) = true := by
    decide +kernel
  exact initial.scan (w := 1) (n := 511) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at1024 : Covered 1024 ((256646217,1521624217283276),(1622764982,9880381418310926)) := by
  have h : check 1 ((256646217,1521624217283276),(1622764982,9880381418310926)) 512 512 ((129314420,677857106188328),(728761601,3951510551427990)) = true := by
    decide +kernel
  exact at512.scan (w := 1) (n := 512) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at2048 : Covered 2048 ((514278687,3406381497994204),(3608851318,24420203312597554)) := by
  have h : check 2 ((514278687,3406381497994204),(3608851318,24420203312597554)) 512 1024 ((256646217,1521624217283276),(1622764982,9880381418310926)) = true := by
    decide +kernel
  exact at1024.scan (w := 2) (n := 512) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at3072 : Covered 3072 ((771050878,5419819931201293),(5723380607,41004321262163450)) := by
  have h : check 4 ((771050878,5419819931201293),(5723380607,41004321262163450)) 256 2048 ((514278687,3406381497994204),(3608851318,24420203312597554)) = true := by
    decide +kernel
  exact at2048.scan (w := 4) (n := 256) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at4096 : Covered 4096 ((1026855576,7512190988641545),(7917265033,58951020246153705)) := by
  have h : check 4 ((1026855576,7512190988641545),(7917265033,58951020246153705)) 256 3072 ((771050878,5419819931201293),(5723380607,41004321262163450)) = true := by
    decide +kernel
  exact at3072.scan (w := 4) (n := 256) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at5120 : Covered 5120 ((1284921092,9688158859213226),(10194340733,78152084905598161)) := by
  have h : check 8 ((1284921092,9688158859213226),(10194340733,78152084905598161)) 128 4096 ((1026855576,7512190988641545),(7917265033,58951020246153705)) = true := by
    decide +kernel
  exact at4096.scan (w := 8) (n := 128) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at6144 : Covered 6144 ((1542445590,11911817921297888),(12519434917,98229290988838378)) := by
  have h : check 8 ((1542445590,11911817921297888),(12519434917,98229290988838378)) 128 5120 ((1284921092,9688158859213226),(10194340733,78152084905598161)) = true := by
    decide +kernel
  exact at5120.scan (w := 8) (n := 128) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at7168 : Covered 7168 ((1796888617,14151280662436996),(14859851791,118828876909996714)) := by
  have h : check 8 ((1796888617,14151280662436996),(14859851791,118828876909996714)) 128 6144 ((1542445590,11911817921297888),(12519434917,98229290988838378)) = true := by
    decide +kernel
  exact at6144.scan (w := 8) (n := 128) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at8192 : Covered 8192 ((2056856185,16476667136234099),(17287399841,140543513375571235)) := by
  have h : check 8 ((2056856185,16476667136234099),(17287399841,140543513375571235)) 128 7168 ((1796888617,14151280662436996),(14859851791,118828876909996714)) = true := by
    decide +kernel
  exact at7168.scan (w := 8) (n := 128) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at9216 : Covered 9216 ((2314529854,18813777120949609),(19726439815,162666008845528803)) := by
  have h : check 16 ((2314529854,18813777120949609),(19726439815,162666008845528803)) 64 8192 ((2056856185,16476667136234099),(17287399841,140543513375571235)) = true := by
    decide +kernel
  exact at8192.scan (w := 16) (n := 64) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at10240 : Covered 10240 ((2570486124,21163822181357504),(22178212345,185177114637143210)) := by
  have h : check 16 ((2570486124,21163822181357504),(22178212345,185177114637143210)) 64 9216 ((2314529854,18813777120949609),(19726439815,162666008845528803)) = true := by
    decide +kernel
  exact at9216.scan (w := 16) (n := 64) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at11264 : Covered 11264 ((2826319933,23538384202188319),(24651353160,208132185242220782)) := by
  have h : check 16 ((2826319933,23538384202188319),(24651353160,208132185242220782)) 64 10240 ((2570486124,21163822181357504),(22178212345,185177114637143210)) = true := by
    decide +kernel
  exact at10240.scan (w := 16) (n := 64) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at12288 : Covered 12288 ((3083035805,25944534875506114),(27158820082,231634374150119863)) := by
  have h : check 16 ((3083035805,25944534875506114),(27158820082,231634374150119863)) 64 11264 ((2826319933,23538384202188319),(24651353160,208132185242220782)) = true := by
    decide +kernel
  exact at11264.scan (w := 16) (n := 64) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at13312 : Covered 13312 ((3339336550,28368257871606207),(29684157784,255515485038471540)) := by
  have h : check 16 ((3339336550,28368257871606207),(29684157784,255515485038471540)) 64 12288 ((3083035805,25944534875506114),(27158820082,231634374150119863)) = true := by
    decide +kernel
  exact at12288.scan (w := 16) (n := 64) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at14336 : Covered 14336 ((3598018918,30834393426200724),(32253287115,280008266617949360)) := by
  have h : check 16 ((3598018918,30834393426200724),(32253287115,280008266617949360)) 64 13312 ((3339336550,28368257871606207),(29684157784,255515485038471540)) = true := by
    decide +kernel
  exact at13312.scan (w := 16) (n := 64) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at15360 : Covered 15360 ((3855828756,33310583731139042),(34829367198,304750929760498430)) := by
  have h : check 16 ((3855828756,33310583731139042),(34829367198,304750929760498430)) 64 14336 ((3598018918,30834393426200724),(32253287115,280008266617949360)) = true := by
    decide +kernel
  exact at14336.scan (w := 16) (n := 64) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at16384 : Covered 16384 ((4112754408,35795476963582444),(37415053725,329758887618110197)) := by
  have h : check 16 ((4112754408,35795476963582444),(37415053725,329758887618110197)) 64 15360 ((3855828756,33310583731139042),(34829367198,304750929760498430)) = true := by
    decide +kernel
  exact at15360.scan (w := 16) (n := 64) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at17408 : Covered 17408 ((4368024742,38280177003661020),(40001492807,354934336599552681)) := by
  have h : check 32 ((4368024742,38280177003661020),(40001492807,354934336599552681)) 32 16384 ((4112754408,35795476963582444),(37415053725,329758887618110197)) = true := by
    decide +kernel
  exact at16384.scan (w := 32) (n := 32) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at18432 : Covered 18432 ((4625920751,40805610723529168),(42629149393,380665643295175707)) := by
  have h : check 32 ((4625920751,40805610723529168),(42629149393,380665643295175707)) 32 17408 ((4368024742,38280177003661020),(40001492807,354934336599552681)) = true := by
    decide +kernel
  exact at17408.scan (w := 32) (n := 32) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at19456 : Covered 19456 ((4880778045,43315468864750074),(45238626320,406364096487077089)) := by
  have h : check 32 ((4880778045,43315468864750074),(45238626320,406364096487077089)) 32 18432 ((4625920751,40805610723529168),(42629149393,380665643295175707)) = true := by
    decide +kernel
  exact at18432.scan (w := 32) (n := 32) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at20480 : Covered 20480 ((5140448139,45886468768757611),(47909929406,432812769302372561)) := by
  have h : check 32 ((5140448139,45886468768757611),(47909929406,432812769302372561)) 32 19456 ((4880778045,43315468864750074),(45238626320,406364096487077089)) = true := by
    decide +kernel
  exact at19456.scan (w := 32) (n := 32) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at21504 : Covered 21504 ((5399990459,48469202213020958),(50594987807,459532100844517463)) := by
  have h : check 32 ((5399990459,48469202213020958),(50594987807,459532100844517463)) 32 20480 ((5140448139,45886468768757611),(47909929406,432812769302372561)) = true := by
    decide +kernel
  exact at20480.scan (w := 32) (n := 32) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at22528 : Covered 22528 ((5654555787,51014520638562375),(53241118154,485989932470265223)) := by
  have h : check 32 ((5654555787,51014520638562375),(53241118154,485989932470265223)) 32 21504 ((5399990459,48469202213020958),(50594987807,459532100844517463)) = true := by
    decide +kernel
  exact at21504.scan (w := 32) (n := 32) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at23552 : Covered 23552 ((5912039516,53600744405637550),(55931058969,513008319319327298)) := by
  have h : check 32 ((5912039516,53600744405637550),(55931058969,513008319319327298)) 32 22528 ((5654555787,51014520638562375),(53241118154,485989932470265223)) = true := by
    decide +kernel
  exact at22528.scan (w := 32) (n := 32) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem at24576 : Covered 24576 ((6166597554,56168608764096081),(58598557646,539916863835547225)) := by
  have h : check 32 ((6166597554,56168608764096081),(58598557646,539916863835547225)) 32 23552 ((5912039516,53600744405637550),(55931058969,513008319319327298)) = true := by
    decide +kernel
  exact at23552.scan (w := 32) (n := 32) h

end CentralRamp.Explicit.PriceGrid

end
