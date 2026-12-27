import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z05Gap

section PartProfile
noncomputable section
namespace Twist
open Osc Many Complex
open PrimeRows (X coord)
variable {K : ℕ} {D : Device} {b : Base} {S : Many.Spec K} {j : ℝ} {d : Tune}

def profile (K : ℕ) (d : Tune) (a c j : ℝ) :=
  ‖totalU K d a (c+j/Real.log K)‖

lemma re_two (hq : S.g.Q = 2) (x : X K) (j : ℝ) :
    (S.rehold x).amp j = profile K S.d (coord x 2) S.c j := by
  change ‖(choir S.g.Q K (lifted x S.d)).val (S.arg j)‖ = _
  rw [hq,choir_two];rfl

lemma re_three (hq : S.g.Q = 3) (hd : ∀ n, S.d 3 n = 0) (x : X K) (j : ℝ) :
    (S.rehold x).amp j = profile K S.d (coord x 2) S.c j *
      ‖polyG K (orb (S.arg j*Real.log 3)*turn (coord x 3))‖ := by
  change ‖(choir S.g.Q K (lifted x S.d)).val (S.arg j)‖ = _
  rw [hq,choir_three _ _ hd,norm_mul];rfl

lemma re_floor (hq : S.g.Q = 2 ∨ S.g.Q = 3) (hd : ∀ n, S.d 3 n = 0) (x : X K) (j : ℝ) :
    profile K S.d (coord x 2) S.c j / 8 ≤ (S.rehold x).amp j := by
  have hn : 0 ≤ profile K S.d (coord x 2) S.c j := norm_nonneg _
  rcases hq with h|h
  · rw [re_two h];linarith
  rw [re_three h hd,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (geo_floor K (orb_cap _ _)) hn

lemma profile_floor (h : Sized D b K) (hd : d = D.swing b ∨ d = 0) (a c j : ℝ) :
    b.w (-1198978) ≤ profile K d a c j := by
  rw [profile]
  rcases hd with rfl|rfl
  · rw [u_jolt];exact h.all _
  have he : b.w (-1) ≤ 1/8 := by
    rw [← neg_one_mul (1:ℤ),neg_one_mul,← b.inv,one_div]
    exact (inv_le_inv₀ (b.p _) (by norm_num)).mpr (h.num (by norm_num))
  exact (b.le (by decide)).trans (he.trans (base_plain ..))
end Twist
end
end PartProfile

section PartShiftValue
noncomputable section
namespace Twist
open Many Osc MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {D : Device} {b : Base} {S : Many.Spec K} {j : ℝ}

lemma three_zero (D : Device) (b : Base) {d : Tune} (hd : d=D.swing b ∨ d=0) :
    ∀ n, d 3 n=0 := by
  rcases hd with rfl|rfl
  · exact swing_three D b
  exact fun _ => rfl

lemma re_safe (hq : S.g.Q = 2 ∨ S.g.Q = 3) (h : Sized D b K)
    (hd : S.d = D.swing b ∨ S.d = 0) (x : X K) (j : ℝ) :
    b.w (-1198979) ≤ (S.rehold x).amp j := by
  apply le_trans _ (re_floor hq (three_zero _ _ hd) x j)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  exact (b.mul_le le_rfl (h.num (by norm_num)) (by norm_num)
    (k := -1198978) le_rfl).trans (profile_floor h hd _ _ _)

def energyAt (S : Many.Spec K) (b : Base) (x : X K) (j : ℝ) := energy (S.rehold x) b j

lemma replace2 (x y : X K) (hk : 3 ≤ K) : coord (renew {3} x y) 2 = coord x 2 :=
  renew_two x y (by
    simp only [Finset.singleton_subset_iff,odds_mem];exact ⟨by decide,hk,by decide⟩) (by omega)

lemma replace3 (x y : X K) : coord (renew {3} x y) 3 = coord y 3 :=
  renew_in x y (Finset.mem_singleton_self _)

def avgEnergy (S : Many.Spec K) (b : Base) (x : X K) (j : ℝ) :=
  ∫ y, energyAt S b (renew {3} x y) j ∂law K

lemma h2_energy (hq : S.g.Q=2) (h : Sized D b K) (hd : S.d = D.swing b ∨ S.d = 0)
    (x : X K) (j : ℝ) :
    avgEnergy S b x j = 2/(Real.log K*profile K S.d (coord x 2) S.c j ^ 2) *
      (S.g.factor * baseSum S.g (pairU S.d (coord x 2) (S.arg j))) := by
  have he (y : X K) := bias_two (b := b) hq (renew {3} x y)
    ((b.le (by decide)).trans (re_safe (Or.inl hq) h hd _ j))
  simp_rw [avgEnergy,energyAt,he,replace2 x _ (by have := h.big;omega)]
  simp [Many.Spec.arg,profile]

lemma h3_energy (hq : S.g.Q=3) (h : Sized D b K) (hd : S.d = D.swing b ∨ S.d = 0)
    (x : X K) (j : ℝ) :
    avgEnergy S b x j = 2/(Real.log K*profile K S.d (coord x 2) S.c j ^ 2) *
      ∫ t, S.g.factor * sampled S.g (pairU S.d (coord x 2) (S.arg j))
        (S.arg j*Real.log 3) t ∂unitLaw := by
  have he (y : X K) := bias_three (b := b) hq (three_zero _ _ hd) (renew {3} x y)
    ((b.le (by decide)).trans (re_safe (Or.inr hq) h hd _ j))
  simp_rw [avgEnergy,energyAt,he,replace2 x _ (by have := h.big;omega),replace3,integral_const_mul]
  have hc := sampled_ct S.g (pairU S.d (coord x 2) (S.arg j)) (S.arg j*Real.log 3)
  exact congrArg (fun r => 2/(Real.log K*profile K S.d (coord x 2) S.c j ^ 2) * (S.g.factor*r))
    (integral_comp_eval (μ := fun _ => unitLaw) (i := ix K 3) hc.aestronglyMeasurable)
end Twist
end
end PartShiftValue

section PartStrict
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K n : ℕ} {D : Device} {b : Base} {S U : Many.Spec K} {j : ℝ} {a : ℤ}

lemma strict (hc : Coupled S.g U.g n) (h : Sized D b K) (ht : S.c=U.c)
    (hp : S.d=D.swing b) (hq : U.d=D.swing b) (x : X K) (j : ℝ) :
    1/(1000000*Real.log K*profile K (D.swing b) (coord x 2) S.c j ^ 2) ≤
    avgEnergy U b x j - avgEnergy S b x j := by
  rw [h2_energy hc.two h (Or.inl hp),h3_energy hc.three h (Or.inl hq)]
  have hv := hc.gain (priced (D.swing b) (coord x 2) (S.arg j))
    (u_zero (swing_two ..) _ _) (S.arg j*Real.log 3)
  have he : U.arg j=S.arg j := by rw [Many.Spec.arg,Many.Spec.arg,ht]
  rw [hp,hq,he,← ht,← mul_sub]
  have hh := S.g.logpos
  have ha := (b.p _).trans_le (profile_floor h (Or.inl rfl) (coord x 2) S.c j)
  refine le_trans (b := (2/(Real.log K*profile K (D.swing b) (coord x 2) S.c j ^2)) *
    (1/1000000)) ?_ (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  field_simp
  <;> linarith

lemma strict_rate (hc : Coupled S.g U.g n) (h : Sized D b K) (ht : S.c=U.c)
    (hp : S.d=D.swing b) (hq : U.d=D.swing b) (x : X K) (hl : Real.log K = b.w 2400000)
    (ha : profile K (D.swing b) (coord x 2) S.c j ≤ b.w (1-a)) :
    b.w (2*a-2400003) ≤ avgEnergy U b x j - avgEnergy S b x j := by
  apply le_trans _ (strict hc h ht hp hq x j)
  have hz := (b.p _).trans_le (profile_floor h (Or.inl rfl) (coord x 2) S.c j)
  have hh := S.g.logpos
  rw [one_div]
  have he := b.mul_le (h.num (show (1000000:ℝ) ≤ 10^80 by norm_num)) hl.le hh.le
    (k := 2400001) le_rfl
  have hx := b.mul_le he ((pow_le_pow_left₀ hz.le ha 2).trans_eq (b.pow ..))
    (sq_nonneg _) (k := -(2*a-2400003)) (by push_cast;omega)
  exact le_inv_comm₀ (b.p _) (by positivity) |>.mpr (by rw [b.inv];exact hx)
end Twist
end
end PartStrict

section PartFrame
noncomputable section
namespace Twist
open Many Osc MeasureTheory Finset
open PrimeRows (X coord)
open scoped Classical

structure Frame (K : ℕ) where
  b : Base
  D : Device
  big : Sized D b K
  S : Many.Spec K
  U : Many.Spec K
  n : ℕ
  matchGrid : Coupled S.g U.g n
  T : ℝ
  center : S.c=U.c
  twist : S.d=U.d
  mode : S.d=D.swing b ∨ S.d=0
  x : X K
  low : 5*Real.log K ≤ T
  left : Many.Hall S b T 2
  right : Many.Hall U b T 2

variable {K : ℕ}
namespace Frame
variable (V : Frame K)

def F (y : X K) := V.S.rehold (renew {3} V.x y)
def G (y : X K) := V.U.rehold (renew {3} V.x y)
def amp := profile K V.S.d (coord V.x 2) V.S.c
lemma log : Real.log K = V.b.w 2400000 := V.left.armed.log
lemma fund : Fund V.b := V.left.fund
lemma rich : Rich V.b := V.big.toRich
lemma low_amp (j : ℝ) : V.b.w (-1198978) ≤ V.amp j := profile_floor V.big V.mode _ _ _
lemma pos (j : ℝ) : 0 < V.amp j := (V.b.p _).trans_le (V.low_amp j)
lemma high_amp (j : ℝ) : V.amp j ≤ 4 := u_small .. 
lemma count : ((indices V.T).card:ℝ) ≤ V.b.w 2400002 := V.left.count
lemma large : 1 ≤ V.T := V.left.large

lemma ampF (y : X K) (j : ℝ) : (V.F y).amp j = V.amp j := by
  rw [F,re_two V.matchGrid.two,replace2 _ _ (by have := V.big.big;omega)];rfl

lemma ampG (y : X K) (j : ℝ) : V.amp j/8 ≤ (V.G y).amp j ∧ (V.G y).amp j ≤ 4*V.amp j := by
  have hh (r : ℝ) (hr : 1/8 ≤ r) (hu : r ≤ 4) :
      V.amp j/8 ≤ V.amp j*r ∧ V.amp j*r ≤ 4*V.amp j := by
    constructor <;> nlinarith [V.pos j]
  rw [G,re_three V.matchGrid.three (by rw [← V.twist];exact three_zero _ _ V.mode)]
  rw [← V.center,← V.twist,replace2 _ _ (by have := V.big.big;omega)]
  exact hh _ (geo_floor _ (orb_cap ..)) (geo_cap _ (orb_cap ..))

lemma lip (j k : ℝ) : |V.amp j - V.amp k| ≤ V.b.w 1 * (|j-k|/Real.log K) := by
  rw [← V.ampF V.x,← V.ampF V.x]
  exact ((V.F V.x).amp_lip _ _).trans (mul_le_mul_of_nonneg_right V.left.armed.cap
    (div_nonneg (abs_nonneg _) V.S.g.logpos.le))
end Frame
end Twist
end
end PartFrame

section PartCoreSize
noncomputable section
namespace Twist
open Osc Many Finset Real

lemma bell_floor {t : ℝ} (ht : |t| ≤ 24/25) : 1/625 ≤ bell t := by
  rw [← bell_abs,bell_raw (by rw [abs_abs];linarith)]
  have h := Real.one_sub_mul_le_cos (x := Real.pi*|t|/2) (by positivity)
    (by nlinarith [Real.pi_pos])
  rw [show 2/π*(π*|t|/2)=|t| by field_simp] at h
  nlinarith

lemma unit_box {p H T u : ℝ} (hh : 0 < H) (ht : 5*H ≤ T)
    (hp : |p| ≤ 23/5 * H) (hu : u ≤ H/5) {i : ℤ}
    (hi : |(i:ℝ)-p| ≤ u) : i ∈ indices T ∧ 1/625 ≤ bell (i/T) := by
  have hn : 0 < T := by linarith
  have he : |(i:ℝ)| ≤ 24/25*T := by
    have hx := abs_add_le ((i:ℝ)-p) p
    rw [sub_add_cancel] at hx
    linarith
  refine ⟨mem_Icc.mpr ?_,bell_floor (by rw [abs_div,abs_of_pos hn,div_le_iff₀ hn];exact he)⟩
  have hy := Int.le_ceil (T+2)
  have hc := abs_le.mp he
  constructor
  · exact Int.cast_le (R := ℝ) |>.mp (by push_cast;linarith)
  exact Int.cast_le (R := ℝ) |>.mp (by push_cast;linarith)

def cluster (p u : ℝ) := Finset.Icc ⌈p⌉ ⌊p+u⌋

lemma cluster_mem {p u : ℝ} {i : ℤ} (h : i ∈ cluster p u) : |(i:ℝ)-p| ≤ u := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp h
  have hi := Int.ceil_le.mp ha
  have hj := Int.le_floor.mp hb
  rw [abs_of_nonneg (by linarith)];linarith

lemma cluster_size (p u : ℝ) : u-1 ≤ ((cluster p u).card:ℝ) := by
  rw [cluster,Int.card_Icc,← Int.cast_natCast]
  refine le_trans ?_ (Int.cast_le.mpr (Int.self_le_toNat _))
  push_cast
  linarith [Int.ceil_lt_add_one p,Int.lt_floor_add_one (p+u)]
end Twist
end
end PartCoreSize

section PartScout
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

def toll (a : ℤ) := max (2*a-2400000) (-850000)

structure Scout {K : ℕ} (S : Many.Spec K) (s : Scale) (j : ℝ) (f : ℕ → Vec)
    (F : ℝ → Vec) (a : ℤ) (L : ℝ) : Prop where
  armed : Many.Armed S s.b
  lo : 0 ≤ a
  hi : a ≤ 1110001
  amp : s.b.w (-a) ≤ S.amp j
  align : S.Aligned j f F L
  cheap : L ≤ s.b.w 1100000000000
  tame : Tame 1 (s.w 280010 1) F
  zero : ‖F 0‖ ≤ s.w 175 1
  taps : (F 0).2 = 0
  small : ‖ideal F‖ ≤ s.w 359 2
  shield : Shield s (ideal F).1 179

namespace Scout
variable {K : ℕ} {S : Many.Spec K} {s : Scale} {j L : ℝ} {a : ℤ}
  {f : ℕ → Vec} {F : ℝ → Vec}

lemma pos (h : Scout S s j f F a L) : 0 < S.amp j := (s.b.p _).trans_le h.amp

lemma error (h : Scout S s j f F a L) :
    S.errRate L (s.w 280010 1)/S.amp j ≤ s.w 280010 1 := by
  have hh := h.armed.toReady.err h.cheap (by decide : (0:ℤ) ≤ 280010)
  exact (s.ratio hh h.amp).trans (s.le (by have := h.hi;omega) le_rfl)

lemma buffered (h : Scout S s j f F a L) :
    Buffer s (ideal F) (Many.actualCov S.g (S.col j f)) 180 360 (toll a) := by
  have hp := h.align.price h.armed.toReady h.cheap (by decide) h.tame h.amp (by have := h.hi;omega)
  have he := (hp.price h.armed.toReady h.lo).trans
    (s.le (show loss 280010 a ≤ toll a by unfold loss toll;omega) le_rfl)
  have hm : toll a ≤ -179998 := by have := h.hi;unfold toll;omega
  have ht := h.shield.transfer (Many.actual_nn _ _) he (by omega)
  exact ⟨h.shield.weaken le_rfl (by decide),ht,h.small.trans (s.le (by decide) le_rfl),
    (norm_le_norm_sub_add _ _).trans (s.plus he h.small (by omega) le_rfl le_rfl le_rfl),he⟩
end Scout
end Twist
end
end PartScout
