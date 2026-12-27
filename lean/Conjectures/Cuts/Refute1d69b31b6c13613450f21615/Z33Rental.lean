import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z32NetScore

section PartRental
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

def rentAt (S : Many.Spec K) (T L v : ℝ) (x : X K) := revenue (S.rehold x) T L v
def rent (S : Many.Spec K) (T L v : ℝ) := bump v * ∫ x, rentAt S T L v x ∂law K

lemma rent_eq (h : Many.Hall S b T l) (p : Pulse b L) (v : ℝ)
    {A C : ℝ} (he : Clear T (L*pin v) A C) (x y : X K) :
    chargeAt S.unheld T (L*pin v) A C (renew (axes S.g.Q K) x y) =
      (S.rehold x).bill T (L*pin v) y := by
  rw [S.rehold_charge,((retune h p (pin_in v)).rehold x).charge_eq he]

lemma rentAt_eq (h : Many.Hall S b T l) (p : Pulse b L) (v : ℝ)
    {A C : ℝ} (he : Clear T (L*pin v) A C) (x : X K) :
    rentAt S T L v x = ∫ y, chargeAt S.unheld T (L*pin v) A C
      (renew (axes S.g.Q K) x y) ∂law K := by
  rw [rentAt,revenue,billSum_re (h.rehold x) p (pin_in v)]
  simp_rw [rent_eq h p v he]

lemma zero_clear (T l : ℝ) : Clear T l 0 0 := fun _ _ => by norm_num

lemma rentAt_int (h : Many.Hall S b T l) (p : Pulse b L) (v : ℝ) :
    Integrable (rentAt S T L v) (law K) := by
  have hi := (retune h p (pin_in v)).raw_int 0 0
  rw [funext (rentAt_eq h p v (zero_clear _ _))]
  exact ((renew_mp (axes S.g.Q K)).integrable_comp_of_integrable hi).integral_prod_left

lemma rentAt_bound (h : Many.Hall S b T l) (p : Pulse b L) (v : ℝ) (x : X K) :
    |rentAt S T L v x| ≤ b.w 4800020 := by
  rw [rentAt,revenue,billSum_re (h.rehold x) p (pin_in v)]
  have hh := (retune h p (pin_in v)).rehold x
  exact score_bound (hh.waves (Subset.refl _)) (hh.diags (Subset.refl _))
end Twist
end
end PartRental

section PartCollect
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

lemma rent_process (h : Many.Hall S b T l) (p : Pulse b L) :
    Integrable (Frame.shift S T L) (law K) ∧ Integrable (rent S T L) ∧
    (∫ x, Frame.shift S T L x ∂law K) = ∫ v, rent S T L v := by
  have he : Frame.shift S T L = fun x => ∫ v, bump v * rentAt S T L v x :=
    funext fun x => harvest_eq (h.rehold x) p
  rw [he]
  exact channel (H := rentAt S T L) (fun x => revenue_ct (h.rehold x) p)
    (rentAt_int h p) (rentAt_bound h p)

lemma rent_ae (h : Many.Hall S b T l) (p : Pulse b L) :
    ∀ᵐ x ∂law K, Integrable (fun y => Frame.shift S T L (renew {3} x y)) (law K) :=
  ((renew_mp {3}).integrable_comp_of_integrable (rent_process h p).1).prod_right_ae

def deposit (S : Many.Spec K) (T L : ℝ) (x : X K) :=
  ∫ y, Frame.shift S T L (renew {3} x y) ∂law K

lemma deposit_int (h : Many.Hall S b T l) (p : Pulse b L) :
    Integrable (deposit S T L) (law K) ∧ (∫ x, deposit S T L x ∂law K) = ∫ v, rent S T L v := by
  obtain ⟨hi,_,he⟩ := rent_process h p
  refine ⟨((renew_mp {3}).integrable_comp_of_integrable hi).integral_prod_left,?_⟩
  rw [← he]
  exact (show (∫ x, Frame.shift S T L x ∂law K) = ∫ x, deposit S T L x ∂law K from
    choose_int _ hi).symm

lemma rent_raw (h : Many.Hall S b T l) (p : Pulse b L) {v : ℝ} (hv : v ∈ Set.Icc (1:ℝ) 2)
    {A C : ℝ} (he : Clear T (L*v) A C) :
    rent S T L v = bump v * ∫ x, chargeAt S.unheld T (L*v) A C x ∂law K := by
  have hu := rentAt_eq h p v (A := A) (C := C) (by rwa [pin_eq hv])
  rw [pin_eq hv] at hu
  rw [rent,funext hu]
  exact congrArg (bump v * ·)
    (show (∫ x, chargeAt S.unheld T (L*v) A C x ∂law K) = ∫ x, ∫ y,
      chargeAt S.unheld T (L*v) A C (renew (axes S.g.Q K) x y) ∂law K ∂law K from
        choose_int _ ((retune h p hv).raw_int _ _)).symm
end Twist
end
end PartCollect

section PartTrading
noncomputable section
namespace Twist.Frame
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}
variable (V : Frame K) (R : Ruler V.b)

def gains (L : ℝ) (x : X K) := deposit V.U V.T L x - deposit V.S V.T L x
def spreadRent (L : ℝ) (v : ℝ) := rent V.U V.T L v - rent V.S V.T L v

lemma gains_int : Integrable (V.gains R.L) (law K) :=
  (deposit_int V.right R.pulse).1.sub (deposit_int V.left R.pulse).1
lemma spread_int : Integrable (V.spreadRent R.L) :=
  (rent_process V.right R.pulse).2.1.sub (rent_process V.left R.pulse).2.1

lemma gains_eq : (∫ v, V.spreadRent R.L v) = ∫ x, V.gains R.L x ∂law K := by
  obtain ⟨hu,he⟩ := deposit_int V.right R.pulse
  obtain ⟨hs,hf⟩ := deposit_int V.left R.pulse
  unfold gains spreadRent
  rw [integral_sub hu hs,he,hf,integral_sub (rent_process V.right R.pulse).2.1
    (rent_process V.left R.pulse).2.1]

lemma spread_up (hr : Ruler.Stocks V.b) (hs : V.S.d = V.D.swing V.b) :
    V.b.w 1678400 ≤ ∫ v, V.spreadRent R.L v := by
  rw [V.gains_eq R]
  have he : (fun _ : X K => V.b.w 1678400) ≤ᵐ[law K] V.gains R.L := by
    filter_upwards [rent_ae V.left R.pulse,rent_ae V.right R.pulse] with x hf hg
    exact gain_good {V with x := x} R hr hf hg hs
  simpa using integral_mono_ae (integrable_const _) (V.gains_int R) he

lemma spread_down (hr : Ruler.Stocks V.b) (hs : V.S.d = 0) :
    (∫ v, V.spreadRent R.L v) ≤ V.b.w 1676700 := by
  rw [V.gains_eq R]
  have he : V.gains R.L ≤ᵐ[law K] (fun _ : X K => V.b.w 1676700) := by
    filter_upwards [rent_ae V.left R.pulse,rent_ae V.right R.pulse] with x hf hg
    exact gain_flat {V with x := x} R hr hf hg hs
  simpa using integral_mono_ae (V.gains_int R) (integrable_const _) he
end Twist.Frame
end
end PartTrading

section PartParallelRows
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

variable {g u : Many.Grid K} {n : ℕ} {M : ℝ}
lemma room_limits (hk : (0:ℝ) < K) (hs : 100 ≤ Real.log K) (hl : Real.log K = b.w 2400000)
    (s : Supply g.Q g.lo b) (hg : Many.Limits g (b.w 3000000000000)) :
    Chamber g b := by
  have hf := s.fund
  have hv := hf.toRich.maximal hk hl
  have h₂ : 3*Real.log K^8 ≤ b.w 3000000000000 := by
    rw [hl,b.pow]
    exact b.mul_le (hf.num (by norm_num)) le_rfl (b.nn _) (by decide)
  have hr : Many.Ready g b := ⟨hf.toRich,hl,hg.wide (by linarith) h₂,hg.debt hf.toRich hk,
    hg.size,flaw_small hk s.fluct hv,s.height,s.cap,s.guard,s.speed,s.period,g.prime_bound⟩
  have hx : Many.Reserve g b := ⟨s.rate,s.count,s.khin,(b.le (by decide)).trans hv⟩
  exact ⟨hr,hf,hx,hf.toRich.rem_rate hk hl s.rem,hv⟩

lemma point_eq (i : ℕ) : Many.point 2 (3*i) = Many.point 3 i := by
  change 2*(3*i)+1 = 6*i+1;omega

lemma twin (hu : u.Q=3) (hl : Many.Limits u M) (hm : (10^8:ℝ) ≤ M) :
    ∃ g : Many.Grid K, Coupled g u u.n ∧ Many.Limits g M := by
  have hx (i : ℕ) : Many.point 2 (3*i) = Many.point u.Q i := by rw [hu,point_eq]
  have hroom : (Many.step 2:ℝ)*Real.log K ≤ Many.point 2 (3*u.m) := by
    rw [hx];apply le_trans _ u.room
    exact mul_le_mul_of_nonneg_right (by rw [hu];exact_mod_cast
      (show Many.step 2 ≤ Many.step 3 by decide)) u.logpos.le
  let g : Many.Grid K := ⟨2,by decide,3*u.m,3*u.n,by have := u.start;omega,
    Nat.mul_le_mul_left _ u.ordered,by rw [hx];exact u.stop,hroom,u.log,u.full⟩
  have hs : Many.Limits g M := by
    constructor <;> simp only [g,hx]
    · exact hl.lower
    · exact hl.upper
    · exact hl.endLo
    exact hl.endHi
  have hh : Many.point u.Q u.n = 6*u.n+1 := by rw [hu];rfl
  refine ⟨g,⟨rfl,hu,(hx _).trans hh,hh,?_,?_⟩,hs⟩
  · have hv := hm.trans (hl.lower.trans (Nat.cast_le.mpr u.size))
    rw [hh] at hv
    norm_num at hv
    exact_mod_cast hv
  have hp : 0 < M := by linarith
  have he := mul_le_mul_of_nonneg_left hl.endHi zero_le_two
  rw [hh,← mul_assoc,← mul_div_assoc,le_div_iff₀ hp] at he
  have hz : 2*(↑(6*u.n+1):ℝ) ≤ K := by
    apply (mul_le_mul_iff_left₀ hp).mp
    exact he.trans ((mul_comm _ (K:ℝ)).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  exact_mod_cast hz
end Twist
end
end PartParallelRows

section PartJointGrid
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

lemma parallel (hk : (0:ℝ) < K) (hs : 100 ≤ Real.log K) (hl : Real.log K = b.w 2400000)
    (h2 : Supply 2 (by decide) b) (h3 : Supply 3 (by decide) b) :
    ∃ g u : Many.Grid K, Chamber g b ∧ Chamber u b ∧ Coupled g u u.n := by
  have hf := h3.fund
  have hv := hf.toRich.maximal hk hl
  have ht : 10^8 ≤ b.w 3000000000000 :=
    (hf.num (show (10:ℝ)^8 ≤ 10^80 by norm_num)).trans (b.le (by decide))
  have h₁ : 5*b.w 3000000000000*b.w 3000000000000 ≤ K := by
    apply le_trans _ hv
    exact b.mul_le (b.mul_le (hf.num (by norm_num)) le_rfl (b.nn _)
      (k := 3000000000001) le_rfl) le_rfl (b.nn _) (by decide)
  obtain ⟨u,he,hu⟩ := grid_exists (Q := 3) (by decide) (by linarith : 4 ≤ Real.log K)
    (b.mul_le h3.period hl.le (by linarith) (by decide)) (by linarith) h₁
  obtain ⟨g,hc,hg⟩ := twin he hu ht
  have hq {i j : ℕ} {hi : 2 ≤ i} {hj : 2 ≤ j} (e : i=j) (a : Supply j hj b) :
      Supply i hi b := by subst i;exact a
  exact ⟨g,u,room_limits hk hs hl (hq hc.two h2) hg,room_limits hk hs hl (hq he h3) hu,hc⟩

structure Arena (K : ℕ) where
  b : Base
  D : Device
  R : Ruler b
  goods : Ruler.Stocks b
  big : Sized D b K
  g : Many.Grid K
  u : Many.Grid K
  left : Chamber g b
  right : Chamber u b
  sync : Coupled g u u.n
  large : 1000 ≤ K
  tall : 100 ≤ Real.log K

namespace Arena
variable (A : Arena K)
lemma rich : Rich A.b := A.big.toRich
lemma log : Real.log K = A.b.w 2400000 := A.left.log
include A in
lemma kp : 0 < (K:ℝ) := Nat.cast_pos.mpr (by have := A.large;omega)
include A in
lemma hp : 0 < Real.log K := by linarith [A.tall]
end Arena
end Twist
end
end PartJointGrid

section PartEquip
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

open Ruler
lemma gear :
    ∃ B : ℝ, ∀ b : Base, Rich b → B ≤ b.x → Nonempty (Ruler b) ∧ Stocks b := by
  classical
  obtain ⟨N,hN⟩ := totalSign_price
  obtain ⟨C,hC⟩ := decay_exists
  obtain ⟨A,hA⟩ := feel_lipschitz
  let s : Finset ℝ := {N,C,A,(∫ g, gauLarge g ∂gau),rootD⁻¹,
    (∫ g, growth4 g ∂noise),(∫ g, ‖g‖^64 ∂noise)}
  obtain ⟨B,hB⟩ := (s ∪ (range 4097).image kh).finite_toSet.bddAbove
  refine ⟨B,fun b hr hb => ?_⟩
  have hx {r : ℝ} (h : r ∈ s) : r ≤ b.w 1 :=
    (hB (show r ∈ s ∪ (range 4097).image kh from mem_union_left _ h)).trans (hb.trans_eq b.w1.symm)
  have hw : Weather b := by
    refine ⟨hr,hx (by simp [s]),hx (by simp [s]),fun p hp => ?_⟩
    exact (hB (mem_union_right s (mem_image_of_mem kh (mem_range.mpr (by omega : p < 4097))))).trans
      (hb.trans_eq b.w1.symm)
  have hp : Pulse b (b.w 60000) := ⟨rfl,fun u v => (hA u v).trans
    (mul_le_mul_of_nonneg_right ((hx (show A ∈ s by simp [s])).trans (b.le (by decide))) (abs_nonneg _))⟩
  have hg : GoodSign (b.w 60000 * b.w (-59000)) := by
    rw [b.prod]
    exact hN _ ((hx (by simp [s])).trans (b.le (by decide)))
  refine ⟨⟨⟨b.w (-59000),b.w 60000,b.w 200,b.w (-20000),b.w (-39000),b.w (-220000),
    rfl,rfl,rfl,rfl,hp,hw,⟨b.p _,rfl⟩,hC _ (hx (by simp [s])),hg⟩⟩,
    hx (by simp [s]),?_⟩
  rw [← b.inv,inv_le_comm₀ (b.p _) rootD_pos]
  exact hx (by simp [s])

lemma size_bound (D : Device) :
    ∃ B : ℝ, ∀ b : Base, Rich b → B ≤ b.x → ∀ K : ℕ, 1000 ≤ K →
      Real.log K = b.w 2400000 → Sized D b K := by
  classical
  let s : Finset ℝ := {Angles.tax,1+D.p^2+D.q^2,1+|D.p|+|D.q|,D.c⁻¹}
  obtain ⟨B,hB⟩ := s.finite_toSet.bddAbove
  refine ⟨B,fun b hr hb K hk hl => ?_⟩
  have hx {r : ℝ} (h : r ∈ s) : r ≤ b.w 1 := (hB h).trans (hb.trans_eq b.w1.symm)
  refine ⟨hr,by omega,hr.maximal (Nat.cast_pos.mpr (by omega)) hl,
    hx (by simp [s]),hx (by simp [s]),hx (by simp [s]),?_⟩
  rw [← b.inv,inv_le_comm₀ (b.p _) D.pos]
  exact hx (by simp [s])
end Twist
end
end PartEquip

section PartLocate
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

open Filter
lemma locate : ∃ K : ℕ, Nonempty (Arena K) := by
  obtain ⟨D⟩ := device
  obtain ⟨B,hB⟩ := gear
  obtain ⟨C,hC⟩ := size_bound D
  obtain ⟨H,hH⟩ := Many.supply_bound (Q := 2) (by decide) 1
  obtain ⟨J,hJ⟩ := Many.supply_bound (Q := 3) (by decide) 1
  have he := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha : ∀ᶠ K : ℕ in atTop, Nonempty (Arena K) := by
    filter_upwards [eventually_ge_atTop (1000:ℕ),he.eventually (eventually_ge_atTop 100),
      rare_large 2,rare_large B,rare_large C,rare_large H,rare_large J] with K hk hs ht hb hc hh hj
    change 100 ≤ Real.log K at hs
    let b := Base.mk (rareBase (Real.log K)) ht
    have hl : Real.log K = b.w 2400000 := rare_law (by linarith) ht
    obtain ⟨g,u,hg,hu,hcoup⟩ := parallel (Nat.cast_pos.mpr (by omega)) hs hl (hH b hh).1 (hJ b hj).1
    obtain ⟨⟨R⟩,hr⟩ := hB b hg.toRich hb
    exact ⟨⟨b,D,R,hr,hC b hg.toRich hc K hk hl,g,u,hg,hu,hcoup,hk,hs⟩⟩
  exact ha.exists

def epoch (K : ℕ) := 2*Real.pi*K^2
def extent (K : ℕ) := 2*Real.sqrt (epoch K)
def radius (K : ℕ) := extent K/K*Real.log K

lemma log_epoch (K : ℕ) : logAt (epoch K) = Real.log K := by
  rw [logAt,epoch,mul_div_cancel_left₀ _ (by positivity),Real.log_pow]
  norm_num

lemma extent_low (K : ℕ) : 5*(K:ℝ) ≤ extent K := by
  have he := mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (sq_nonneg (K:ℝ))
  have ht : 5/2*(K:ℝ) ≤ Real.sqrt (epoch K) :=
    Real.le_sqrt_of_sq_le (by unfold epoch;linarith [sq_nonneg (K:ℝ)])
  unfold extent;linarith

namespace Arena
variable (A : Arena K)
include A
lemma time : SpanTime K (epoch K) := by
  have he := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg (K:ℝ))
  have hk := A.kp
  have hu : Real.sqrt (epoch K) ≤ 3*K :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by unfold epoch;linarith [sq_nonneg (K:ℝ)]⟩
  refine ⟨A.large,A.tall,le_rfl,?_⟩
  unfold epoch at *
  linarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hk.le,Real.pi_pos]
lemma low : 5*Real.log K ≤ radius K :=
  mul_le_mul_of_nonneg_right ((le_div_iff₀ A.kp).mpr (extent_low _)) A.hp.le
end Arena
end Twist
end
end PartLocate
