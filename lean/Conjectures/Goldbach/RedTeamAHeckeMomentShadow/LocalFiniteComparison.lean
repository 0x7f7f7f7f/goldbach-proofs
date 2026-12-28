import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalGraphEstimates
-- SPDX-License-Identifier: Apache-2.0

section
/-! Integer approximation of a bounded linear combination of the even characters. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scaling
noncomputable section

variable {m q : ℕ} {v : ℕ → ℝ} {K : ℝ}

def mass (m : ℕ) : ℝ := m * ((m:ℝ)+2) * (2*m+1)

lemma mass_pos (hm : 1 ≤ m) : 0 < mass m := by unfold mass;positivity

def rounded (m : ℕ) (K : ℝ) (v : ℕ → ℝ) (j : Fin m) := ⌊K * v (j.val+1)⌋

def approx (m : ℕ) (K : ℝ) (v : ℕ → ℝ) (q : ℕ) :=
  ∑ j : Fin m, ((rounded m K v j:ℝ) / K) * Frozen.A (j.val+1) q

lemma differ (hK : 0 < K) (v : ℕ → ℝ) (j : Fin m) :
    |(rounded m K v j:ℝ) / K - v (j.val+1)| ≤ 1 / K := by
  rw [show (rounded m K v j:ℝ) / K - v (j.val+1) = ((rounded m K v j:ℝ) - K * v (j.val+1)) / K by field_simp,abs_div,abs_of_pos hK]
  apply div_le_div_of_nonneg_right _ hK.le
  unfold rounded
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le (K * v (j.val+1)),Int.lt_floor_add_one (K * v (j.val+1))]

lemma normA (hq : q.Prime) (j : Fin m) :
    |Frozen.A (j.val+1) q| ≤ (2*m+1:ℝ) := by
  refine (DeltaAngles.Uval_le hq (deg j)).trans ?_
  exact_mod_cast Nat.add_le_add_right (deg_le j) 1

lemma approx_le (hK : 1 ≤ K) (hv : ∀ i, |v i| ≤ (m:ℝ)+1) (hq : q.Prime) :
    |approx m K v q| ≤ mass m := by
  have hk := zero_lt_one.trans_le hK
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _j : Fin m, ((m:ℝ)+2)*(2*m+1) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      have h₁ := (abs_sub_abs_le_abs_sub ((rounded m K v j:ℝ) / K) (v (j.val+1))).trans
        (differ hk v j)
      apply mul_le_mul _ (normA hq j) (abs_nonneg _) (by positivity)
      linarith only [h₁, hv (j.val+1),one_div_le_one_div_of_le zero_lt_one hK]
    _ = _ := by simp [mass,mul_assoc]

lemma approx_gap (hK : 0 < K) (m : ℕ) (v : ℕ → ℝ) (hq : q.Prime) :
    |approx m K v q - Frozen.signal m v q| ≤ mass m / K := by
  rw [approx,signal_fin,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _j : Fin m, (1/K)*(2*m+1:ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (differ hK v j) (normA hq j) (abs_nonneg _) (by positivity)
    _ = m * (2*m+1:ℝ) / K := by simp;ring
    _ ≤ _ := by
      unfold mass
      gcongr
      exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) m])

lemma rounded_eq (hK : 0 < K) (m : ℕ) (v : ℕ → ℝ) (hq : q.Prime) :
    (jointZ q (rounded m K v):ℝ) = (q:ℝ)^weight m * K * approx m K v q := by
  rw [jointZ_cast hq,mul_assoc]
  congr 1
  rw [approx,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,mul_div_cancel₀ _ hK.ne']

end
end HeckeResearch.Scaling
end

section
/-! Stability of the common power factor across aligned logarithmic intervals. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scaling
noncomputable section

variable {m q : ℕ} {Q X s t : ℝ}

def level (m : ℕ) (Q : ℝ) := Q * 4^weight m
def height (m : ℕ) (Q t : ℝ) := Q * exp (-t)^weight m
def lift (m : ℕ) (Q t : ℝ) (q : ℕ) := height m Q t * (q:ℝ)^weight m

lemma level_nn (m : ℕ) (hQ : 0 ≤ Q) : 0 ≤ level m Q := by unfold level;positivity

lemma height_nn (m : ℕ) (hQ : 0 ≤ Q) (t : ℝ) : 0 ≤ height m Q t :=
  mul_nonneg hQ (pow_nonneg (exp_pos _).le _)

lemma width_bound (hx : 2 ≤ X) : 1/X^6 ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num)
    (hx.trans (le_self_pow₀ (by linarith : 1 ≤ X) (by decide)))

lemma narrow (h : gap X s t q) (hx : 2 ≤ X) (hs : exp (-s) ≤ 2) :
    exp (log q-t) ≤ 4 := by
  have he : exp (s+log q-t) ≤ 2 := by
    refine (exp_le_exp.mpr (le_trans (le_abs_self _) (h.trans (width_bound hx)))).trans ?_
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [show log q-t = s+log q-t + (-s) by ring,exp_add]
  exact (mul_le_mul he hs (exp_pos _).le (by norm_num)).trans_eq (by norm_num)

lemma height_le (m : ℕ) (hQ : 0 ≤ Q) (hs : exp (-s) ≤ 2) :
    height m Q s ≤ level m Q :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le
    (hs.trans (by norm_num)) _) hQ

lemma lift_eq (m : ℕ) (Q t : ℝ) (hq : q.Prime) :
    lift m Q t q = Q * exp ((weight m:ℝ)*(log q - t)) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  rw [lift,height,mul_assoc,← mul_pow,exp_nat_mul,sub_eq_neg_add,exp_add,exp_log hp]

lemma lift_le (m : ℕ) (hQ : 0 ≤ Q) (hs : exp (-s) ≤ 2)
    (hx : 2 ≤ X) (hq : q.Prime) (h : gap X s t q) :
    lift m Q t q ≤ level m Q := by
  rw [lift_eq _ _ _ hq,exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le (narrow h hx hs) _) hQ

lemma lift_diff (m : ℕ) (hQ : 0 ≤ Q) (hs : exp (-s) ≤ 2)
    (hx : 2 ≤ X) (hq : q.Prime) (h : gap X s t q) :
    |lift m Q t q - height m Q s| ≤ level m Q * ((weight m:ℝ)/X^6) := by
  rw [lift_eq _ _ _ hq,height,← mul_sub,abs_mul,abs_of_nonneg hQ,
    ← exp_nat_mul,level,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hQ
  apply Graph.exp_gap
  · rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (narrow h hx hs) _
  · rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (hs.trans (by norm_num)) _
  rw [← mul_sub,show log q-t - -s = s+log q-t by ring,abs_mul,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)

end
end HeckeResearch.Scaling
end

section
/-! Sufficient scalar inequalities for the digit and real comparisons. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scaling
noncomputable section

variable {p m r M b D : ℕ} {U X E d δ : ℝ}
  {Y Z Z' ι : Type} [Fintype Y] [Fintype Z] [Fintype Z'] [Fintype ι]
  {g : Bip (Fin (r+1)) (Fin r) Y Z d} {g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ}
  {v : ℕ → ℝ} {Q S K vel η γ : ℝ} {a l s H B : ℕ}

structure Controls (p m M b a s l : ℕ) (U X E Q K S vel γ δ η : ℝ) : Prop where
  base : 0 < p
  upper : 1 ≤ U
  large : 2 ≤ X
  pos : 0 < Q
  denom : 1 ≤ K
  step : 1 ≤ S
  speed : 0 ≤ vel
  small : γ ∈ Set.Ioc (0:ℝ) 1
  mass : δ ≤ η*γ
  defect : E ≤ γ
  mesh : (weight m:ℝ) / X^6 ≤ γ
  rounding : Scaling.mass m / K ≤ γ
  tolerance : level m Q * (6*γ) ≤ S
  travel : X^6 * (X^weight m * K * Scaling.mass m) ≤ S
  motion : level m Q * Scaling.mass m ≤ vel*S
  short : U^weight m * (2*m+1:ℝ) * (p:ℝ)^a ≤ (p:ℝ)^l
  height : U^weight m ≤ S
  fit : (level m Q + 4*S) * (p:ℝ)^b * (p:ℝ)^a ≤ (p:ℝ)^M
  top : Q ≤ (p:ℝ)^M
  bottom : (p:ℝ)^s*(p:ℝ)^a * U^weight m ≤ Q

namespace Controls
variable (N : Controls p m M b a s l U X E Q K S vel γ δ η)

include N in
lemma step_pos : 0 < S := zero_lt_one.trans_le N.step

include N in
lemma denom_pos : 0 < K := zero_lt_one.trans_le N.denom

include N in
lemma x_pos : 0 < X := (by norm_num : (0:ℝ) < 2).trans_le N.large

include N in
lemma single : level m Q * γ ≤ S := by
  have h := N.small.1
  exact (mul_le_mul_of_nonneg_left (by linarith only [h] : γ ≤ 6*γ)
    (level_nn _ N.pos.le)).trans N.tolerance

include N in
lemma small_lift {y z : ℝ} {q : ℕ} (hs : exp (-y) ≤ 2)
    (hq : q.Prime) (h : gap X y z q) : |lift m Q z q - Scaling.height m Q y| ≤ S :=
  (lift_diff m N.pos.le hs N.large hq h).trans
    ((mul_le_mul_of_nonneg_left N.mesh (level_nn _ N.pos.le)).trans N.single)

end Controls

end
end HeckeResearch.Scaling
end

section
/-! Short integer lifts and integral shifts at the near end. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scaling
noncomputable section

variable {p m r M b D : ℕ} {U X E d δ : ℝ}
  {Y Z Z' ι : Type} [Fintype Y] [Fintype Z] [Fintype Z'] [Fintype ι]
  {g : Bip (Fin (r+1)) (Fin r) Y Z d} {g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ}
  {v : ℕ → ℝ} {Q S K vel η γ : ℝ} {a l s H B : ℕ}
variable (N : Controls p m M b a s l U X E Q K S vel γ δ η)
  (F : Routes p m M b D U X E v g g' ι)

include N
lemma short_price {q : ℕ} (hq : q.Prime) (h : (q:ℝ) ≤ U) (j : Fin m) :
    (tauZ q j).natAbs*p^b*p^a ≤ p^(b+l) := by
  have hu := zero_lt_one.trans_le N.upper
  have ht : ((tauZ q j).natAbs : ℝ) ≤ U^weight m * (2*m+1:ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact (tauZ_abs hq j).trans (by gcongr)
  have he : ((tauZ q j).natAbs : ℝ)*(p:ℝ)^b*(p:ℝ)^a ≤ (p:ℝ)^(b+l) := by
    rw [pow_add,mul_comm _ ((p:ℝ)^b),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right ht (by positivity)).trans N.short) (by positivity)
  exact_mod_cast he

def entry (N : Controls p m M b a s l U X E Q K S vel γ δ η) : Entry g F.panel a (b+l) where
  row := F.near
  short y z h := by
    obtain ⟨q,j,hq,hu,_,he,_⟩ := F.short y z h
    exact ⟨_,he,short_price N hq hu j⟩

omit N in
def shift (m : ℕ) (Q z : ℝ) := ⌊height m Q z⌋₊

lemma shift_bounds {z : ℝ} (hz : exp z ∈ Set.Icc 1 U) :
    0 < shift m Q z ∧ shift m Q z ≤ p^M ∧ p^s*p^a ≤ shift m Q z := by
  have hl : p^s*p^a ≤ shift m Q z := by
    apply Nat.le_floor
    rw [height,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,exp_neg,inv_pow,
      ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact le_trans (by gcongr; exact hz.2) N.bottom
  have hu : (shift m Q z:ℝ) ≤ (p:ℝ)^M := by
    refine (Nat.floor_le (height_nn m N.pos.le z)).trans (le_trans ?_ N.top)
    rw [height,exp_neg]
    exact mul_le_of_le_one_right N.pos.le
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hz.1))
  exact ⟨lt_of_lt_of_le (mul_pos (pow_pos N.base _) (pow_pos N.base _)) hl,
    by exact_mod_cast hu,hl⟩

lemma shift_error {y z : ℝ} {q : ℕ} (hy : exp (-y) ≤ 2)
    (hq : q.Prime) (hu : (q:ℝ) ≤ U) (hg : gap X y z q) :
    |height m Q y - shift m Q z * ((q^weight m:ℕ):ℝ)| ≤ 4*S := by
  rw [Nat.cast_pow]
  refine (abs_sub_le _ (lift m Q z q) _).trans ?_
  rw [abs_sub_comm (height m Q y)]
  have hl := N.small_lift hy hq hg
  have hh : |height m Q z - shift m Q z| ≤ 1 := by
    rw [abs_le,shift]
    have hp := height_nn m N.pos.le z
    constructor <;> linarith only [Nat.floor_le hp,Nat.lt_floor_add_one (height m Q z)]
  have hb : |lift m Q z q - shift m Q z * (q:ℝ)^weight m| ≤ S := by
    rw [lift,← sub_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (q:ℝ)^weight m)]
    exact (mul_le_of_le_one_left (by positivity) hh).trans
      ((pow_le_pow_left₀ (by positivity) hu _).trans N.height)
  linarith only [hl,hb,N.step]

omit N in
def aim (Q : ℝ) (y) := height m Q (F.s y)

def landAt (N : Controls p m M b a s l U X E Q K S vel γ δ η) (hr : 0 < r) :
    Landing g F.extra a s b S (aim F Q) where
  j := ⟨0,hr⟩
  w z := shift m Q (F.t (⟨0,hr⟩,z))
  zeta z := F.zeta (⟨0,hr⟩,z)
  wrap y := by
    rw [aim,abs_of_nonneg (height_nn _ N.pos.le _)]
    apply le_trans _ N.fit
    gcongr
    exact height_le _ N.pos.le (F.src y)
  local_edge y z hy := by
    obtain ⟨q,j,hq,hu,hg,_,he⟩ := F.short y (⟨0,hr⟩,z) hy
    obtain ⟨h₁,h₂,h₃⟩ := shift_bounds N (F.snk (⟨0,hr⟩,z))
    exact ⟨h₁,h₂,h₃,q^weight m,he,shift_error N (F.src y) hq hu hg⟩

end
end HeckeResearch.Scaling
end

section
/-! Size and displacement of the integral periods for the comparison graph. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scaling
noncomputable section

variable {p m r M b D : ℕ} {U X E d δ : ℝ}
  {Y Z Z' ι : Type} [Fintype Y] [Fintype Z] [Fintype Z'] [Fintype ι]
  {g : Bip (Fin (r+1)) (Fin r) Y Z d} {g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ}
  {v : ℕ → ℝ} {Q S K vel η γ : ℝ} {a l s H B : ℕ}
variable (N : Controls p m M b a s l U X E Q K S vel γ δ η)
  (F : Routes p m M b D U X E v g g' ι)

def period (m : ℕ) (K : ℝ) (v : ℕ → ℝ) (q : ℕ) : ℤ :=
  if q=0 then 0 else jointZ q (rounded m K v)

def scalar (m : ℕ) (Q K t : ℝ) := height m Q t / K

def pulse (m : ℕ) (Q K t : ℝ) (v : ℕ → ℝ) (q : ℕ) :=
  scalar m Q K t * (period m K v q : ℝ)

lemma pulse_eq {q : ℕ} (hq : q.Prime) (hk : 0 < K) (m : ℕ) (Q t : ℝ) (v : ℕ → ℝ) :
    pulse m Q K t v q = lift m Q t q * approx m K v q := by
  rw [pulse,period,ite_eq_right hq.ne_zero,rounded_eq hk _ _ hq,lift,scalar]
  field_simp

lemma mass_nn (m : ℕ) : 0 ≤ mass m := by unfold mass;positivity

lemma lift_nn (m : ℕ) (hQ : 0 ≤ Q) (z : ℝ) (q : ℕ) : 0 ≤ lift m Q z q :=
  mul_nonneg (height_nn _ hQ _) (by positivity)

include N

lemma per_size (hv : ∀ j, |v j| ≤ (m:ℝ)+1) (i y) :
    |(period m K v (F.prime i y):ℝ)| ≤ X^weight m * K * mass m := by
  have hx := N.x_pos
  have hk := N.denom_pos
  rcases F.valid i y with h|⟨hq,hu,_⟩
  · simp only [period,h,↓reduceIte,Int.cast_zero,abs_zero]
    exact mul_nonneg (by positivity) (mass_nn _)
  rw [period,ite_eq_right hq.ne_zero,rounded_eq hk _ _ hq,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (F.prime i y:ℝ)^weight m * K)]
  exact mul_le_mul (by gcongr) (approx_le N.denom hv hq) (abs_nonneg _) (by positivity)

lemma budget (hv : ∀ j, |v j| ≤ (m:ℝ)+1) (y) :
    ∑ i, |(period m K v (F.prime i y):ℝ)| ≤ S := by
  have hc := mul_nonneg (mul_nonneg (pow_nonneg N.x_pos.le (weight m)) N.denom_pos.le) (mass_nn m)
  refine (sum_le_sum (s:=univ) (fun i _ => per_size N F hv i y)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right F.count hc).trans N.travel

lemma speed_le (hv : ∀ j, |v j| ≤ (m:ℝ)+1) (i y) :
    |pulse m Q K (F.clock i) v (F.prime i y)| ≤ vel*S := by
  rcases F.valid i y with h|⟨hq,_,hg⟩
  · simpa [pulse,period,h] using mul_nonneg N.speed N.step_pos.le
  rw [pulse_eq hq N.denom_pos,abs_mul,abs_of_nonneg (lift_nn m N.pos.le _ _)]
  exact (mul_le_mul (lift_le m N.pos.le (F.src y) N.large hq hg)
    (approx_le N.denom hv hq) (abs_nonneg _) (level_nn _ N.pos.le)).trans N.motion

lemma pulse_gap {q : ℕ} {u z : ℝ} (hv : ℕ → ℝ) (hs : exp (-u) ≤ 2)
    (hq : q.Prime) (h : gap X u z q) :
    |pulse m Q K z hv q - height m Q u| ≤ level m Q * (err m hv q + 2*γ) := by
  rw [pulse_eq hq N.denom_pos]
  have hg : |approx m K hv q - 1| ≤ err m hv q + γ := by
    refine (abs_sub_le _ (Frozen.signal m hv q) _).trans ?_
    rw [abs_sub_comm (Frozen.signal m hv q),add_comm]
    exact add_le_add le_rfl ((approx_gap N.denom_pos m hv hq).trans N.rounding)
  have ht := lift_le m N.pos.le hs N.large hq h
  have hd := (lift_diff m N.pos.le hs N.large hq h).trans
    (mul_le_mul_of_nonneg_left N.mesh (level_nn _ N.pos.le))
  have he : |lift m Q z q * approx m K hv q - lift m Q z q| ≤
      level m Q * (err m hv q + γ) := by
    rw [← mul_sub_one,abs_mul,abs_of_nonneg (lift_nn m N.pos.le _ _)]
    exact mul_le_mul ht hg (abs_nonneg _) (level_nn _ N.pos.le)
  exact (abs_sub_le _ (lift m Q z q) _).trans ((add_le_add he hd).trans_eq (by ring))

end
end HeckeResearch.Scaling
end

section
/-! Integral periods in the comparison graph and the total error at a source. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scaling
noncomputable section

variable {p m r M b D : ℕ} {U X E d δ : ℝ}
  {Y Z Z' ι : Type} [Fintype Y] [Fintype Z] [Fintype Z'] [Fintype ι]
  {g : Bip (Fin (r+1)) (Fin r) Y Z d} {g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ}
  {v : ℕ → ℝ} {Q S K vel η γ : ℝ} {a l s H B : ℕ}
variable (N : Controls p m M b a s l U X E Q K S vel γ δ η)
  (F : Routes p m M b D U X E v g g' ι)
variable (hv : ∀ j, |v j| ≤ (m:ℝ)+1)

def orbit (N : Controls p m M b a s l U X E Q K S vel γ δ η)
    (F : Routes p m M b D U X E v g g' ι) (hv : ∀ j, |v j| ≤ (m:ℝ)+1) :
    Orbit g' F.panel ι S vel where
  time := F.time
  per i y := period m K v (F.prime i y)
  speed z := scalar m Q K (F.clock (F.time z))
  row := F.far (rounded m K v)
  scale := N.step
  nn := N.speed
  sum := budget N F hv
  bound z y := speed_le N F hv _ y
  congr z y hy := by
    obtain ⟨hq,he⟩ := F.long (rounded m K v) y z hy
    rw [he,period,ite_eq_right hq.ne_zero]

lemma local_bound (z y) :
    |g'.f y (0,z) * ((orbit N F hv).wave z y - aim F Q y)| ≤
      level m Q * (g'.f y (0,z) * err m v (F.prime (F.time z) y) + g'.f y (0,z) * (2*γ)) := by
  rcases (g'.f_nonneg y (0,z)).eq_or_lt with hz|hz
  · simp [← hz]
  have hq := (F.long (rounded m K v) y z hz).1
  have hg := (F.valid (F.time z) y).resolve_left hq.ne_zero
  have hh := pulse_gap N v (F.src y) hq hg.2.2
  rw [abs_mul,abs_of_pos hz]
  apply (mul_le_mul_of_nonneg_left hh hz.le).trans_eq
  ring

def total (g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ) (y) := ∑ z, g'.f y (0,z)

lemma total_bound (y) :
    |(orbit N F hv).push y - total g' y * aim F Q y| ≤
      level m Q * (γ + total g' y * (2*γ)) := by
  rw [Orbit.push,total,sum_mul,← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum (s:=univ) fun z _ => local_bound N F hv z y)).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add ((F.error y).trans N.defect) le_rfl)
    (level_nn _ N.pos.le)

lemma close (y) (h : |total g' y - 1| ≤ γ) :
    |(orbit N F hv).push y - aim F Q y| ≤ S := by
  have ht : total g' y ≤ 2 := by linarith only [(abs_le.mp h).2,N.small.2]
  have ha : |total g' y * aim F Q y - aim F Q y| ≤ γ * level m Q := by
    rw [← sub_one_mul,abs_mul,aim,abs_of_nonneg (height_nn _ N.pos.le _)]
    exact mul_le_mul h (height_le m N.pos.le (F.src y))
      (height_nn _ N.pos.le _) N.small.1.le
  have hl := level_nn m N.pos.le
  refine (abs_sub_le _ _ _).trans ((add_le_add (total_bound N F hv y) ha).trans ?_)
  rw [mul_comm γ,← mul_add]
  apply le_trans _ N.tolerance
  apply mul_le_mul_of_nonneg_left _ hl
  linarith only [mul_le_mul_of_nonneg_right ht N.small.1.le]

end
end HeckeResearch.Scaling
end

section
/-! Discarding the exceptional mass and applying the finite obstruction. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scaling
noncomputable section

variable {p m r M b D : ℕ} {U X E d δ : ℝ}
  {Y Z Z' ι : Type} [Fintype Y] [Fintype Z] [Fintype Z'] [Fintype ι]
  {g : Bip (Fin (r+1)) (Fin r) Y Z d} {g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ}
  {v : ℕ → ℝ} {Q S K vel η γ : ℝ} {a l s H B : ℕ}
variable (N : Controls p m M b a s l U X E Q K S vel γ δ η)
  (F : Routes p m M b D U X E v g g' ι)
variable {C₀ : ℝ}

def exceptional (g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ) (γ : ℝ) :=
  univ.filter (fun y => γ < |total g' y - 1|)

lemma exceptional_small (g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ)
    (hγ : 0 < γ) (hδ : δ ≤ η*γ) : Drift.Small g' η (exceptional g' γ) := by
  intro i
  apply le_of_mul_le_mul_right _ hγ
  apply le_trans _ hδ
  apply le_trans _ (g'.outgoing i 0)
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  have hy := (g'.μ_pos (i,y)).le
  split
  next h => exact mul_le_mul_of_nonneg_left (mem_filter.mp h).2.le hy
  rw [zero_mul]
  exact mul_nonneg hy (abs_nonneg _)

lemma target (hv : ∀ j, |v j| ≤ (m:ℝ)+1) : Target (orbit N F hv) (aim F Q) η := by
  refine ⟨exceptional g' γ,exceptional_small g' N.small.1 N.mass,fun y hy => ?_⟩
  exact close N F hv y (le_of_not_gt fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem impossible (hC : Drift.Limit C₀) (hr : 0 < r)
    (L : Limits p r b M H s a l B S d δ η vel)
    (N : Controls p m M b a s l U X E Q K S vel γ δ η)
    (hv : ∀ j, |v j| ≤ (m:ℝ)+1)
    (Z : Realized p m r M b D U X E d δ C₀ v) : False := by
  let _ : NeZero p := ⟨N.base.ne'⟩
  let _ := Z.fy
  let _ := Z.fz
  let _ := Z.fz'
  let _ := Z.fi
  obtain ⟨k,hk⟩ := Z.ratio
  exact Word.exclude hC L (landAt Z.track N hr) (orbit N Z.track hv)
    Z.track.read (entry Z.track N) (target N Z.track hv) Z.data Z.data' k hk Z.same

lemma rank_positive (hm : 2 ≤ m) : 0 < size m := by
  let j : Fin m := ⟨0,by omega⟩
  let x : Axis m := ⟨j,0,0⟩
  exact Fintype.card_pos_iff.mpr ⟨x⟩

end
end HeckeResearch.Scaling
end

section
/-! Reduction of the Delta moment obstruction to three sets of scalar inequalities. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scaling
noncomputable section

def Admits (p B P n m : ℕ) (K₀ C₀ : ℝ) : Prop :=
  ∃ t M b a s l H G : ℕ, ∃ C R L d δ Q K S vel γ η : ℝ,
    Feasible p B P t m M b K₀ C₀ C R L n d δ ∧
    Controls p m M b a s l (C*L) n (price C R n) Q K S vel γ δ η ∧
    Limits p (size m) b M H s a l G S d δ η vel

def Sufficient : Prop :=
  ∀ (p B P : ℕ), 2 < p → p.Prime → ∀ (K₀ C₀ : ℝ), 0 < K₀ → 1 ≤ C₀ →
    ∀ᶠ n : ℕ in atTop, Admits p B P n (2*HeckeShadow.order n) K₀ C₀

theorem reduction (num : Sufficient) : ∀ᶠ n : ℕ in atTop, HeckeShadow.goal n := by
  obtain ⟨p,hp,B,P,ρ,A⟩ := ground_exists
  obtain ⟨K₀,hK⟩ := Windows.universal
  obtain ⟨C₀,hC,hL⟩ := Drift.limit
  filter_upwards [num p B P A.odd hp.out K₀ C₀ hK.1 hC,
    Frozen.necessary (by norm_num : (0:ℝ)<1/2)] with n h hn
  by_contra hg
  obtain ⟨res,v,hres,hv,hd⟩ := hn hg
  rw [← sqrt_eq_rpow] at hd
  obtain ⟨t,M,b,a,s,l,H,G,C,R,L,d,δ,Q,K,S,vel,γ,η,hF,hT,hI⟩ := h
  obtain ⟨Z⟩ := feasible A hK hF hres hd
  apply impossible hL (rank_positive hF.deg) hI hT _ Z
  intro j
  exact (hv j).trans (by gcongr;omega)

end
end HeckeResearch.Scaling
end
