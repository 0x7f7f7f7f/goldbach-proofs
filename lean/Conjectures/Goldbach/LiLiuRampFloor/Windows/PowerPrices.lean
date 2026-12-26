import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Prices
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Powers

section

-- SPDX-License-Identifier: Apache-2.0
/-! One integer certificate for the positive Möbius rows of all four windows.
Each block underestimates log d and overestimates log y throughout the block.
The two running integers are the slope and the subtracted intercept. -/

open Finset ArithmeticFunction Conjectures.Goldbach.GmUnsmoothPsiApAux
open CentralRamp.Explicit.MassCheck CentralRamp.Explicit.PriceGrid

namespace CentralRamp.Hybrid.PowerGrid

def signedRoots : ℕ → ℕ → ℤ
  | 0, _ => 1
  | k+1, n =>
    if n = 1 then 1 else
    let p := smallFactor n
    let d := n / p
    if d % p = 0 then 0 else -2 * signedRoots k d

def coeff (n : ℕ) : ℕ :=
  if n % 2 = 0 then 0 else
  let t := (signedRoots 13 n).toNat
  if t = 0 then 0 else 5000 + 40*t + (250000*t/n + 1)

theorem signedRoots_eq (k n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 1048576)
    (hk : n < 2^(k+1)) (hs : Squarefree n) :
    signedRoots k n = moebius n * 2 ^ n.primeFactors.card := by
  induction k generalizing n with
  | zero =>
    have h : n = 1 := by omega
    simp [h,signedRoots]
  | succ k ih =>
    by_cases h1 : n = 1
    · simp [h1,signedRoots]
    let p := smallFactor n
    let d := n/p
    have hfac : p = n.minFac := smallFactor_eq (by omega) hu
    have hp : p.Prime := by rw [hfac]; exact Nat.minFac_prime h1
    have hdvd : p ∣ n := by rw [hfac]; exact Nat.minFac_dvd n
    have hpd : p*d = n := Nat.mul_div_cancel' hdvd
    have hd1 : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
    have hdu : d ≤ 1048576 := (Nat.div_le_self n p).trans hu
    have hdk : d < 2^(k+1) := by
      have hle : 2*d ≤ n := (Nat.mul_le_mul_right d hp.two_le).trans_eq hpd
      rw [pow_succ] at hk
      omega
    have hdvd' : d ∣ n := ⟨p, ((Nat.mul_comm d p).trans hpd).symm⟩
    have hc := Nat.coprime_of_squarefree_mul (show Squarefree (p*d) by rwa [hpd])
    have hz := mt Nat.dvd_of_mod_eq_zero (hp.coprime_iff_not_dvd.mp hc)
    have heq : signedRoots (k+1) n = -2 * signedRoots k d := by
      rw [signedRoots,ite_eq_right h1]
      exact ite_eq_right hz
    have hcard : n.primeFactors.card = 1 + d.primeFactors.card := by
      rw [← hpd, hc.primeFactors_mul, card_union_of_disjoint hc.disjoint_primeFactors,
        hp.primeFactors, card_singleton]
    have hμ : moebius n = -1 * moebius d := by
      rw [← hpd, isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime hp]
    rw [heq, ih d hd1 hdu hdk (hs.squarefree_of_dvd hdvd'), hμ, hcard, pow_add, pow_one]
    ring

theorem coeff_lower {d : ℕ} (hd : 1 ≤ d) (hu : d ≤ 9025) (ho : ¬ 2 ∣ d)
    (hμ : moebius d = 1) :
    5000 + 40*(2:ℝ)^d.primeFactors.card + 250000*(2:ℝ)^d.primeFactors.card/d ≤ coeff d := by
  have hs := moebius_ne_zero_iff_squarefree.mp (show moebius d ≠ 0 by rw [hμ]; decide)
  have ht : (signedRoots 13 d).toNat = 2 ^ d.primeFactors.card := by
    rw [signedRoots_eq 13 d hd (by omega) (by norm_num; omega) hs,hμ,one_mul]
    rw [show (2:ℤ)^d.primeFactors.card = ((2^d.primeFactors.card:ℕ):ℤ) by norm_cast,
      Int.toNat_natCast]
  have ht' : (2:ℕ)^d.primeFactors.card ≠ 0 := by positivity
  have h := mt Nat.dvd_of_mod_eq_zero ho
  simp only [coeff, ite_eq_right h, ht, ite_eq_right ht', Nat.cast_add]
  have hu' := div_upper (250000 * 2 ^ d.primeFactors.card) d hd
  push_cast at hu' ⊢
  exact add_le_add le_rfl hu'

def verify (w : ℕ) (out : Code) : ℕ → ℕ → Code → Bool
  | 0, _, s => decide (s = out)
  | n+1, a, s =>
    let z := extend coeff a w s
    decide (a+w ≤ 1200 ∨ z.1 * logHi (a+w) ≤ z.2 + 4200000000*a) &&
      verify w out n (a+w) z

structure Bound (a : ℕ) (s : Code) : Prop where
  pos : 1 ≤ a
  tracks : Tracks coeff s a
  bound : ∀ y : ℝ, 1200 ≤ y → y < a → globalCost coeff y ≤ 4200000000*y

theorem initial_bound : Bound 1 (0,0) := by
  refine ⟨le_rfl, ?_, ?_⟩
  · simp [Tracks,prefixCost,CentralRamp.Explicit.PriceGrid.line]
  · intro y hy hu
    norm_num at hu
    linarith

theorem Bound.advance {a w : ℕ} {s : Code} (h : Bound a s)
    (hp : a+w ≤ 1200 ∨ (extend coeff a w s).1 * logHi (a+w) ≤
      (extend coeff a w s).2 + 4200000000*a) :
    Bound (a+w) (extend coeff a w s) := by
  have ha := h.pos
  have hu : 1 ≤ a+w := by omega
  have ht := h.tracks.advance ha w
  refine ⟨hu,ht,?_⟩
  intro y hy he
  rcases lt_or_ge y (a:ℝ) with hlo | hlo
  · exact h.bound y hy hlo
  rcases hp with hsmall | hs
  · have h' : ((a+w:ℕ):ℝ) ≤ 1200 := by exact_mod_cast hsmall
    linarith
  let z := extend coeff a w s
  have hc : (z.1:ℝ)*logHi (a+w) ≤ z.2 + 4200000000*(a:ℝ) := by exact_mod_cast hs
  have hn : 1 ≤ y := by linarith
  have hb := (upper_mono coeff hn he).trans ((ht _ le_rfl).trans (line_upper z hu))
  change globalCost coeff y ≤ (z.1:ℝ) * logHi (a+w) - z.2 at hb
  linarith only [hb,hc,hlo]

theorem Bound.scan {a w n : ℕ} {s out : Code} (h : Bound a s)
    (hv : verify w out n a s = true) : Bound (a+w*n) out := by
  induction n generalizing a s with
  | zero =>
    simp only [verify,decide_eq_true_eq] at hv
    subst out
    simpa using h
  | succ n ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [Nat.mul_succ,show a+(w*n+w) = a+w+w*n by omega]
    exact ih (h.advance hv.1) hv.2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem at65 : Bound 65 (550460,994690145939) :=
  initial_bound.scan (w := 1) (n := 64) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem at257 : Bound 257 (1019365,3274484557493) :=
  at65.scan (w := 16) (n := 12) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem at1153 : Bound 1153 (2234749,11070551296363) :=
  at257.scan (w := 32) (n := 28) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem at1537 : Bound 1537 (2707672,14460558913837) :=
  at1153.scan (w := 64) (n := 6) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem at3073 : Bound 3073 (4453513,27895913826380) :=
  at1537.scan (w := 128) (n := 12) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem at5121 : Bound 5121 (6719250,46641158889133) :=
  at3073.scan (w := 256) (n := 8) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem at7169 : Bound 7169 (8930349,65872765698456) :=
  at5121.scan (w := 256) (n := 8) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem at9217 : Bound 9217 (11165360,85966057730430) :=
  at7169.scan (w := 256) (n := 8) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem cost_bound {y : ℝ} (hl : 1200 ≤ y) (hu : y ≤ 9025) :
    globalCost coeff y ≤ 4200000000*y :=
  at9217.bound y hl (by norm_num; linarith)

end CentralRamp.Hybrid.PowerGrid

/-! The grid majorizes a single coefficient independent of X. At D ≥ 1200,
√X ≥ 34D and log D ≥ 7. In particular, replacing the individual square
intervals by the full [√X/2, 5√X/6] is affordable. -/

open Finset ArithmeticFunction Conjectures.Goldbach.GmUnsmoothPsiApAux
open CentralRamp.Explicit CentralRamp.Explicit.MassCheck CentralRamp.Explicit.PriceGrid

namespace CentralRamp.Hybrid
noncomputable section

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem scale_logs {X : ℕ} (hl : 1200 ≤ root X) :
    7 ≤ Real.log (root X) ∧ 34*root X ≤ Real.sqrt X ∧
      Real.log (root X) * root X ≤ 0.22 * Real.sqrt X := by
  have hp : 0 < root X := by linarith
  have hl₀ : 7 ≤ Real.log (root X) := by
    have ha : (7000000:ℝ) ≤ logLo 1200 :=
      by exact_mod_cast (show 7000000 ≤ logLo 1200 by decide +kernel)
    have hb := (logLo_le_log_le_logHi (n := 1200) (by decide)).1
    have hc := Real.log_le_log (by norm_num : (0:ℝ) < ((1200:ℕ):ℝ))
      (show ((1200:ℕ):ℝ) ≤ root X by norm_num; exact hl)
    refine le_trans ?_ (hb.trans hc)
    rw [le_div_iff₀ (by norm_num)]
    exact le_trans (le_of_eq (by norm_num : (7:ℝ)*1000000 = 7000000)) ha
  let r := Real.sqrt (root X)
  have hr : 34 ≤ r := Real.le_sqrt_of_sq_le (by linarith)
  have hr₀ : 0 < r := by linarith
  have hsq : r^2 = root X := Real.sq_sqrt hp.le
  have hR : r*root X = Real.sqrt X := by
    rw [← pow_left_inj₀ (by positivity : 0 ≤ r*root X) (Real.sqrt_nonneg _)
      (by decide : 2 ≠ 0),mul_pow,hsq,Real.sq_sqrt (Nat.cast_nonneg X)]
    exact (show root X*root X^2 = root X^3 by ring).trans (root_cube X)
  have h34 : Real.log 34 ≤ 3.6 := by
    have ha : (logHi 34:ℝ) ≤ 3600000 :=
      by exact_mod_cast (show logHi 34 ≤ 3600000 by decide +kernel)
    have hb := (logLo_le_log_le_logHi (n := 34) (by decide)).2
    rw [show ((34:ℕ):ℝ) = 34 by norm_num] at hb
    refine hb.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    exact ha.trans_eq (by norm_num)
  have hlog : Real.log (root X) ≤ 0.22*r := by
    have hu := Real.log_le_sub_one_of_pos (show 0 < r/34 by positivity)
    rw [Real.log_div hr₀.ne' (by norm_num)] at hu
    rw [← hsq,Real.log_pow]
    push_cast
    linarith only [hu,h34,hr]
  rw [← hR,← mul_assoc]
  exact ⟨hl₀,mul_le_mul_of_nonneg_right hr hp.le,mul_le_mul_of_nonneg_right hlog hp.le⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem scaled_row {X d : ℕ} (hl : 1200 ≤ root X) (hd : 1 ≤ d) (hu : d ≤ 9025)
    (ho : ¬ 2 ∣ d) (hμ : moebius d = 1) :
    1000000 * rowCost X d (Real.sqrt X/3) ≤
      Real.sqrt X * Real.log (root X) * PowerGrid.coeff d := by
  obtain ⟨hL,hR,_⟩ := scale_logs hl
  have hL₀ : 0 ≤ Real.log (root X) := by linarith
  have hx : 0 < X := (root_cut X 1).mp ((Nat.one_le_floor_iff _).mpr (by linarith))
  have hlog : Real.log X = 3 * Real.log (root X) := by rw [log_root hx]; ring
  have hD : 1000000 * root X ≤ 5000 * (Real.sqrt X * Real.log (root X)) := by
    linarith only [hl,hR,mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg (X:ℝ))]
  have hR' : 1500000 ≤ 40 * Real.sqrt X := by linarith only [hl,hR]
  let Z := (2:ℝ)^d.primeFactors.card
  have hZ := mul_le_mul_of_nonneg_right hR' (show 0 ≤ Real.log (root X)*Z by
    dsimp [Z]; positivity)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (PowerGrid.coeff_lower hd hu ho hμ)
    (mul_nonneg (Real.sqrt_nonneg _) hL₀))
  rw [rowCost,hlog,mul_add]
  have he : 1000000 * (3 * Real.log (root X) / 2 * (Z * (1 + Real.sqrt X/3 / (2*d)))) =
      1500000 * (Real.log (root X)*Z) +
      Real.sqrt X * Real.log (root X) * (250000*Z/d) := by field_simp <;> ring
  rw [he]
  dsimp [Z] at hZ ⊢
  linarith only [hD,hZ]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem scaled_powerPrice {X : ℕ} (hl : 1200 ≤ root X) (hu : root X ≤ 9025) :
    1000000000000 * powerPrice X (root X) (Real.sqrt X/3) ≤
      Real.sqrt X * Real.log (root X) * globalCost PowerGrid.coeff (root X) := by
  have hL : 0 ≤ Real.log (root X) := Real.log_nonneg (by linarith)
  rw [powerPrice,sum_filter,globalCost,mul_sum,mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  have hdy := (Nat.le_floor_iff (by linarith : 0 ≤ root X)).mp hd₂
  have hp : (0:ℝ) < d := by exact_mod_cast hd₁
  have hlog := sub_nonneg.mpr (Real.log_le_log hp hdy)
  have hlog' := sub_nonneg.mpr (L_mono hp hdy)
  split
  next h =>
    have hd' : d ≤ 9025 := by exact_mod_cast hdy.trans hu
    have hrow := scaled_row hl hd₁ hd' h.1 h.2
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hrow hlog]
  next =>
    rw [mul_zero]
    positivity

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem compact_price {X : ℕ} (hl : 1200 ≤ root X) (hu : root X ≤ 9025) :
    powerPrice X (root X) (Real.sqrt X/3) + 11 * root X ≤ (X:ℝ)/3 * 0.0028 := by
  have hp : 0 ≤ root X := by linarith
  have hL : 0 ≤ Real.log (root X) := Real.log_nonneg (by linarith)
  have hs := (scaled_powerPrice hl hu).trans
    (mul_le_mul_of_nonneg_left (PowerGrid.cost_bound hl hu)
      (mul_nonneg (Real.sqrt_nonneg _) hL))
  have hlog := mul_le_mul_of_nonneg_left (scale_logs hl).2.2 (Real.sqrt_nonneg (X:ℝ))
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) X)
  have hlarge := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1200) hl 2) hp
  linarith only [hs,hlog,hsq,hlarge,root_cube X,hp]

end
end CentralRamp.Hybrid

end

section

-- SPDX-License-Identifier: Apache-2.0
/-! Merge cutoff differences at the same ambient modulus before charging
proper prime powers, primitive induction and the bounded correction. -/

open Finset ArithmeticFunction AquilaHinge GoldbachR581
open CentralRamp.Explicit CentralRamp.ZeroBridge CentralRamp.Edge
open Conjectures.Goldbach.GmUnsmoothPsiApAux (logHi logLo_le_log_le_logHi)

namespace CentralRamp.Hybrid
noncomputable section

private def rampForm (y : ℝ) (f : ℕ → ℝ) :=
  ∑ d ∈ Icc 1 ⌊y⌋₊, (Real.log y - Real.log d) * f d

private def traceRow (X : ℕ) (F : ∀ q, chars q → ℂ) (d : ℕ) :=
  sievedCoefficient X d * (liftedBlock X F d).re

private theorem trace_rows (X : ℕ) (y : ℝ) (F : ∀ q, chars q → ℂ) :
    (traces X y F).re = rampForm y (traceRow X F) := by
  rw [traces, ← weighted_conductor, Complex.re_sum, rampForm]
  refine sum_congr rfl fun d _ => ?_
  rw [Complex.real_smul,Complex.re_ofReal_mul,traceRow]
  ring

/-- The slack against any common majorant increases with the cutoff.
This holds even when the original rows have both signs. -/
private theorem rampForm_step {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    {f g : ℕ → ℝ} (h : ∀ d ∈ Icc 1 ⌊b⌋₊, f d ≤ g d) :
    rampForm b f - rampForm a f ≤ rampForm b g - rampForm a g := by
  have hs : Icc 1 ⌊a⌋₊ ⊆ Icc 1 ⌊b⌋₊ := Icc_subset_Icc le_rfl (Nat.floor_mono hab)
  have hm : rampForm a g - rampForm a f ≤ rampForm b g - rampForm b f := by
    unfold rampForm
    simp only [← sum_sub_distrib, ← mul_sub]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ =>
      (Real.log b - Real.log d) * (g d - f d)) hs ?_)
    · exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
        (sub_le_sub (Real.log_le_log (zero_lt_one.trans_le ha) hab) le_rfl)
        (sub_nonneg.mpr (h d (hs hd)))
    · intro d hd _
      obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
      have hp : (0:ℝ) < d := by exact_mod_cast hd₁
      have hu := (Nat.le_floor_iff (zero_le_one.trans (ha.trans hab))).mp hd₂
      exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log hp hu)) (sub_nonneg.mpr (h d hd))
  linarith only [hm]

private def posCost (X d : ℕ) : ℝ :=
  if ¬ 2 ∣ d ∧ moebius d = 1 then rowCost X d (Real.sqrt X/3) else 0

private theorem posCost_nonneg (X d : ℕ) : 0 ≤ posCost X d := by
  have h := Real.log_natCast_nonneg X
  unfold posCost rowCost root
  split <;> positivity

private theorem signed_row {X d : ℕ} (hx : 625^3 ≤ X) (ho : ¬ 2 ∣ d)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 4/125) :
    (moebius d:ℝ) * properRow (Edge.box X) (fun n => thirds X δ (Real.log n)) X d ≤
      posCost X d := by
  have hw := compact_unit (by exact_mod_cast (show 0 < X by omega) : (0:ℝ) < X) hδ hd
  by_cases h : moebius d = 1
  · have hs := moebius_ne_zero_iff_squarefree.mp (show moebius d ≠ 0 by rw [h]; decide)
    have hodd := Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr ho)
    have hsqrt : 5 ≤ Real.sqrt X :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (show 5^2 ≤ X by omega))
    have hpos : ¬ 2 ∣ d ∧ moebius d = 1 := ⟨ho,h⟩
    rw [posCost,ite_eq_left hpos, h, Int.cast_one, one_mul,
      show Real.sqrt X/3 = 5*Real.sqrt X/6 - Real.sqrt X/2 by ring]
    refine properRow_le (s := Edge.box X) (w := fun n => thirds X δ (Real.log n))
      hx hs hodd (a := Real.sqrt X/2) (b := 5*Real.sqrt X/6)
      (by linarith) (by linarith) box_ratio ?_ ?_ (fun n _ => (hw (Real.log n)).2)
    · intro n hn
      simp only [Edge.box,mem_filter,mem_Icc] at hn
      omega
    · intro n hn _ he
      refine square_support (Nat.cast_nonneg X) ?_ (box_upper n hn) he
      have hm := (mem_filter.mp hn).2.1
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (show X ≤ n*4 by omega)
  have hμ : (moebius d:ℝ) ≤ 0 := by
    rcases moebius_eq_or d with h0 | h1 | hneg
    · simp [h0]
    · exact (h h1).elim
    · simp [hneg]
  have hn := properRow_nonneg (s := Edge.box X) (w := fun n => thirds X δ (Real.log n))
    (fun n _ => (hw (Real.log n)).1) X d
  exact (mul_nonpos_of_nonpos_of_nonneg hμ hn).trans (posCost_nonneg X d)

private def composites (X : ℕ) := (Edge.box X).filter fun n => ¬ n.Prime

private theorem split_twist {X : ℕ} (hx : 0 < X) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 4/125)
    (q : ℕ) (χ : chars q) :
    mangoldtSum χ (thirds X δ) - primeTwist X δ q χ =
      twist (composites X) (mangoldtWeight (thirds X δ)) q χ := by
  rw [← twist_mangoldtSum (compact_off_box hx hδ hd)]
  unfold primeTwist Edge.support composites twist
  have hp : (∑ p ∈ (Edge.box X).filter Nat.Prime,
      mangoldtWeight (thirds X δ) p * χ (p : ZMod q)) =
      ∑ p ∈ (Edge.box X).filter Nat.Prime,
        ((Real.log p * thirds X δ (Real.log p) : ℝ) : ℂ) * χ (p : ZMod q) := by
    refine sum_congr rfl fun p hpr => ?_
    rw [mangoldtWeight, vonMangoldt_apply_prime (mem_filter.mp hpr).2]
  rw [← hp, ← sum_filter_add_sum_filter_not (Edge.box X) Nat.Prime, add_sub_cancel_left]

private theorem norm_lifted_correction {d : ℕ} [NeZero d] (X : ℕ)
    (G : ∀ q, chars q → ℂ) (hG : ∀ q : ℕ, 0 < q → ∀ χ : chars q, ‖G q χ‖ ≤ 1) :
    ‖liftedBlock X G d‖ ≤ (d.totient:ℝ) := by
  have hc : (univ : Finset (chars d)).card = d.totient := by
    rw [card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  unfold liftedBlock
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _χ : chars d, (1:ℝ) := by
      refine sum_le_sum fun χ _ => ?_
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
        (hG _ (Nat.pos_of_ne_zero χ.conductor_ne_zero) _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc,mul_one]

private theorem norm_induction {X d : ℕ} [NeZero d] (ho : ¬ 2 ∣ d) {δ : ℝ} (hδ : 0 < δ) :
    ‖nonunitBlock (composites X) (mangoldtWeight (thirds X δ)) X d‖ ≤
      (d.totient:ℝ)*Real.log d := by
  refine norm_nonunitBlock_mangoldt (s := composites X) X d ho
    (fun n hn k hk => box_ratio (X := X) n (mem_filter.mp hn).1 k (mem_filter.mp hk).1) ?_
  intro n _
  rw [mangoldtWeight, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (thirds_unit hδ X n)

private theorem row_decomp {X d : ℕ} [NeZero d] (hx : 0 < X) (hc : d.Coprime X)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 4/125) (F : ∀ q, chars q → ℂ) :
    liftedBlock X (fun q χ => F q χ - primeTwist X δ q χ) d =
      (d.totient:ℂ) * (properRow (Edge.box X) (fun n => thirds X δ (Real.log n)) X d : ℂ) +
      (nonunitBlock (composites X) (mangoldtWeight (thirds X δ)) X d +
        liftedBlock X (fun q χ => F q χ - mangoldtSum χ (thirds X δ)) d) := by
  let G := fun q (χ : chars q) => F q χ - mangoldtSum χ (thirds X δ)
  have he : (fun q χ => F q χ - primeTwist X δ q χ) =
      fun q χ => twist (composites X) (mangoldtWeight (thirds X δ)) q χ + G q χ := by
    funext q χ
    rw [← split_twist hx hδ hd]
    dsimp [G]
    ring
  have hl (H : ∀ q, chars q → ℂ) :
      liftedBlock X (fun q χ => H q χ + G q χ) d = liftedBlock X H d + liftedBlock X G d := by
    simp only [liftedBlock,mul_add,sum_add_distrib]
  have hap : ap (composites X) (mangoldtWeight (thirds X δ)) X d =
      (properRow (Edge.box X) (fun n => thirds X δ (Real.log n)) X d : ℂ) := by
    rw [ap,composites,filter_filter,properRow,Complex.ofReal_sum]
    rfl
  rw [he,hl (twist (composites X) (mangoldtWeight (thirds X δ))),
    liftedBlock_twist hc.symm,hap,add_assoc]

private theorem log_upper {d : ℕ} (hd : 1 ≤ d) (hu : (d:ℝ) ≤ 9025) : Real.log d ≤ 10 := by
  have h := (logLo_le_log_le_logHi (n := 9025) (by decide)).2
  have h' : (logHi 9025:ℝ) ≤ 10000000 :=
    by exact_mod_cast (show logHi 9025 ≤ 10000000 by decide +kernel)
  rw [show ((9025:ℕ):ℝ) = 9025 by norm_num] at h
  have hm := Real.log_le_log (by exact_mod_cast hd : (0:ℝ) < d) hu
  refine (hm.trans h).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  exact h'.trans_eq (by norm_num)

private theorem error_scaled {d : ℕ} (hd : 1 ≤ d) (hu : (d:ℝ) ≤ 9025)
    {u v : ℂ} (hu' : ‖u‖ ≤ (d.totient:ℝ)*Real.log d) (hv : ‖v‖ ≤ (d.totient:ℝ)) :
    (moebius d:ℝ) / d.totient * (u+v).re ≤ 11 := by
  have hp : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hμ : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  have hn : |(u+v).re| ≤ d.totient * (11:ℝ) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le u v).trans ?_)
    linarith only [hu',hv,mul_le_mul_of_nonneg_left (log_upper hd hu) hp.le]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_div,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']
  linarith only [hμ]

private theorem traceRow_le {X : ℕ} (hx : 625^3 ≤ X) (hu : root X ≤ 9025) (he : Even X)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 4/125) (F : ∀ q, chars q → ℂ)
    (hF : ∀ q : ℕ, 0 < q → ∀ χ : chars q, ‖F q χ - mangoldtSum χ (thirds X δ)‖ ≤ 1)
    (d : ℕ) (hm : d ∈ Icc 1 ⌊root X⌋₊) :
    traceRow X (fun q χ => F q χ - primeTwist X δ q χ) d ≤ posCost X d + 11 := by
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hm
  have : NeZero d := ⟨(show 0 < d from hd₁).ne'⟩
  have hs : (d:ℝ) ≤ 9025 := ((Nat.le_floor_iff (real_column_mem hm).2.1.le).mp hd₂).trans hu
  unfold traceRow
  by_cases hc : d.Coprime X
  · have ho : ¬ 2 ∣ d := by
      intro he'
      have := Nat.eq_one_of_dvd_coprimes hc he' (even_iff_two_dvd.mp he)
      omega
    have hp : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd₁
    have hv := norm_lifted_correction (d := d) X (fun q χ => F q χ - mangoldtSum χ (thirds X δ)) hF
    have hm' := error_scaled hd₁ hs (norm_induction (X := X) ho hδ) hv
    rw [row_decomp (by omega : 0 < X) hc hδ hd, Complex.add_re,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [sievedCoefficient,ArithmeticFunction.coe_mk,ite_eq_left hc]
    rw [mul_add, ← mul_assoc,div_mul_cancel₀ _ hp.ne']
    exact add_le_add (signed_row hx ho hδ hd) hm'
  · simp only [sievedCoefficient,ArithmeticFunction.coe_mk,ite_eq_right hc,zero_mul]
    exact add_nonneg (posCost_nonneg X d) (by norm_num)

private theorem rampForm_cost (X : ℕ) (hy : 1 ≤ root X) :
    rampForm (root X) (fun d => posCost X d + 11) ≤
      powerPrice X (root X) (Real.sqrt X/3) + 11 * root X := by
  simp only [rampForm,mul_add,sum_add_distrib,← sum_mul]
  rw [powerPrice,sum_filter]
  refine add_le_add (le_of_eq ?_) ?_
  · refine sum_congr rfl fun d _ => ?_
    rw [posCost,mul_ite,mul_zero]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (log_sum_le _ (zero_lt_one.trans_le hy)) (by norm_num)

set_option maxHeartbeats 800000 in
theorem fourTrace_le {X : ℕ} (hl : 1200 ≤ root X) (hu : root X ≤ 9025) (he : Even X)
    (F : TestFamily)
    (hF : ∀ δ : ℝ, 0 < δ → δ ≤ 4/125 → ∀ q : ℕ, 0 < q → ∀ χ : chars q,
      ‖F δ q χ - mangoldtSum χ (thirds X δ)‖ ≤ 1) :
    fourTrace X F - fourTrace X (primeTwist X) ≤
      powerPrice X (root X) (Real.sqrt X/3) + 11 * root X := by
  have hx : 625^3 ≤ X := (root_cut X 625).mp
    ((Nat.le_floor_iff (by linarith : 0 ≤ root X)).mpr (by norm_num; linarith))
  let G := fun δ d => traceRow X (fun q χ => F δ q χ - primeTwist X δ q χ) d
  let P := fun d => posCost X d + 11
  have step {δ a b : ℝ} (hδ : 0 < δ) (hd : δ ≤ 4/125)
      (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ root X) :
      rampForm b (G δ) - rampForm a (G δ) ≤ rampForm b P - rampForm a P := by
    refine rampForm_step ha hab ?_
    intro d hm
    exact traceRow_le hx hu he hδ hd (F δ) (hF δ hδ hd) d
      (Icc_subset_Icc le_rfl (Nat.floor_mono hb) hm)
  have h₁ := step (δ := 1/250) (a := 1) (b := 100) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by linarith)
  have h₂ := step (δ := 1/125) (a := 100) (b := 250) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith)
  have h₃ := step (δ := 2/125) (a := 250) (b := 600) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith)
  have h₄ := step (δ := 4/125) (a := 600) (b := root X) (by norm_num) le_rfl
    (by norm_num) (by linarith) le_rfl
  have hz (g : ℕ → ℝ) : rampForm 1 g = 0 := by simp [rampForm]
  simp only [hz,sub_zero] at h₁
  refine le_trans ?_ (rampForm_cost X (by linarith))
  rw [fourTrace_sub, fourTrace_by_cutoff]
  simp only [trace_rows]
  change rampForm 100 (G (1/250)) + (rampForm 250 (G (1/125)) - rampForm 100 (G (1/125))) +
    (rampForm 600 (G (2/125)) - rampForm 250 (G (2/125))) +
    (rampForm (root X) (G (4/125)) - rampForm 600 (G (4/125))) ≤ rampForm (root X) P
  linarith only [h₁,h₂,h₃,h₄]

/-- Any per-character remainder bounded by 1 may be included once in
the window, before forming the differences. The endpoints are real. -/
theorem compact_power_bound {X : ℕ} (hl : 1200 ≤ root X) (hu : root X ≤ 9025)
    (he : Even X) (F : TestFamily)
    (hF : ∀ δ : ℝ, 0 < δ → δ ≤ 4/125 → ∀ q : ℕ, 0 < q → ∀ χ : chars q,
      ‖F δ q χ - mangoldtSum χ (thirds X δ)‖ ≤ 1) :
    fourTrace X F - fourTrace X (primeTwist X) ≤ (X:ℝ)/3 * 0.0028 :=
  (fourTrace_le hl hu he F hF).trans (compact_price hl hu)

theorem compact_root_range {X : ℕ} (hl : 1440^3 ≤ X) (hu : X ≤ 87^6) :
    1200 ≤ root X ∧ root X ≤ 9025 := by
  have hr : 0 ≤ root X := by unfold root; positivity
  constructor
  · rw [← pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1200) hr (by decide : 3 ≠ 0), root_cube]
    exact_mod_cast (show 1200^3 ≤ X by omega)
  · rw [← pow_le_pow_iff_left₀ hr (by norm_num : (0:ℝ) ≤ 9025) (by decide : 3 ≠ 0), root_cube]
    exact_mod_cast (show X ≤ 9025^3 by omega)

theorem compact_power_sharp {X : ℕ} (hl : 1200 ≤ root X) (hu : root X ≤ 9025)
    (he : Even X) :
    fourTrace X (gamma X) - fourTrace X (primeTwist X) ≤ (X:ℝ)/3 * 0.0028 := by
  have hx : 128 ≤ X := by
    have h := (root_cut X 1200).mp
      ((Nat.le_floor_iff (by linarith : 0 ≤ root X)).mpr (by norm_num; exact hl))
    omega
  refine compact_power_bound hl hu he (gamma X) ?_
  intro δ hδ hd q hq χ
  have : NeZero q := ⟨hq.ne'⟩
  exact compact_trivial hx hδ hd χ

theorem compact_power {X : ℕ} (hl : 1440^3 ≤ X) (hu : X ≤ 87^6) (he : Even X) :
    fourTrace X (gamma X) - (X:ℝ)/1000 ≤ fourTrace X (primeTwist X) := by
  obtain ⟨ha,hb⟩ := compact_root_range hl hu
  have h := compact_power_sharp ha hb he
  linarith only [h, Nat.cast_nonneg (α := ℝ) X]

theorem compact_mangoldt {X : ℕ} (hl : 1440^3 ≤ X) (hu : X ≤ 87^6) (he : Even X) :
    fourTrace X (fun δ _ χ => mangoldtSum χ (thirds X δ)) - (X:ℝ)/1000 ≤
      fourTrace X (primeTwist X) := by
  obtain ⟨ha,hb⟩ := compact_root_range hl hu
  have h := compact_power_bound ha hb he (fun δ _ χ => mangoldtSum χ (thirds X δ))
    (by intros; simp)
  linarith only [h, Nat.cast_nonneg (α := ℝ) X]

end
end CentralRamp.Hybrid

end
