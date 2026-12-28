import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.BaseMeasure
-- SPDX-License-Identifier: Apache-2.0

@[local simp] private theorem modulusCastSigned01 (n : ℕ) : (n : ZMod n) = 0 := ZMod.natCast_self n

/- Source module RedTeamBHeckeSignedResidual.Fibers. -/
namespace SignedDelta
/-!
Orthogonal cancellation for two *different* weights, using the actual
sizes of the residue fibers, including incomplete periods.
-/

namespace HeckeSigned

open Finset GoldbachProjectionBDH

noncomputable section

def tau (p : ℕ) : ℤ :=
  ((Polynomial.X : Polynomial ℤ) *
    (∏ j ∈ Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff p

def mark (s : Bool) (p : ℕ) : ℝ :=
  if p.Prime ∧ decide (0 ≤ tau p) = s then Real.log p else 0

def signed (p : ℕ) : ℝ :=
  if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0

def avg (a : ℕ → ℝ) (n q k : ℕ) :=
  (∑ i ∈ F n q (k % q), a i) / ((F n q (k % q)).card:ℝ)

def gram (s t : Bool) (n q : ℕ) :=
  ∑ k ∈ range (n+1), avg (mark s) n q k * avg (mark t) n q (n-k)

def leftover (s t : Bool) (n q : ℕ) :=
  ∑ k ∈ range (n+1),
    (mark s k - avg (mark s) n q k) * (mark t (n-k) - avg (mark t) n q (n-k))

def miss (n : ℕ) : Prop := ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n

theorem mirror_mod {n k q : ℕ} (hq : 0 < q) (hk : k ≤ n) :
    (n-k) % q = refl n q (k % q) := by
  change n-k ≡ n+q-k % q [MOD q]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_sub hk, Nat.cast_sub (show k % q ≤ n+q by have := Nat.mod_lt k hq; omega)]
  push_cast
  simp

theorem partition {q : ℕ} (n : ℕ) (hq : 0 < q) (g : ℕ → ℝ) :
    ∑ r ∈ range q, ∑ k ∈ F n q r, g k = ∑ k ∈ range (n+1), g k :=
  sum_fiberwise_of_maps_to (g := fun k => k % q) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)) g

theorem flip (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ range (n+1), g (n-k) = ∑ k ∈ range (n+1), g k := by
  simpa only [Nat.add_sub_cancel] using sum_range_reflect g (n+1)

theorem centered (S : Finset ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ S, (a i - (∑ j ∈ S, a j) / (S.card:ℝ)) = 0 := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  have hc : (S.card:ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc, sub_self]

theorem orthogonal (a b : ℕ → ℝ) (n q : ℕ) (hq : 0 < q) :
    (∑ k ∈ range (n+1), (a k - avg a n q k) * avg b n q (n-k)) = 0 := by
  rw [← partition n hq]
  refine sum_eq_zero fun r _ => ?_
  let u := (∑ j ∈ F n q (refl n q r), b j) / ((F n q (refl n q r)).card:ℝ)
  calc
    _ = ∑ k ∈ F n q r, (a k - (∑ j ∈ F n q r, a j) / ((F n q r).card:ℝ)) * u := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hm,he⟩ := mem_filter.mp hk
      have hl : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
      unfold avg u
      rw [mirror_mod hq hl, he]
    _ = 0 := by rw [← sum_mul, centered, zero_mul]

theorem decomposition (a b : ℕ → ℝ) (n q : ℕ) (hq : 0 < q) :
    (∑ k ∈ range (n+1),
      (a k - avg a n q k) * (b (n-k) - avg b n q (n-k))) =
    (∑ k ∈ range (n+1), a k * b (n-k)) -
      ∑ k ∈ range (n+1), avg a n q k * avg b n q (n-k) := by
  have h₂ : (∑ k ∈ range (n+1), (b (n-k) - avg b n q (n-k)) * avg a n q k) = 0 := by
    rw [← flip n (fun k => (b (n-k) - avg b n q (n-k)) * avg a n q k)]
    refine Eq.trans ?_ (orthogonal b a n q hq)
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hk))]
  have alg (x y u v : ℝ) :
      (x-u)*(y-v) = x*y - u*v - (x-u)*v - (y-v)*u := by ring
  simp_rw [alg (a _) (b _) (avg a _ _ _) (avg b _ _ _), sum_sub_distrib]
  rw [orthogonal a b n q hq, h₂, sub_zero, sub_zero]

theorem cancelling (n q : ℕ) (hq : 0 < q) (hm : miss n) (s t : Bool) :
    leftover s t n q = -(gram s t n q) := by
  have h : (∑ k ∈ range (n+1), mark s k * mark t (n-k)) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have hl := Nat.le_of_lt_succ (mem_range.mp hk)
    unfold mark
    split_ifs with h₁ h₂
    · exact False.elim (hm ⟨k,n-k,h₁.1,h₂.1,Nat.add_sub_of_le hl⟩)
    all_goals simp
  unfold leftover gram
  rw [decomposition _ _ _ _ hq, h, zero_sub]

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Transfer. -/
namespace SignedDelta
/-!
A common error budget for every ordered sign pair. The positive part of
the local model is constant wherever both of its factors are nonzero.
This prevents a loss from an upper bound for q / φ(q).
-/

namespace HeckeSigned

open Finset GoldbachProjectionBDH GoldbachMajorArc

noncomputable section

def variance (n q : ℕ) :=
  ∑ r ∈ range q, (∑ p ∈ F n q r, signed p)^2 / ((F n q r).card:ℝ)

def model (_n q k : ℕ) := unitModel q (k % q)

def loss (n q k : ℕ) : ℝ :=
  (avg primeWeight n q k - model n q k)^2 + (avg signed n q k)^2

def sign (s : Bool) : ℝ := if s then 1 else -1

theorem variance_pos (n q : ℕ) : 0 ≤ variance n q :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem pointwise_split (s : Bool) (p : ℕ) :
    2 * mark s p = primeWeight p + sign s * signed p := by
  cases s <;> by_cases hp : p.Prime <;> by_cases h : 0 ≤ tau p <;>
    simp [mark, primeWeight, sign, signed, hp, h] <;> ring

theorem split_avg (s : Bool) (n q k : ℕ) :
    2 * avg (mark s) n q k = avg primeWeight n q k + sign s * avg signed n q k := by
  unfold avg
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  exact congrArg (fun t => t / ((F n q (k % q)).card:ℝ))
    (sum_congr rfl fun p _ => pointwise_split s p)

theorem avg_nonneg (s : Bool) (n q k : ℕ) : 0 ≤ avg (mark s) n q k := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro i _
  unfold mark
  split
  · exact Real.log_natCast_nonneg _
  exact le_rfl

theorem loss_majorizes (s : Bool) (n q k : ℕ) :
    (2 * avg (mark s) n q k - model n q k)^2 ≤ 2 * loss n q k := by
  rw [split_avg, loss]
  cases s
  · simp only [sign, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    nlinarith only [sq_nonneg (avg primeWeight n q k - model n q k + avg signed n q k)]
  · simp only [sign, ↓reduceIte, one_mul]
    nlinarith only [sq_nonneg (avg primeWeight n q k - model n q k - avg signed n q k)]

theorem local_bound (s t : Bool) (n q k j : ℕ) :
    4 / 5 * (model n q k * model n q j) ≤
      4 * (avg (mark s) n q k * avg (mark t) n q j) + 4 * (loss n q k + loss n q j) := by
  have hr : model n q k = model n q j ∨ model n q k * model n q j = 0 := by
    unfold model unitModel
    split_ifs <;> simp
  rcases hr with h | h
  · have a := loss_majorizes s n q k
    have b := loss_majorizes t n q j
    rw [h] at a ⊢
    let x := 2 * avg (mark s) n q k
    let y := 2 * avg (mark t) n q j
    let z := model n q j
    have h₁ := sq_nonneg (5 * (x+y) - 8*z)
    have h₂ := sq_nonneg (x-y)
    dsimp [x,y,z] at h₁ h₂
    linarith only [h₁,h₂,a,b]
  rw [h, mul_zero]
  have h₁ := avg_nonneg s n q k
  have h₂ := avg_nonneg t n q j
  unfold loss
  positivity

theorem sum_model (n q : ℕ) (hq : 0 < q) :
    (∑ k ∈ range (n+1), model n q k * model n q (n-k)) = K n q := by
  rw [← partition n hq]
  refine sum_congr rfl fun r _ => ?_
  have he :
      (∑ k ∈ F n q r, model n q k * model n q (n-k)) =
      ∑ _k ∈ F n q r, unitModel q r * unitModel q (refl n q r) := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hm,hr⟩ := mem_filter.mp hk
    unfold model
    rw [mirror_mod hq (Nat.le_of_lt_succ (mem_range.mp hm)), hr]
  rw [he, sum_const, nsmul_eq_mul, mul_assoc]

theorem sum_loss (n q : ℕ) (hq : 0 < q) :
    (∑ k ∈ range (n+1), loss n q k) = energy n q + variance n q := by
  rw [← partition n hq]
  unfold energy variance
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  let c := ((F n q r).card : ℝ)
  let m := ∑ i ∈ F n q r, primeWeight i
  let a := ∑ i ∈ F n q r, signed i
  let u := unitModel q r
  have h : (∑ k ∈ F n q r, loss n q k) =
      ∑ _k ∈ F n q r, ((m/c - u)^2 + (a/c)^2) := by
    refine sum_congr rfl fun k hk => ?_
    unfold loss avg model
    rw [(mem_filter.mp hk).2]
  rw [h, sum_const, nsmul_eq_mul]
  change c * ((m/c - u)^2 + (a/c)^2) = (m-c*u)^2/c + a^2/c
  by_cases hc : c = 0
  · simp [hc]
  field_simp

theorem transfer (s t : Bool) (n q : ℕ) (hq : 0 < q) :
    4/5 * K n q ≤ 4 * gram s t n q + 8 * (energy n q + variance n q) := by
  have h := sum_le_sum (s := range (n+1)) fun k _ => local_bound s t n q k (n-k)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib,
    flip n (loss n q), sum_loss _ _ hq, sum_model _ _ hq] at h
  unfold gram
  linarith only [h]

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Minorant. -/
namespace SignedDelta
/-!
One-sided polynomial for the sign of the actual integer coefficient.
The polynomial agrees to first order at ±1/2 and ±5/6, and vanishes
at zero. Its two factorizations certify the bounds on both half-lines.
-/

namespace HeckeSigned

open Finset GoldbachMajorArc

noncomputable section

def eigen (p : ℕ) : ℝ := (tau p : ℝ) / (2 * (p:ℝ) ^ (11/2:ℝ))

def minor (x : ℝ) : ℝ :=
  x * (2*x+1)^2 * (6*x+5)^2 *
    (45915 + 154592*(-x) + 182388*(-x)^2 + 73728*(-x)^3) / 640000

def mean : ℝ := 207/625

theorem minor_neg {x : ℝ} (hx : x ≤ 0) : minor x ≤ 0 := by
  have ht : 0 ≤ -x := by linarith
  unfold minor
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
  apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg _)

theorem minor_le (x : ℝ) : minor x ≤ 1 := by
  rcases le_total x 0 with hx|hx
  · exact (minor_neg hx).trans zero_le_one
  apply sub_nonneg.mp
  rw [show 1 - minor x = (2*x-1)^2 * (6*x-5)^2 *
    (73728*x^4 + 210828*x^3 + 230432*x^2 + 117925*x + 25600) / 640000 by
      unfold minor; ring]
  positivity

def lowerWt (s : Bool) (p : ℕ) : ℝ := primeWeight p * minor (sign s * eigen p)
def fluct (s : Bool) (p : ℕ) : ℝ := lowerWt s p - mean * primeWeight p

theorem mismatch (s : Bool) (p : ℕ) (h : decide (0 ≤ tau p) ≠ s) :
    sign s * eigen p ≤ 0 := by
  cases s
  · have ht : 0 ≤ tau p := by simpa using h
    have ht' : (0:ℝ) ≤ tau p := by exact_mod_cast ht
    simp only [sign,Bool.false_eq_true,↓reduceIte,neg_one_mul,neg_nonpos,eigen]
    positivity
  have ht : tau p < 0 := by simpa using h
  have ht' : (tau p:ℝ) ≤ 0 := by exact_mod_cast ht.le
  simp only [sign,↓reduceIte,one_mul,eigen]
  exact div_nonpos_of_nonpos_of_nonneg ht' (by positivity)

theorem lowerWt_le (s : Bool) (p : ℕ) : lowerWt s p ≤ mark s p := by
  unfold lowerWt primeWeight mark
  by_cases hp : Nat.Prime p
  · rw [ite_eq_left hp]
    split
    · exact mul_le_of_le_one_right (Real.log_natCast_nonneg _) (minor_le _)
    next h =>
      exact mul_nonpos_of_nonneg_of_nonpos (Real.log_natCast_nonneg _)
        (minor_neg (mismatch s p (fun he => h ⟨hp,he⟩)))
  simp [hp]

def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2*x
  | j+2, x => 2*x * cheb (j+1) x - cheb j x

def coeff : ℕ → ℝ
  | 1 => 25189/64000
  | 2 => 61/625
  | 3 => -33643/256000
  | 4 => -83/625
  | 5 => 11979/256000
  | 6 => 9/250
  | 7 => -6399/256000
  | 8 => -81/1250
  | _ => 0

theorem minor_expansion (s : Bool) (x : ℝ) :
    minor (sign s * x) - mean =
      ∑ j ∈ range 9, coeff j * sign s ^ j * cheb j x := by
  cases s <;>
    simp only [sum_range_succ,sum_range_zero,sign,Bool.false_eq_true,↓reduceIte,
      coeff,cheb,minor,mean] <;> ring

def heckeWt (j p : ℕ) : ℝ := primeWeight p * cheb j (eigen p)

theorem fluct_decomposition (s : Bool) (p : ℕ) :
    fluct s p = ∑ j ∈ range 9, coeff j * sign s ^ j * heckeWt j p := by
  rw [fluct,lowerWt,mul_comm mean,← mul_sub,minor_expansion,mul_sum]
  exact sum_congr rfl fun j _ => by unfold heckeWt; ring

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Positive. -/
namespace SignedDelta
namespace HeckeSigned

open Finset Filter GoldbachProjectionBDH

noncomputable section

def base (n : ℕ) := n/(Nat.log 2 n)^8
def block (n : ℕ) := Ioc (base n) (2 * base n)
def goodAt (n q : ℕ) : Prop := ∀ s t : Bool,
  (n:ℝ)/16 < gram s t n q ∧ (miss n → leftover s t n q = -(gram s t n q))

theorem block_range {n q : ℕ} (hn : 4 ≤ n) (hq : q ∈ block n) :
    0 < q ∧ 16 * q ≤ n := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hq
  have hg : 2 ≤ Nat.log 2 n := (show 2 ≤ Nat.log 2 4 by decide).trans (Nat.log_mono_right hn)
  have hp : 32 ≤ (Nat.log 2 n)^8 := (show 32 ≤ (2:ℕ)^8 by decide).trans
    (Nat.pow_le_pow_left hg _)
  have hd : base n * 32 ≤ n := (Nat.mul_le_mul_left (base n) hp).trans
    (Nat.div_mul_le_self _ _)
  omega

/-- Endpoint rounding only costs q times the local main term. -/
theorem model_lower {n q : ℕ} (he : Even n) (hq : 0 < q) (hsmall : 16 * q ≤ n) :
    15 * (n:ℝ) / 32 ≤ K n q := by
  have hr : 16 * (q:ℝ) ≤ n := by exact_mod_cast hsmall
  have hm : (1:ℝ)/2 ≤ mainTerm n q := GoldbachBDHLocalFloor.lower n q he hq
  have hs : |K n q - ((n+1:ℕ):ℝ) * mainTerm n q| ≤ q * mainTerm n q := by
    have h := Rounding.singular n q hq
    change |K n q - ((n+1:ℕ):ℝ) * (q:ℝ) * (good n q).card / (q.totient:ℝ)^2| ≤
      ((q:ℝ)/q.totient)^2 * (good n q).card at h
    unfold mainTerm
    convert h using 1
    · congr 2
      ring
    rw [div_pow]
    ring
  push_cast at hs
  have hnq : (0:ℝ) ≤ (n:ℝ) + 1 - q := by linarith [Nat.cast_nonneg (α:=ℝ) q]
  linarith only [(abs_le.mp hs).1, mul_le_mul_of_nonneg_left hm hnq, hr]

theorem failure_cost {n q : ℕ} (hn : 4 ≤ n) (he : Even n)
    (hq : q ∈ block n) (hbad : ¬ goodAt n q) :
    (n:ℝ)/64 ≤ energy n q + variance n q := by
  obtain ⟨hq0,hsmall⟩ := block_range hn hq
  by_contra! hlo
  apply hbad
  intro s t
  refine ⟨?_,fun hm => cancelling n q hq0 hm s t⟩
  linarith only [hlo, transfer s t n q hq0, model_lower he hq0 hsmall]

def quota (n : ℕ) := (n:ℝ) * base n / (128 * Real.log (Real.log n))

open scoped Classical in
theorem exceptional {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (hU : (∑ q ∈ block n, energy n q) ≤ quota n)
    (hV : (∑ q ∈ block n, variance n q) ≤ quota n) :
    (((block n).filter (fun q => ¬ goodAt n q)).card:ℝ) ≤
      (base n:ℝ) / Real.log (Real.log n) := by
  classical
  let bad := (block n).filter (fun q => ¬ goodAt n q)
  have h₁ : (bad.card:ℝ) * ((n:ℝ)/64) ≤ quota n + quota n := by
    calc
      _ = ∑ _ ∈ bad, (n:ℝ)/64 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ bad, (energy n q + variance n q) := by
        refine sum_le_sum fun q hq => ?_
        exact failure_cost hn he (mem_filter.mp hq).1 (mem_filter.mp hq).2
      _ ≤ ∑ q ∈ block n, (energy n q + variance n q) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
          (add_nonneg) (energy_pos n q) (variance_pos n q)
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hU hV
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (n:ℝ)/64)
  refine h₁.trans (le_of_eq ?_)
  unfold quota
  ring

theorem eventually_quota (C : ℝ) (b : ℕ) (hb : 2 ≤ b) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ) * base n / (Real.log n)^b ≤ quota n := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_ge_atTop 2, hlog.eventually_ge_atTop (128*C)]
    with n h1 h2
  change 2 ≤ Real.log n at h1
  change 128*C ≤ Real.log n at h2
  have hpos : 1 < Real.log n := by linarith
  have hl : 0 < Real.log n := by linarith
  have ht := Real.log_pos hpos
  have hh : 128 * C * Real.log (Real.log n) ≤ (Real.log n)^b := by
    calc
      _ ≤ Real.log n * Real.log (Real.log n) := mul_le_mul_of_nonneg_right h2 ht.le
      _ ≤ Real.log n * Real.log n := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos hl]) hl.le
      _ ≤ (Real.log n)^b := by rw [← sq]; exact pow_le_pow_right₀ hpos.le hb
  unfold quota
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ) * base n)]

theorem unsigned_quota : ∀ᶠ n : ℕ in atTop, (∑ q ∈ block n, energy n q) ≤ quota n := by
  obtain ⟨C,_,h⟩ := energy_rate
  filter_upwards [h, eventually_quota C 5 (by decide)] with n hn hc
  exact le_trans hn hc

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Euler. -/
namespace SignedDelta
/-!
Keeping 4 and 6 out of the Euler product improves the elementary
one-half lower bound to 75/128. This extra margin makes a polynomial
of degree eight sufficient for the lower-bound argument.
-/

namespace HeckeSigned

open Finset GoldbachProjectionBDH

noncomputable section

def factor (p : ℕ) : ℝ := if 3 ≤ p then 1 - 1 / ((p:ℝ)-1)^2 else 1

theorem factor_range (p : ℕ) : 0 ≤ factor p ∧ factor p ≤ 1 := by
  unfold factor
  split
  next hp =>
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
    have hb : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith
    exact ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr hb),
      sub_le_self _ (by positivity)⟩
  exact ⟨zero_le_one,le_rfl⟩

theorem factor_product (m : ℕ) :
    ∏ p ∈ range (m+3), factor p = ((m:ℝ)+2)/(2*((m:ℝ)+1)) := by
  induction m with
  | zero => norm_num [prod_range_succ, factor]
  | succ m ih =>
    rw [show (m+1)+3 = m+3+1 by omega, prod_range_succ, ih, factor, ite_eq_left (by omega)]
    push_cast
    have h₀ : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
    have h₁ : 0 < (m:ℝ)+3-1 := by linarith
    field_simp
    ring

theorem prime_factor_floor (q : ℕ) (hq : 0 < q) :
    (75:ℝ)/128 ≤ ∏ p ∈ q.primeFactors, factor p := by
  let S := insert 4 (insert 6 q.primeFactors)
  have hs : S ⊆ range ((q+5)+3) := by
    intro p hp
    rw [mem_range]
    rcases mem_insert.mp hp with rfl | hp
    · omega
    rcases mem_insert.mp hp with rfl | hp
    · omega
    have h := Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hl : 1/2 ≤ ∏ p ∈ S, factor p := by
    apply le_trans _ (prod_le_prod_of_subset_of_le_one₀ hs
      (fun p _ => (factor_range p).1) (fun p _ _ => (factor_range p).2))
    rw [factor_product,le_div_iff₀ (by positivity)]
    push_cast
    linarith
  have h₄ : 4 ∉ q.primeFactors :=
    fun h => (by decide : ¬ Nat.Prime 4) (Nat.prime_of_mem_primeFactors h)
  have h₆ : 6 ∉ q.primeFactors :=
    fun h => (by decide : ¬ Nat.Prime 6) (Nat.prime_of_mem_primeFactors h)
  unfold S at hl
  rw [prod_insert (by simp [h₄]),prod_insert h₆,show factor 4 = 8/9 by norm_num [factor],
    show factor 6 = 24/25 by norm_num [factor]] at hl
  linarith

theorem strong_floor (n q : ℕ) (he : Even n) (hq : 0 < q) :
    (75:ℝ)/128 ≤ mainTerm n q := by
  have h := Conjectures.Goldbach.CosetNormalizedEuler n q hq
  change mainTerm n q = _ at h
  rw [h]
  refine (prime_factor_floor q hq).trans
    (prod_le_prod₀ (fun p _ => (factor_range p).1) ?_)
  intro p hp
  have hp' := (Nat.prime_of_mem_primeFactors hp).two_le
  by_cases ht : p = 2
  · subst p; norm_num [factor,he.two_dvd]
  have hp3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hp0 : 0 < (p:ℝ) - 1 := by linarith
  rw [factor,ite_eq_left (by omega)]
  split <;> field_simp <;> nlinarith

theorem strong_model {n q : ℕ} (hn : 8 ≤ n) (he : Even n) (hq : q ∈ block n) :
    29 * (n:ℝ) / 50 ≤ K n q := by
  obtain ⟨hq0,_⟩ := block_range (by omega) hq
  have hh : 512 ≤ (Nat.log 2 n)^8 := (show 512 ≤ (Nat.log 2 8)^8 by decide).trans
    (Nat.pow_le_pow_left (Nat.log_mono_right hn) _)
  have hd : base n * 512 ≤ n :=
    (Nat.mul_le_mul_left (base n) hh).trans (Nat.div_mul_le_self _ _)
  have hq' := (mem_Ioc.mp hq).2
  have hr : 256 * (q:ℝ) ≤ n := by exact_mod_cast (show 256*q ≤ n by omega)
  have hm := strong_floor n q he hq0
  have hs : |K n q - ((n+1:ℕ):ℝ) * mainTerm n q| ≤ q * mainTerm n q := by
    have h := Rounding.singular n q hq0
    change |K n q - ((n+1:ℕ):ℝ) * (q:ℝ) * (good n q).card / (q.totient:ℝ)^2| ≤
      ((q:ℝ)/q.totient)^2 * (good n q).card at h
    unfold mainTerm
    convert h using 1
    · congr 2
      ring
    rw [div_pow]
    ring
  push_cast at hs
  have hnq : (0:ℝ) ≤ (n:ℝ)+1-q := by linarith [Nat.cast_nonneg (α:=ℝ) q]
  linarith only [(abs_le.mp hs).1,mul_le_mul_of_nonneg_left hm hnq,hr,Nat.cast_nonneg (α:=ℝ) q]

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.LowerModel. -/
namespace SignedDelta
namespace HeckeSigned

open Finset GoldbachMajorArc GoldbachProjectionBDH

noncomputable section

def projEnergy (f : ℕ → ℝ) (n q : ℕ) :=
  ∑ r ∈ range q, (∑ p ∈ F n q r, f p)^2 / ((F n q r).card:ℝ)

def lowerLoss (s : Bool) (n q k : ℕ) : ℝ :=
  (avg primeWeight n q k - model n q k)^2 + (avg (fluct s) n q k)^2

theorem proj_nonneg (f : ℕ → ℝ) (n q : ℕ) : 0 ≤ projEnergy f n q :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem avg_lowerWt (s : Bool) (n q k : ℕ) :
    avg (lowerWt s) n q k ≤ avg (mark s) n q k :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => lowerWt_le s i) (Nat.cast_nonneg _)

theorem fluct_avg (s : Bool) (n q k : ℕ) :
    avg (fluct s) n q k = avg (lowerWt s) n q k - mean * avg primeWeight n q k := by
  unfold avg fluct
  rw [sum_sub_distrib,← mul_sum,sub_div,mul_div_assoc]

theorem lowerLoss_bound (s : Bool) (n q k : ℕ) :
    (max 0 (avg (lowerWt s) n q k) - mean * model n q k)^2 ≤ 2 * lowerLoss s n q k := by
  have hm : 0 ≤ mean * model n q k := by
    unfold mean model unitModel
    split <;> positivity
  let x := avg (lowerWt s) n q k
  let v := avg primeWeight n q k
  let z := model n q k
  change (max 0 x - mean * z)^2 ≤ 2 * lowerLoss s n q k
  calc
    _ ≤ (x - mean * z)^2 := by
      rcases le_total x 0 with h|h
      · rw [max_eq_left h]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ mean*z from hm)]
      rw [max_eq_right h]
    _ ≤ 2 * ((v-z)^2 + (x - mean*v)^2) := by
      have h := sq_nonneg (mean * (v-z) - (x-mean*v))
      unfold mean at *
      linarith only [h,sq_nonneg (v-z)]
    _ = _ := by rw [lowerLoss,fluct_avg]

theorem quad_gram (a b z : ℝ) :
    109/1000 * (z*z) ≤ a*b + 100*((a-mean*z)^2 + (b-mean*z)^2) := by
  have h₁ := sq_nonneg (201*(a+b)-400*mean*z)
  have h₂ := sq_nonneg (a-b)
  unfold mean at *
  linarith only [h₁,h₂,sq_nonneg z]

theorem local_lower (s t : Bool) (n q k j : ℕ) :
    109/1000 * (model n q k * model n q j) ≤
      avg (mark s) n q k * avg (mark t) n q j +
      200 * (lowerLoss s n q k + lowerLoss t n q j) := by
  have h₁ := avg_nonneg s n q k
  have h₂ := avg_nonneg t n q j
  have hr : model n q k = model n q j ∨ model n q k * model n q j = 0 := by
    unfold model unitModel
    split_ifs <;> simp
  rcases hr with h|h
  · have hs := lowerLoss_bound s n q k
    have ht := lowerLoss_bound t n q j
    have hu := quad_gram (max 0 (avg (lowerWt s) n q k))
      (max 0 (avg (lowerWt t) n q j)) (model n q j)
    have hp := mul_le_mul (max_le h₁ (avg_lowerWt s n q k))
      (max_le h₂ (avg_lowerWt t n q j)) (le_max_left _ _) h₁
    rw [h] at hs ⊢
    linarith only [hu,hs,ht,hp]
  rw [h,mul_zero]
  unfold lowerLoss
  positivity

theorem sum_lowerLoss (s : Bool) (n q : ℕ) (hq : 0 < q) :
    ∑ k ∈ range (n+1), lowerLoss s n q k = energy n q + projEnergy (fluct s) n q := by
  rw [← partition n hq]
  unfold energy projEnergy
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  let c := ((F n q r).card : ℝ)
  let m := ∑ i ∈ F n q r, primeWeight i
  let a := ∑ i ∈ F n q r, fluct s i
  let u := unitModel q r
  have h : (∑ k ∈ F n q r, lowerLoss s n q k) =
      ∑ _k ∈ F n q r, ((m/c-u)^2 + (a/c)^2) := by
    refine sum_congr rfl fun k hk => ?_
    unfold lowerLoss avg model
    rw [(mem_filter.mp hk).2]
  rw [h,sum_const,nsmul_eq_mul]
  change c * ((m/c-u)^2 + (a/c)^2) = (m-c*u)^2/c + a^2/c
  by_cases hc : c = 0
  · simp [hc]
  field_simp

theorem lower_transfer (s t : Bool) (n q : ℕ) (hq : 0 < q) :
    109/1000 * K n q ≤ gram s t n q +
      200 * ((energy n q + projEnergy (fluct s) n q) +
             (energy n q + projEnergy (fluct t) n q)) := by
  have h := sum_le_sum (s := range (n+1)) fun k _ => local_lower s t n q k (n-k)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib,flip n (lowerLoss t n q),
    sum_lowerLoss _ _ _ hq,sum_lowerLoss _ _ _ hq,sum_model _ _ hq] at h
  exact h

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.LowerExceptional. -/
namespace SignedDelta
namespace HeckeSigned

open Finset Filter GoldbachProjectionBDH

noncomputable section

def totalError (n q : ℕ) := energy n q + projEnergy (fluct false) n q + projEnergy (fluct true) n q

theorem totalError_nn (n q : ℕ) : 0 ≤ totalError n q :=
  (add_nonneg) (add_nonneg (energy_pos n q) (proj_nonneg _ _ _)) (proj_nonneg _ _ _)

theorem error_le_total (s : Bool) (n q : ℕ) :
    energy n q + projEnergy (fluct s) n q ≤ totalError n q := by
  cases s <;> unfold totalError <;>
    linarith only [proj_nonneg (fluct true) n q,proj_nonneg (fluct false) n q]

theorem lower_failure {n q : ℕ} (hn : 8 ≤ n) (he : Even n)
    (hq : q ∈ block n) (hbad : ¬ goodAt n q) :
    (n:ℝ)/2000000 ≤ totalError n q := by
  have hq0 := (block_range (by omega) hq).1
  by_contra! hs
  apply hbad
  intro s t
  refine ⟨?_,fun hm => cancelling n q hq0 hm s t⟩
  linarith only [lower_transfer s t n q hq0,error_le_total s n q,error_le_total t n q,
    hs,strong_model hn he hq,Nat.cast_nonneg (α:=ℝ) n]

open scoped Classical in
theorem lower_exceptional {n : ℕ} (hn : 8 ≤ n) (he : Even n)
    (hU : 46875 * (∑ q ∈ block n, energy n q) ≤ quota n)
    (hF : ∀ s : Bool, 46875 * (∑ q ∈ block n, projEnergy (fluct s) n q) ≤ quota n) :
    (((block n).filter (fun q => ¬ goodAt n q)).card:ℝ) ≤
      (base n:ℝ) / Real.log (Real.log n) := by
  classical
  let D := (block n).filter (fun q => ¬ goodAt n q)
  have hb : (D.card:ℝ) * ((n:ℝ)/2000000) ≤ quota n / 15625 := by
    calc
      _ = ∑ _q ∈ D, (n:ℝ)/2000000 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ q ∈ D, totalError n q :=
        sum_le_sum fun _ hq => lower_failure hn he (mem_filter.mp hq).1 (mem_filter.mp hq).2
      _ ≤ ∑ q ∈ block n, totalError n q :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => totalError_nn n q
      _ ≤ _ := by
        unfold totalError
        rw [sum_add_distrib,sum_add_distrib]
        linarith only [hU,hF true,hF false]
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (n:ℝ)/2000000)
  refine hb.trans (le_of_eq ?_)
  unfold quota
  ring

def Rate (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
    (∑ q ∈ block n, projEnergy f n q) ≤ C * (n:ℝ) * base n / (Real.log n)^2

theorem Rate.quota_le {f : ℕ → ℝ} (h : Rate f) :
    ∀ᶠ n : ℕ in atTop, Even n → 46875 * (∑ q ∈ block n, projEnergy f n q) ≤ quota n := by
  obtain ⟨C,_,h⟩ := h
  filter_upwards [h,eventually_quota (46875*C) 2 le_rfl] with n hn hc he
  exact (mul_le_mul_of_nonneg_left (hn he) (by norm_num : (0:ℝ) ≤ 46875)).trans
    (le_trans (le_of_eq (by ring)) hc)

theorem lower_unsigned :
    ∀ᶠ n : ℕ in atTop, 46875 * (∑ q ∈ block n, energy n q) ≤ quota n := by
  obtain ⟨C,_,h⟩ := energy_rate
  filter_upwards [h,eventually_quota (46875*C) 5 (by decide)] with n hn hc
  exact (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 46875)).trans
    (le_trans (le_of_eq (by unfold base; ring)) hc)

open scoped Classical in
theorem eventual_lower (h : ∀ s, Rate (fluct s)) :
    ∀ᶠ n : ℕ in atTop, Even n →
    (((block n).filter (fun q => ¬ goodAt n q)).card:ℝ) ≤
      (base n:ℝ) / Real.log (Real.log n) := by
  filter_upwards [eventually_ge_atTop (8:ℕ),lower_unsigned,(h false).quota_le,(h true).quota_le]
    with n hn hU hf ht he
  exact lower_exceptional hn he hU (fun s => by cases s; exact hf he; exact ht he)

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Spectrum. -/
namespace SignedDelta
/-!
The additive-frequency argument of the Goldbach community module
CosetBlockMostPositive, adapted to arbitrary real sequences. For a
sequence with small progression means there is no local-model subtraction.
-/

namespace HeckeSigned

open Finset GoldbachMajorArc GoldbachBDH GoldbachProjectionBDH

noncomputable section

def fourier (f : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ range (n+1), (f k:ℂ) * phase ((k:ℝ)*x)
def spec (f : ℕ → ℝ) (n d : ℕ) : ℝ :=
  ∑ a ∈ num d, ‖fourier f n ((a:ℝ)/d)‖^2
def l2 (f : ℕ → ℝ) (n : ℕ) := ∑ k ∈ range (n+1), f k ^ 2
def classEnergy (f : ℕ → ℝ) (n q : ℕ) :=
  ∑ r ∈ range q, (∑ p ∈ F n q r, f p)^2

theorem spec_nn (f : ℕ → ℝ) (n d : ℕ) : 0 ≤ spec f n d :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem l2_nn (f : ℕ → ℝ) (n : ℕ) : 0 ≤ l2 f n :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem dft (f : ℕ → ℝ) (n q a : ℕ) (hq : 0 < q) :
    fourier f n ((a:ℝ)/q) =
      ∑ r ∈ range q, ((∑ i ∈ F n q r, f i : ℝ):ℂ) * phase ((a:ℝ)*r/q) := by
  let : NeZero q := ⟨hq.ne'⟩
  unfold fourier
  rw [← sum_fiberwise_of_maps_to (t := range q)
    (fun i (_ : i ∈ range (n+1)) => mem_range.mpr (Nat.mod_lt i hq))]
  refine sum_congr rfl fun r _ => ?_
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hm := (mem_filter.mp hk).2
  rw [show (a:ℝ)*r/q = r*(a/(q:ℝ)) by ring,
    phase_residue,phase_residue,←hm,ZMod.natCast_mod]

theorem spec_all (f : ℕ → ℝ) (n q : ℕ) (hq : 0 < q) :
    (∑ a ∈ range q, ‖fourier f n ((a:ℝ)/q)‖^2) = q * classEnergy f n q := by
  simp_rw [dft f n q _ hq]
  have h := GoldbachBDH.parseval q (fun r => ((∑ i ∈ F n q r, f i : ℝ):ℂ))
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs,classEnergy,phase] using h

theorem primitive_le (f : ℕ → ℝ) (n q : ℕ) (hq : 0 < q) :
    spec f n q / q ≤ classEnergy f n q := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < q),mul_comm,← spec_all f n q hq]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

theorem class_reduced (f : ℕ → ℝ) (n q : ℕ) (hq : 0 < q) :
    classEnergy f n q = (∑ d ∈ q.divisors, spec f n d) / (q:ℝ) := by
  rw [eq_div_iff (by positivity : (q:ℝ) ≠ 0),mul_comm,← spec_all f n q hq,
    all_frequencies q hq]
  refine sum_congr rfl fun d hd => sum_congr rfl fun a _ => ?_
  have hdq := Nat.dvd_of_mem_divisors hd
  have hd0 := Nat.pos_of_mem_divisors hd
  have hk := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
  have hx : ((a * (q/d):ℕ):ℝ) / q = (a:ℝ)/d := by
    have he := Nat.mul_div_cancel' hdq
    have he' : (d:ℝ) * (↑(q/d):ℝ) = q := by exact_mod_cast he
    rw [Nat.cast_mul]
    field_simp
    nlinarith
  rw [hx]

theorem reduced_sum (f : ℕ → ℝ) (n Q : ℕ) (hQ : 0 < Q) :
    (∑ q ∈ Ioc Q (2*Q), classEnergy f n q) ≤
    ∑ d ∈ Icc 1 (2*Q), 2/(d:ℝ) * spec f n d := by
  calc
    _ = ∑ q ∈ Ioc Q (2*Q), (∑ d ∈ q.divisors, spec f n d) / (q:ℝ) :=
      sum_congr rfl fun q hq => class_reduced f n q (hQ.trans (mem_Ioc.mp hq).1)
    _ ≤ _ := aggregate Q hQ _ (spec_nn f n)

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Sieve. -/
namespace SignedDelta
/-!
Generalization of the Goldbach community's GoldbachBDH.bounded_spectrum
in CosetBlockMostPositive to any sequence. The separation, sharp large
sieve and Abel bound are used directly from the verified module.
-/

namespace HeckeSigned

open Finset GoldbachMajorArc GoldbachBDH GoldbachBDHSharp.OAI.Ostmann

noncomputable section

theorem bounded_spec (f : ℕ → ℝ) (n Y : ℕ) (hY : 0<Y) :
    (∑ d ∈ Icc 1 Y, spec f n d) ≤ ((n:ℝ)+1+(Y:ℝ)^2)*l2 f n := by
  classical
  let pairs := (Icc 1 Y).sigma num
  let x : pairs → ℝ := fun p => (p.val.2:ℝ)/p.val.1
  let δ := 1/(Y:ℝ)^2
  have hd : 0<δ := by dsimp [δ]; positivity
  have hsep : CircleSeparated x δ := by
    rintro ⟨⟨d,a⟩,ha⟩ ⟨⟨e,b⟩,hb⟩ hne t
    obtain ⟨hd1,ha'⟩ := mem_sigma.mp ha
    obtain ⟨he1,hb'⟩ := mem_sigma.mp hb
    apply farey_sep Y a b d e (mem_Icc.mp hd1).1 (mem_Icc.mp hd1).2
      (mem_Icc.mp he1).1 (mem_Icc.mp he1).2 (mem_filter.mp ha').2 (mem_filter.mp hb').2 _ t
    by_contra! hh
    obtain ⟨de,numEq⟩ := hh
    rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha').1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb').1)] at numEq
    subst e; change a=b at numEq; subst b; exact hne rfl
  have hs := separated_additive_sieve x δ hd hsep (n+1) 0 (fun k => (f k.val:ℂ))
  have hphase (k : Fin (n+1)) (p : pairs) :
      sieveHalfPhase (2*(0+(k.val:ℝ))*x p) = phase ((k.val:ℝ)*x p) := by
    unfold sieveHalfPhase phase; congr 2; ring
  simp_rw [hphase] at hs
  have hs1 (p : pairs) :
      (∑ k : Fin (n+1), (f k.val:ℂ)*phase ((k.val:ℝ)*x p))=fourier f n (x p) :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => (f k:ℂ)*phase ((k:ℝ)*x p)) (n+1)
  simp_rw [hs1] at hs
  have he : (∑ k:Fin (n+1), ‖(f k.val:ℂ)‖^2) = l2 f n := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ‖(f k:ℂ)‖^2)]
    simp [l2,Real.norm_eq_abs]
  rw [he] at hs
  have hconst : (((n+1:ℕ):ℝ)+1/δ) = (n:ℝ)+1+(Y:ℝ)^2 := by dsimp [δ]; push_cast; field_simp
  rw [hconst] at hs
  calc
    _ = ∑ p ∈ pairs, ‖fourier f n ((p.2:ℝ)/p.1)‖^2 := by
      dsimp [spec,pairs]; rw [sum_sigma']
    _ = ∑ p : pairs, ‖fourier f n (x p)‖^2 := (sum_attach pairs _).symm
    _ ≤ _ := hs

def lowMass (f : ℕ → ℝ) (n T : ℕ) := ∑ d ∈ Icc 1 T, classEnergy f n d

theorem block_class (f : ℕ → ℝ) (n Q T : ℕ) (hQ : 0 < Q)
    (hT : 0 < T) (ht : T ≤ 2*Q) :
    (∑ q ∈ Ioc Q (2*Q), classEnergy f n q) ≤
      2 * (lowMass f n T + (((n:ℝ)+1)/T + 4*Q) * l2 f n) := by
  have hs : (∑ d ∈ Icc 1 T, spec f n d / d) ≤ lowMass f n T :=
    sum_le_sum fun d hd => primitive_le f n d (mem_Icc.mp hd).1
  have hh := abel_bound T (2*Q) hT ht ((n:ℝ)+1) (l2 f n) (l2_nn _ _)
    (spec f n) (spec_nn f n) (fun d hd => bounded_spec f n d (hT.trans_le hd))
  push_cast at hh
  rw [show 2*(2*(Q:ℝ)) = 4*Q by ring] at hh
  refine le_trans (reduced_sum f n Q hQ) ?_
  have hsplit : Icc 1 (2*Q) = Icc 1 T ∪ Ioc T (2*Q) := by
    ext i
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 T) (Ioc T (2*Q)) :=
    disjoint_left.mpr fun i hi hi' => (mem_Ioc.mp hi').1.not_ge (mem_Icc.mp hi).2
  rw [hsplit, sum_union hd]
  simp_rw [div_mul_eq_mul_div,mul_div_assoc,← mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hs hh) (by norm_num)

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Project. -/
namespace SignedDelta
namespace HeckeSigned

open Finset GoldbachProjectionBDH

noncomputable section

theorem full_periods {q r : ℕ} (n : ℕ) (hr : r < q) : n/q ≤ (F n q r).card := by
  let f (k : ℕ) := r + q*k
  have hq : 0 < q := by omega
  have hf : Function.Injective f :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)
  have hs : (range (n/q)).image f ⊆ F n q r := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have hb := (Nat.mul_le_mul_left q (show k + 1 ≤ n/q from mem_range.mp hk)).trans
      (Nat.mul_div_le n q)
    rw [Nat.mul_succ] at hb
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold f; omega),
      by rw [show f k = r + q*k from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
  simpa only [card_image_of_injective _ hf,card_range] using card_le_card hs

theorem period_lower {q r n : ℕ} (hr : r < q) (hs : q ≤ n) :
    (n:ℝ) ≤ 2*q*((F n q r).card:ℝ) := by
  have hq : 0 < q := by omega
  have h₁ : 1 ≤ n/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa)
  have h₂ := Nat.mul_le_mul_left q h₁
  have h₃ := Nat.mul_le_mul_left q (full_periods n hr)
  have h₄ := Nat.mod_lt n hq
  have h₅ := Nat.div_add_mod n q
  exact_mod_cast (show n ≤ 2*q*(F n q r).card by rw [mul_assoc]; omega)

theorem projection_bound (f : ℕ → ℝ) {n q : ℕ} (hn : 4 ≤ n) (hq : q ∈ block n) :
    (n:ℝ)*projEnergy f n q ≤ 4 * base n * classEnergy f n q := by
  have hqsmall := (block_range hn hq).2
  have hb : (q:ℝ) ≤ 2 * base n := by exact_mod_cast (mem_Ioc.mp hq).2
  unfold projEnergy classEnergy
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun r hr => ?_
  have ht : (n:ℝ) ≤ 4 * base n * ((F n q r).card:ℝ) := by
    apply le_trans (period_lower (mem_range.mp hr) (by omega : q ≤ n))
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_right ht
    (show 0 ≤ (∑ p ∈ F n q r, f p)^2/((F n q r).card:ℝ) by positivity))
  by_cases h : (F n q r).card = 0
  · rw [h,Nat.cast_zero,mul_zero,zero_mul]; positivity
  have h0 : ((F n q r).card:ℝ) ≠ 0 := by exact_mod_cast h
  exact le_of_eq (by field_simp)

theorem block_project (f : ℕ → ℝ) (n T : ℕ) (hn : 4 ≤ n)
    (hT : 0 < T) (ht : T ≤ 2*base n) :
    (n:ℝ)*(∑ q ∈ block n, projEnergy f n q) ≤
      8 * base n * (lowMass f n T + (((n:ℝ)+1)/T + 4*base n) * l2 f n) := by
  have hQ : 0 < base n := by omega
  calc
    _ ≤ 4 * (base n:ℝ) * (∑ q ∈ block n, classEnergy f n q) := by
      rw [mul_sum,mul_sum]
      exact sum_le_sum fun _ hq => projection_bound f hn hq
    _ ≤ 4 * (base n:ℝ) *
        (2 * (lowMass f n T + (((n:ℝ)+1)/T + 4*base n) * l2 f n)) :=
      mul_le_mul_of_nonneg_left (block_class f n _ T hQ hT ht) (by positivity)
    _ = _ := by ring

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Cutoff. -/
namespace SignedDelta
namespace HeckeSigned

open Filter GoldbachProjectionBDH

noncomputable section

def cutoff (n : ℕ) := ⌊(Real.log n)^3⌋₊

theorem cutoff_le (n : ℕ) : (cutoff n:ℝ) ≤ (Real.log n)^3 :=
  Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg n) 3)

theorem cutoff_pos {n : ℕ} (hl : 1 ≤ Real.log n) : 1 ≤ cutoff n :=
  Nat.le_floor (by simpa using one_le_pow₀ hl (n := 3))

theorem cutoff_lower {n : ℕ} (hl : 1 ≤ Real.log n) :
    (Real.log n)^3 ≤ 2 * (cutoff n:ℝ) := by
  have h : (1:ℝ) ≤ cutoff n := by exact_mod_cast cutoff_pos hl
  unfold cutoff at *
  linarith [Nat.lt_floor_add_one ((Real.log n)^3)]

theorem log₂_upper {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n:ℝ) ≤ 2 * Real.log n := by
  have hp := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hb := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ Nat.log 2 n)
    (show (2:ℝ) ^ Nat.log 2 n ≤ n by exact_mod_cast hp)
  rw [Real.log_pow] at hb
  have h₂ : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Nat.log 2 n))]

theorem cutoff_base {n : ℕ} (hn : 4 ≤ n) (hl : 1 ≤ Real.log n)
    (hg : 512*(Real.log n)^32 ≤ (n:ℝ)) : cutoff n ≤ base n := by
  have hb : 2 ≤ Nat.log 2 n := (show 2 ≤ Nat.log 2 4 by decide).trans (Nat.log_mono_right hn)
  have hl' : 0 < Real.log n := by linarith
  unfold base
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have h : (cutoff n:ℝ) * (Nat.log 2 n:ℝ)^8 ≤ (n:ℝ) := by
    calc
      _ ≤ (Real.log n)^3 * (2*Real.log n)^8 :=
        mul_le_mul (cutoff_le n) (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (log₂_upper (by omega)) _) (by positivity) (by positivity)
      _ = 256 * (Real.log n)^11 := by ring
      _ ≤ 512*(Real.log n)^32 :=
        mul_le_mul (by norm_num) (pow_le_pow_right₀ hl (by decide)) (by positivity) (by norm_num)
      _ ≤ _ := hg
  exact_mod_cast h

theorem high_scale {n : ℕ} (hn : 4 ≤ n) (hl : 1 ≤ Real.log n) :
    ((n:ℝ)+1)/cutoff n + 4 * base n ≤ 1028 * n / (Real.log n)^3 := by
  have ht : 0 < (cutoff n:ℝ) := by exact_mod_cast cutoff_pos hl
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl' : 0 < Real.log n := by linarith
  have ha : ((n:ℝ)+1)/cutoff n ≤ 4*n/(Real.log n)^3 := by
    rw [div_le_div_iff₀ ht (by positivity)]
    calc
      _ ≤ (2*(n:ℝ))*(2*cutoff n) := mul_le_mul (by linarith) (cutoff_lower hl)
        (by positivity) (by positivity)
      _ = _ := by ring
  have hb : (base n:ℝ) * (Real.log n)^3 ≤ 256*n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 3 ≤ 8))
      (Nat.cast_nonneg _)).trans (binary_scale n (by omega))
  rw [le_div_iff₀ (by positivity)] at ha ⊢
  linarith only [ha,hb]

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Rate. -/
namespace SignedDelta
namespace HeckeSigned

open Finset Filter GoldbachProjectionBDH

noncomputable section

def BoundedL2 (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, l2 f n ≤ C * n * Real.log n

def MeanAP (f : ℕ → ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, Even n →
    lowMass f n (cutoff n) ≤ D * (n:ℝ)^2 / (Real.log n)^2

def SmallAP (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ d ∈ Icc 1 (cutoff n), ∀ r < d,
    |∑ p ∈ F n d r, f p| ≤ C * n / (Real.log n)^4

theorem SmallAP.meanAP {f : ℕ → ℝ} (h : SmallAP f) : MeanAP f := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C^2,by positivity,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,hlog.eventually_ge_atTop 1] with n hn hl he
  change 1 ≤ Real.log n at hl
  have ht : 0 < Real.log n := by linarith
  let B := C * n / (Real.log n)^4
  have hs (d : ℕ) (hd : d ∈ Icc 1 (cutoff n)) :
      classEnergy f n d ≤ (cutoff n:ℝ)*B^2 := by
    calc
      _ ≤ ∑ _r ∈ range d, B^2 := by
        refine sum_le_sum fun r hr => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hn he d hd r (mem_range.mp hr)) _
      _ = (d:ℝ)*B^2 := by rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hd).2) (sq_nonneg _)
  calc
    _ ≤ ∑ _d ∈ Icc 1 (cutoff n), (cutoff n:ℝ)*B^2 := sum_le_sum hs
    _ = (cutoff n:ℝ)^2*B^2 := by simp [Nat.card_Icc]; ring
    _ ≤ ((Real.log n)^3)^2 * B^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (cutoff_le n) _) (sq_nonneg _)
    _ = _ := by unfold B; field_simp

theorem rate_of_mean {f : ℕ → ℝ} (h : MeanAP f) (hb : BoundedL2 f) : Rate f := by
  obtain ⟨C,hC,hc⟩ := hb
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨8*(D+1028*C),by positivity,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc,hd,GoldbachBDH.logs32,hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (4:ℕ)] with n he hlow hg hl hn hev
  change 1 ≤ Real.log n at hl
  have hp : 0 < Real.log n := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := cutoff_base hn hl hg
  have hr := block_project f n (cutoff n) hn (cutoff_pos hl) (by omega)
  apply le_of_mul_le_mul_left _ hn0
  refine hr.trans ?_
  calc
    _ ≤ 8 * (base n:ℝ) * (D * (n:ℝ)^2 / (Real.log n)^2 +
        1028 * n / (Real.log n)^3 * (C * n * Real.log n)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hlow hev)
        (mul_le_mul (high_scale hn hl) he (l2_nn _ _) (by positivity))) (by positivity)
    _ = _ := by field_simp

theorem SmallAP.rate {f : ℕ → ℝ} (h : SmallAP f) (hb : BoundedL2 f) : Rate f :=
  rate_of_mean h.meanAP hb

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Bounded. -/
namespace SignedDelta
namespace HeckeSigned

open Finset Filter GoldbachMajorArc

noncomputable section

theorem prime_nonneg (p : ℕ) : 0 ≤ primeWeight p := by
  unfold primeWeight
  split
  · exact Real.log_natCast_nonneg _
  exact le_rfl

theorem l2_of_bound {f : ℕ → ℝ} {K : ℝ} (hp : 0 < K)
    (h : ∀ p : ℕ, |f p| ≤ K * primeWeight p) : BoundedL2 f := by
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨K^2 * Real.log 4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  calc
    _ ≤ ∑ p ∈ range (n+1), K^2 * (primeWeight p)^2 := by
      refine sum_le_sum fun p _ => ?_
      rw [← mul_pow,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h p) 2
    _ = K^2 * GoldbachBDH.weightEnergy n := by rw [← mul_sum]; rfl
    _ ≤ K^2 * (Real.log 4 * n * Real.log n) :=
      mul_le_mul_of_nonneg_left (GoldbachBDH.energy_bound n hn) (sq_nonneg _)
    _ = _ := by ring

theorem signed_l2 : BoundedL2 signed := by
  apply l2_of_bound (K := 1) zero_lt_one
  intro p
  unfold signed primeWeight
  split_ifs <;> simp [abs_of_nonneg (Real.log_natCast_nonneg p)]

theorem eigen_large {p : ℕ} (hp : p.Prime) (h : 1344 ≤ p) :
    |eigen p| ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  exact HeckeNormalization.normalized_abs_le_one p hp (R67.tau_bound h)

/-- Only finitely many small primes fall outside the range of the imported
Deligne bound. No computation of their coefficients is needed. -/
theorem prime_continuous_bound (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ K : ℝ, 0 < K ∧ ∀ p, |primeWeight p * g (eigen p)| ≤ K * primeWeight p := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨m,_,hm⟩ := exists_max_image (range 1344) (fun i => |g (eigen i)|)
    ⟨0,mem_range.mpr (by decide)⟩
  let K := |C| + |g (eigen m)| + 1
  refine ⟨K,by unfold K; positivity,?_⟩
  intro p
  by_cases hp : p.Prime
  · rw [abs_mul,abs_of_nonneg (prime_nonneg p),mul_comm K]
    apply mul_le_mul_of_nonneg_left _ (prime_nonneg p)
    rcases lt_or_ge p 1344 with h|h
    · exact (hm p (mem_range.mpr h)).trans (by unfold K; linarith [abs_nonneg C])
    have hle := hC (eigen p) (abs_le.mp (eigen_large hp h))
    rw [Real.norm_eq_abs] at hle
    unfold K
    linarith [le_abs_self C,abs_nonneg (g (eigen m))]
  simp [primeWeight,hp]

theorem fluct_l2 (s : Bool) : BoundedL2 (fluct s) := by
  obtain ⟨C,hC,h⟩ := prime_continuous_bound (fun x => minor (sign s * x)-mean)
    (by unfold minor; fun_prop)
  apply l2_of_bound hC
  intro p
  rw [fluct,lowerWt,mul_comm mean,← mul_sub]
  exact h p

end

end HeckeSigned
end SignedDelta

