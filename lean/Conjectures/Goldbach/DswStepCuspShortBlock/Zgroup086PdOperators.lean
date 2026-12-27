import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup085PdCombined
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup081PdForms

section zPdOperators

/- Adapted from Operators.lean, F3bgcWeilTwoFullModulusMoment by @zhengjieji,
   Goldbach 5827b4f858 (Apache-2.0). Generalized to arbitrary odd primes. -/
open FullMoment
namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

section Wedges
variable {X : Finset I → Type} [∀ t, DecidableEq (X t)] {w : ∀ t, X t → PosReal}

omit [∀ t, DecidableEq (X t)] in
theorem trace_parity (U : FredFamily w) (n : ℕ) :
    fdTrace (evenFamily U) n - fdTrace (oddFamily U) n =
      ∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((U S)^n) := by
  symm
  rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset I))
    (fun s => Even s.card), sub_eq_add_neg, fdTrace, fdTrace, ← sum_neg_distrib]
  congr 1
  · refine Eq.trans ?_ (sum_subtype (p := fun s : Finset I => Even s.card)
      (univ.filter fun s : Finset I => Even s.card) (by intro s; simp)
      (fun s => nuclearTrace ((U s)^n)))
    exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2.neg_one_pow, one_mul]
  · refine Eq.trans ?_ (sum_subtype (p := fun s : Finset I => Odd s.card)
      (univ.filter fun s : Finset I => ¬ Even s.card) (by intro s; simp [Nat.not_even_iff_odd])
      (fun s => -nuclearTrace ((U s)^n)))
    exact sum_congr rfl fun s hs => by
      rw [(Nat.not_even_iff_odd.mp (mem_filter.mp hs).2).neg_one_pow, neg_one_mul]

def wedgeModel (U : FredFamily w) (hU : ∀ t, IsNuclear (U t))
    (s : ℕ → ℤ) (hs : s 0 = 0) (hb : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, |(s j : ℝ)| ≤ B^j)
    (ht : ∀ n : ℕ, 0 < n →
      ∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((U S)^n) = (s n : K)) : Model s :=
  Model.fromOperators s (oddFamily U) (evenFamily U)
    (fun t => hU t.val) (fun t => hU t.val) hs hb (fun n hn => (trace_parity U n).trans (ht n hn))

def negWedgeModel (U : FredFamily w) (hU : ∀ t, IsNuclear (U t))
    (s : ℕ → ℤ) (hs : s 0 = 0) (hb : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, |(s j : ℝ)| ≤ B^j)
    (ht : ∀ n : ℕ, 0 < n →
      -(∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((U S)^n)) = (s n : K)) : Model s :=
  Model.fromOperators s (evenFamily U) (oddFamily U)
    (fun t => hU t.val) (fun t => hU t.val) hs hb (fun n hn => by
      rw [← ht n hn, ← trace_parity, neg_sub])

end Wedges

open Action Filter Topology

lemma radius_good (W : J → Index I) :
    ∃ r : Radius, ∀ j, good pz r (total (W j)) := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ j, t ^ (pz * total (W j)) < maxDist pz := by
    refine eventually_all.mpr fun j => ?_
    have h : Continuous fun t : ℝ => t ^ (pz * total (W j)) := by fun_prop
    exact h.continuousWithinAt.eventually (gt_mem_nhds (by simpa using high pz))
  obtain ⟨x,hx,hr⟩ := (hh.and (show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin)).exists
  exact ⟨⟨x,hr⟩,hx⟩

abbrev wedgeOp (I : Type) [Fintype I] (r : Radius) :=
  FredFamily (I := fun _ : Finset I => Index I) (fun _ => rad pz r)

structure Realization (hd : 0 < d) (a : J → FF pz d 1) (W : J → Index I) (r : Radius) where
  e : Expansion pz I r
  goodDeg : ∀ j, good pz r (total (W j))
  realizes : e.realizes d (fun j => lift pz d 1 (a j)) W
  comm : ∀ (T : Finset I) (c : Finset I → I → K) (U S : Finset I),
      arrow pz (fun j => lift pz d 1 (a j)) W r T c U S * Reduction.L hd T e S =
        Reduction.L hd T e U * arrow pz (fun j => lift pz d 1 (a j)) W r T c U S

lemma realization_exists (hd : 0 < d) (a : J → FF pz d 1) (W : J → Index I) :
    ∃ r, Nonempty (Realization hd a W r) := by
  obtain ⟨r,hr⟩ := radius_good W
  obtain ⟨e,he,hc⟩ := all_comm (podd : Odd pz) hd a hr
  exact ⟨r,⟨e,hr,he,hc⟩⟩

namespace Realization
variable {hd : 0 < d} {a : J → FF pz d 1} {W : J → Index I} {r : Radius}
    (R : Realization hd a W r) (T : Finset I)

def op : wedgeOp I r := Reduction.L hd T R.e

theorem nuclear (S : Finset I) : IsNuclear (R.op T S) :=
  (R.e.act_nuc _ _ R.realizes.1).smul _

theorem trace_eq (n : ℕ) (hn : 0 < n) :
    ∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((R.op T S)^n) = twisted a W T n := by
  rw [trace_formula a W T (podd : Odd pz) hd R.realizes hn, Reduction.frob_sum]
  rfl

end Realization
end
end DSWBlock.Phase.Germ

end zPdOperators

section zPdChain

/- Adapted from Chain.lean, F3bgcWeilTwoFullModulusMoment by @zhengjieji,
   Goldbach 5827b4f858 (Apache-2.0). Generalized to arbitrary odd primes. -/
noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]
open Dwork Filter Topology
variable {I J : Type} [Fintype I] {Q : ℕ} {r : Radius}

def logScan (Q : ℕ) (t b : Prop) [Decidable t] [Decidable b] (m : ℕ) : ℂ_[p] :=
  let a := if t then (Q-1)/2 else if b then 0 else Q-1
  let z := if t then (Q-1)/2 else 0
  (-1 : ℂ_[p]) * (if fixed Q a m then 1 else 0)
    + Q * (if fixed Q z m then 1 else 0)

theorem logSuper (T : Finset I) (h : I) (r : Radius) (hq : p ≤ Q) (m : Index I) :
    (∑ S : Finset I, factor Q S * nuclearTrace (drop r (digit Q T (S.erase h)) m hq)) =
      ∏ i, logScan (p:=p) Q (i ∈ T) (i = h) (m i) := by
  unfold logScan
  rw [Fintype.prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [drop_trace, factor, ← prod_mul_prod_compl S, prod_mul_distrib, prod_mul_distrib,
      prod_const, prod_const, card_compl]
  rw [mul_mul_mul_comm]
  congr 2
  · refine prod_congr rfl fun i hi => ?_
    by_cases he : i = h <;> simp [digit, he, hi]
  · refine prod_congr rfl fun i hi => ?_
    simp [digit, mem_compl.mp hi]

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
    (u : L →*₀ ℂ_[p]) (hu : Function.Injective u)

def logSign (t b : Prop) [Decidable t] [Decidable b] (x : L) : ℂ_[p] :=
  if b ∧ x = 0 then 0 else sign (p:=p) t x

include hu in
theorem logPowerSum (ho : Odd (Fintype.card L)) (t b : Prop) [Decidable t] [Decidable b]
    (ht : b → ¬t) (m : ℕ) :
    (∑ x : L, logSign (p:=p) t b x * u x^m) = logScan (Fintype.card L) t b m := by
  by_cases hb : b
  · have hzero : fixed (Fintype.card L) 0 m ↔ Fintype.card L - 1 ∣ m :=
      by simp [fixed,dvd_def]
    simp only [logSign, sign, ht hb, hb, true_and, ite_false, logScan, ite_true, hzero]
    have hs : (∑ x : L, (if x = 0 then 0 else 1 : ℂ_[p]) * u x^m) =
        (∑ x : L, u x^m) - u 0^m := by
      rw [← sum_erase_eq_sub (f := fun x => u x ^ m) (mem_univ (0:L)),
        ← sum_erase_add univ _ (mem_univ (0:L))]
      simp only [ite_true, zero_mul, add_zero]
      exact sum_congr rfl fun x hx => by rw [ite_eq_right (mem_erase.mp hx).1, one_mul]
    rw [hs, geo_sum u hu, map_zero]
    by_cases hm : m = 0
    · simp [hm]; ring
    rw [ite_eq_right hm, zero_pow hm]
    split <;> ring
  simpa only [logSign, hb, false_and, ite_false, logScan, scan] using power_sum u hu ho t m

include hu in
theorem logMixedMonomial (ho : Odd (Fintype.card L)) (T : Finset I) (h : I) (hh : h ∉ T)
    (m : Index I) :
    (∑ x : I → L, (∏ i, logSign (p:=p) (i ∈ T) (i=h) (x i)) * ∏ i, u (x i) ^ m i) =
      ∏ i, logScan (Fintype.card L) (i ∈ T) (i=h) (m i) := by
  have he (i : I) := logPowerSum u hu ho (i ∈ T) (i=h) (by rintro rfl; exact hh) (m i)
  simp_rw [← prod_mul_distrib, ← he]
  rw [Fintype.prod_sum (κ:=fun _ => L)]

namespace Expansion
variable (e : Expansion p I r) (T : Finset I) (h : I)

def logTrace (hq : p ≤ Q) : ℂ_[p] :=
  ∑ S : Finset I, factor Q S * nuclearTrace (e.act (digit Q T (S.erase h)) hq)

def logWeightedEval (u : L →*₀ ℂ_[p]) : ℂ_[p] :=
  ∑ x : I → L, (∏ i, logSign (p:=p) (i ∈ T) (i=h) (x i)) * e.eval (fun i => u (x i))

theorem logTrace_decomp (hq : p ≤ Q) (he : e.fits Q) :
    e.logTrace T h hq = ∑' j, e.a j * ∏ i, logScan (p:=p) Q (i ∈ T) (i=h) (e.m j i) := by
  have hh : ∀ S ∈ (univ:Finset (Finset I)),
      HasSum (fun j => factor Q S * nuclearTrace (e.elem (digit Q T (S.erase h)) hq j))
        (factor Q S * nuclearTrace (e.act (digit Q T (S.erase h)) hq)) :=
    fun S _ => (trace_hasSum (e.elem_nuc _ _) (e.op_sum _ _ he).hasSum).mul_left _
  rw [logTrace, ← (hasSum_sum hh).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [← logSuper T h r hq, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [elem, nuclearTrace_smul, mul_left_comm]

include hu in
theorem logEval_decomp (hh : h ∉ T) (ho : Odd (Fintype.card L)) (hx : ∀ x, ‖u x‖ ≤ 1) :
    e.logWeightedEval T h u = ∑' j,
      e.a j * ∏ i, logScan (p:=p) (Fintype.card L) (i ∈ T) (i=h) (e.m j i) := by
  have hs : ∀ x ∈ (univ:Finset (I → L)),
      HasSum (fun j => (∏ i, logSign (p:=p) (i ∈ T) (i=h) (x i)) *
        (e.a j * mon (e.m j) (fun i => u (x i))))
        ((∏ i, logSign (p:=p) (i ∈ T) (i=h) (x i)) * e.eval (fun i => u (x i))) :=
    fun x _ => (e.eval_sum (x:=fun i => u (x i)) (fun i => hx _)).hasSum.mul_left _
  rw [logWeightedEval, ← (hasSum_sum hs).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [← logMixedMonomial u hu ho T h hh (e.m j), mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm ..

include hu in
theorem logarithmic_evaluation (hh : h ∉ T) (ho : Odd (Fintype.card L)) (hx : ∀ x, ‖u x‖ ≤ 1)
    (hc : Fintype.card L = Q) (hq : p ≤ Q) (he : e.fits Q) :
    e.logWeightedEval T h u = e.logTrace T h hq := by
  rw [e.logEval_decomp u hu T h hh ho hx, e.logTrace_decomp T h hq he, hc]

end Expansion

variable {d n : ℕ} [Fintype J]
variable (a : J → FF p d 1) (W : J → Index I) (T : Finset I) (h : I)
    {e : Expansion p I r}

def logTwisted (n : ℕ) : ℂ_[p] :=
  ∑ x : I → FF p d n with x h ≠ 0,
    (∏ i, sign (p:=p) (i ∈ T) (x i)) * add p d n (poly a W x)

theorem logSplit_eval (hd : 0 < d) (hn : 0 < n) {f : Expansion p I r}
    (hf : f.realizes (d*n) (fun j => lift p d 1 (a j)) W) :
    f.logWeightedEval T h (lift p d n) = logTwisted a W T h n := by
  rw [logTwisted, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x h = 0
  · have hz : (∏ i, logSign (p:=p) (i ∈ T) (i=h) (x i)) = 0 :=
      prod_eq_zero (mem_univ h) (by simp [logSign, hx])
    simp [hx, hz]
  rw [ite_eq_left hx]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    by_cases hi : i = h <;> simp [logSign, hi, hx]
  rw [hf.2 _ (fun i => lift_bound _), poly, add_sum]
  refine prod_congr rfl fun j _ => ?_
  let y := fqSubfieldIncl p d n (a j) * ∏ i, x i ^ W j i
  have he : lift p d n y = lift p d 1 (a j) * mon (W j) (fun i => lift p d n (x i)) := by
    unfold y
    rw [map_mul, map_prod]
    simp only [map_pow]
    rfl
  rw [← he]
  exact prod_dworkTheta_teichLift_eq_canonicalAddChar hd hn y

def logFrobTrace (e : Expansion p I r) (hd : 0 < d) (T : Finset I) (h : I) (n : ℕ) : ℂ_[p] :=
  ∑ S : Finset I, factor (p^(d*n)) S * nuclearTrace (e.operator hd T (S.erase h) ^ n)

theorem log_trace_formula (hh : h ∉ T) (ho : Odd p) (hd : 0 < d)
    (he : e.realizes d (fun j => lift p d 1 (a j)) W) (hn : 0 < n) :
    logTwisted a W T h n = logFrobTrace e hd T h n := by
  obtain ⟨f,hf,hact⟩ := he.iterate ho (fun j t ht => fixed_base hd ht _) hd hn
  have hq := card_fqSubfield p d n hd hn
  have hOdd : Odd (Fintype.card (FF p d n)) := by rw [hq]; exact ho.pow
  rw [← logSplit_eval a W T h hd hn hf,
    f.logarithmic_evaluation (lift p d n) lift_inj T h hh hOdd lift_bound hq
      (p_le p (Nat.mul_pos hd hn)) hf.1]
  refine sum_congr rfl fun S _ => ?_
  rw [← hact T (S.erase h)]
  rfl

namespace Reduction

def logL (hd : 0 < d) (T : Finset I) (h : I) (e : Expansion p I r) (S : Finset I) :
    Op p I r :=
  ((p:ℂ_[p]) ^ (d * (Fintype.card I - S.card))) • e.operator hd T (S.erase h)

theorem logFrob_sum (hd : 0 < d) (T : Finset I) (h : I) (e : Expansion p I r) (n : ℕ) :
    logFrobTrace e hd T h n = ∑ S : Finset I,
      (-1:ℂ_[p])^S.card * nuclearTrace ((logL hd T h e S)^n) := by
  refine sum_congr rfl fun S _ => ?_
  rw [logL, smul_pow, nuclearTrace_smul, factor, Nat.cast_pow, ← pow_mul, ← pow_mul]
  ring_nf

theorem logTwisted_sum (hh : h ∉ T) (ho : Odd p) (hd : 0 < d)
    (he : e.realizes d (fun j => lift p d 1 (a j)) W) (hn : 0 < n) :
    logTwisted a W T h n = ∑ S : Finset I,
      (-1:ℂ_[p])^S.card * nuclearTrace ((logL hd T h e S)^n) := by
  rw [log_trace_formula a W T h hh ho hd he hn, logFrob_sum]

theorem logL_nuclear (hd : 0 < d) (T : Finset I) (h : I) (e : Expansion p I r)
    (he : e.fits (p^d)) (S : Finset I) : IsNuclear (logL hd T h e S) :=
  (e.act_nuc _ (p_le p hd) he).smul _

theorem logL_eq_L_of_notMem (hd : 0 < d) (T : Finset I) (h : I) (e : Expansion p I r)
    (S : Finset I) (hs : h ∉ S) : logL hd T h e S = Reduction.L hd T e S := by
  rw [logL, erase_eq_of_notMem hs, Reduction.L]

theorem logL_smul_eq_L_erase (hd : 0 < d) (T : Finset I) (h : I) (e : Expansion p I r)
    (S : Finset I) (hs : h ∈ S) :
    (p : ℂ_[p])^d • logL hd T h e S = Reduction.L hd T e (S.erase h) := by
  have hc := card_le_univ S
  have hp := card_pos.mpr ⟨h,hs⟩
  have he : Fintype.card I - (S.erase h).card = 1 + (Fintype.card I - S.card) := by
    rw [card_erase_of_mem hs]
    omega
  rw [logL, Reduction.L, he, smul_smul, Nat.mul_add, Nat.mul_one, pow_add]

end Reduction

end TgfqtLongProof.EvalSum
end

end zPdChain

section zPdGauge

/- Adapted from Gauge.lean, F3bgcWeilTwoFullModulusMoment by @zhengjieji,
   Goldbach 5827b4f858 (Apache-2.0). Generalized to arbitrary odd primes. -/
open FullMoment


namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
open Action Filter Topology

variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

/- The radius is chosen for the whole finite polynomial, including coefficients
   that reduce to zero. This is the continuity argument of Glass.radius_exists. -/
theorem realization_near (hd : 0 < d) (a : J → FF pz d 1) (W : J → Index I)
    (b : J → K) (hb : ∀ j, ‖lift pz d 1 (a j) - b j‖ < 1) :
    ∃ r, Nonempty (Realization hd a W r) ∧ near r (fun j => lift pz d 1 (a j)) b W := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ j, t ^ (pz * total (W j)) < maxDist pz ∧
      ‖lift pz d 1 (a j) - b j‖ * t ^ (pz * total (W j)) < 1 := by
    refine eventually_all.mpr fun j => ?_
    have h₁ : Continuous fun t : ℝ => t ^ (pz * total (W j)) := by fun_prop
    have h₂ : Continuous fun t : ℝ => ‖lift pz d 1 (a j) - b j‖ * t ^ (pz * total (W j)) :=
      continuous_const.mul h₁
    exact (h₁.continuousWithinAt.eventually (gt_mem_nhds (by simpa using high pz))).and
      (h₂.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hb j)))
  obtain ⟨x,hx,hr⟩ := (hh.and (show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin)).exists
  let r : Radius := ⟨x,hr⟩
  have hg : ∀ j, good pz r (total (W j)) := fun j => (hx j).1
  obtain ⟨e,he,hc⟩ := all_comm (podd : Odd pz) hd a hg
  exact ⟨r,⟨e,hg,he,hc⟩,fun j => (hx j).2⟩

namespace Realization
variable {hd : 0 < d} {a : J → FF pz d 1} {W : J → Index I} {r : Radius}
    (R : Realization hd a W r) (T : Finset I) {b : J → K}
    (hb : near r (fun j => lift pz d 1 (a j)) b W)

include R in
theorem support_lift : supported pz r W univ (fun j => lift pz d 1 (a j)) :=
  ⟨fun _ _ => lift_bound _,fun j _ => R.goodDeg j⟩

def gauge : (Op pz I r)ˣ := (is_unit R.support_lift hb).unit

theorem gauge_intertwines (c : Finset I → I → K) (U S : Finset I) :
    chainMap r b W T c U S * (R.gauge hb).val =
      (R.gauge hb).val * arrow pz (fun j => lift pz d 1 (a j)) W r T c U S :=
  intertwines R.support_lift hb T c U S

def conjugated : wedgeOp I r :=
  fun S => (R.gauge hb).val * R.op T S * ((R.gauge hb)⁻¹).val

theorem conjugated_nuclear (S : Finset I) : IsNuclear (R.conjugated T hb S) :=
  ((R.nuclear T S).comp_left (R.gauge hb).val).comp_right ((R.gauge hb)⁻¹).val

theorem conjugated_mul (S : Finset I) :
    R.conjugated T hb S * (R.gauge hb).val = (R.gauge hb).val * R.op T S := by
  rw [conjugated, mul_assoc, Units.inv_mul, mul_one]

theorem conjugated_comm (c : Finset I → I → K) (U S : Finset I) :
    chainMap r b W T c U S * R.conjugated T hb S =
      R.conjugated T hb U * chainMap r b W T c U S := by
  apply (R.gauge hb).isUnit.mul_left_inj.mp
  have hc : arrow pz (fun j => lift pz d 1 (a j)) W r T c U S * R.op T S =
      R.op T U * arrow pz (fun j => lift pz d 1 (a j)) W r T c U S := R.comm T c U S
  rw [mul_assoc, R.conjugated_mul T hb, ← mul_assoc, R.gauge_intertwines T hb,
    mul_assoc, hc, ← mul_assoc, ← R.conjugated_mul T hb, mul_assoc,
    ← R.gauge_intertwines T hb, mul_assoc]

theorem conjugated_trace (n : ℕ) (hn : 0 < n) :
    ∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((R.conjugated T hb S)^n) =
      twisted a W T n := by
  rw [← R.trace_eq T n hn]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine sum_congr rfl fun S _ => ?_
  rw [Reduction.conjugate_trace (R.gauge hb) (R.conjugated_mul T hb S)
    (R.conjugated_nuclear T hb S)]

end Realization
end
end DSWBlock.Phase.Germ

end zPdGauge
