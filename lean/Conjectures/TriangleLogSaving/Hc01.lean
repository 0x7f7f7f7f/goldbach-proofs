import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.ExponentialSums.LinearAndWeyl
import Conjectures.TriangleLogSaving.Ts03
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger
import Conjectures.Goldbach.CosetBdhCalibration

noncomputable section
namespace RefineCells
open Finset Filter TwoSieve

def err (q c t : ℕ) : ℝ :=
  (∑ p ∈ ap t q c, F p) - (t:ℝ) / q.totient

def Low (R X : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ 2 * R ^ 4120 →
    ∀ t : ℕ, (t:ℝ) ≤ 4 * X →
      (∑ c ∈ (range q).filter (fun c => c.Coprime q), (err q c t)^2) ≤ X * R ^ 20

def jump (q c u H : ℕ) := |err q c (u+H) - err q c u|

def step (R X : ℝ) : ℕ := ⌈X / R^3110⌉₊
def count (R : ℝ) : ℕ := ⌈R^3110⌉₊

def grid (R X : ℝ) (q c : ℕ) :=
  ∑ j ∈ range (count R), jump q c (j * step R X) (step R X)

def Energy (R X : ℝ) : Prop :=
  ∀ (u H : ℕ), 0 < H → ((u+H:ℕ):ℝ) ≤ 4 * X →
    ∑ q ∈ Icc 1 ⌈R^4120⌉₊, ∑ c ∈ (range q).filter (fun c => c.Coprime q),
        (jump q c u H)^2 ≤
      R^40 * (X * R^1400 + (H:ℝ)^2/R^1400 + R^4120 * (H:ℝ))

def points (q A N : ℕ) : Finset ℕ :=
  (range q).filter fun c => c.Coprime q ∧ A.Coprime q ∧ Nat.ModEq q (A*c) N

def fee (R X : ℝ) (w q A N : ℕ) : ℝ :=
  (∑ c ∈ points q A N, grid R X q c) + R^3010 * ((step R X : ℝ) / w + 1)

def sumFee (R X : ℝ) (s : Finset ℕ) (w A N : ℕ) :=
  ∑ t ∈ s.powerset, fee R X w (w*pr t) A N

def grouped (n m a b : ℕ) (s : Finset ℕ) (j : ℕ) (rev : Bool) :=
  let V := keep n m a b s
  let label := fun v : ℕ × ℕ => if rev then j * b * v.2 / n else j * a * v.1 / n
  let g := a.gcd b
  let dens := if (n/g).Coprime (b/g) then rho (pr s*(b/g)) else 0
  ∑ i ∈ V.image label, let T := V.filter fun v => label v = i
                       |(∑ v ∈ T, F v.1) - T.card * dens|



-- Adapted from Conjectures/Goldbach/CosetBdhCalibration.lean under Apache-2.0.
-- Goldbach Proofs PR 316, DFQDZZ, e4ab24712555ae8c2c926adf19d368a9fb392c35.
-- Sharp separated additive large sieve, OpenAI, openai/math,
-- lean/OAI/NumberTheory/Ostmann/Preliminaries, 3344da59991ed94f9ba711217b29c1d760badfa6.
-- Discrete Parseval, houmy555809, PR 208, dcfadb86851309af7a32ea86bafabb81491bb206.
-- Adaptation by the Goldbach Proofs contributors. Here we localize the variance to
-- (u,u+H], with shifted sieve coefficients and all moduli up to Q.
namespace BdhLocal
open GoldbachBDH GoldbachMajorArc GoldbachBDHSharp.OAI.Ostmann

def var (u H q : ℕ) : ℝ :=
  ∑ c ∈ range q, (dev (u+H) q c - dev u q c)^2

def freq (u H q : ℕ) : ℝ :=
  ∑ a ∈ num q, ‖GoldbachBDH.diff (u+H) q a - GoldbachBDH.diff u q a‖^2

def spec (u H q : ℕ) : ℝ :=
  ∑ a ∈ num q, ‖primeSum (u+H) ((a:ℝ)/q) - primeSum u ((a:ℝ)/q)‖^2

lemma freq_nn (u H d : ℕ) : 0 ≤ freq u H d :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma parse (u H q : ℕ) (hq : 0 < q) :
    (∑ a ∈ range q, ‖GoldbachBDH.diff (u+H) q a - GoldbachBDH.diff u q a‖^2) =
      (q:ℝ) * var u H q := by
  let f := fun c => dev (u+H) q c - dev u q c
  have h (a : ℕ) : GoldbachBDH.diff (u+H) q a - GoldbachBDH.diff u q a =
      ∑ c ∈ range q, (f c : ℂ) * phase ((a:ℝ)*c/q) := by
    rw [transform _ _ _ hq, transform _ _ _ hq, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sub_mul, show (c:ℝ) * (a/q) = a*c/q by ring]
    simp only [f, Complex.ofReal_sub]
  simp_rw [h]
  have he := GoldbachBDH.parseval q (fun c => (f c : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at he
  exact he

lemma reduce (u H q : ℕ) (hq : 0 < q) :
    var u H q = (∑ d ∈ q.divisors, freq u H d) / (q:ℝ) := by
  apply (eq_div_iff (by exact_mod_cast hq.ne')).mpr
  rw [mul_comm, ← parse u H q hq, all_frequencies q hq]
  refine sum_congr rfl fun d hd => sum_congr rfl fun a _ => ?_
  have hdq := Nat.dvd_of_mem_divisors hd
  have hp := Nat.pos_of_mem_divisors hd
  have hk := Nat.div_pos (Nat.le_of_dvd hq hdq) hp
  have e (n : ℕ) := freq_reduce n d a (q/d) hp hk
  simp only [Nat.mul_div_cancel' hdq] at e
  rw [e, e]

lemma reciprocal (Q d : ℕ) (hd : 0 < d) :
    (∑ q ∈ (Icc 1 Q).filter fun q => d ∣ q, 1/(q:ℝ)) ≤ (1+Real.log Q)/d := by
  let S := (Icc 1 Q).filter fun q => d ∣ q
  have hq {q} (h : q ∈ S) : 0 < q ∧ q ≤ Q ∧ d ∣ q := by
    obtain ⟨h,hdq⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2, hdq⟩
  have hi : Set.InjOn (fun q => q/d) S := by
    intro q hq' r hr e
    exact (Nat.mul_div_cancel' (hq hq').2.2).symm.trans
      ((congrArg (d * ·) e).trans (Nat.mul_div_cancel' (hq hr).2.2))
  have hs : S.image (fun q => q/d) ⊆ Icc 1 Q := by
    intro i h
    obtain ⟨q,hm,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hq hm).1 (hq hm).2.2) hd,
      (Nat.div_le_self ..).trans (hq hm).2.1⟩
  have he := wt_bound_up (n := Q) le_rfl 0
  rw [pow_zero, pow_one] at he
  calc
    _ = (∑ i ∈ S.image (fun q => q/d), wt 0 i) / (d:ℝ) := by
      rw [sum_image hi, sum_div]
      refine sum_congr rfl fun q h => ?_
      rw [wt, pow_zero, div_div, mul_comm, ← Nat.cast_mul, Nat.mul_div_cancel' (hq h).2.2]
    _ ≤ _ := div_le_div_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => wt_nn ..).trans he) (by positivity)

lemma total (u H Q : ℕ) :
    ∑ q ∈ Icc 1 Q, var u H q ≤
      (1+Real.log Q) * ∑ d ∈ Icc 1 Q, freq u H d / d := by
  let S := Icc 1 Q
  have he (q : ℕ) (hq : q ∈ S) : q.divisors = S.filter (fun d => d ∣ q) := by
    have hp : 0 < q := (mem_Icc.mp hq).1
    ext d
    exact ⟨fun hd => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd hp (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hq).2⟩,
      Nat.dvd_of_mem_divisors hd⟩, fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, hp.ne'⟩⟩
  calc
    _ = ∑ q ∈ S, ∑ d ∈ S, if d ∣ q then (1/(q:ℝ))*freq u H d else 0 := by
      refine sum_congr rfl fun q hq => ?_
      rw [reduce _ _ _ (mem_Icc.mp hq).1, he q hq, sum_div, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    _ = ∑ d ∈ S, (∑ q ∈ S.filter (fun q => d ∣ q), 1/(q:ℝ))*freq u H d := by
      rw [sum_comm]
      exact sum_congr rfl fun d _ => by rw [sum_mul, sum_filter]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      exact (mul_le_mul_of_nonneg_right (reciprocal Q d (mem_Icc.mp hd).1)
        (freq_nn u H d)).trans_eq (by ring)

lemma shifted (u H : ℕ) (x : ℝ) :
    primeSum (u+H) x - primeSum u x =
      ∑ k : Fin H, (primeWeight (u+1+k.val) : ℂ) * phase (((u+1+k.val : ℕ):ℝ)*x) := by
  rw [primeSum, primeSum, show u+H+1=u+1+H by omega, sum_range_add, add_sub_cancel_left]
  exact (Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (primeWeight (u+1+k) : ℂ) * phase (((u+1+k : ℕ):ℝ)*x)) H).symm

lemma spectrum_bound (u H Y : ℕ) (hY : 0 < Y) {L : ℝ}
    (hL : ∀ k ≤ u+H, |primeWeight k| ≤ L) :
    (∑ d ∈ Icc 1 Y, spec u H d) ≤ ((H:ℝ)+(Y:ℝ)^2) * (H*L^2) := by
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
  have hs := separated_additive_sieve x δ hd hsep H ((u+1:ℕ):ℝ)
    (fun k => (primeWeight (u+1+k.val):ℂ))
  have hphase (k : Fin H) (p : pairs) :
      sieveHalfPhase (2*(((u+1:ℕ):ℝ)+(k.val:ℝ))*x p) =
        phase (((u+1+k.val:ℕ):ℝ)*x p) := by
    unfold sieveHalfPhase phase
    push_cast
    congr 2
    ring
  simp_rw [hphase, ← shifted] at hs
  have he : (∑ k : Fin H, ‖(primeWeight (u+1+k.val):ℂ)‖^2) ≤ H*L^2 := by
    refine (sum_le_sum (g := fun _ => L^2) ?_).trans_eq (by simp)
    intro k _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hL _ (by omega)) 2
  rw [show 1/δ = (Y:ℝ)^2 by simp [δ]] at hs
  calc
    _ = ∑ p ∈ pairs, ‖primeSum (u+H) ((p.2:ℝ)/p.1) - primeSum u ((p.2:ℝ)/p.1)‖^2 := by
      dsimp [spec,pairs]; rw [sum_sigma']
    _ = ∑ p : pairs, ‖primeSum (u+H) (x p) - primeSum u (x p)‖^2 := (sum_attach pairs _).symm
    _ ≤ _ := hs.trans (mul_le_mul_of_nonneg_left he (by positivity))

lemma high (u H d : ℕ) (hd : 0 < d) :
    freq u H d ≤ 2 * spec u H d + 2*(H:ℝ)^2 / d.totient := by
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  calc
    _ ≤ ∑ a ∈ num d, (2*‖primeSum (u+H) ((a:ℝ)/d) - primeSum u ((a:ℝ)/d)‖^2 +
        2*((H:ℝ)/d.totient)^2) := by
      refine sum_le_sum fun a ha => ?_
      let A := primeSum (u+H) ((a:ℝ)/d) - primeSum u ((a:ℝ)/d)
      have h : GoldbachBDH.diff (u+H) d a - GoldbachBDH.diff u d a =
          A - (H:ℂ)*unitMean d a := by
        unfold GoldbachBDH.diff A
        push_cast
        ring
      rw [h]
      have h' : ‖A - (H:ℂ)*unitMean d a‖ ≤ ‖A‖ + H/d.totient := by
        apply (norm_sub_le _ _).trans
        rw [norm_mul, Complex.norm_natCast]
        apply add_le_add_right
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
          (norm_unitMean_le_inv_totient (mem_filter.mp ha).2) (Nat.cast_nonneg (α := ℝ) H)
      exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans
        (by nlinarith only [sq_nonneg (‖A‖-(H:ℝ)/d.totient)])
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, num_card, nsmul_eq_mul]; unfold spec; field_simp

lemma upper (u H T Q : ℕ) (hT : 0 < T) (hQ : T ≤ Q) {L : ℝ}
    (hL : ∀ k ≤ u+H, |primeWeight k| ≤ L) :
    (∑ d ∈ Ioc T Q, freq u H d / d) ≤
      2 * (((H:ℝ)/T + 2*Q) * (H*L^2)) + 2*(H:ℝ)^2/T * (1+Real.log Q)^2 := by
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have hs := abel_bound T Q hT hQ H (H*L^2) (by positivity) (spec u H)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun d hd => spectrum_bound u H d (hT.trans_le hd) hL)
  have hf : (∑ d ∈ Ioc T Q, 1/(d.totient:ℝ)) ≤ (1+Real.log Q)^2 := by
    refine le_trans ?_ (GoldbachEstermann.sum_inv_totient_le Q)
    refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => by positivity)
    exact mem_Icc.mpr ⟨(hT.trans (mem_Ioc.mp hd).1), (mem_Ioc.mp hd).2⟩
  calc
    _ ≤ ∑ d ∈ Ioc T Q, (2 * (spec u H d / d) + 2*(H:ℝ)^2/T * (1/(d.totient:ℝ))) := by
      refine sum_le_sum fun d hd => ?_
      have htd := (mem_Ioc.mp hd).1
      have htd' : (T:ℝ) ≤ d := Nat.cast_le.mpr htd.le
      refine (div_le_div_of_nonneg_right (high u H d (hT.trans htd)) (Nat.cast_nonneg d)).trans ?_
      calc
        _ = 2 * (spec u H d / d) + 2*(H:ℝ)^2/d * (1/(d.totient:ℝ)) := by ring
        _ ≤ _ := by gcongr
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
        (mul_le_mul_of_nonneg_left hf (by positivity))

lemma class_eq {c q : ℕ} (t : ℕ) (hc : c < q) :
    classMass (t+1) q c = ∑ p ∈ ap t q c, F p := by
  have hs : ap t q c ⊆ (range (t+1)).filter (fun p => p % q = c) := by
    intro p hp
    obtain ⟨ht, he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp ht).2),
      (show p % q = c % q from he).trans (Nat.mod_eq_of_lt hc)⟩
  change (∑ p ∈ (range (t+1)).filter (fun p => p % q = c), F p) = _
  symm
  refine sum_subset hs fun p hp hn => ?_
  by_cases he : p = 0
  · simp [he, F]
  exfalso
  obtain ⟨hr, hmod⟩ := mem_filter.mp hp
  exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero he,
    Nat.le_of_lt_succ (mem_range.mp hr)⟩, hmod.trans (Nat.mod_eq_of_lt hc).symm⟩)

lemma unit_dev {c q : ℕ} (t : ℕ) (hc : c < q) (hu : c.Coprime q) :
    dev t q c = err q c t := by
  rw [dev, class_eq _ hc, ite_eq_left hu, err]

lemma singular {c q t : ℕ} (hc : c < q) (hu : ¬c.Coprime q) {L : ℝ} (hl : 0 ≤ L)
    (hw : ∀ k ≤ t, |primeWeight k| ≤ L) :
    |dev t q c| ≤ L := by
  rw [dev, class_eq _ hc, ite_eq_right hu, sub_zero]
  have hz (p : ℕ) (hp : p ∈ ap t q c) (hne : p ≠ c.gcd q) : F p = 0 := by
    unfold F
    refine ite_eq_right fun hpr => ?_
    have he := (mem_filter.mp hp).2.gcd_eq
    have hd : p ∣ q := by
      by_contra hnd
      exact hu (show Nat.gcd c q = 1 from he.symm.trans (hpr.coprime_iff_not_dvd.mpr hnd))
    exact hne ((Nat.gcd_eq_left hd).symm.trans he)
  by_cases hg : c.gcd q ∈ ap t q c
  · rw [sum_eq_single_of_mem _ hg hz]
    exact hw _ (mem_Icc.mp (mem_filter.mp hg).1).2
  · rw [sum_eq_zero (fun p hp => hz p hp (fun e => hg (e ▸ hp))), abs_zero]
    exact hl

lemma single {R X : ℝ} (hR : 1 ≤ R) (hLow : Low R X)
    {q t : ℕ} (hq : 0 < q) (hqX : (q:ℝ) ≤ X) (hqr : (q:ℝ) ≤ 2 * R ^ 4120)
    (ht : (t:ℝ) ≤ 4 * X) (hw : ∀ k ≤ t, |primeWeight k| ≤ R^2) :
    (∑ c ∈ range q, (dev t q c)^2) ≤ 2 * (X * R^20) := by
  rw [← sum_filter_add_sum_filter_not (range q) (fun c => c.Coprime q), two_mul]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) (hLow q hq hqr t ht)
    refine sum_congr rfl fun c hc => ?_
    rw [unit_dev _ (mem_range.mp (mem_filter.mp hc).1) (mem_filter.mp hc).2]
  · refine (sum_le_sum (g := fun _ => (R^2)^2) ?_).trans ?_
    · intro c hc
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (singular (mem_range.mp (mem_filter.mp hc).1)
        (mem_filter.mp hc).2 (sq_nonneg R) hw) 2
    · rw [sum_const, nsmul_eq_mul, ← pow_mul]
      have hn : 0 ≤ X := (Nat.cast_nonneg q).trans hqX
      exact mul_le_mul ((Nat.cast_le.mpr ((card_filter_le ..).trans_eq (card_range _))).trans hqX)
        (pow_le_pow_right₀ hR (by decide)) (by positivity) hn

lemma lower {R X : ℝ} (hR : 1 ≤ R) (hLow : Low R X)
    {u H T : ℕ} (hT : (T:ℝ) ≤ X) (hTr : (T:ℝ) ≤ 2 * R^4120)
    (ht : ((u+H:ℕ):ℝ) ≤ 4 * X) (hw : ∀ k ≤ u+H, |primeWeight k| ≤ R^2) :
    (∑ d ∈ Icc 1 T, freq u H d / d) ≤ T * (8 * (X * R^20)) := by
  refine (sum_le_sum (g := fun _ => 8 * (X * R^20)) ?_).trans_eq (by simp [Nat.card_Icc])
  intro d hd
  have hp : 0 < d := (mem_Icc.mp hd).1
  have hdt := (Nat.cast_le (α := ℝ)).mpr (mem_Icc.mp hd).2
  have hpre (v : ℕ) := single (t := v) hR hLow hp (hdt.trans hT) (hdt.trans hTr)
  have h1 := hpre _ ht hw
  have h2 := hpre _ ((Nat.cast_le.mpr (Nat.le_add_right u H)).trans ht)
    (fun k hk => hw k (hk.trans (Nat.le_add_right ..)))
  refine (div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < d)).mpr ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [parse u H d hp, mul_comm (8 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  refine (sum_le_sum (g := fun c => 2*(dev (u+H) d c)^2 + 2*(dev u d c)^2) ?_).trans ?_
  · intro c _
    nlinarith only [sq_nonneg (dev (u+H) d c + dev u d c)]
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith only [h1, h2]

lemma compare (u H Q : ℕ) :
    (∑ q ∈ Icc 1 Q, ∑ c ∈ (range q).filter (fun c => c.Coprime q),
      (jump q c u H)^2) ≤ ∑ q ∈ Icc 1 Q, var u H q := by
  refine sum_le_sum fun q _ => ?_
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun c => c.Coprime q) (range q)) (fun _ _ _ => sq_nonneg _))
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨hr,hu⟩ := mem_filter.mp hc
  rw [jump, sq_abs, unit_dev _ (mem_range.mp hr) hu, unit_dev _ (mem_range.mp hr) hu]

lemma log_bound {R y : ℝ} (hR : 100000 ≤ R) (hy : 0 < y) (hyR : y ≤ 8*R^9000) :
    1 + Real.log y ≤ R^2 := by
  have h := Real.log_le_log hy hyR
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  norm_num at h
  have hsq := mul_le_mul_of_nonneg_right hR (by linarith : 0 ≤ R)
  rw [← sq] at hsq
  linarith only [h, hR, hsq, Real.log_le_sub_one_of_pos hy,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
    Real.log_le_sub_one_of_pos (by linarith : 0 < R)]

lemma normalize {R X H T Q L : ℝ} (hR : 100000 ≤ R) (hx : 0 ≤ X) (hH : 0 ≤ H)
    (ht : R^1400 ≤ T) (ht' : T ≤ 2*R^1400) (hq : Q ≤ 2*R^4120)
    (hl : 0 ≤ L) (hl' : L ≤ R^2) :
    L * (T * (8 * (X * R^20)) +
      (2 * ((H/T + 2*Q) * (H*(R^2)^2)) + 2*H^2/T * L^2)) ≤
      R^40 * (X * R^1400 + H^2/R^1400 + R^4120*H) := by
  have h1 : 1 ≤ R := by linarith
  calc
    _ ≤ R^2 * (2*R^1400 * (8 * (X * R^20)) +
        (2 * ((H/R^1400 + 2*(2*R^4120)) * (H*(R^2)^2)) + 2*H^2/R^1400 * (R^2)^2)) := by
      refine (mul_le_mul_of_nonneg_left ?_ hl).trans (mul_le_mul_of_nonneg_right hl' (by positivity))
      refine add_le_add (mul_le_mul_of_nonneg_right ht' (by positivity)) (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add
          (div_le_div_of_nonneg_left hH (by positivity) ht)
          (mul_le_mul_of_nonneg_left hq (by norm_num))) (by positivity)) (by norm_num)
      · exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) ht)
          (pow_le_pow_left₀ hl hl' 2) (sq_nonneg _) (by positivity)
    _ = (16*R^22) * (X * R^1400) + (4*R^6) * (H^2/R^1400) + (8*R^6) * (R^4120*H) := by
      ring
    _ ≤ _ := by
      rw [mul_add (R^40), mul_add (R^40)]
      have h16 : 16*R^22 ≤ R^40 :=
        (mul_le_mul_of_nonneg_right (by linarith : 16 ≤ R)
          (by positivity : 0 ≤ R^22)).trans (by rw [← pow_succ']; exact pow_le_pow_right₀ h1 (by decide))
      have h8 : 8*R^6 ≤ R^40 :=
        (mul_le_mul_of_nonneg_right (by linarith : 8 ≤ R)
          (by positivity : 0 ≤ R^6)).trans (by rw [← pow_succ']; exact pow_le_pow_right₀ h1 (by decide))
      have h4 := (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8)
        (by positivity : 0 ≤ R^6)).trans h8
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h16 (by positivity))
        (mul_le_mul_of_nonneg_right h4 (by positivity)))
        (mul_le_mul_of_nonneg_right h8 (by positivity))

lemma ceil_bound {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2*x := by
  linarith only [hx, Nat.ceil_lt_add_one (zero_le_one.trans hx)]

end BdhLocal

open BdhLocal in
theorem bdh {R X : ℝ} (hR : 100000 ≤ R) (hx : R^8000 ≤ X) (hX : X ≤ 2*R^9000)
    (hlow : Low R X) : Energy R X := by
  intro u H _ hut
  let T := ⌈R^1400⌉₊
  let Q := ⌈R^4120⌉₊
  have h1 : 1 ≤ R := by linarith
  have ht : R^1400 ≤ (T:ℝ) := Nat.le_ceil _
  have hT : 0 < T := Nat.ceil_pos.mpr (by positivity)
  have ht' : (T:ℝ) ≤ 2*R^1400 := ceil_bound (one_le_pow₀ h1)
  have hq : (Q:ℝ) ≤ 2*R^4120 := ceil_bound (one_le_pow₀ h1)
  have hTQ : T ≤ Q := Nat.ceil_mono (pow_le_pow_right₀ h1 (by decide : 1400 ≤ 4120))
  have hqp : 0 < Q := hT.trans_le hTQ
  have htx : (T:ℝ) ≤ X := by
    refine ht'.trans (le_trans ?_ hx)
    refine (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ R) (by positivity : 0 ≤ R^1400)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  have hw (k : ℕ) (hk : k ≤ u+H) : |GoldbachMajorArc.primeWeight k| ≤ R^2 := by
    by_cases he : k = 0
    · simpa [he, GoldbachMajorArc.primeWeight] using sq_nonneg R
    have ha := (Nat.cast_le.mpr hk).trans hut
    have hb : (k:ℝ) ≤ 8*R^9000 := by linarith only [ha,hX]
    exact F_bound k (sq_nonneg R) (by
      linarith only [log_bound hR (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)) hb])
  have hlow' := lower h1 hlow htx ((Nat.cast_le.mpr hTQ).trans hq) hut hw
  have hhigh := upper u H T Q hT hTQ hw
  have hL : 0 ≤ 1 + Real.log Q := add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast hqp))
  have hl' : 1 + Real.log Q ≤ R^2 := by
    refine log_bound hR (Nat.cast_pos.mpr hqp) (hq.trans ?_)
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ h1 (by decide)) (by positivity) (by norm_num)
  refine (compare u H Q).trans ((total u H Q).trans ?_)
  rw [show Icc 1 Q = Icc 1 T ∪ Ioc T Q by ext; simp; omega, sum_union
    (disjoint_left.mpr (fun _ hi hj => (mem_Ioc.mp hj).1.not_ge (mem_Icc.mp hi).2))]
  exact (mul_le_mul_of_nonneg_left (add_le_add hlow' hhigh) hL).trans
    (BdhLocal.normalize hR ((Nat.cast_nonneg T).trans htx) (Nat.cast_nonneg H) ht ht' hq hL hl')

namespace SmallTwist

open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

def residues (r : ℕ) : Finset ℕ := (range r).filter fun c => c.Coprime r

def fourier (f : ℕ → ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ c ∈ residues q, (f c : ℂ) * χ (c : ZMod q)

omit [NeZero q] in
lemma conj_unit (χ : DirichletCharacter ℂ q) {a : ZMod q} (ha : IsUnit a) :
    conj (χ a) = χ (a⁻¹) := by
  have hn : ‖χ a‖ = 1 := χ.unit_norm_eq_one ha.unit
  have hz : χ a ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  apply mul_right_cancel₀ hz
  rw [Complex.conj_mul', hn, ← map_mul, (ZMod.inv_mul_eq_one_of_isUnit ha a).mpr rfl, map_one]
  simp

lemma recover (f : ℕ → ℝ) {c : ℕ} (hc : c ∈ residues q) :
    (∑ χ : DirichletCharacter ℂ q, conj (χ (c : ZMod q)) * fourier f χ) =
      (q.totient : ℂ) * f c := by
  have hu := (ZMod.isUnit_iff_coprime c q).mpr (mem_filter.mp hc).2
  have hlt := mem_range.mp (mem_filter.mp hc).1
  simp only [fourier, conj_unit _ hu, mul_sum, mul_left_comm _ ((f _ : ℝ) : ℂ)]
  rw [sum_comm]
  simp_rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  rw [sum_eq_single_of_mem c hc]
  · simp [mul_comm]
  · intro d hd hdc
    have hne : (c : ZMod q) ≠ d := fun h =>
      hdc (((ZMod.natCast_eq_natCast_iff c d q).mp h).symm.eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hd).1) hlt)
    rw [ite_eq_right hne, mul_zero]

lemma energy (f : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ q, ‖fourier f χ‖^2) =
      (q.totient : ℝ) * ∑ c ∈ residues q, (f c)^2 := by
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ c ∈ residues q,
        (f c : ℂ) * (conj (χ (c : ZMod q)) * fourier f χ) := by
      refine sum_congr rfl fun χ _ => ?_
      rw [← Complex.conj_mul']
      simp only [fourier, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_assoc]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun c hc => ?_
      rw [← mul_sum, recover f hc]
      ring

lemma char_sum (χ : DirichletCharacter ℂ q) :
    (∑ c ∈ residues q, χ (c : ZMod q)) = if χ = 1 then (q.totient : ℂ) else 0 := by
  classical
  split_ifs with he
  · subst χ
    have hcard : (residues q).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      unfold residues
      exact congrArg Finset.card (filter_congr fun c _ => Nat.coprime_comm)
    rw [sum_congr (s₂ := residues q) (g := fun _ => (1 : ℂ)) rfl
      (fun c hc => MulChar.one_apply ((ZMod.isUnit_iff_coprime c q).mpr (mem_filter.mp hc).2))]
    simp [hcard]
  · calc
      _ = ∑ c ∈ range q, χ (c : ZMod q) := by
        apply sum_subset (filter_subset _ _)
        intro c hc hnc
        exact χ.map_nonunit fun h =>
          hnc (mem_filter.mpr ⟨hc, (ZMod.isUnit_iff_coprime c q).mp h⟩)
      _ = ∑ x : ZMod q, χ x := by
        exact sum_bij' (fun c _ => (c : ZMod q)) (fun x _ => x.val)
          (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr x.val_lt)
          (fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h))
          (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
      _ = 0 := MulChar.sum_eq_zero_of_ne_one he

def loss (r t c : ℕ) : ℝ := (∑ p ∈ ap t r c, TwoSieve.F p) - (t : ℝ) / r.totient

lemma sum_ap (χ : DirichletCharacter ℂ q) (t : ℕ) :
    (∑ c ∈ residues q, ((∑ p ∈ ap t q c, TwoSieve.F p : ℝ) : ℂ) * χ (c : ZMod q)) =
    ∑ p ∈ Icc 1 t, (TwoSieve.F p : ℂ) * χ (p : ZMod q) := by
  simp only [ap, Complex.ofReal_sum, sum_mul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hlt : p % q < q := Nat.mod_lt p (NeZero.pos q)
  have hu (c : ℕ) (hc : c ∈ residues q) (h : Nat.ModEq q p c) : p % q = c :=
    ((Nat.mod_modEq p q).trans h).eq_of_lt_of_lt hlt (mem_range.mp (mem_filter.mp hc).1)
  by_cases hp : p.Coprime q
  · have hmod : (p % q).Coprime q := by
      rw [Nat.Coprime, (Nat.mod_modEq p q).gcd_eq]
      exact hp
    have hpm : p % q ∈ residues q := mem_filter.mpr ⟨mem_range.mpr hlt, hmod⟩
    rw [sum_eq_single_of_mem (p % q) hpm]
    · rw [ite_eq_left (Nat.mod_modEq p q).symm, ZMod.natCast_mod]
    · intro c hc hne
      rw [ite_eq_right (show ¬ Nat.ModEq q p c from fun h => hne (hu c hc h).symm),
        Complex.ofReal_zero, zero_mul]
  · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime p q).mp hp), mul_zero]
    refine sum_eq_zero fun c hc => ?_
    have hn : ¬ Nat.ModEq q p c := by
      intro h
      apply hp
      rw [Nat.Coprime, h.gcd_eq]
      exact (mem_filter.mp hc).2
    rw [ite_eq_right hn, Complex.ofReal_zero, zero_mul]

lemma loss_fourier (χ : DirichletCharacter ℂ q) (t : ℕ) :
    fourier (loss q t) χ =
      (∑ p ∈ Icc 1 t, (TwoSieve.F p : ℂ) * χ (p : ZMod q)) -
      (if χ = 1 then (t : ℂ) else 0) := by
  simp only [fourier, loss, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_natCast, sub_mul, sum_sub_distrib]
  rw [sum_ap, ← mul_sum, char_sum]
  have hq : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  split_ifs
  · rw [div_mul_cancel₀ _ (show (q.totient : ℂ) ≠ 0 by exact_mod_cast hq.ne')]
  · rw [mul_zero]

omit [NeZero q] in
lemma higher (χ : DirichletCharacter ℂ q) (t : ℕ) :
    ‖(∑ p ∈ Icc 1 t, (TwoSieve.F p : ℂ) * χ (p : ZMod q)) -
      (∑ p ∈ Icc 1 t, (ArithmeticFunction.vonMangoldt p : ℂ) * χ (p : ZMod q))‖ ≤
       Chebyshev.psi t - Chebyshev.theta t := by
  have hset : Ioc 0 t = Icc 1 t := by ext; simp; omega
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, hset, sum_filter,
    ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases hp : p.Prime
  · simp [TwoSieve.F, hp, ArithmeticFunction.vonMangoldt_apply_prime]
  · simp only [TwoSieve.F, hp, ite_false, not_false_eq_true, ite_true, Complex.ofReal_zero,
      zero_mul, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)

-- SPDX-License-Identifier: Apache-2.0
-- Integer character estimate by the Goldbach Frontier authors, copyright 2026.
-- https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-- The correction here is applied to the prime sum after removing prime powers.

def PrimitiveBound (K : ℝ) : Prop :=
  ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
    ∀ t : ℕ, 1 ≤ t →
      ‖(∑ p ∈ Icc 1 t, (ArithmeticFunction.vonMangoldt p : ℂ) * χ (p : ZMod r)) -
       (if χ = 1 then (t : ℂ) else 0)‖ ≤
        K * Real.sqrt ((t : ℝ) + 1) * Real.log (4 * r * (((t : ℝ) + 2)^3 + 4))^2

lemma primitive_estimate : ∃ K : ℝ, 0 < K ∧ PrimitiveBound K := by
  obtain ⟨K, hk, hb⟩ := Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger
  refine ⟨K, hk, fun r _ χ hp t ht => ?_⟩
  have h := hb r χ hp t 0 ht
  have hi : range (t + 1) = insert 0 (Icc 1 t) := by
    ext i
    simp
    omega
  rw [hi, sum_insert (by simp)] at h
  have hz : ArithmeticFunction.vonMangoldt 0 = 0 := by simp
  simp only [neg_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    sub_zero, Complex.cpow_one, div_one, abs_zero, zero_add,
    hz, mul_zero] at h
  simpa only [mul_comm (χ _)] using h

lemma sum_prime_logs (r : ℕ) (hr : 0 < r) :
    ∑ p ∈ r.primeFactors, Real.log p ≤ Real.log r := by
  have hp (p : ℕ) (h : p ∈ r.primeFactors) : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  rw [← Real.log_prod (f := fun p : ℕ => (p : ℝ)) (fun p h => (hp p h).ne')]
  apply Real.log_le_log (prod_pos hp)
  simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr
    (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r))

def freq {r : ℕ} (χ : DirichletCharacter ℂ r) (t : ℕ) : ℂ :=
  ∑ p ∈ Icc 1 t, (TwoSieve.F p : ℂ) * χ (p : ZMod r)

lemma primitive_gap (χ : DirichletCharacter ℂ q) (t : ℕ) :
    ‖freq χ t - freq χ.primitiveCharacter t‖ ≤ Real.log q := by
  let f (p : ℕ) := (TwoSieve.F p : ℂ) * χ (p : ZMod q) -
    (TwoSieve.F p : ℂ) * χ.primitiveCharacter (p : ZMod χ.conductor)
  have he : freq χ t - freq χ.primitiveCharacter t =
      ∑ p ∈ Icc 1 t ∩ q.primeFactors, f p := by
    unfold freq
    rw [← sum_sub_distrib]
    symm
    refine sum_subset inter_subset_left ?_
    intro p hp hn
    unfold f
    by_cases hpr : p.Prime
    · have hcop : p.Coprime q := hpr.coprime_iff_not_dvd.mpr fun hd =>
        hn (mem_inter.mpr ⟨hp, Nat.mem_primeFactors.mpr ⟨hpr, hd, NeZero.ne _⟩⟩)
      have h := χ.primitiveCharacter_apply_of_isCoprime (a := (p : ℤ))
        (Nat.isCoprime_iff_coprime.2 hcop)
      push_cast at h
      rw [h, sub_self]
    · simp [TwoSieve.F, hpr]
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_prime_logs q (NeZero.pos _)))
  refine (sum_le_sum (g := fun p : ℕ => Real.log p) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (t := q.primeFactors) (s := Icc 1 t ∩ q.primeFactors)
      (f := fun p : ℕ => Real.log p) inter_subset_right fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
  intro p hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp (mem_inter.mp hp).2
  have hn : ¬ IsUnit (p : ZMod q) := fun h =>
    hpr.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime p q).mp h) hd
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
  unfold f
  rw [χ.map_nonunit hn, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, TwoSieve.F, ite_eq_left hpr, abs_of_nonneg hl]
  exact mul_le_of_le_one_right hl (χ.primitiveCharacter.norm_le_one _)

lemma principal (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro h
    exact χ.changeLevel_primitiveCharacter.symm.trans
      ((congrArg (DirichletCharacter.changeLevel χ.conductor_dvd_level) h).trans (map_one _))
  · intro h
    subst χ
    exact DirichletCharacter.primitiveCharacter_one

omit [NeZero q] in
lemma logarithm {R X : ℝ} (hR : 100000 ≤ R) (hX : X ≤ 2 * R^9000) (hq : 0 < q) (hl : Real.log q ≤ R^3)
    {t : ℕ} (hx : (t : ℝ) ≤ 4 * X) :
    Real.log (4 * q * (((t : ℝ) + 2)^3 + 4)) ≤ 2 * R^3 := by
  have h1 : 1 ≤ R := by linarith
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h3 : 100000 * R ≤ R^3 := by
    refine (mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ R)).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ h1 (by decide)
  have hu : (t : ℝ) + 2 ≤ 10 * R^9000 := by linarith [one_le_pow₀ h1 (n := 9000)]
  have h4 := Real.log_le_log (by positivity : 0 < (t : ℝ) + 2) hu
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h4
  norm_num at h4
  have ha : ((t : ℝ) + 2)^3 + 4 ≤ 5 * ((t : ℝ) + 2)^3 := by
    linarith [one_le_pow₀ (by linarith : 1 ≤ (t : ℝ) + 2) (n := 3)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hq'.ne']
  apply (add_le_add le_rfl (Real.log_le_log (by positivity) ha)).trans
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num
  linarith only [h3, h1, hl, h4, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
    Real.log_le_sub_one_of_pos (by linarith : 0 < R)]

lemma twist_est {K C R X : ℝ} (hK : 0 < K) (hb : PrimitiveBound K)
    (hc : ∀ x, Chebyshev.psi x - Chebyshev.theta x ≤ C * Real.sqrt x)
    (hR : 100000 ≤ R) (hx1 : 1 ≤ X) (hX : X ≤ 2 * R^9000)
    (hl : Real.log q ≤ R^3) {t : ℕ} (hx : (t : ℝ) ≤ 4 * X)
    (χ : DirichletCharacter ℂ q) : ‖fourier (loss q t) χ‖ ≤ (1 + 3 * |C| + 12 * K) * (Real.sqrt X * R^6) := by
  have h1 : 1 ≤ R := by linarith
  rw [loss_fourier]
  by_cases ht : 1 ≤ t
  case neg =>
    have : t = 0 := by omega
    simp [this]
    positivity
  have hn := Nat.pos_of_ne_zero χ.conductor_ne_zero
  let : NeZero χ.conductor := ⟨hn.ne'⟩
  have hcl := (Real.log_le_log (by exact_mod_cast hn : (0:ℝ) < χ.conductor)
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level))).trans hl
  have htw := hb _ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive t ht
  simp only [principal χ] at htw
  have hsq : Real.sqrt ((t : ℝ) + 1) ≤ 3 * Real.sqrt X := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hx1)]
    linarith only [hx1, hx]
  have hs := (Real.sqrt_le_sqrt (show (t : ℝ) ≤ t + 1 by linarith)).trans hsq
  have hq₁ : 1 ≤ (χ.conductor : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (4 * χ.conductor * (((t : ℝ)+2)^3+4)) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hq₁)
      (by linarith [one_le_pow₀ (by linarith : 1 ≤ (t : ℝ) + 2) (n := 3)])
  have hpow := pow_le_pow_left₀ hlog (logarithm hR hX hn hcl hx) 2
  have hhi := (higher χ.primitiveCharacter t).trans (hc t)
  have hupper := (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg t)).trans
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  have hlower := mul_le_mul (mul_le_mul_of_nonneg_left hsq hK.le) hpow
    (sq_nonneg _) (by positivity)
  have hgap := (primitive_gap χ t).trans hl
  rw [← dist_eq_norm] at hhi htw hgap ⊢
  have hnear := (dist_triangle _ _ _).trans (add_le_add (hhi.trans hupper) (htw.trans hlower))
  refine (dist_triangle _ _ _).trans (add_le_add hgap hnear) |>.trans ?_
  have hterm : Real.sqrt X ≤ Real.sqrt X * R^6 :=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ h1)
  have hlow : R^3 ≤ Real.sqrt X * R^6 :=
    (pow_le_pow_right₀ h1 (by decide : 3 ≤ 6)).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hx1))
  calc
    _ ≤ Real.sqrt X * R^6 + (|C| * (3 * (Real.sqrt X * R^6)) +
        K * (3 * Real.sqrt X) * (2 * R^3)^2) := by gcongr
    _ = _ := by ring

lemma eventual_of_twist {K : ℝ} (hK : 0 < K) (hb : PrimitiveBound K) :
    ∀ᶠ R : ℝ in atTop, ∀ X : ℝ, R^8000 ≤ X → X ≤ 2*R^9000 → Low R X := by
  obtain ⟨C, hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  filter_upwards [eventually_ge_atTop (100000 : ℝ),
    eventually_ge_atTop ((1 + 3 * |C| + 12 * K)^2)] with R hR hcoef
  have h1 : 1 ≤ R := by linarith
  intro X hmin hX q hq hq' t hx
  have hx1 : 1 ≤ X := (one_le_pow₀ h1).trans hmin
  have hl : Real.log q ≤ R^3 := by
    have hl' := Real.log_le_log (Nat.cast_pos.mpr hq) hq'
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl'
    norm_num at hl'
    have h3 : 100000 * R ≤ R^3 := by
      refine (mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ R)).trans ?_
      rw [← sq]
      exact pow_le_pow_right₀ h1 (by decide)
    linarith only [h3, h1, hl', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      Real.log_le_sub_one_of_pos (by linarith : 0 < R)]
  let : NeZero q := ⟨hq.ne'⟩
  have hbound (χ : DirichletCharacter ℂ q) : ‖fourier (loss q t) χ‖^2 ≤ X * R^20 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (twist_est hK hb hc hR hx1 hX hl hx χ) 2).trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hx1)]
    calc
      _ ≤ R * (X * (R ^ 6)^2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = X * R^13 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) (by positivity)
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  change (∑ c ∈ residues q, (loss q t c)^2) ≤ X * R ^ 20
  apply le_of_mul_le_mul_left _ hφ
  rw [← energy]
  refine (sum_le_sum fun χ _ => hbound χ).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, hcard]

end SmallTwist

theorem low_eventually : ∀ᶠ R : ℝ in atTop, ∀ X : ℝ, R^8000 ≤ X → X ≤ 2*R^9000 → Low R X := by
  obtain ⟨K, hK, hb⟩ := SmallTwist.primitive_estimate
  exact SmallTwist.eventual_of_twist hK hb

namespace GroupCost

open SmallTwist (residues)

variable {R X U Y : ℝ}

theorem label_card (q a N : ℕ) : (points q a N).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro c hc d hd
  obtain ⟨hcq, _, hac, he⟩ := mem_filter.mp hc
  obtain ⟨hdq, _, _, he'⟩ := mem_filter.mp hd
  exact (Nat.ModEq.cancel_left_of_coprime hac.symm (he.trans he'.symm)).eq_of_lt_of_lt
    (mem_range.mp hcq) (mem_range.mp hdq)

theorem multiplicity (hy : 0 ≤ Y) (w q N : ℕ) (hw : 0 < w) (hd : w ∣ q)
    (V : Finset ℕ) (hv : ∀ a ∈ V, (a : ℝ) ≤ Y) (c : ℕ) :
    ((V.filter fun a => c ∈ points q a N).card : ℝ) ≤ Y / w + 1 := by
  have hcard : (V.filter fun a => c ∈ points q a N).card ≤ ⌊Y / w⌋₊ + 1 := by
    rw [← card_range (⌊Y / w⌋₊ + 1)]
    refine card_le_card_of_injOn (fun a => a / w) ?_ ?_
    · intro a ha
      have hl : ((a / w : ℕ) : ℝ) * w ≤ a := by exact_mod_cast Nat.div_mul_le_self a w
      have hu := hv a (mem_filter.mp ha).1
      have hp : (0 : ℝ) < w := by exact_mod_cast hw
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hp).mpr (hl.trans hu))))
    · intro a ha b hb he
      obtain ⟨_, hc, _, h₁⟩ := mem_filter.mp (mem_filter.mp ha).2
      obtain ⟨_, _, _, h₂⟩ := mem_filter.mp (mem_filter.mp hb).2
      exact (Nat.ext_div_modEq_iff w a b).mpr
        ⟨he, (Nat.ModEq.cancel_right_of_coprime hc.symm (h₁.trans h₂.symm)).of_dvd hd⟩
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

theorem regroup (q N : ℕ) (V : Finset ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ V, ∑ c ∈ points q a N, f c =
      ∑ c ∈ residues q, ((V.filter fun a => c ∈ points q a N).card : ℝ) * f c := by
  calc
    _ = ∑ a ∈ V, ∑ c ∈ residues q, if c ∈ points q a N then f c else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter]
      have he : (residues q).filter (fun c => c ∈ points q a N) = points q a N := by
        ext c
        constructor
        · exact fun h => (mem_filter.mp h).2
        · intro hc
          obtain ⟨hcq, hc', _⟩ := mem_filter.mp hc
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hcq, hc'⟩, hc⟩
      rw [he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]

def weight (Y : ℝ) (w : ℕ) := Y * (Y / w + 1)
def budget (R X : ℝ) (q : ℕ) := ∑ c ∈ residues q, grid R X q c ^ 2

theorem row (hy : 0 ≤ Y) (R X : ℝ) (w q N : ℕ) (hw : 0 < w) (hd : w ∣ q) :
    (∑ a ∈ Icc 1 ⌊Y⌋₊, ∑ c ∈ points q a N, grid R X q c)^2 ≤
      weight Y w * budget R X q := by
  let V := Icc 1 ⌊Y⌋₊
  have hV : (V.card : ℝ) ≤ Y := by
    rw [show V.card = ⌊Y⌋₊ by simp [V, Nat.card_Icc]]
    exact Nat.floor_le hy
  have hm (a : ℕ) : (∑ c ∈ points q a N, grid R X q c)^2 ≤
      ∑ c ∈ points q a N, grid R X q c ^ 2 :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_of_le_one_left
      (sum_nonneg fun _ _ => sq_nonneg _) (by exact_mod_cast label_card q a N))
  have hb : (∑ a ∈ V, (∑ c ∈ points q a N, grid R X q c)^2) ≤
      (Y / w + 1) * budget R X q := by
    refine (sum_le_sum (fun a _ => hm a)).trans ?_
    rw [regroup, budget, mul_sum]
    refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact multiplicity hy w q N hw hd V
      (fun _ ha => (Nat.cast_le.mpr (mem_Icc.mp ha).2).trans (Nat.floor_le hy)) c
  rw [weight, mul_assoc]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul hV hb (sum_nonneg fun _ _ => sq_nonneg _) hy)

theorem harmonic (hR : 100000 ≤ R) :
    ∑ w ∈ Icc 1 ⌊R^4000⌋₊, (1 : ℝ) / w ≤ R ^ 2 := by
  have h1 : 1 ≤ R := by linarith only [hR]
  have hpow : 1 ≤ R ^ 4000 := one_le_pow₀ h1
  have hn : 1 ≤ ⌊R ^ 4000⌋₊ := Nat.le_floor (by simpa using hpow)
  have hl := Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.floor_le (zero_le_one.trans hpow))
  rw [Real.log_pow] at hl
  norm_num at hl
  have hw := wt_bound 0 ⌊R^4000⌋₊
  simp only [wt, pow_zero, pow_one] at hw
  refine hw.trans ?_
  nlinarith only [hR, hl, Real.log_le_sub_one_of_pos (by linarith only [hR] : 0 < R)]

theorem weights (hR : 100000 ≤ R) (hu : 0 ≤ U) (hU : U ≤ R^4000) :
    ∑ w ∈ Icc 1 ⌊R^4000⌋₊, weight (R*U) w ≤ U * R ^ 4005 := by
  have h1 : 1 ≤ R := by linarith only [hR]
  have hb : (R*U) * ∑ w ∈ Icc 1 ⌊R^4000⌋₊, (1 : ℝ) / w ≤ R ^ 4003 := by
    calc
      _ ≤ R * R ^ 4000 * R ^ 2 := mul_le_mul
        (mul_le_mul_of_nonneg_left hU (by positivity)) (harmonic hR)
        (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  have hb' : (⌊R ^ 4000⌋₊ : ℝ) ≤ R ^ 4003 :=
    (Nat.floor_le (by positivity)).trans (pow_le_pow_right₀ h1 (by decide))
  unfold weight
  simp_rw [show ∀ w : ℕ, R * U / (w : ℝ) = R * U * (1 / (w : ℝ)) from fun w => by ring]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
    Nat.card_Icc, Nat.add_sub_cancel]
  calc
    _ ≤ (R * U) * (R ^ 4003 + R ^ 4003) :=
      mul_le_mul_of_nonneg_left (add_le_add hb hb') (by positivity)
    _ = 2 * (U * R ^ 4004) := by ring
    _ ≤ R * (U * R ^ 4004) := mul_le_mul_of_nonneg_right (by linarith only [hR]) (by positivity)
    _ = _ := by ring

theorem ceils {Z X : ℝ} (hz : 1 ≤ Z) (hx : Z ≤ X) :
    (⌈Z⌉₊ : ℝ) ≤ 2 * Z ∧ 0 < ⌈X/Z⌉₊ ∧ (⌈X/Z⌉₊ : ℝ) * Z ≤ 2 * X := by
  have hp : 0 < Z := zero_lt_one.trans_le hz
  have hdiv : 1 ≤ X / Z := by rw [le_div_iff₀ hp, one_mul]; exact hx
  have hc : 0 < (⌈X/Z⌉₊ : ℝ) := (zero_lt_one.trans_le hdiv).trans_le (Nat.le_ceil _)
  refine ⟨?_, Nat.cast_pos.mp hc, ?_⟩
  · exact (Nat.ceil_lt_add_one hp.le).le.trans (by linarith only [hz])
  · have he : (⌈X/Z⌉₊ : ℝ) ≤ 2 * (X / Z) :=
      (Nat.ceil_lt_add_one (zero_le_one.trans hdiv)).le.trans (by linarith only [hdiv])
    rw [← mul_div_assoc] at he
    exact (le_div_iff₀ hp).mp he

theorem parameters (hR : 100000 ≤ R) (hx : R^8000 ≤ X) :
    (count R : ℝ) ≤ 2 * R ^ 3110 ∧ 0 < step R X ∧
    (step R X : ℝ) * R ^ 3110 ≤ 2 * X := by
  have h1 : 1 ≤ R := by linarith only [hR]
  exact ceils (Z := R^3110) (one_le_pow₀ h1) ((pow_le_pow_right₀ h1 (by decide)).trans hx)

theorem in_grid (hR : 100000 ≤ R) (hx : R^8000 ≤ X)
    (j : ℕ) (hj : j ∈ range (count R)) :
    ((j * step R X + step R X : ℕ) : ℝ) ≤ 4 * X := by
  obtain ⟨hc, _, hh⟩ := parameters hR hx
  have hj' : ((j+1:ℕ):ℝ) ≤ 2 * R ^ 3110 :=
    (Nat.cast_le.mpr (Nat.succ_le_of_lt (mem_range.mp hj))).trans hc
  rw [← Nat.succ_mul, Nat.cast_mul]
  calc
    _ ≤ (2 * R ^ 3110) * (step R X : ℝ) := mul_le_mul_of_nonneg_right hj' (by positivity)
    _ = 2 * ((step R X : ℝ) * R ^ 3110) := by ring
    _ ≤ 2 * (2 * X) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

theorem energy_size (hR : 100000 ≤ R) (hx : R^8000 ≤ X) (hX : X ≤ 2*R^9000) :
    R^40 * (X * R^1400 + (step R X : ℝ)^2/R^1400 + R^4120 * (step R X : ℝ)) ≤
      X * R ^ 1441 := by
  have h1 : 1 ≤ R := by linarith only [hR]
  have hx0 : 0 ≤ X := (zero_le_one.trans (one_le_pow₀ h1)).trans hx
  have hh := (parameters hR hx).2.2
  have hsq : (step R X : ℝ)^2 / R^1400 ≤ X * R^1400 := by
    refine (div_le_iff₀ (by positivity : 0 < R^1400)).mpr ?_
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < R^6220)
    calc
      _ = ((step R X : ℝ) * R ^ 3110)^2 := by ring
      _ ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (by positivity) hh 2
      _ = (4 * X) * X := by ring
      _ ≤ (4 * X) * (2 * R ^ 9000) := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = 8 * (X * R ^ 9000) := by ring
      _ ≤ R * (X * R ^ 9000) := mul_le_mul_of_nonneg_right (by linarith only [hR]) (by positivity)
      _ = X * R ^ 9001 := by ring
      _ ≤ X * R ^ 9020 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) hx0
      _ = _ := by ring
  have hlin : R^4120 * (step R X : ℝ) ≤ X * R^1400 := by
    calc
      _ = ((step R X : ℝ) * R ^ 3110) * R ^ 1010 := by ring
      _ ≤ 2 * X * R ^ 1010 := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = 2 * (X * R ^ 1010) := by ring
      _ ≤ R * (X * R ^ 1010) := mul_le_mul_of_nonneg_right (by linarith only [hR]) (by positivity)
      _ = X * R ^ 1011 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) hx0
  calc
    _ ≤ R ^ 40 * (X * R ^ 1400 + X * R ^ 1400 + X * R ^ 1400) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hsq) hlin) (by positivity)
    _ = 3 * (X * R ^ 1440) := by ring
    _ ≤ R * (X * R ^ 1440) := mul_le_mul_of_nonneg_right (by linarith only [hR]) (by positivity)
    _ = _ := by ring

theorem interchange (L : Finset ℕ) (M : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ q ∈ L, ∑ c ∈ residues q, (M : ℝ) * ∑ j ∈ range M, f q c j) =
      (M : ℝ) * ∑ j ∈ range M, ∑ q ∈ L, ∑ c ∈ residues q, f q c j := by
  simp_rw [← mul_sum]
  refine congrArg (fun x : ℝ => (M : ℝ) * x) ?_
  symm
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem grid_squares (hR : 100000 ≤ R) (hx : R^8000 ≤ X) (hX : X ≤ 2*R^9000)
    (h : Energy R X) :
    ∑ q ∈ Icc 1 ⌈R^4120⌉₊, budget R X q ≤ X * R ^ 7663 := by
  let L := Icc 1 ⌈R^4120⌉₊
  let f := fun q c j => jump q c (j * step R X) (step R X) ^ 2
  have hx0 : 0 ≤ X := (pow_nonneg (by linarith only [hR] : 0 ≤ R) 8000).trans hx
  obtain ⟨hc, hp, _⟩ := parameters hR hx
  have hbound (j) (hj : j ∈ range (count R)) :
      ∑ q ∈ L, ∑ c ∈ residues q, f q c j ≤ X * R ^ 1441 :=
    (h _ _ hp (in_grid hR hx j hj)).trans (energy_size hR hx hX)
  have hs : (count R : ℝ) ≤ R ^ 3111 :=
    hc.trans ((mul_le_mul_of_nonneg_right (by linarith only [hR] : 2 ≤ R)
      (by positivity : 0 ≤ R^3110)).trans_eq (pow_succ' R 3110).symm)
  calc
    _ ≤ ∑ q ∈ L, ∑ c ∈ residues q, (count R : ℝ) * ∑ j ∈ range (count R), f q c j := by
      refine sum_le_sum fun q _ => sum_le_sum fun c _ => ?_
      unfold grid
      exact sq_sum_le_card_mul_sum_sq.trans_eq (by rw [card_range])
    _ = (count R : ℝ) * ∑ j ∈ range (count R), ∑ q ∈ L, ∑ c ∈ residues q, f q c j :=
      interchange L (count R) f
    _ ≤ (count R : ℝ) * ∑ _j ∈ range (count R), X * R ^ 1441 :=
      mul_le_mul_of_nonneg_left (sum_le_sum hbound) (by positivity)
    _ = (count R : ℝ) ^ 2 * (X * R ^ 1441) := by
      rw [sum_const, card_range, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ (R ^ 3111)^2 * (X * R ^ 1441) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) (by positivity)
    _ = _ := by ring

theorem sparse_moduli (hR : 100000 ≤ R) (hx : R^8000 ≤ X) (hX : X ≤ 2*R^9000)
    (h : Energy R X) (D : ℕ) (hd : 0 < D) (hD : (D:ℝ) ≤ R^120) :
    ∑ w ∈ Icc 1 ⌊R^4000⌋₊, budget R X (w*D) ≤ X * R ^ 7663 := by
  let L := Icc 1 ⌊R^4000⌋₊
  have hinj : Set.InjOn (fun w : ℕ => w * D) L :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hd he
  have hincl : L.image (fun w => w * D) ⊆ Icc 1 ⌈R^4120⌉₊ := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hq
    have h1 : 0 < w := (mem_Icc.mp hw).1
    have h2 : (w : ℝ) ≤ R ^ 4000 :=
      (Nat.cast_le.mpr (mem_Icc.mp hw).2).trans (Nat.floor_le (by positivity))
    refine mem_Icc.mpr ⟨Nat.mul_pos h1 hd, ?_⟩
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    exact (mul_le_mul h2 hD (by positivity) (by positivity)).trans
      ((pow_add R 4000 120).symm.le.trans (Nat.le_ceil _))
  rw [← sum_image hinj]
  exact (sum_le_sum_of_subset_of_nonneg hincl
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans (grid_squares hR hx hX h)

end GroupCost

theorem grid_aggregate {R X U : ℝ} (hR : 100000 ≤ R) (hx : R^8000 ≤ X) (hX : X ≤ 2*R^9000)
    (hu : R^3000 ≤ U) (hU : U ≤ R^4000) (heq : U * X = R^12000)
    (h : Energy R X) (D N : ℕ) (hd : 0 < D) (hD : (D:ℝ) ≤ R^120) :
    (∑ w ∈ Icc 1 ⌊R^4000⌋₊, ∑ a ∈ Icc 1 ⌊R*U⌋₊,
       ∑ c ∈ points (w*D) a N, grid R X (w*D) c) ≤ R^11860 := by
  have h1 : 1 ≤ R := by linarith only [hR]
  have hu0 : 0 ≤ U := (pow_nonneg (zero_le_one.trans h1) 3000).trans hu
  have hy : 0 ≤ R * U := mul_nonneg (zero_le_one.trans h1) hu0
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (f := GroupCost.weight (R*U))
    (g := fun w => GroupCost.budget R X (w*D))
    (fun _ _ => by unfold GroupCost.weight; positivity)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun w hw => GroupCost.row hy R X w (w*D) N (mem_Icc.mp hw).1 (dvd_mul_right ..))).trans ?_
  calc
    _ ≤ (U * R ^ 4005) * (X * R ^ 7663) :=
      mul_le_mul (GroupCost.weights hR hu0 hU)
        (GroupCost.sparse_moduli hR hx hX h D hd hD)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = R ^ 23668 := by
      rw [mul_mul_mul_comm, heq, ← pow_add, ← pow_add]
    _ ≤ (R ^ 11860)^2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ h1 (by decide)


-- Adapted from Conjectures/TriangleLogSaving/Ts03.lean by gfhdhytghd under Apache-2.0.
-- Decompose each sieve piece into ordered label intervals sharing one grid of prime sums.
namespace GroupedProof

variable {R L X : ℝ} {n m a b g w A N j q c u v i H : ℕ} {s : Finset ℕ}

def lab (rev : Bool) (j n a p : ℕ) :=
  if rev then j*(n-a*p)/n else j*a*p/n

theorem ordered (rev : Bool) (j n a : ℕ) :
    Monotone (lab rev j n a) ∨ Antitone (lab rev j n a) := by
  cases rev
  · exact Or.inl fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_left (j*a) h)
  · exact Or.inr fun _ _ h => Nat.div_le_div_right
      (Nat.mul_le_mul_left j (Nat.sub_le_sub_left (Nat.mul_le_mul_left a h) n))

structure Segment (f : ℕ → ℕ) (i lo hi u v : ℕ) : Prop where
  lower : lo ≤ u
  upper : v ≤ hi
  ok : u ≤ v
  rule : ∀ p, u < p ∧ p ≤ v ↔ (lo < p ∧ p ≤ hi) ∧ f p = i

theorem segment_exists {f : ℕ → ℕ} {lo hi : ℕ}
    (ord : Monotone f ∨ Antitone f) (ex : ∃ r ∈ Ioc lo hi, f r = i) :
    ∃ u v, Segment f i lo hi u v := by
  let V := (Ioc lo hi).filter (fun x => f x = i)
  have ne : V.Nonempty := by
    obtain ⟨x,hx,he⟩ := ex
    exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  let x := V.min' ne
  let y := V.max' ne
  have hx : x ∈ V := V.min'_mem ne
  have hy : y ∈ V := V.max'_mem ne
  have xy : x ≤ y := V.le_max' x hx
  obtain ⟨lx,ex⟩ := mem_filter.mp hx
  obtain ⟨uy,ey⟩ := mem_filter.mp hy
  have lx' : lo < x := (mem_Ioc.mp lx).1
  have uy' : y ≤ hi := (mem_Ioc.mp uy).2
  refine ⟨x-1,y,by omega,uy',by omega,?_⟩
  intro r
  constructor
  · rintro ⟨hr,hr'⟩
    have xr : x ≤ r := by omega
    refine ⟨⟨lx'.trans_le xr,hr'.trans uy'⟩,?_⟩
    rcases ord with ho|ho
    · exact le_antisymm ((ho hr').trans_eq ey) (ex.symm.trans_le (ho xr))
    · exact le_antisymm ((ho xr).trans_eq ex) (ey.symm.trans_le (ho hr'))
  · rintro ⟨hr,he⟩
    have hm : r ∈ V := mem_filter.mpr ⟨mem_Ioc.mpr hr,he⟩
    have hx' : x ≤ r := V.min'_le r hm
    exact ⟨by omega,V.le_max' r hm⟩

theorem grid_cover (hR : 0 < R) (ht : (v:ℝ) ≤ X) : v / step R X ≤ count R := by
  apply Nat.div_le_of_le_mul
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact ht.trans (((div_le_iff₀ (by positivity : 0 < R ^ 3110)).mp (Nat.le_ceil (X / R^3110))).trans
    (mul_le_mul_of_nonneg_left (Nat.le_ceil (R^3110)) (Nat.cast_nonneg _)))

theorem combine_grid {f : ℕ → ℕ} {lo hi : ℕ} {T : Finset ℕ} {l r : ℕ → ℕ}
    (seg : ∀ i ∈ T, Segment f i lo hi (l i) (r i)) (hR : 0 < R)
    (hX : (hi:ℝ) ≤ X) (hH : 0 < step R X) (q c : ℕ) :
    (∑ i ∈ T, ∑ z ∈ Ico (l i / step R X) (r i / step R X),
        jump q c (z * step R X) (step R X)) ≤ grid R X q c := by
  let I := fun i => Ico (l i / step R X) (r i / step R X)
  have key (i) (hi : i ∈ T) (z) (hz : z ∈ I i) : f ((z+1) * step R X) = i := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hz
    exact ((seg i hi).rule _ |>.mp ⟨(Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_of_le hl),
      (Nat.le_div_iff_mul_le hH).mp hr⟩).2
  have disj : (T:Set ℕ).PairwiseDisjoint I := by
    intro i hi j hj hne
    exact disjoint_left.mpr fun {z} hz hz' => hne ((key i hi z hz).symm.trans (key j hj z hz'))
  rw [← sum_biUnion disj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro z hz
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hz
  exact mem_range.mpr ((mem_Ico.mp hm).2.trans_le
    (grid_cover hR ((Nat.cast_le.mpr (seg i hi).upper).trans hX)))

theorem grid_nn (R X : ℝ) (q c : ℕ) : 0 ≤ grid R X q c :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem endpoint (hR : 1 ≤ R) (hw : 0 < w) (hwq : w ≤ q) (ht : τ q ≤ R^2)
    (hL : Real.log X ≤ L) (hl : 0 ≤ L) (hl' : L ≤ R) (hv : (v:ℝ) ≤ X) (hH : 0 < H) (c : ℕ) :
    |err q c v - err q c (v/H*H)| ≤ 3*R^2*((H:ℝ)/w+1) := by
  let u := v/H*H
  have hq := hw.trans_le hwq
  have huv : u ≤ v := Nat.div_mul_le_self v H
  have hd : 0 ≤ (v:ℝ)-u := sub_nonneg.mpr (Nat.cast_le.mpr huv)
  have hgap : ((v:ℝ)-u)/q ≤ (H:ℝ)/w := by
    have hsmall : (v:ℝ) ≤ (u:ℝ)+H := by exact_mod_cast (Nat.lt_div_mul_add hH (a := v)).le
    exact (div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr hsmall) (Nat.cast_nonneg q)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg H) (Nat.cast_pos.mpr hw) (Nat.cast_le.mpr hwq))
  have hu := ap_mono u v q c huv
  have hcard : ((ap v q c \ ap u q c).card:ℝ) ≤ 2*((H:ℝ)/w+1) := by
    rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)]
    rw [sub_div] at hgap
    linarith only [hgap,(abs_le.mp (ap_card v q c hq)).2,
      (abs_le.mp (ap_card u q c hq)).1,(by positivity : 0 ≤ (H:ℝ)/w)]
  have hf : |(∑ p ∈ ap v q c, F p) - ∑ p ∈ ap u q c, F p| ≤ 2*((H:ℝ)/w+1)*R^2 := by
    rw [← sum_sdiff_eq_sub hu]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ L ?_).trans ?_)
    · intro p hp
      have hi := mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
      exact F_bound _ hl ((Real.log_le_log (by exact_mod_cast hi.1)
        ((Nat.cast_le.mpr hi.2).trans hv)).trans hL)
    · rw [nsmul_eq_mul]
      exact mul_le_mul hcard (hl'.trans (le_self_pow₀ hR (by decide))) hl (by positivity)
  have hm : |(v:ℝ)/q.totient - (u:ℝ)/q.totient| ≤ R^2*((H:ℝ)/w+1) := by
    rw [← sub_div,abs_of_nonneg (div_nonneg hd (by positivity))]
    calc
      _ = rho q * (((v:ℝ)-u)/q) := by rw [rho]; field_simp
      _ ≤ _ := mul_le_mul ((rho_le_tau q hq).trans ht)
        (hgap.trans (le_add_of_nonneg_right zero_le_one)) (div_nonneg hd (by positivity)) (sq_nonneg _)
  unfold err
  rw [sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add hf hm).trans ?_)
  exact le_of_eq (by ring)

theorem interval_err (hR : 1 ≤ R) (hw : 0 < w) (hwq : w ≤ q) (ht : τ q ≤ R^2)
    (hL : Real.log X ≤ L) (hl : 0 ≤ L) (hl' : L ≤ R) (hv : (v:ℝ) ≤ X) (hu : u ≤ v)
    (hH : 0 < H) (c : ℕ) :
    |err q c v - err q c u| ≤
      (∑ z ∈ Ico (u/H) (v/H), jump q c (z*H) H) + 6*R^2*((H:ℝ)/w+1) := by
  have e := endpoint hR hw hwq ht hL hl hl' hv hH c
  have e' := endpoint hR hw hwq ht hL hl hl' ((Nat.cast_le.mpr hu).trans hv) hH c
  rw [abs_sub_comm] at e'
  have hg : |err q c (v/H*H) - err q c (u/H*H)| ≤
      ∑ z ∈ Ico (u/H) (v/H), jump q c (z*H) H := by
    rw [← sum_Ico_sub (fun z => err q c (z*H)) (Nat.div_le_div_right hu)]
    simpa only [jump,Nat.succ_mul] using
      (abs_sum_le_sum_abs (fun z => err q c ((z+1)*H) - err q c (z*H)) (Ico (u/H) (v/H)))
  refine (abs_sub_le _ (err q c (v/H*H)) _).trans ?_
  refine (add_le_add e ((abs_sub_le _ (err q c (u/H*H)) _).trans (add_le_add hg e'))).trans ?_
  exact le_of_eq (by ring)

theorem slice_err (hs : primes s) (hu : u ≤ v) (cut : ∀ p ∈ s, p ≤ u)
    (hq : 0 < q) (hc : c.Coprime q) :
    |∑ p ∈ TwoSieve.slice u v q c s, (F p - rho (pr s*q))| ≤
      |err q c v - err q c u| + 2*rho (pr s*q)*2^s.card := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,slice_card _ _ _ _ _ hu,slice_sum hs hu cut]
  let r := fun t : ℕ => rho (pr s*q) * ((clean t q c s).card:ℝ) - (t:ℝ)/q.totient
  have e : (∑ p ∈ ap v q c, F p) - (∑ p ∈ ap u q c, F p) -
      (((clean v q c s).card:ℝ) - (clean u q c s).card) * rho (pr s*q) =
        (err q c v - err q c u) - (r v - r u) := by unfold r err; ring
  have hr (t) : |r t| ≤ rho (pr s*q)*2^s.card := rough_ap hs t q c hq hc
  rw [e]
  exact (abs_sub ..).trans (add_le_add le_rfl ((abs_sub ..).trans
    ((add_le_add (hr v) (hr u)).trans (le_of_eq (by ring)))))

theorem constant_bound {Y M ρ : ℝ} (hR : 10 ≤ R) (hy : 1 ≤ Y) (hl : L ≤ R)
    (hm : M ≤ R) (hm₀ : 0 ≤ M) (hρ : ρ ≤ R^2) :
    6*R^2*Y + 2*ρ*M + (L+ρ) ≤ R^4*Y := by
  have h1 : 1 ≤ R := by linarith
  have hp : R^2 ≤ R^3 := pow_le_pow_right₀ h1 (by decide)
  have hs : R^2 ≤ R^3*Y := hp.trans (le_mul_of_one_le_right (by positivity) hy)
  have hl' := hl.trans ((le_self_pow₀ h1 (show 2 ≠ (0:ℕ) by decide)).trans hs)
  calc
    _ ≤ 6*R^3*Y + 2*R^2*R*Y + (R^3*Y+R^3*Y) := by
      refine add_le_add (add_le_add (by gcongr) ?_) (add_le_add hl' (hρ.trans hs))
      exact (show 2*ρ*M ≤ 2*R^2*R by gcongr).trans (le_mul_of_one_le_right (by positivity) hy)
    _ = 10*(R^3*Y) := by ring
    _ ≤ R*(R^3*Y) := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by ring

theorem segment_bound (win : Window n m a s X L) (ha : 0 < a)
    (hR : 10 ≤ R) (hw : 0 < w) (hwq : w ≤ q) (ht : τ q ≤ R^2)
    (hc : c.Coprime q) (hl' : L ≤ R) (hM : (2:ℝ)^s.card ≤ R)
    (hρ : rho (pr s*q) ≤ R^2) (hH : 0 < H)
    (hlow : lo n m a ≤ u) (hu : u ≤ v) (hhigh : v ≤ hi n m a b) :
    |∑ p ∈ (TwoSieve.slice u v q c s).filter (fun p => (a+b)*p ≠ n),
        (F p - rho (pr s*q))| ≤
      (∑ z ∈ Ico (u/H) (v/H), jump q c (z*H) H) + R^4*((H:ℝ)/w+1) := by
  have hv : (v:ℝ) ≤ X := (Nat.cast_le.mpr
    (hhigh.trans (Nat.div_le_div_right (Nat.sub_le n _)))).trans win.hv
  have hq := hw.trans_le hwq
  have hr := rho_pos (Nat.mul_pos win.hs.pos hq)
  have hl := win.hl
  have est := slice_err win.hs hu (fun p hp => (win.cut p hp).trans hlow) hq hc
  have h1 : 1 ≤ R := by linarith
  have h2 := interval_err h1 hw hwq ht win.hL hl hl' hv hu hH c
  refine (omit_point _ _ (Nat.add_pos_left ha b) _ _ (L+rho (pr s*q))
    (by positivity) ?_).trans ((add_le_add (est.trans (add_le_add h2 le_rfl)) le_rfl).trans ?_)
  · intro p hp
    have hh := mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    refine (abs_sub ..).trans (add_le_add ?_ (abs_of_pos hr).le)
    exact F_bound _ hl ((Real.log_le_log (by exact_mod_cast hh.1)
      ((Nat.cast_le.mpr hh.2).trans hv)).trans win.hL)
  · rw [add_assoc,add_assoc,← add_assoc (6*R^2*_) ]
    exact add_le_add le_rfl (constant_bound hR (le_add_of_nonneg_left (by positivity))
      hl' hM (by positivity) hρ)

theorem residue_cost (A N q p : ℕ) (hq : 0 < q) (hp : p.Coprime q)
    (ha : A.Coprime q) (hr : Nat.ModEq q (A*p) N) :
    grid R X q p ≤ ∑ c ∈ points q A N, grid R X q c := by
  let c := p % q
  have he : Nat.ModEq q c p := Nat.mod_mod p q
  have hc : c.Coprime q := by rw [Nat.Coprime,he.gcd_eq]; exact hp
  have hin : c ∈ points q A N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt p hq),hc,ha,(he.mul_left A).trans hr⟩
  have eq : err q p = err q c := by
    funext t
    have ee : ap t q p = ap t q c := by
      ext x
      simp only [ap,mem_filter]
      exact and_congr_right' ⟨fun h => h.trans he.symm,fun h => h.trans he⟩
    rw [err,err,ee]
  have eg : grid R X q p = grid R X q c := by simp only [grid,jump,eq]
  rw [eg]
  exact single_le_sum (f := grid R X q) (fun z _ => grid_nn R X q z) hin

theorem fee_nn (hR : 0 ≤ R) (X : ℝ) (w q A N : ℕ) : 0 ≤ fee R X w q A N :=
  (add_nonneg (sum_nonneg (fun _ _ => grid_nn ..)) (mul_nonneg (pow_nonneg hR _) (by positivity)))

theorem pack {T : Finset ℕ} (hR : 10 ≤ R) (ht : (T.card : ℝ) ≤ R^3000+1)
    {Y : ℝ} (hy : 0 ≤ Y) : (T.card:ℝ)*(R^4*Y) ≤ R^3010*Y := by
  have h1 : 1 ≤ R := by linarith
  have h2 : 2 ≤ R^6 :=
    (show 2 ≤ R by linarith).trans (le_self_pow₀ h1 (by decide))
  have hb : R^3000+1 ≤ 2*R^3000 := by linarith only [one_le_pow₀ h1 (n := 3000)]
  calc
    _ ≤ (R^6*R^3000)*(R^4*Y) := mul_le_mul_of_nonneg_right
      (ht.trans (hb.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))) (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,← pow_add]

theorem fiber_interval {f : ℕ → ℕ} {D p r : ℕ} (z : Factors a b n g A w N)
    (h0 : (p,r) ∈ part n m a b s D) (hd : A.Coprime D)
    (hs : Segment f i (lo n m a) (hi n m a b) u v) (G : ℕ → ℝ) :
    (∑ x ∈ (part n m a b s D).filter (fun x => f x.1 = i), G x.1) =
      ∑ x ∈ (TwoSieve.slice u v (w*D) p s).filter (fun r => (a+b)*r ≠ n), G x := by
  rw [sum_filter,z.fiber h0 hd (fun x => if f x = i then G x else 0),← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  have hx := hs.rule x
  simp only [TwoSieve.slice,clean,ap,mem_filter,mem_Icc]
  grind

theorem part_bound {f : ℕ → ℕ} {T : Finset ℕ} {l r : ℕ → ℕ}
    (z : Factors a b n g A w N) (win : Window n m a s X L)
    (seg : ∀ i ∈ T, Segment f i (lo n m a) (hi n m a b) (l i) (r i))
    (hR : 10 ≤ R) (hc : N.Coprime w) (ht : τ w ≤ R) (hl : 1 ≤ L) (hl' : L ≤ R)
    (hp : ∀ p ∈ s, (p:ℝ) ≤ L) (hM : (2:ℝ)^s.card ≤ R)
    (hcard : (T.card:ℝ) ≤ R^3000+1) (hH : 0 < step R X)
    (t : Finset ℕ) (hsub : t ∈ (away s A).powerset) :
    (∑ i ∈ T, |∑ x ∈ (part n m a b s (pr t)).filter (fun x => f x.1 = i),
      (F x.1 - rho (pr s*w))|) ≤ fee R X w (w*pr t) A N := by
  have hR₀ : 0 < R := by linarith
  by_cases ne : (part n m a b s (pr t)).Nonempty
  case neg => simpa [not_nonempty_iff_eq_empty.mp ne] using fee_nn hR₀.le X w (w*pr t) A N
  obtain ⟨⟨p,y⟩,h₀⟩ := ne
  have sub := (mem_powerset.mp hsub).trans (away_sub s A)
  have hD := win.hs.mono sub
  have hmq := Nat.mul_pos z.hw hD.pos
  have hwq := Nat.le_mul_of_pos_right w hD.pos
  have had := (win.hs.copAway A).of_dvd_right (pr_dvd (mem_powerset.mp hsub))
  obtain ⟨e,_,_,_,pc,_⟩ := (row_mem z.apos z.bpos).mp (mem_filter.mp h₀).1
  have hcp := Nat.coprime_mul_iff_right.mpr
    ⟨(z.rcop e).mpr hc,pc.of_dvd_right (pr_dvd sub)⟩
  have hq : τ (w * pr t) ≤ R^2 := by
    have hτ := (tau_pr hD).trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (card_le_card sub)).trans hM)
    rw [sq]
    exact (tau_mul ..).trans (mul_le_mul ht hτ (tau_nn _) hR₀.le)
  have hr : rho (pr s * (w*pr t)) = rho (pr s*w) := by
    rw [← mul_assoc,rho_stable (Nat.mul_pos win.hs.pos z.hw) (dvd_mul_of_dvd_left (pr_dvd sub) _)]
  have hρ : rho (pr s * (w*pr t)) ≤ R^2 := by
    rw [hr,sq]
    exact (rho_cost win.hs z.hw hl hp).trans (mul_le_mul ht hl' win.hl hR₀.le)
  have hub : (hi n m a b : ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le n _))).trans win.hv
  refine (sum_le_sum (g := fun i =>
    (∑ z ∈ Ico (l i / step R X) (r i / step R X), jump (w*pr t) p (z*step R X) (step R X)) +
      R^4*((step R X:ℝ)/w+1)) ?_).trans ?_
  · intro i hi
    rw [fiber_interval z h₀ had (seg i hi) (fun x => F x - rho (pr s*w))]
    have hb := segment_bound win z.apos hR z.hw hwq hq hcp hl' hM hρ hH
      (seg i hi).lower (seg i hi).ok (seg i hi).upper
    rwa [hr] at hb
  · rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add ((combine_grid seg hR₀ hub hH _ _).trans (residue_cost A N _ p hmq hcp
      (Nat.coprime_mul_iff_right.mpr ⟨z.cp,had⟩) (z.rem e (mem_filter.mp h₀).2)))
      (pack hR hcard (by positivity))

theorem unfold_group (rev : Bool) (n m a b j : ℕ) (s : Finset ℕ) :
    grouped n m a b s j rev =
      ∑ i ∈ (keep n m a b s).image (fun x => lab rev j n a x.1),
        |∑ v ∈ (keep n m a b s).filter (fun v => lab rev j n a v.1 = i),
          (F v.1 - (if (n/a.gcd b).Coprime (b/a.gcd b)
            then rho (pr s*(b/a.gcd b)) else 0))| := by
  let V := keep n m a b s
  let f := fun v : ℕ × ℕ => if rev then j*b*v.2/n else j*a*v.1/n
  have key (v) (hv : v ∈ V) : f v = lab rev j n a v.1 := by
    have he := (mem_filter.mp (mem_filter.mp hv).1).2.1
    have hv' : n - a*v.1 = b*v.2 := by omega
    simp only [f,lab,hv',mul_assoc]
  refine sum_congr (image_congr (fun v hv => key v hv)) ?_
  intro i _
  have eq : V.filter (fun v => f v = i) = V.filter (fun v => lab rev j n a v.1 = i) := by
    ext v
    simp only [mem_filter]
    exact and_congr_right fun hv => by rw [key v hv]
  dsimp only [grouped]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold V f at eq
  rw [eq]

theorem decompose (z : Factors a b n g A w N) (hs : primes s)
    (he : (keep n m a b s).Nonempty) (f : ℕ → ℕ) (i : ℕ) :
    |∑ v ∈ (keep n m a b s).filter (fun v => f v.1 = i), (F v.1 - rho (pr s*w))| ≤
      ∑ t ∈ (away s A).powerset,
        |∑ v ∈ (part n m a b s (pr t)).filter (fun v => f v.1 = i), (F v.1 - rho (pr s*w))| := by
  obtain ⟨⟨p,q⟩,hp⟩ := he
  obtain ⟨hr,hq⟩ := mem_filter.mp hp
  have e := ((row_mem z.apos z.bpos).mp hr).1
  let G := fun v : ℕ × ℕ => if f v.1 = i then F v.1 - rho (pr s*w) else 0
  have hh : (∑ v ∈ keep n m a b s, G v) =
      ∑ t ∈ (away s A).powerset, sg t * ∑ v ∈ part n m a b s (pr t), G v := by
    simp only [part,mul_sum,sum_filter,keep,mul_ite,mul_zero]
    rw [sum_comm (s := (away s A).powerset)]
    refine sum_congr rfl ?_
    rintro ⟨x,y⟩ hxy
    have hj := ((row_mem z.apos z.bpos).mp hxy).1
    have hu := (hs.mono (away_sub s A)).mobius y
    have e1 := z.qcop hj e hq hs
    have e2 := congrArg (· * G (x,y)) hu
    simpa only [sum_mul,ite_mul,one_mul,zero_mul,e1] using e2
  rw [sum_filter,hh]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul,abs_sg,one_mul,sum_filter]

theorem side (rev : Bool) (z : Factors a b n g A w N)
    (win : Window n m a s X L) (hR : 10 ≤ R) (hn : 0 < n) (hw : w ≤ n.sqrt)
    (ht : τ w ≤ R) (hj : (j:ℝ) ≤ R^3000) (hl : 1 ≤ L) (hl' : L ≤ R)
    (hp : ∀ p ∈ s, (p:ℝ) ≤ L) (hM : (2:ℝ)^s.card ≤ R) (hH : 0 < step R X) :
    (∑ i ∈ (keep n m a b s).image (fun x => lab rev j n a x.1),
        |∑ v ∈ (keep n m a b s).filter (fun v => lab rev j n a v.1 = i),
          (F v.1 - (if N.Coprime w then rho (pr s*w) else 0))|) ≤ sumFee R X s w A N := by
  have hR₀ : 0 ≤ R := by linarith
  have nn : 0 ≤ sumFee R X s w A N := sum_nonneg fun _ _ => fee_nn hR₀ ..
  by_cases hc : N.Coprime w
  case neg =>
    rw [ite_eq_right hc]
    refine le_trans (le_of_eq (sum_eq_zero ?_)) nn
    intro i _
    rw [abs_eq_zero]
    refine sum_eq_zero ?_
    rintro ⟨p,q⟩ hpq
    have hrow := (mem_filter.mp (mem_filter.mp hpq).1).1
    obtain ⟨he,_,hl,_⟩ := (row_mem z.apos z.bpos).mp hrow
    have hwp : w < p := hw.trans_lt ((le_max_right ..).trans_lt hl)
    rw [sub_zero]
    apply ite_eq_right
    intro hprime
    exact hc ((z.rcop he).mp (hprime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt z.hw hwp)))
  rw [ite_eq_left hc]
  by_cases e : (keep n m a b s).Nonempty
  case neg => simpa [not_nonempty_iff_eq_empty.mp e] using nn
  let f := lab rev j n a
  let T := (keep n m a b s).image (fun x => f x.1)
  have hcard : (T.card:ℝ) ≤ R^3000+1 := by
    have sub : T ⊆ range (j+1) := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      have h₀ := (mem_filter.mp (mem_filter.mp hx).1).2.1
      refine mem_range.mpr ?_
      have hb := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) hn
      unfold f lab
      split
      · exact (Nat.div_lt_iff_lt_mul hn).mpr
          ((Nat.mul_le_mul_left j (Nat.sub_le ..)).trans_lt hb)
      · rw [mul_assoc]
        exact (Nat.div_lt_iff_lt_mul hn).mpr
          ((Nat.mul_le_mul_left j ((Nat.le_add_right ..).trans_eq h₀)).trans_lt hb)
    have hc := card_le_card sub
    rw [card_range] at hc
    exact (Nat.cast_le.mpr hc).trans (by push_cast; exact add_le_add hj le_rfl)
  have segments (i) (hi₀ : i ∈ T) :
      ∃ u v, Segment f i (lo n m a) (hi n m a b) u v := by
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hi₀
    obtain ⟨_,_,h₁,h₂,_⟩ := (row_mem z.apos z.bpos).mp (mem_filter.mp hpq).1
    exact segment_exists (ordered rev j n a) ⟨p,mem_Ioc.mpr ⟨h₁,h₂⟩,rfl⟩
  choose! l r seg using segments
  refine (sum_le_sum (fun i _ => decompose z win.hs e f i)).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (fun t ht' => part_bound z win seg hR hc ht hl hl' hp hM hcard hH t ht')).trans
    (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (away_sub s A))
      (fun _ _ _ => fee_nn hR₀ ..))

end GroupedProof

theorem grouped_control {n m a b j : ℕ} {s : Finset ℕ} {R L X : ℝ} (rev : Bool)
    (hR : 100000 ≤ R) (hx : R^8000 ≤ X) (hX : X ≤ 2*R^9000)
    (win : Window n m a s X L) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hd : a.gcd b ∣ n) (hw : b ≤ n.sqrt) (ht : τ (b/a.gcd b) ≤ R)
    (hj : (j:ℝ) ≤ R^3000) (hl : 1 ≤ L) (hl' : L ≤ R)
    (hp : ∀ p ∈ s, (p:ℝ) ≤ L) (hc : (2:ℝ)^s.card ≤ R) :
    grouped n m a b s j rev ≤ sumFee R X s (b/a.gcd b) (a/a.gcd b) (n/a.gcd b) := by
  have hrange : X ∈ Set.Icc (R^8000) (2*R^9000) := ⟨hx,hX⟩
  have hg := Nat.gcd_pos_of_pos_left b ha
  have h : Factors a b n (a.gcd b) (a/a.gcd b) (b/a.gcd b) (n/a.gcd b) :=
    ⟨hg,Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..)) hg,
     Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right ..)) hg,
     Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),
     Nat.mul_div_cancel' hd,Nat.coprime_div_gcd_div_gcd hg⟩
  have hr : 0 < R := by linarith only [hR]
  have hpos : 0 < X := (by positivity : 0 < R ^ 8000).trans_le hrange.1
  have hH : 0 < step R X := Nat.ceil_pos.mpr (by positivity)
  rw [GroupedProof.unfold_group]
  exact GroupedProof.side rev h win (by linarith only [hR]) hn ((Nat.div_le_self ..).trans hw)
    ht hj hl hl' hp hc hH

structure Size (n j : ℕ) (s : Finset ℕ) (R L : ℝ) : Prop where
  big : 100000 ≤ R
  scale : R^12000 = (n:ℝ)
  logeq : L = 1+Real.log n
  one : 1 ≤ L
  small : L ≤ R
  sieved : primes s
  cut : ∀ p ∈ s, (p:ℝ) ≤ L
  many : (2:ℝ)^s.card ≤ R
  cells : (j:ℝ) ≤ R^3000
  divisors : ∀ b : ℕ, 0 < b → b ≤ n → τ b ≤ R
  low : ∀ X : ℝ, R^8000 ≤ X → X ≤ 2*R^9000 → Low R X

theorem grid_sieve_count :
    ∀ᶠ L : ℝ in atTop, ∀ s : Finset ℕ, primes s → (∀ p ∈ s, (p:ℝ) ≤ L) →
      (2:ℝ)^s.card ≤ Real.exp (L / 24000) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (24000*(Real.log 4+1)*Real.log 2)),
    eventually_ge_atTop (1:ℝ)] with L h h' hl
  intro s hs hp
  have e : s ⊆ Nat.primesLE ⌊L⌋₊ :=
    fun p hq => Nat.mem_primesLE.mpr ⟨Nat.le_floor (hp p hq),hs p hq⟩
  have g := card_le_card e
  rw [Nat.primesLE_card_eq_primeCounting] at g
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_exp]
  have hlog : 0 < Real.log L := lt_of_lt_of_le (by positivity) h'
  refine (mul_le_mul_of_nonneg_right ((show (s.card:ℝ) ≤ _ by exact_mod_cast g).trans h)
    h2.le).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hlog]
  nlinarith only [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ L)]

theorem sizes (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop,
      let L := 1 + Real.log (n:ℝ)
      let s := (Icc 1 n).filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ L)
      let j := 2^⌊Real.log n / (4*Real.log 2)⌋₊
      ∃ R : ℝ, Size n j s R L ∧ L^A ≤ R := by
  obtain ⟨C,hC,hτ⟩ :=
    LixiangAnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow
      (show (0:ℝ) < 1/24000 by norm_num)
  have hl : Tendsto (fun n : ℕ => 1+Real.log n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/12000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12000)).comp tendsto_natCast_atTop_atTop
  have hr' : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/24000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/24000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hl.eventually (eventually_ge_atTop 2),
      hl.eventually grid_sieve_count, hr.eventually (eventually_ge_atTop 100000),
      hr.eventually low_eventually, hr'.eventually (eventually_ge_atTop C),
      hl.eventually (smalllog 1 (24000*A) (by norm_num) (by positivity)),
      hl.eventually (smalllog 1 24000 (by norm_num) (by norm_num))] with n hn hL hc hR hs hdiv hpow hlog
  let R := (n:ℝ)^((1:ℝ)/12000)
  let L := 1+Real.log (n:ℝ)
  let s := (Icc 1 n).filter fun r => Nat.Prime r ∧ (r:ℝ) ≤ L
  have hp : primes s := fun _ h => (mem_filter.mp h).2.1
  have hcut : ∀ p ∈ s, (p:ℝ) ≤ L := fun p h => (mem_filter.mp h).2.2
  change 2 ≤ L at hL
  have hl0 : 0 < L := by linarith
  have hn0 : 0 < (n:ℝ) := by positivity
  have hr0 : 0 < R := by unfold R; positivity
  have hlogR : L / 24000 ≤ Real.log R := by
    unfold R
    rw [Real.log_rpow hn0]
    unfold L at *
    linarith only [hL]
  change 24000 * A * Real.log L ≤ L ^ (1:ℝ) at hpow
  change 24000 * Real.log L ≤ L ^ (1:ℝ) at hlog
  rw [Real.rpow_one] at hpow hlog
  refine ⟨R,⟨hR,?_,rfl,by linarith,?_,hp,hcut,?_,?_,?_,hs⟩,?_⟩
  · unfold R
    rw [← Real.rpow_mul_natCast hn0.le]
    norm_num
  · exact (Real.log_le_log_iff hl0 hr0).mp (by linarith only [hlog,hlogR])
  · exact (hc s hp hcut).trans ((Real.exp_le_exp.mpr hlogR).trans_eq (Real.exp_log hr0))
  · have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hf : (⌊Real.log n / (4*Real.log 2)⌋₊ : ℝ) * (4*Real.log 2) ≤ Real.log n :=
      (le_div_iff₀ (by positivity)).mp (Nat.floor_le
        (div_nonneg (Real.log_nonneg hn') (by positivity)))
    rw [Nat.cast_pow,Nat.cast_ofNat]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    unfold R
    rw [Real.log_rpow hn0]
    push_cast
    linarith only [hf]
  · intro b hb hb'
    refine (hτ b hb).trans ?_
    calc
      _ ≤ (n:ℝ)^((1:ℝ)/24000) * (n:ℝ)^((1:ℝ)/24000) :=
        mul_le_mul hdiv (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb') (by norm_num))
          (by positivity) (by positivity)
      _ = R := by rw [← Real.rpow_add hn0]; unfold R; norm_num
  · apply (Real.log_le_log_iff (by positivity) hr0).mp
    rw [Real.log_rpow hl0]
    linarith only [hpow,hlogR]

def Band (n : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ n < p.1^4 ∧ p.1^3 ≤ n ∧
    p.2^3 ≤ n ∧ p.1.gcd p.2 ∣ n



namespace Outer
variable {R X U : ℝ} {w D q c : ℕ}

lemma absorb (hR : 100000 ≤ R) (k : ℕ) : R^k + R^k ≤ R^(k+1) := by
  rw [← two_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith only [hR]) (pow_nonneg (by linarith only [hR]) k)

lemma prime_pos (p : ℕ) : 0 ≤ F p := by
  unfold F
  split
  · next h => exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

lemma total_var (N H q c : ℕ) :
    (∑ j ∈ range N, jump q c (j*H) H) ≤
      (∑ p ∈ ap (N*H) q c, F p) + ((N*H : ℕ):ℝ) / q.totient := by
  let val := fun j => ∑ p ∈ ap (j*H) q c, F p
  let v := fun j : ℕ => val j + ((j*H:ℕ):ℝ) / q.totient
  calc
    _ ≤ ∑ j ∈ range N, (v (j+1) - v j) := by
      refine sum_le_sum fun j _ => ?_
      have hle : j*H ≤ (j+1)*H := Nat.mul_le_mul_right H (Nat.le_succ _)
      have e : val j ≤ val (j+1) :=
        sum_le_sum_of_subset_of_nonneg (ap_mono _ _ _ _ hle) (fun _ _ _ => prime_pos _)
      have f := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hle)
        (Nat.cast_nonneg (α:=ℝ) q.totient)
      rw [jump,← Nat.succ_mul,err,err,abs_le]
      dsimp only [v,val] at *
      constructor <;> linarith only [e,f]
    _ ≤ _ := by
      rw [sum_range_sub]
      exact sub_le_self _ (add_nonneg (sum_nonneg fun _ _ => prime_pos _)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 80000 in
lemma crude_grid (hR : 100000 ≤ R) (hx : R^8000 ≤ X) (hX : X ≤ 2*R^9000)
    (hq : 0 < q) (hτ : τ q ≤ R^2) (c : ℕ) :
    grid R X q c ≤ R ^ 4 * (X / q + 1) := by
  have h0 : 0 < R := by linarith
  have hx0 : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hq0 := Nat.cast_pos (α:=ℝ) |>.mpr hq
  let t := count R * step R X
  obtain ⟨hm,_,hh⟩ := GroupCost.parameters hR hx
  have ht : (t:ℝ) ≤ 4 * X := by
    unfold t
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans ?_
    linarith only [hh]
  have hθ : ∑ p ∈ ap t q c, F p ≤ (4 * X / q + 1) * R^2 := by
    have hcard := (abs_le.mp (ap_card t q c hq)).2
    have hℓ : (↑(ap t q c).card:ℝ) ≤ 4 * X/q + 1 := by
      linarith only [hcard,div_le_div_of_nonneg_right ht hq0.le]
    refine le_trans (sum_le_card_nsmul _ _ (R^2) ?_) ?_
    · intro p hp
      have h := mem_Icc.mp (mem_filter.mp hp).1
      have hle : (p:ℝ) ≤ 8*R^9000 := (Nat.cast_le.mpr h.2).trans (by linarith only [ht,hX])
      exact (le_abs_self _).trans (F_bound _ (sq_nonneg _) (by
        linarith only [BdhLocal.log_bound hR (Nat.cast_pos.mpr h.1) hle]))
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hℓ (sq_nonneg _)
  have hφ : (t:ℝ) / q.totient ≤ R^2 * (4 * X/q) := by
    calc
      _ ≤ 4*X/q.totient := div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)
      _ = rho q * (4 * X/q) := by unfold rho; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((rho_le_tau q hq).trans hτ) (by positivity)
  refine (total_var ..).trans ((add_le_add hθ hφ).trans ?_)
  rw [mul_div_assoc]
  have ht1 : 8 * R^2 ≤ R^4 := by
    rw [show (4:ℕ) = 2+2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hR]) (sq_nonneg _)
  exact le_trans (by nlinarith only [sq_nonneg R] :
    (4 * (X / q) + 1) * R^2 + R^2 * (4 * (X/q)) ≤ 8 * R^2 * (X/q + 1))
    (mul_le_mul_of_nonneg_right ht1 (by positivity))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 80000 in
lemma sliced (hR : 100000 ≤ R) (hu : 0 ≤ U) (hU : U ≤ R^4000)
    (f : ℕ → ℕ → ℝ) (K Y : ℝ) (hk : 0 ≤ K) (hy : 0 ≤ Y)
    (hk' : K ≤ R^3010) (hxy : U*K*Y ≤ R^11901)
    (hf : ∀ w ∈ Icc 1 ⌊R^4000⌋₊, ∀ a : ℕ, f w a ≤ K * (Y/w + 1)) :
    (∑ w ∈ Icc 1 ⌊R^4000⌋₊, ∑ a ∈ Icc 1 ⌊R*U⌋₊, f w a) ≤ R^11910 := by
  have hr : 0 < R := by linarith only [hR]
  have h1 : 1 ≤ R := by linarith only [hR]
  let I := Icc 1 ⌊R^4000⌋₊
  let T := Icc 1 ⌊R*U⌋₊
  have hi : (I.card:ℝ) ≤ R^4000 := by
    simp only [I,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have ht : (T.card:ℝ) ≤ R*U := by
    simp only [T,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  calc
    _ ≤ ∑ w ∈ I, R*U * (K * (Y * (1 / (w:ℝ)) + 1)) := by
      refine sum_le_sum fun w e => ?_
      have h := sum_le_card_nsmul T (f w) _ (fun a _ => hf w e a)
      rw [nsmul_eq_mul] at h
      rw [← mul_div_assoc,mul_one]
      exact h.trans (mul_le_mul_of_nonneg_right ht (by positivity))
    _ ≤ R*U * (K * (Y*R^2 + R^4000)) := by
      rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (GroupCost.harmonic hR) hy) hi) hk) (by positivity)
    _ = U*K*Y * R^3 + R * U * K * R^4000 := by ring
    _ ≤ R^11901*R^3 + R*R^4000*R^3010*R^4000 := by gcongr
    _ = R^11904 + R^11011 := by ring
    _ ≤ R^11904 + R^11904 := add_le_add le_rfl (pow_le_pow_right₀ h1 (by decide))
    _ ≤ R^11905 := absorb hR 11904
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 80000 in
lemma fee_bound (hR : 100000 ≤ R) (hx : R^8000 ≤ X) (hX : X ≤ 2*R^9000)
    (hu : R^3000 ≤ U) (hU : U ≤ R^4000) (heq : U * X = R^12000)
    (h : Energy R X) (D N : ℕ) (hd : 0 < D) (ht : τ D ≤ R)
    (hw : ∀ w ∈ Icc 1 ⌊R^4000⌋₊, τ w ≤ R) :
    (∑ w ∈ Icc 1 ⌊R^4000⌋₊, ∑ a ∈ Icc 1 ⌊R*U⌋₊, fee R X w (w*D) a N) ≤ R^11911 := by
  have hr : 0 < R := by linarith only [hR]
  have h1 : 1 ≤ R := by linarith only [hR]
  have hu0 : 0 < U := zero_lt_one.trans_le ((one_le_pow₀ h1).trans hu)
  have hx0 : 0 < X := zero_lt_one.trans_le ((one_le_pow₀ h1).trans hx)
  have he : U * R^3010 * (step R X : ℝ) ≤ R^11901 := by
    apply le_of_mul_le_mul_right _ (pow_pos hr 100)
    have hs := (GroupCost.parameters hR hx).2.2
    calc
      _ = U * ((step R X : ℝ) * R^3110) := by ring
      _ ≤ U * (2*X) := mul_le_mul_of_nonneg_left hs hu0.le
      _ = 2 * R^12000 := by rw [← heq]; ring
      _ ≤ R * R^12000 := mul_le_mul_of_nonneg_right (by linarith only [hR]) (by positivity)
      _ = _ := by ring
  unfold fee
  simp only [sum_add_distrib]
  refine le_trans ?_ (absorb hR 11910)
  refine add_le_add ?_ (sliced hR hu0.le hU _ (R^3010) (step R X) (by positivity) (by positivity)
      le_rfl he (fun _ _ _ => le_rfl))
  by_cases hD : (D:ℝ) ≤ R^120
  · exact (grid_aggregate hR hx hX hu hU heq h D N hd hD).trans
      (pow_le_pow_right₀ h1 (by decide))
  have hz : U * R^4 * (X/D) ≤ R^11901 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ = R^11901 * R^103 := by
        rw [show U*R^4*X = U*X*R^4 by ring,heq]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ h1 (by decide : (103:ℕ) ≤ 120)).trans (not_le.mp hD).le) (by positivity)
  refine sliced hR hu0.le hU _ (R^4) (X/D) (by positivity) (by positivity)
    (pow_le_pow_right₀ h1 (by decide)) hz ?_
  intro w ew a
  have hp := Nat.mul_pos (mem_Icc.mp ew).1 hd
  have hτ := (tau_mul w D).trans ((mul_le_mul (hw w ew) ht (tau_nn _) hr.le).trans_eq (sq R).symm)
  have hc := sum_le_card_nsmul (points (w*D) a N) (grid R X (w*D)) _
    (fun c _ => crude_grid hR hx hX hp hτ c)
  rw [nsmul_eq_mul,Nat.cast_mul, mul_comm (w:ℝ) (D:ℝ),← div_div] at hc
  exact hc.trans (mul_le_of_le_one_left (by positivity) (by exact_mod_cast GroupCost.label_card _ _ _))



variable {n j m g : ℕ} {s : Finset ℕ} {L : ℝ} (h : Size n j s R L)
include h

lemma big : 1 ≤ R := le_trans (by norm_num) h.big
lemma pos : 0 < R := lt_of_lt_of_le (by norm_num) h.big
lemma scale_one {a : ℕ} (he : R^a = (n:ℝ)) : 1 ≤ n := by
  have h1 : 1 ≤ (n:ℝ) := (one_le_pow₀ (big h)).trans_eq he
  exact_mod_cast h1

lemma npos : 0 < n := scale_one h h.scale

lemma next_pow {r : ℝ} (hr : r ≤ R) (k : ℕ) : r * R^k ≤ R^(k+1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hr (pow_nonneg (pos h).le _)

lemma window_ok (m : ℕ) (a : ℕ) (ha : 0 < a)
    (hx : R^8000 ≤ X) (hux : U*X = R^12000) (hu : 1 ≤ U) (hUa : U ≤ a) :
    Window n m a s X L := by
  have hr := pos h
  have hn := npos h
  have hx0 : 0 < X := zero_lt_one.trans_le ((one_le_pow₀ (big h)).trans hx)
  rw [h.scale] at hux
  refine ⟨h.sieved,?_,hx0.le,?_,?_,zero_le_one.trans h.one⟩
  · intro p hp
    refine le_trans ?_ (le_max_right ..)
    rw [Nat.le_sqrt']
    have hpr := (h.cut p hp).trans h.small
    have hu' := (pow_le_pow_left₀ (Nat.cast_nonneg p) hpr 2).trans
      ((pow_le_pow_right₀ (big h) (by decide : (2:ℕ) ≤ 12000)).trans_eq h.scale)
    exact_mod_cast hu'
  · refine (Nat.cast_div_le (α:=ℝ)).trans ?_
    rw [div_le_iff₀ (by positivity),← hux,mul_comm X]
    exact mul_le_mul_of_nonneg_right hUa hx0.le
  · rw [h.logeq]
    exact (Real.log_le_log hx0 ((le_mul_of_one_le_left hx0.le hu).trans_eq hux)).trans
      (le_add_of_nonneg_left zero_le_one)

lemma third {b : ℕ} (hb : b^3 ≤ n) : (b:ℝ) ≤ R^4000 := by
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg b)
    (pow_nonneg (pos h).le 4000) (by decide : (3:ℕ) ≠ 0)).mp
  rw [← pow_mul, show 4000 * 3 = 12000 by decide, h.scale]
  exact_mod_cast hb

set_option maxRecDepth 80000 in
lemma sum_fee (hx : R^8000 ≤ X) (hX : X ≤ 2*R^9000)
    (hu : R^3000 ≤ U) (hU : U ≤ R^4000) (heq : U * X = R^12000) (N : ℕ) :
    (∑ p ∈ Icc 1 ⌊R^4000⌋₊ ×ˢ Icc 1 ⌊R*U⌋₊, sumFee R X s p.1 p.2 N) ≤ R^11912 := by
  have hr := pos h
  have hE := bdh h.big hx hX (h.low X hx hX)
  have hw (w : ℕ) (hw : w ∈ Icc 1 ⌊R^4000⌋₊) : τ w ≤ R := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hw
    apply h.divisors _ h₁
    have he := ((Nat.cast_le.mpr h₂).trans (Nat.floor_le (pow_nonneg hr.le 4000))).trans
      ((pow_le_pow_right₀ (big h) (by decide : (4000:ℕ) ≤ 12000)).trans_eq h.scale)
    exact_mod_cast he
  unfold sumFee
  rw [sum_comm]
  have hi : (s.powerset.card:ℝ) ≤ R := by
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]; exact h.many
  refine (sum_le_card_nsmul _ _ (R ^ 11911) ?_).trans ?_
  · intro t ht
    have sub := mem_powerset.mp ht
    have hp := h.sieved.mono sub
    have hτ := (tau_pr hp).trans ((pow_le_pow_right₀ (by norm_num) (card_le_card sub)).trans h.many)
    rw [sum_product]
    exact fee_bound h.big hx hX hu hU heq hE _ N hp.pos hτ hw
  · rw [nsmul_eq_mul]
    exact next_pow h hi 11911

def weighted (n m j : ℕ) (s : Finset ℕ) (rev : Bool) (p : ℕ × ℕ) :=
  τ p.1 * τ p.2 * grouped n m p.1 p.2 s j rev

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1000000 in
lemma gcd_part (rev : Bool) (hx : R^8000 ≤ X) (hX : X ≤ 2*R^9000)
    (hu : R^3000 ≤ U) (hU : U ≤ R^4000) (heq : U * X = R^12000)
    (hg : g ∈ n.divisors) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, Band n p ∧ U ≤ (p.1:ℝ) ∧ (p.1:ℝ) ≤ R*U ∧ p.1.gcd p.2 = g) :
    ∑ p ∈ P, weighted n m j s rev p ≤ R^11914 := by
  have hr := pos h
  have h1 := big h
  have hg0 := Nat.pos_of_mem_divisors hg
  let f := fun p : ℕ × ℕ => (p.2/g,p.1/g)
  let V := Icc 1 ⌊R^4000⌋₊ ×ˢ Icc 1 ⌊R*U⌋₊
  have hdiv (p) (hp : p ∈ P) : g ∣ p.1 ∧ g ∣ p.2 := by
    rw [← (hP p hp).2.2.2]; exact ⟨Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..⟩
  have hf : Set.InjOn f ↑P := by
    intro p hp q hq e
    have hl : p.2/g=q.2/g := congrArg Prod.fst e
    have hh : p.1/g=q.1/g := congrArg Prod.snd e
    exact Prod.ext
      ((Nat.mul_div_cancel' (hdiv p hp).1).symm.trans ((congrArg (g*·) hh).trans
        (Nat.mul_div_cancel' (hdiv q hq).1)))
      ((Nat.mul_div_cancel' (hdiv p hp).2).symm.trans ((congrArg (g*·) hl).trans
        (Nat.mul_div_cancel' (hdiv q hq).2)))
  have hsub : P.image f ⊆ V := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨⟨ha,hb,_,_,hb3,_⟩,_,hup,_⟩ := hP p hp
    exact mem_product.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hb (hdiv p hp).2) hg0,
        Nat.le_floor ((Nat.cast_le.mpr (Nat.div_le_self ..)).trans (third h hb3))⟩,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha (hdiv p hp).1) hg0,
        Nat.le_floor ((Nat.cast_le.mpr (Nat.div_le_self ..)).trans hup)⟩⟩
  let z := fun t : ℕ × ℕ => sumFee R X s t.1 t.2 (n/g)
  have hz (t) : 0 ≤ z t := sum_nonneg fun _ _ => GroupedProof.fee_nn hr.le ..
  calc
    _ ≤ R^2 * ∑ t ∈ P.image f, z t := by
      rw [sum_image hf,mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨⟨ha,hb,_,ha3,hb3,hd⟩,hlo,_,eg⟩ := hP p hp
      have han := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans ha3
      have hbn := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hb3
      have hwb := h.divisors _ (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right p.1 p.2))
        (Nat.gcd_pos_of_pos_left p.2 ha)) ((Nat.div_le_self ..).trans hbn)
      have hw := Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hb (by decide : 2 ≤ 3)).trans hb3)
      have e := grouped_control rev h.big hx hX (window_ok h m _ ha hx heq
        ((one_le_pow₀ h1).trans hu) hlo) ha hb (npos h) hd hw hwb h.cells h.one h.small h.cut h.many
      rw [eg] at e
      exact (mul_le_mul_of_nonneg_left e (mul_nonneg (tau_nn _) (tau_nn _))).trans
        (mul_le_mul_of_nonneg_right ((mul_le_mul (h.divisors _ ha han) (h.divisors _ hb hbn)
          (tau_nn _) hr.le).trans_eq (sq R).symm) (hz (f p)))
    _ ≤ R^2 * R^11912 := by
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub
        (fun t _ _ => hz t)).trans (sum_fee h hx hX hu hU heq _)) (sq_nonneg _)
    _ = R^11914 := by rw [← pow_add]


set_option maxRecDepth 80000 in
lemma range_part (rev : Bool) (k : ℕ) (hk : k ∈ Icc 3000 4000)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, Band n p ∧ R^k ≤ (p.1:ℝ) ∧ (p.1:ℝ) ≤ R*R^k) :
    ∑ p ∈ P, weighted n m j s rev p ≤ R^11915 := by
  let U := R^k
  let X := R^(12000-k)
  have h1 := big h
  obtain ⟨hkl,hkr⟩ := mem_Icc.mp hk
  have hu : R^3000 ≤ U := pow_le_pow_right₀ h1 hkl
  have hU : U ≤ R^4000 := pow_le_pow_right₀ h1 hkr
  have hx : R^8000 ≤ X := pow_le_pow_right₀ h1 (by omega : 8000 ≤ 12000-k)
  have hX : X ≤ 2*R^9000 := (pow_le_pow_right₀ h1 (by omega : 12000-k ≤ 9000)).trans
    (le_mul_of_one_le_left (pow_nonneg (pos h).le _) (by norm_num))
  have heq : U*X = R^12000 := by
    unfold U X
    rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ 12000)]
  have hm (p) (hp : p ∈ P) : p.1.gcd p.2 ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨(hP p hp).1.2.2.2.2.2, (npos h).ne'⟩
  rw [← sum_fiberwise_of_maps_to (g:=fun p : ℕ × ℕ => p.1.gcd p.2) hm (weighted n m j s rev)]
  refine (sum_le_card_nsmul _ _ (R^11914) ?_).trans ?_
  · intro g hg
    refine gcd_part h rev hx hX hu hU heq hg _ ?_
    intro p hp
    obtain ⟨he,eg⟩ := mem_filter.mp hp
    exact ⟨(hP p he).1,(hP p he).2.1,(hP p he).2.2,eg⟩
  · rw [nsmul_eq_mul]
    exact next_pow h (h.divisors n (npos h) le_rfl) 11914

set_option maxRecDepth 80000 in
lemma global (rev : Bool) (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, Band n p) :
    ∑ p ∈ P, weighted n m j s rev p ≤ R^11916 := by
  let k := fun p : ℕ × ℕ => Nat.findGreatest (fun r => R^r ≤ (p.1:ℝ)) 4000
  have hlo (p) (hp : p ∈ P) : R^3000 ≤ (p.1:ℝ) := by
    apply (pow_le_pow_iff_left₀ (pow_nonneg (pos h).le _)
      (Nat.cast_nonneg p.1) (by decide : (4:ℕ) ≠ 0)).mp
    rw [← pow_mul, show (3000:ℕ) * 4 = 12000 by decide,h.scale]
    exact_mod_cast (hP p hp).2.2.1.le
  have hm (p) (hp : p ∈ P) : k p ∈ Icc 3000 4000 :=
    mem_Icc.mpr ⟨Nat.le_findGreatest (by decide : (3000:ℕ) ≤ 4000) (hlo p hp),
      Nat.findGreatest_le _⟩
  rw [← sum_fiberwise_of_maps_to (g:=k) hm (weighted n m j s rev)]
  refine (sum_le_card_nsmul _ _ (R^11915) ?_).trans ?_
  · intro z hz
    refine range_part h rev z hz _ ?_
    intro p hp
    obtain ⟨hep,he⟩ := mem_filter.mp hp
    subst z
    refine ⟨hP p hep,Nat.findGreatest_spec (P:=fun r => R^r ≤ (p.1:ℝ)) (by decide : (3000:ℕ) ≤ 4000) (hlo p hep),?_⟩
    by_cases hlt : k p < 4000
    · rw [← pow_succ']
      exact (not_le.mp (Nat.findGreatest_is_greatest (P:=fun r => R^r ≤ (p.1:ℝ))
        (Nat.lt_succ_self (k p)) hlt)).le
    · have heq : k p = 4000 := le_antisymm (mem_Icc.mp (hm p hep)).2 (le_of_not_gt hlt)
      rw [heq]
      exact (third h (hP p hep).2.2.2.1).trans
        (le_mul_of_one_le_left (pow_nonneg (pos h).le _) (big h))
  · rw [nsmul_eq_mul,Nat.card_Icc]
    exact next_pow h (le_trans (by norm_num) h.big) 11915

end Outer


theorem single_side (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop,
      let L := 1 + Real.log (n:ℝ)
      let s := (Icc 1 n).filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ L)
      let j := 2^⌊Real.log n / (4*Real.log 2)⌋₊
      ∀ (m : ℕ) (P : Finset (ℕ × ℕ)), (∀ p ∈ P, Band n p) → ∀ rev : Bool,
        (∑ p ∈ P, τ p.1 * τ p.2 * grouped n m p.1 p.2 s j rev) ≤ n/(L ^ A) := by
  filter_upwards [sizes A hA] with n hh
  obtain ⟨R,h,hs⟩ := hh
  intro L s j m P hp rev
  have hl : 0 < L := zero_lt_one.trans_le h.one
  refine (Outer.global (m:=m) h rev P hp).trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hs (pow_nonneg (Outer.pos h).le 11916)).trans ?_
  rw [← pow_succ]
  exact (pow_le_pow_right₀ (Outer.big h) (by decide : 11916+1 ≤ 12000)).trans_eq h.scale


namespace Nested

abbrev Row := ℕ × ℕ

def meanProd (s : Finset Row) : ℝ :=
  if s.Nonempty then (∑ x ∈ s, F x.1)*(∑ x ∈ s, F x.2)/(s.card:ℝ) else 0

def second (s : Finset Row) : ℝ := ∑ x ∈ s, F x.2

def valAt (s : Finset Row) (g : Row → ℕ) :=
  ∑ t ∈ s.image g, meanProd (s.filter fun x => g x = t)

def debt (s : Finset Row) (g : Row → ℕ) (d : ℝ) :=
  ∑ t ∈ s.image g, |∑ x ∈ s.filter (fun x => g x = t), (F x.1 - d)|

lemma cost_bound (s : Finset Row) {L : ℝ} (_hL : 0 ≤ L)
    (hs : ∀ x ∈ s, |F x.2| ≤ L) (d : ℝ) :
    |meanProd s - d * second s| ≤ L * |∑ x ∈ s, (F x.1 - d)| := by
  have hq : |second s| ≤ s.card * L := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hs).trans_eq ?_)
    simp [nsmul_eq_mul]
  by_cases h : s.Nonempty
  · have hpos : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr h
    have h1 : |second s / s.card| ≤ L := by
      rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos,mul_comm L]
      exact hq
    have eq : meanProd s - d * second s = second s / s.card * ∑ x ∈ s, (F x.1 - d) := by
      rw [meanProd,ite_eq_left h,sum_sub_distrib,sum_const,nsmul_eq_mul]
      unfold second
      field_simp
    rw [eq,abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · simp [not_nonempty_iff_eq_empty.mp h,meanProd,second]

lemma estimate (s : Finset Row) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ x ∈ s, |F x.2| ≤ L) (g : Row → ℕ) (d : ℝ) :
    |valAt s g - d * second s| ≤ L * debt s g d := by
  have hg : second s = ∑ t ∈ s.image g, second (s.filter fun x => g x = t) :=
    (sum_fiberwise_of_maps_to (g:=g) (s:=s) (t:=s.image g) (fun _ hi => mem_image_of_mem _ hi)
      (fun x => F x.2)).symm
  rw [hg,valAt,mul_sum,← sum_sub_distrib,debt,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  exact cost_bound _ hL (fun x h => hs x (mem_filter.mp h).1) d

lemma refine_bound (s : Finset Row) (g : Row → ℕ) (q : ℕ → ℕ) (d : ℝ) :
    debt s (q ∘ g) d ≤ debt s g d := by
  let u := fun t => ∑ x ∈ s.filter (fun x => g x = t), (F x.1 - d)
  have hq : ∀ t ∈ s.image g, q t ∈ s.image (q ∘ g) := by
    rintro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_image_of_mem _ hx
  change debt s (q ∘ g) d ≤ ∑ t ∈ s.image g, |u t|
  rw [← sum_fiberwise_of_maps_to hq (fun t => |u t|)]
  refine sum_le_sum fun i _ => ?_
  have eq : ∑ t ∈ (s.image g).filter (fun t => q t = i), u t =
      ∑ x ∈ s.filter (fun x => (q ∘ g) x = i), (F x.1 - d) := by
    unfold u
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter,Function.comp_apply]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_image_of_mem _ h.1,h.2⟩⟩
  rw [← eq]
  exact abs_sum_le_sum_abs _ _

def tag (n a j : ℕ) (x : Row) := 2^j*a*x.1/n

lemma dyadic {j k : ℕ} (h : j ≤ k) (n a : ℕ) :
    tag n a j = (fun t => t / 2^(k-j)) ∘ tag n a k := by
  funext x
  simp only [Function.comp_apply,tag,Nat.div_div_eq_div_mul]
  conv_rhs => lhs; lhs; lhs; rw [← Nat.sub_add_cancel h, pow_add]
  rw [Nat.mul_comm n, Nat.mul_assoc (2^(k-j)) (2^j), Nat.mul_assoc (2^(k-j)), Nat.mul_div_mul_left _ _ (by positivity)]

def coeff (n a : ℕ) : ℝ :=
  -(∑ d ∈ a.divisors.filter (fun d => d^16 ≤ n), (ArithmeticFunction.moebius d : ℝ))

lemma coeff_le (n a : ℕ) : |coeff n a| ≤ τ a := by
  rw [coeff, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ a.divisors.filter (fun d => d^16 ≤ n), (1 : ℝ) :=
      sum_le_sum fun d _ => by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
    _ ≤ τ a := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (card_filter_le _ _)

def sifts (n : ℕ) := (Icc 1 n).filter fun r => Nat.Prime r ∧ (r:ℝ) ≤ 1 + Real.log n
def slice (n m a b : ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun pq =>
    a*pq.1 + b*pq.2 = n ∧ m < a*pq.1 ∧ a*pq.1 + m < n ∧ pq.1 ≠ pq.2 ∧
    n < pq.1^2 ∧ n < pq.2^2 ∧
    ∀ r ∈ Icc 2 n, Nat.Prime r → (r:ℝ) ≤ 1+Real.log n → ¬ r ∣ pq.1*pq.2

lemma slice_eq (n m a b : ℕ) : slice n m a b = keep n m a b (sifts n) := by
  have hs : primes (sifts n) := fun _ hu => (mem_filter.mp hu).2.1
  rw [← arena_keep]
  ext x
  have eq : (x.1*x.2).Coprime (pr (sifts n)) ↔
      ∀ r ∈ Icc 2 n, Nat.Prime r → (r:ℝ) ≤ 1+Real.log n → ¬ r ∣ x.1*x.2 := by
    rw [hs.rough]
    constructor
    · intro h r hr hpr hl
      exact h r (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,(mem_Icc.mp hr).2⟩,hpr,hl⟩)
    · intro h r hr
      obtain ⟨hu,hpr,hl⟩ := mem_filter.mp hr
      exact h r (mem_Icc.mpr ⟨hpr.two_le,(mem_Icc.mp hu).2⟩) hpr hl
  simp only [slice,arena,mem_filter,eq]

def allPairs (n : ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun ab =>
    n < ab.1^4 ∧ (ab.1:ℝ)*Real.exp (uexp (1+Real.log n)) < ab.2 ∧ ab.2^3 ≤ n

def goodPairs (n : ℕ) := (allPairs n).filter fun ab => ab.1.gcd ab.2 ∣ n

def density₁ (n a b : ℕ) :=
  if (n / a.gcd b).Coprime (b / a.gcd b) then rho (pr (sifts n) * (b / a.gcd b)) else 0

def baseK (n m : ℕ) :=
  ∑ p ∈ goodPairs n, coeff n p.1 * coeff n p.2 *
    (density₁ n p.1 p.2 * second (slice n m p.1 p.2))

def costK (n m j : ℕ) :=
  ∑ p ∈ allPairs n, coeff n p.1 * coeff n p.2 * valAt (slice n m p.1 p.2) (tag n p.1 j)

lemma drop_bad (n m j : ℕ) : costK n m j =
    ∑ p ∈ goodPairs n, coeff n p.1 * coeff n p.2 * valAt (slice n m p.1 p.2) (tag n p.1 j) := by
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro p hp hx
  have h : slice n m p.1 p.2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    apply hx
    apply mem_filter.mpr
    refine ⟨hp, ?_⟩
    have h0 := (mem_filter.mp hz).2.1
    rw [← h0]
    exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  simp only [h,valAt,image_empty,sum_empty,mul_zero]

lemma coarse {n m k j : ℕ} (hn : 1 ≤ n) (hjk : j ≤ k) :
    |costK n m j - baseK n m| ≤
    (1+Real.log n) * ∑ p ∈ goodPairs n, τ p.1 * τ p.2 *
      grouped n m p.1 p.2 (sifts n) (2^k) false := by
  rw [drop_bad,baseK,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p _ => ?_)
  rw [← mul_sub,abs_mul,abs_mul]
  let d := density₁ n p.1 p.2
  let V := slice n m p.1 p.2
  let L := 1+Real.log n
  have hL : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hn))
  have hs : ∀ x ∈ V, |F x.2| ≤ L := by
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp (mem_product.mp (mem_filter.mp hx).1).2
    exact F_bound _ hL ((Real.log_le_log (by exact_mod_cast hx₁)
      (Nat.cast_le.mpr hx₂)).trans (le_add_of_nonneg_left zero_le_one))
  have e := estimate V hL hs (tag n p.1 j) d
  have u : debt V (tag n p.1 j) d ≤ debt V (tag n p.1 k) d := by
    rw [dyadic hjk]
    exact refine_bound V _ _ d
  have eq : debt V (tag n p.1 k) d = grouped n m p.1 p.2 (sifts n) (2^k) false := by
    simp only [V,slice_eq,tag,d,debt,grouped,density₁,Bool.false_eq_true,ite_false,
      sum_sub_distrib,sum_const,nsmul_eq_mul]
    rfl
  have h := e.trans (mul_le_mul_of_nonneg_left (u.trans_eq eq) hL)
  exact (mul_le_mul (mul_le_mul (coeff_le n p.1) (coeff_le n p.2) (abs_nonneg _) (tau_nn _))
    h (abs_nonneg _) (mul_nonneg (tau_nn _) (tau_nn _))).trans_eq (by unfold L;ring)

def topK (n : ℕ) := ⌊Real.log n / (4*Real.log 2)⌋₊

lemma agg (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    ∑ j ∈ range (topK n), |costK n m (j+1) - costK n m j| ≤ ε*n := by
  have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [single_side 3 (by norm_num), eventually_ge_atTop 4,
    hu.eventually (eventually_ge_atTop (2/ε))] with n h hn he m
  let L := 1 + Real.log n
  have hl : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  have hl0 : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have ha : ∀ p ∈ goodPairs n, Band n p := by
    intro p hp
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    obtain ⟨hP,h1,h2,h3⟩ := mem_filter.mp hp
    obtain ⟨hpa,hpb⟩ := mem_product.mp hP
    have h4 : 1 ≤ Real.exp (uexp L) := Real.one_le_exp_iff.mpr (by unfold uexp; positivity)
    have h5 : p.1 ≤ p.2 := Nat.cast_le.mp
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) h4).trans h2.le)
    exact ⟨(mem_Icc.mp hpa).1,(mem_Icc.mp hpb).1,h1,(Nat.pow_le_pow_left h5 3).trans h3,h3,hg⟩
  have hx (j : ℕ) (hj : j ≤ topK n) :
      |costK n m j - baseK n m| ≤ L * (n / L^3) := by
    have hum := h m (goodPairs n) ha false
    simp only [Real.rpow_ofNat] at hum
    exact (coarse (by omega) hj).trans (mul_le_mul_of_nonneg_left hum hl0.le)
  have hsize : (topK n : ℝ) ≤ L := by
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have h2 : 1 ≤ 4*Real.log 2 := by linarith [Real.log_two_gt_d9]
    refine (Nat.floor_le (div_nonneg hlog (by linarith : 0 ≤ 4*Real.log 2))).trans ?_
    exact (div_le_self hlog h2).trans (le_add_of_nonneg_left zero_le_one)
  have hc : 2 ≤ ε*L := by
    have h₁ : 2 / ε ≤ L := (show 2/ε ≤ Real.log (n:ℝ) from he).trans (le_add_of_nonneg_left zero_le_one)
    exact (div_le_iff₀' hε).mp h₁
  calc
    _ ≤ ∑ _j ∈ range (topK n), (L*(n/L^3)+L*(n/L^3)) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      exact (abs_sub_le _ (baseK n m) _).trans
        (add_le_add (hx _ hj') (by rw [abs_sub_comm];exact hx j hj'.le))
    _ ≤ L * (L*(n/L^3)+L*(n/L^3)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = (2/L)*n := by field_simp;ring
    _ ≤ ε*n := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl0).mpr hc) (by positivity)

end Nested
end RefineCells
end


theorem Conjectures.TriangleLogSaving.Hc01 : (open scoped Classical in
let F := fun p : ℕ => if Nat.Prime p then Real.log p else 0
let c := fun n a : ℕ =>
 -(∑ d ∈ a.divisors.filter (fun d => d^16 ≤ n), (ArithmeticFunction.moebius d : ℝ))
∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
 let L := 1 + Real.log n
 let m := ⌊(n:ℝ)/L^12⌋₊
 let U := Finset.Icc 1 n
 let P := (U ×ˢ U).filter fun ab =>
   n < ab.1^4 ∧ (ab.1:ℝ)*Real.exp (L^((3:ℝ)/50)) < ab.2 ∧ ab.2^3 ≤ n
 let H := fun a b : ℕ => (U ×ˢ U).filter fun pq =>
   let p := pq.1
   let q := pq.2
   a*p + b*q = n ∧ m < a*p ∧ a*p + m < n ∧ p ≠ q ∧ n < p^2 ∧ n < q^2 ∧
    ∀ r ∈ Finset.Icc 2 n, Nat.Prime r → (r:ℝ) ≤ L → ¬ r ∣ p*q
 let avg := fun B : Finset (ℕ × ℕ) =>
  if B.Nonempty then (∑ x ∈ B, F x.1)*(∑ x ∈ B, F x.2)/(B.card:ℝ) else 0
 let G := fun (j a b : ℕ) =>
  let label := fun x : ℕ × ℕ => 2^j * a * x.1 / n
  ∑ t ∈ (H a b).image label, avg ((H a b).filter fun x => label x = t)
 let K := fun j => ∑ ab ∈ P, c n ab.1 * c n ab.2 * G j ab.1 ab.2
 let J := ⌊Real.log n / (4*Real.log 2)⌋₊
 (∑ j ∈ Finset.range J, |K (j+1)-K j|) ≤ ε*n) := by
  intro _ _ ε hε
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (RefineCells.Nested.agg ε hε)
  exact ⟨max N 4,le_max_right _ _,fun n hn _ =>
    hN n ((le_max_left _ _).trans hn) ⌊(n:ℝ)/(1+Real.log n)^12⌋₊⟩
