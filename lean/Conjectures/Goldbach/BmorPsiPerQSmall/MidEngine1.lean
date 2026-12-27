import Conjectures.Goldbach.BmorPsiPerQSmall.MidKernel

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv Bmor10797aCore.FastMu Bmor10797aCore.Center
open Bmor10797aCore.SharpLong Bmor10797aCore.WheelCert Bmor10797aCore Bmor10797aEngine

def nodeCheck1042Stride (S M B bLog wd D q resv xPrev x xNext j : ℕ) (r : Reg) (refLo refHi : ℕ) : Bool :=
  let cb := centerBox M B bLog wd q x j r
  let d := den M wd
  let sLo : ℤ := (refLo : ℤ) - bias
  let sHi : ℤ := (refHi : ℤ) - bias
  let jS1 : ℤ := (j : ℤ) + S + 1
  let lhsLo : ℤ := (1042 * jS1 * q.totient) *
    (sLo * F * wd + cb.lo - 420 * F * wd * (r.c * D * (j + 1)))
  let rhsLo : ℤ := (d : ℤ) *
    (1042 * jS1 * (((xNext : ℤ) - x) + (resv : ℤ) * q.totient) - q.totient * M * x)
  let lhsHi : ℤ := (1042 * ((j : ℤ) + 1) * q.totient) *
    (sHi * F * wd + cb.hi + 420 * F * wd * ((r.c * D + 11) * (j + 1)))
  let rhsHi : ℤ := (d : ℤ) *
    (q.totient * M * xPrev - 1042 * ((j : ℤ) + 1) * (((x : ℤ) - xPrev) + (resv : ℤ) * q.totient))
  decide (rhsLo ≤ lhsLo ∧ lhsHi ≤ rhsHi)

theorem nodeCheck1042Stride_sound {S M W B bLog wd D q resv a xPrev x xNext j refLo refHi : ℕ}
    (hM : 0 < M) (hB : 0 < B) (hW : wheel ∣ W) (hWeq : ∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel))
    (hw1 : 1 < W) (hwd : 0 < wd) (hq : 0 < q) (hdiv : q ∣ W ^ 6)
    (ha : a < q) (hc : a.Coprime q) (hx3 : 3 ≤ x)
    (ht : x < (B + 1) * (B + 1)) (hx37 : x < 37 ^ 8) (hpow : x ^ 2 ≤ B ^ 3)
    {E E0 : ℝ} (hden : ErrorBound q W ((phiWheel : ℝ) / wd) E)
    (ep : AtEndpoint q W ((phiWheel : ℝ) / wd) B E0)
    (hE : 0 ≤ E) (he : 0 ≤ E0) (hD : 4 * E + 3 * E0 ≤ 3 * D)
    {r : Reg} (hr : Reg.Correct M W (x / B) r)
    (hj : Contains ⟨j, (j : ℤ) + 1⟩ ((M : ℝ) * Real.log x))
    (hb : Contains ⟨bLog, (bLog : ℤ) + 1⟩ ((M : ℝ) * Real.log B))
    (hshortLo : (((refLo : ℤ) - bias : ℤ) : ℝ) / (420 * M) ≤
      ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short W B n)
    (hshortHi : (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short W B n) ≤
      (((refHi : ℤ) - bias : ℤ) : ℝ) / (420 * M))
    (hok : nodeCheck1042Stride S M B bLog wd D q resv xPrev x xNext j r refLo refHi = true) :
    let ψ := ∑ n ∈ (range (x + 1)).filter (fun n : ℕ => n % q = a % q), ArithmeticFunction.vonMangoldt n;
    -((M : ℝ) * x / (1042 * ((j : ℝ) + S + 1))) + (resv : ℝ) ≤ (ψ - x / q.totient) - ((xNext : ℝ) - x) / q.totient ∧
    (ψ - x / q.totient) + ((x : ℝ) - xPrev) / q.totient + (resv : ℝ) ≤ (M : ℝ) * xPrev / (1042 * ((j : ℝ) + 1)) := by
  intro ψ
  have hx1 : 1 ≤ x := by omega
  obtain ⟨hmLo, hmHi⟩ := full_mass_bounds_of_coprime W B q a x hW hWeq hc hB hx1 ht hx37
  have hlong := long_bound hw1 hq hdiv ha hc hden hB ep hE he hD hx1 hpow (x := x)
  rw [show Long.divs W B x = divsN W (x / B) from rfl, ← hr.1] at hlong
  have hlog_ub : Real.log x ≤ ((j : ℝ) + 1) / M := by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    exact (le_div_iff₀ hM0).mpr (by rw [mul_comm]; exact_mod_cast hj.2)
  have hcenter := centerBox_sound hM hB hwd hq hx3 hr hj hb
  have hlong_abs := abs_le.mp hlong
  have hshort_eq : mass W B q a x =
      (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short W B n) +
      (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), (long W B n : ℝ)) := by
    unfold mass; rw [Finset.sum_add_distrib]
  have hD0 : 0 ≤ (D : ℝ) := by linarith
  have hrc0 : 0 ≤ (r.c : ℝ) := Nat.cast_nonneg _
  have herrL : (r.c : ℝ) * D * Real.log x ≤ (r.c : ℝ) * D * (((j : ℝ) + 1) / M) :=
    mul_le_mul_of_nonneg_left hlog_ub (mul_nonneg hrc0 hD0)
  have herrL11 : ((r.c : ℝ) * D + 11) * Real.log x ≤ ((r.c : ℝ) * D + 11) * (((j : ℝ) + 1) / M) :=
    mul_le_mul_of_nonneg_left hlog_ub (by linarith [mul_nonneg hrc0 hD0])
  have hden_pos : (0 : ℝ) < den M wd := by unfold den F; positivity
  have hF_pos : (0 : ℝ) < F := by unfold F; norm_num
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hwd_pos : (0 : ℝ) < wd := by exact_mod_cast hwd
  have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hden_eq : (den M wd : ℝ) = 420 * (M : ℝ) * (F : ℝ) * (wd : ℝ) := by
    unfold den; push_cast; ring
  have hψ_lo : ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
      420 * (F : ℝ) * wd * (r.c * D * (j + 1))) / den M wd ≤ ψ - x / q.totient := by
    have h1 : (((refLo : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).lo / den M wd - (r.c : ℝ) * D * (((j : ℝ) + 1) / M) ≤
        mass W B q a x - x / q.totient := by
      have hcv : centerVal W B wd q x =
          ((phiWheel : ℝ) / wd) * (∑ d ∈ divsN W (x / B), (ArithmeticFunction.moebius d : ℝ) * Long.mainTerm B x d) -
            (x : ℝ) / q.totient := rfl
      have hcb_lo : (centerBox M B bLog wd q x j r).lo / (den M wd : ℝ) ≤ centerVal W B wd q x :=
        (div_le_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hcenter.1)
      linarith [hshort_eq, hlong_abs.1, herrL, hcb_lo, hcv]
    have h2 : (((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
        420 * (F : ℝ) * wd * (r.c * D * (j + 1))) / den M wd) =
        (((refLo : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).lo / den M wd - (r.c : ℝ) * D * (((j : ℝ) + 1) / M) := by
      rw [hden_eq]; field_simp [hM_pos.ne', hF_pos.ne', hwd_pos.ne']
    linarith [hmLo, h1, h2]
  have hψ_hi : ψ - x / q.totient ≤
      ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
        420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) / den M wd := by
    have h1 : mass W B q a x + 11 * Real.log x - x / q.totient ≤
        (((refHi : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).hi / den M wd + ((r.c : ℝ) * D + 11) * (((j : ℝ) + 1) / M) := by
      have hcv : centerVal W B wd q x =
          ((phiWheel : ℝ) / wd) * (∑ d ∈ divsN W (x / B), (ArithmeticFunction.moebius d : ℝ) * Long.mainTerm B x d) -
            (x : ℝ) / q.totient := rfl
      have hcb_hi : centerVal W B wd q x ≤ (centerBox M B bLog wd q x j r).hi / (den M wd : ℝ) :=
        (le_div_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hcenter.2)
      linarith [hshort_eq, hlong_abs.2, herrL11, hcb_hi, hcv]
    have h2 : (((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
        420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) / den M wd) =
        (((refHi : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).hi / den M wd + ((r.c : ℝ) * D + 11) * (((j : ℝ) + 1) / M) := by
      rw [hden_eq]; field_simp [hM_pos.ne', hF_pos.ne', hwd_pos.ne']
    linarith [hmHi, h1, h2]
  unfold nodeCheck1042Stride at hok
  simp only [decide_eq_true_eq] at hok
  obtain ⟨hokLo, hokHi⟩ := hok
  have hokLo_r : (den M wd : ℝ) * (1042 * ((j : ℝ) + S + 1) * (((xNext : ℝ) - x) + (resv : ℝ) * q.totient) - q.totient * M * x) ≤
      (1042 * ((j : ℝ) + S + 1) * q.totient) *
        ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
          420 * (F : ℝ) * wd * (r.c * D * (j + 1))) := by exact_mod_cast hokLo
  have hokHi_r : (1042 * ((j : ℝ) + 1) * q.totient) *
        ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
          420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) ≤
      (den M wd : ℝ) * (q.totient * M * xPrev - 1042 * ((j : ℝ) + 1) * (((x : ℝ) - xPrev) + (resv : ℝ) * q.totient)) := by
    exact_mod_cast hokHi
  constructor
  · have hm : 0 < 1042 * ((j : ℝ) + S + 1) * q.totient * den M wd := by positivity
    have hd' : -((M : ℝ) * x / (1042 * ((j : ℝ) + S + 1))) + (resv : ℝ) + ((xNext : ℝ) - x) / q.totient ≤
        ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
          420 * (F : ℝ) * wd * (r.c * D * (j + 1))) / den M wd := by
      rw [← sub_nonneg]
      have hnum : 0 ≤ (1042 * ((j : ℝ) + S + 1) * q.totient) *
          ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
            420 * (F : ℝ) * wd * (r.c * D * (j + 1))) -
          (den M wd : ℝ) * (1042 * ((j : ℝ) + S + 1) * (((xNext : ℝ) - x) + (resv : ℝ) * q.totient) - q.totient * M * x) := by linarith
      have hdiv_nn := div_nonneg hnum hm.le
      convert hdiv_nn using 1
      field_simp [hden_pos.ne', hphi_pos.ne', show (j : ℝ) + (S : ℝ) + 1 ≠ 0 by positivity]; ring
    linarith
  · have hm : 0 < 1042 * ((j : ℝ) + 1) * q.totient * den M wd := by positivity
    have hd' : ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
          420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) / den M wd ≤
        (M : ℝ) * xPrev / (1042 * ((j : ℝ) + 1)) - ((x : ℝ) - xPrev) / q.totient - (resv : ℝ) := by
      rw [← sub_nonneg]
      have hnum : 0 ≤ (den M wd : ℝ) * (q.totient * M * xPrev - 1042 * ((j : ℝ) + 1) * (((x : ℝ) - xPrev) + (resv : ℝ) * q.totient)) -
          (1042 * ((j : ℝ) + 1) * q.totient) *
            ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
              420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) := by linarith
      have hdiv_nn := div_nonneg hnum hm.le
      convert hdiv_nn using 1
      field_simp [hden_pos.ne', hphi_pos.ne', show (j : ℝ) + 1 ≠ 0 by positivity]; ring
    linarith

def leafRefHoist1042 (S M0v D phiQ dDen fWd c420phi resv : ℕ)
    (xPrev x xNext j : ℕ)
    (rc invLo invHi t23PosLo t23NegLo t23PosHi t23NegHi biasLo biasHi : ℕ) :
    Bool × ℕ × ℕ :=
  let jM_lo := Nat.sub j M0v
  let jM_hi := Nat.add jM_lo 1
  let c1 := Nat.mul c420phi x
  let pLo := Nat.mul c1 (Nat.mul invLo jM_lo)
  let pHi := Nat.mul c1 (Nat.mul invHi jM_hi)
  let dx := Nat.mul dDen x
  let t4NegLo := Nat.div (Nat.sub (Nat.add dx phiQ) 1) phiQ
  let t4NegHi := Nat.div dx phiQ
  let cbLoPos := Nat.add pLo t23PosLo
  let cbLoNeg := Nat.add t23NegLo t4NegLo
  let cbHiPos := Nat.add pHi t23PosHi
  let cbHiNeg := Nat.add t23NegHi t4NegHi
  let jS1 := Nat.add (Nat.add j S) 1
  let aLo := Nat.mul (Nat.mul 1042 jS1) phiQ
  let bLo := Nat.mul aLo fWd
  let errLo := Nat.mul (Nat.mul 420 fWd) (Nat.mul (Nat.mul rc D) (Nat.add j 1))
  let numLoPos := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul 1042 jS1) (Nat.add (Nat.sub xNext x) (Nat.mul resv phiQ))))
    (Nat.add (Nat.mul aLo (Nat.add cbLoNeg errLo)) (Nat.add (Nat.mul bLo biasLo) (Nat.sub bLo 1)))
  let numLoNeg := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul phiQ M0v) x)) (Nat.mul aLo cbLoPos)
  let rLo := Nat.div (Nat.sub numLoPos numLoNeg) bLo
  let aHi := Nat.mul (Nat.mul 1042 (Nat.add j 1)) phiQ
  let bHi := Nat.mul aHi fWd
  let errHi := Nat.mul (Nat.mul 420 fWd) (Nat.mul (Nat.add (Nat.mul rc D) 11) (Nat.add j 1))
  let numHiPos := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul phiQ M0v) xPrev))
    (Nat.add (Nat.mul bHi biasHi) (Nat.mul aHi cbHiNeg))
  let numHiNeg := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul 1042 (Nat.add j 1)) (Nat.add (Nat.sub x xPrev) (Nat.mul resv phiQ))))
    (Nat.mul aHi (Nat.add cbHiPos errHi))
  let okHi := Nat.ble numHiNeg numHiPos
  let rHi := Nat.div (Nat.sub numHiPos numHiNeg) bHi
  (okHi, rLo, rHi)

private theorem centerBox_regNat_eq {M0v bLog wd q phiQ dDen c420phi c420FphiB : ℕ}
    (hq : 0 < q) (hphi : phiQ = q.totient) (hdDen : dDen = 420 * M0v * F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (x j : ℕ) (hj_ge : M0v ≤ j) (hbMLo : M0v ≤ bLog)
    {r : RegNat} (hinv : r.Inv c420FphiB (bLog - M0v)) :
    let jM_lo := j - M0v
    let jM_hi := jM_lo + 1
    let pLo := c420phi * x * (r.invLo * jM_lo)
    let pHi := c420phi * x * (r.invHi * jM_hi)
    let t4NegLo := (dDen * x + phiQ - 1) / phiQ
    let t4NegHi := (dDen * x) / phiQ
    let cb := centerBox M0v B0 bLog wd q x j r.toReg
    cb.lo = ((pLo + r.t23PosLo : ℕ) : ℤ) - (r.t23NegLo + t4NegLo : ℕ) ∧
    cb.hi = ((pHi + r.t23PosHi : ℕ) : ℤ) - (r.t23NegHi + t4NegHi : ℕ) := by
  dsimp only
  have hphi_pos : 0 < phiQ := by rw [hphi]; exact Nat.totient_pos.mpr hq
  have hF_pos : 0 < F := by decide
  unfold centerBox
  dsimp only [RegNat.toReg]
  have ht1 : (times (420 * (phiWheel : ℤ) * x)
      (posProd (sub ⟨j, (j : ℤ) + 1⟩ (point M0v)) ⟨r.invLo, r.invHi⟩)) =
      ⟨((c420phi * x * (r.invLo * (j - M0v)) : ℕ) : ℤ), ((c420phi * x * (r.invHi * (j - M0v + 1)) : ℕ) : ℤ)⟩ := by
    have h0c : 0 ≤ (420 * (phiWheel : ℤ) * x) := by positivity
    have hiL : 0 ≤ (r.invLo : ℤ) := Int.natCast_nonneg _
    have hiH : 0 ≤ (r.invHi : ℤ) := Int.natCast_nonneg _
    have hpp : posProd (sub ⟨j, (j : ℤ) + 1⟩ (point M0v)) ⟨r.invLo, r.invHi⟩ =
        ⟨(r.invLo : ℤ) * (j - M0v : ℕ), (r.invHi : ℤ) * (j - M0v + 1 : ℕ)⟩ := by
      unfold posProd sub Bmor10797aCore.Boxes.add Bmor10797aCore.Boxes.neg Bmor10797aCore.Boxes.point Bmor10797aCore.Boxes.times
      simp only [hiL, hiH, ↓reduceIte]
      congr 1 <;> (simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hj_ge]; ring)
    rw [hpp]
    unfold times
    rw [ite_eq_left h0c, hc1]
    congr 1
  have hb_sub : sub ⟨bLog, (bLog : ℤ) + 1⟩ (Bmor10797aCore.Boxes.point M0v) =
      ⟨((bLog - M0v : ℕ) : ℤ), ((bLog - M0v : ℕ) : ℤ) + 1⟩ := by
    unfold sub Bmor10797aCore.Boxes.add Bmor10797aCore.Boxes.neg Bmor10797aCore.Boxes.point
    congr 1 <;> (rw [Nat.cast_sub hbMLo]; ring)
  have ht23 : (Bmor10797aCore.Boxes.add (times (-420 * (F : ℤ) * phiWheel * B0 * r.toReg.m)
        (sub ⟨bLog, (bLog : ℤ) + 1⟩ (point M0v)))
        (times (-420 * (F : ℤ) * phiWheel * B0) ⟨r.toReg.logLo, r.toReg.logHi⟩)) =
      ⟨(r.t23PosLo : ℤ) - r.t23NegLo, (r.t23PosHi : ℤ) - r.t23NegHi⟩ := by
    have hcnz : ¬ 0 ≤ (-420 * (F : ℤ) * phiWheel * B0) := by
      have hpos0 : (0 : ℤ) < 420 * (F : ℤ) * phiWheel * B0 :=
        mul_pos (mul_pos (mul_pos (by decide) (Int.natCast_pos.mpr hF_pos)) (by decide)) (by decide)
      have heq : -420 * (F : ℤ) * phiWheel * B0 = -(420 * (F : ℤ) * phiWheel * B0) := by ring
      rw [heq]; linarith
    rw [hb_sub]
    unfold Bmor10797aCore.Boxes.add times
    rw [ite_eq_right hcnz]
    have hm_eq : -420 * (F : ℤ) * phiWheel * B0 * r.toReg.m = -(c420FphiB : ℤ) * sInt r.mNeg r.mMag := by
      unfold RegNat.toReg; rw [hc2]; push_cast; ring
    have hcf_eq : (-420 * (F : ℤ) * phiWheel * B0) = -(c420FphiB : ℤ) := by
      rw [hc2]; push_cast; ring
    rw [hm_eq, hcf_eq]
    have hc2_pos : 0 < (c420FphiB : ℤ) := Int.natCast_pos.mpr (by
      rw [hc2]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hF_pos) (by decide)) (by decide))
    by_cases hm_neg : sInt r.mNeg r.mMag < 0
    · have hmul_pos : 0 ≤ -(c420FphiB : ℤ) * sInt r.mNeg r.mMag :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc2_pos.le) hm_neg.le
      rw [ite_eq_left hmul_pos]
      congr 1 <;> dsimp only [RegNat.toReg]
      · have hi1 := hinv.2.1; rw [ite_eq_left hm_neg] at hi1; linarith
      · have hi2 := hinv.2.2; rw [ite_eq_left hm_neg] at hi2; linarith
    · by_cases hm0 : sInt r.mNeg r.mMag = 0
      · have h0le : 0 ≤ -(c420FphiB : ℤ) * sInt r.mNeg r.mMag := by rw [hm0, mul_zero]
        rw [ite_eq_left h0le]
        congr 1 <;> dsimp only [RegNat.toReg]
        · have hi1 := hinv.2.1; simp only [hm0, lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul, zero_sub] at hi1
          rw [hm0, mul_zero, zero_mul, zero_add]; linarith
        · have hi2 := hinv.2.2; simp only [hm0, lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul, zero_sub] at hi2
          rw [hm0, mul_zero, zero_mul, zero_add]; linarith
      · have hpos : 0 < sInt r.mNeg r.mMag := by omega
        have hmul_neg : ¬ 0 ≤ -(c420FphiB : ℤ) * sInt r.mNeg r.mMag :=
          not_le.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc2_pos) hpos)
        rw [ite_eq_right hmul_neg]
        congr 1 <;> dsimp only [RegNat.toReg]
        · have : ¬ sInt r.mNeg r.mMag < 0 := by omega
          have hi1 := hinv.2.1; rw [ite_eq_right this] at hi1; linarith
        · have : ¬ sInt r.mNeg r.mMag < 0 := by omega
          have hi2 := hinv.2.2; rw [ite_eq_right this] at hi2; linarith
  have ht4 : (Bmor10797aCore.Boxes.reciprocal (-((den M0v wd : ℤ) * x)) q.totient) =
      ⟨-(((dDen * x + phiQ - 1) / phiQ : ℕ) : ℤ), -(((dDen * x / phiQ : ℕ) : ℤ))⟩ := by
    have hden_eq : den M0v wd = dDen := by rw [hdDen]; unfold den; rfl
    rw [hden_eq, ← hphi]
    unfold Bmor10797aCore.Boxes.reciprocal
    have hneg_cast : -(((dDen : ℤ) * x)) = -(((dDen * x : ℕ) : ℤ)) := by push_cast; ring
    have hl := int_ediv_neg_nat (dDen * x) phiQ hphi_pos
    have hh : -((-(-(((dDen * x : ℕ) : ℤ)))) / (phiQ : ℤ)) = -(((dDen * x / phiQ : ℕ) : ℤ)) := by
      rw [neg_neg, ← Int.natCast_ediv]
    exact congrArg₂ Box.mk (by rw [hneg_cast, hl]) (by rw [hneg_cast, hh])
  rw [ht1, ht4]
  have h23 := congrArg Box.lo ht23
  have h23h := congrArg Box.hi ht23
  dsimp only [Bmor10797aCore.Boxes.add, RegNat.toReg] at h23 h23h ⊢
  constructor
  · rw [Nat.cast_add, Nat.cast_add, show ∀ a b c d : ℤ, a + b + (c + -d) = a + (b + c) - d from fun _ _ _ _ => by ring, h23]; ring
  · rw [Nat.cast_add, Nat.cast_add, show ∀ a b c d : ℤ, a + b + (c + -d) = a + (b + c) - d from fun _ _ _ _ => by ring, h23h]; ring

theorem leafRefHoist1042_sound {S M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB resv : ℕ}
    (hwd : 0 < wd) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (xPrev x xNext j biasLo biasHi : ℕ)
    (hj_ge : M0v ≤ j) (hxp_le : xPrev ≤ x) (hx_le : x ≤ xNext)
    (hbLo : biasLo < bias) (hbHi : biasHi < bias)
    {r : RegNat} (hinv : r.Inv c420FphiB (bLog - M0v)) (hbMLo : M0v ≤ bLog)
    (hok_sub : (leafRefHoist1042 S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
      r.c r.invLo r.invHi r.t23PosLo r.t23NegLo r.t23PosHi r.t23NegHi biasLo biasHi).1 = true) :
    let pr := leafRefHoist1042 S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
      r.c r.invLo r.invHi r.t23PosLo r.t23NegLo r.t23PosHi r.t23NegHi biasLo biasHi
    nodeCheck1042Stride S M0v B0 bLog wd D q resv xPrev x xNext j r.toReg
      ((pr.2.1 : ℤ) - biasLo + bias).toNat ((pr.2.2 : ℤ) - biasHi + bias).toNat = true := by
  dsimp only
  unfold leafRefHoist1042 at hok_sub
  dsimp only at hok_sub
  set pLo := c420phi * x * (r.invLo * (j - M0v))
  set pHi := c420phi * x * (r.invHi * (j - M0v + 1))
  set t4NegLo := (dDen * x + phiQ - 1) / phiQ
  set t4NegHi := (dDen * x) / phiQ
  set cbLoPos := pLo + r.t23PosLo
  set cbLoNeg := r.t23NegLo + t4NegLo
  set cbHiPos := pHi + r.t23PosHi
  set cbHiNeg := r.t23NegHi + t4NegHi
  set jS1 := j + S + 1
  set aLo := 1042 * jS1 * phiQ
  set bLo := aLo * fWd
  set errLo := 420 * fWd * (r.c * D * (j + 1))
  set numLoPos := dDen * (1042 * jS1 * (xNext - x + resv * phiQ)) + (aLo * (cbLoNeg + errLo) + (bLo * biasLo + (bLo - 1)))
  set numLoNeg := dDen * (phiQ * M0v * x) + aLo * cbLoPos
  set rLo := (numLoPos - numLoNeg) / bLo
  set aHi := 1042 * (j + 1) * phiQ
  set bHi := aHi * fWd
  set errHi := 420 * fWd * ((r.c * D + 11) * (j + 1))
  set numHiPos := dDen * (phiQ * M0v * xPrev) + (bHi * biasHi + aHi * cbHiNeg)
  set numHiNeg := dDen * (1042 * (j + 1) * (x - xPrev + resv * phiQ)) + aHi * (cbHiPos + errHi)
  set rHi := (numHiPos - numHiNeg) / bHi
  have hphi_pos : 0 < phiQ := by rw [hphi]; exact Nat.totient_pos.mpr hq
  have hF_pos : 0 < F := by decide
  have hbLo_pos : 0 < bLo := by
    dsimp [bLo, aLo, jS1]; rw [hfWd]; exact mul_pos (mul_pos (by positivity) hphi_pos) (mul_pos hF_pos hwd)
  have hcb_bounds := centerBox_regNat_eq hq hphi hdDen hc1 hc2 x j hj_ge hbMLo hinv
  have hokHi_le : numHiNeg ≤ numHiPos := Nat.ble_eq.mp hok_sub
  have hrefLo_eq : (((((rLo : ℤ) - biasLo + bias).toNat : ℕ) : ℤ) - bias) = (rLo : ℤ) - biasLo := by
    rw [Int.toNat_of_nonneg (by have : (biasLo : ℤ) ≤ bias := Int.ofNat_le.mpr hbLo.le; linarith [Int.natCast_nonneg rLo])]; ring
  have hrefHi_eq : (((((rHi : ℤ) - biasHi + bias).toNat : ℕ) : ℤ) - bias) = (rHi : ℤ) - biasHi := by
    rw [Int.toNat_of_nonneg (by have : (biasHi : ℤ) ≤ bias := Int.ofNat_le.mpr hbHi.le; linarith [Int.natCast_nonneg rHi])]; ring
  have hpr1 : (leafRefHoist1042 S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
      r.c r.invLo r.invHi r.t23PosLo r.t23NegLo r.t23PosHi r.t23NegHi biasLo biasHi).2.1 = rLo := rfl
  have hpr2 : (leafRefHoist1042 S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
      r.c r.invLo r.invHi r.t23PosLo r.t23NegLo r.t23PosHi r.t23NegHi biasLo biasHi).2.2 = rHi := rfl
  rw [hpr1, hpr2]
  unfold nodeCheck1042Stride
  dsimp only
  rw [hcb_bounds.1, hcb_bounds.2, hrefLo_eq, hrefHi_eq, decide_eq_true_eq]
  have hden_eq : (den M0v wd : ℤ) = dDen := by rw [hdDen]; unfold den; push_cast; ring
  have hphi_eq : (q.totient : ℤ) = phiQ := by rw [hphi]
  have hrc_eq : (r.toReg.c : ℤ) = r.c := rfl
  rw [hden_eq, hphi_eq, hrc_eq, (Nat.cast_sub hx_le).symm, (Nat.cast_sub hxp_le).symm]
  have hlo_bound : (numLoPos : ℤ) - numLoNeg ≤ (rLo : ℤ) * bLo + (bLo - 1) := by
    by_cases hle : numLoNeg ≤ numLoPos
    · have hz : ((numLoPos - numLoNeg : ℕ) : ℤ) = (numLoPos : ℤ) - numLoNeg := Nat.cast_sub hle
      have hlt := Nat.lt_div_mul_add hbLo_pos (a := numLoPos - numLoNeg)
      have hnat : numLoPos - numLoNeg ≤ ((numLoPos - numLoNeg) / bLo) * bLo + (bLo - 1) := by omega
      have hz' : ((bLo - 1 : ℕ) : ℤ) = (bLo : ℤ) - 1 := Nat.cast_sub hbLo_pos
      have h_z : ((numLoPos - numLoNeg : ℕ) : ℤ) ≤ (((numLoPos - numLoNeg) / bLo : ℕ) : ℤ) * bLo + ((bLo : ℤ) - 1) := by
        rw [← hz']; exact_mod_cast hnat
      rw [hz] at h_z; exact h_z
    · have : (0 : ℤ) ≤ (rLo : ℤ) * bLo := by positivity
      omega
  have hhi_bound : (rHi : ℤ) * bHi ≤ (numHiPos : ℤ) - numHiNeg := by
    have hnat : rHi * bHi ≤ numHiPos - numHiNeg := Nat.div_mul_le_self _ _
    have hz : ((numHiPos - numHiNeg : ℕ) : ℤ) = (numHiPos : ℤ) - numHiNeg := Nat.cast_sub hokHi_le
    have h_z : ((rHi * bHi : ℕ) : ℤ) ≤ ((numHiPos - numHiNeg : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [hz] at h_z; push_cast at h_z; exact h_z
  have h2_numLoPos : (numLoPos : ℤ) = (dDen : ℤ) * (1042 * ((j : ℤ) + S + 1) * (((xNext - x : ℕ) : ℤ) + (resv : ℤ) * phiQ)) +
      (aLo : ℤ) * ((cbLoNeg : ℤ) + errLo) + (bLo : ℤ) * biasLo + ((bLo : ℤ) - 1) := by
    dsimp [numLoPos, jS1]; rw [Nat.cast_sub (by omega : 1 ≤ bLo)]; push_cast; ring
  have h2_numLoNeg : (numLoNeg : ℤ) = dDen * (phiQ * M0v * x) + aLo * (cbLoPos : ℤ) := by dsimp [numLoNeg]
  have haLo_def : (aLo : ℤ) = 1042 * ((j : ℤ) + S + 1) * phiQ := by dsimp [aLo, jS1]
  have hbLo_def : (bLo : ℤ) = (aLo : ℤ) * fWd := by dsimp [bLo]
  have hfWd_def : (fWd : ℤ) = (F : ℤ) * (wd : ℤ) := by rw [hfWd]; push_cast; ring
  have herrLo_def : (errLo : ℤ) = 420 * (F : ℤ) * (wd : ℤ) * ((r.c : ℤ) * D * ((j : ℤ) + 1)) := by
    dsimp [errLo]; rw [hfWd]; push_cast; ring
  have h2_numHiPos : (numHiPos : ℤ) = dDen * (phiQ * M0v * xPrev) + (bHi : ℤ) * biasHi + aHi * (cbHiNeg : ℤ) := by
    dsimp [numHiPos]; ring
  have h2_numHiNeg : (numHiNeg : ℤ) = dDen * (1042 * ((j : ℤ) + 1) * (((x - xPrev : ℕ) : ℤ) + (resv : ℤ) * phiQ)) +
      aHi * ((cbHiPos : ℤ) + errHi) := by dsimp [numHiNeg]
  have haHi_def : (aHi : ℤ) = 1042 * ((j : ℤ) + 1) * phiQ := by dsimp [aHi]
  have hbHi_def : (bHi : ℤ) = (aHi : ℤ) * fWd := by dsimp [bHi]
  have herrHi_def : (errHi : ℤ) = 420 * (F : ℤ) * (wd : ℤ) * (((r.c : ℤ) * D + 11) * ((j : ℤ) + 1)) := by
    dsimp [errHi]; rw [hfWd]; push_cast; ring
  constructor
  · have hlhs : (1042 * ((j : ℤ) + S + 1) * phiQ) * (((rLo : ℤ) - biasLo) * (F : ℤ) * wd +
        ((cbLoPos : ℤ) - cbLoNeg) - 420 * (F : ℤ) * wd * (r.c * D * (j + 1))) =
        (rLo : ℤ) * bLo - (bLo : ℤ) * biasLo + (aLo : ℤ) * cbLoPos - (aLo : ℤ) * ((cbLoNeg : ℤ) + errLo) := by
      rw [← haLo_def, mul_assoc ((rLo : ℤ) - biasLo), ← hfWd_def, hbLo_def, ← herrLo_def]; ring
    have hrhs : (dDen : ℤ) * (1042 * ((j : ℤ) + S + 1) * (((xNext - x : ℕ) : ℤ) + (resv : ℤ) * phiQ) - phiQ * M0v * x) =
        (numLoPos : ℤ) - (numLoNeg : ℤ) + (aLo : ℤ) * cbLoPos - (aLo : ℤ) * ((cbLoNeg : ℤ) + errLo) -
        (bLo : ℤ) * biasLo - ((bLo : ℤ) - 1) := by
      rw [h2_numLoPos, h2_numLoNeg]; ring
    rw [hlhs, hrhs]; linarith
  · have hlhs : (1042 * ((j : ℤ) + 1) * phiQ) * (((rHi : ℤ) - biasHi) * (F : ℤ) * wd +
        ((cbHiPos : ℤ) - cbHiNeg) + 420 * (F : ℤ) * wd * ((r.c * D + 11) * (j + 1))) =
        (rHi : ℤ) * bHi - (bHi : ℤ) * biasHi + (aHi : ℤ) * ((cbHiPos : ℤ) + errHi) - (aHi : ℤ) * cbHiNeg := by
      rw [← haHi_def, mul_assoc ((rHi : ℤ) - biasHi), ← hfWd_def, hbHi_def, ← herrHi_def]; ring
    have hrhs : (dDen : ℤ) * (phiQ * M0v * xPrev - 1042 * ((j : ℤ) + 1) * (((x - xPrev : ℕ) : ℤ) + (resv : ℤ) * phiQ)) =
        (numHiPos : ℤ) - (numHiNeg : ℤ) - (bHi : ℤ) * biasHi + (aHi : ℤ) * ((cbHiPos : ℤ) + errHi) - (aHi : ℤ) * cbHiNeg := by
      rw [h2_numHiPos, h2_numHiNeg]; ring
    rw [hlhs, hrhs]; linarith

theorem leafRefHoist1042Fast_eq (S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c1042phi resv : ℕ)
    (hcw : c420fWd = Nat.mul 420 fWd) (hdm : dDenPhiM = Nat.mul dDen (Nat.mul phiQ M0v))
    (hrp : resvPhi = Nat.mul resv phiQ) (hcp : c1042phi = Nat.mul 1042 phiQ)
    (xPrev x xNext j rc invLo invHi t23PosLo t23NegLo t23PosHi t23NegHi biasLo biasHi : ℕ) :
    leafRefHoist1042Fast S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c1042phi
      xPrev x xNext j rc invLo invHi t23PosLo t23NegLo t23PosHi t23NegHi biasLo biasHi =
    leafRefHoist1042 S M0v D phiQ dDen fWd c420phi resv
      xPrev x xNext j rc invLo invHi t23PosLo t23NegLo t23PosHi t23NegHi biasLo biasHi := by
  unfold leafRefHoist1042Fast leafRefHoist1042
  subst hcw hdm hrp hcp
  dsimp only
  have h1 : Nat.mul (Nat.mul 1042 phiQ) (Nat.add (Nat.add j S) 1) = Nat.mul (Nat.mul 1042 (Nat.add (Nat.add j S) 1)) phiQ := by
    change 1042 * phiQ * (j + S + 1) = 1042 * (j + S + 1) * phiQ; ring
  have h2 : Nat.mul (Nat.mul 1042 phiQ) (Nat.add j 1) = Nat.mul (Nat.mul 1042 (Nat.add j 1)) phiQ := by
    change 1042 * phiQ * (j + 1) = 1042 * (j + 1) * phiQ; ring
  have h3 (z : ℕ) : Nat.mul (Nat.mul dDen (Nat.mul phiQ M0v)) z = Nat.mul dDen (Nat.mul (Nat.mul phiQ M0v) z) := by
    change dDen * (phiQ * M0v) * z = dDen * (phiQ * M0v * z); ring
  simp only [h1, h2, h3]

theorem leafStrideNode1042_sound {loBound u0 stride3 M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC W resv winBase jMin jMax hiBound dMaxBatch cnt : ℕ}
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hcw : c420fWd = Nat.mul 420 fWd) (hdm : dDenPhiM = Nat.mul dDen (Nat.mul phiQ M0v))
    (hrp : resvPhi = Nat.mul resv phiQ) (hcp : c1042phi = Nat.mul 1042 phiQ)
    (hwb1 : wbBA = Nat.mul winBase B_A) (hwb2 : wbBABC = Nat.add wbBA B_C)
    (hdMax_lt : dMaxBatch < 9409)
    (hwb_lt : winBase < 2 ^ 22) (hwinLen_ub : u0 + cnt * (3 * stride3) < 2 ^ 19) (hM_wb : M0v ≤ winBase)
    (hjFirst_ge : 3 * stride3 ≤ winBase + u0)
    (unit : ℕ × ℕ) (seed : ℕ → ℕ × ℕ)
    (esMod dLogList : List ℕ)
    (hesLen : esMod.length = cnt + 2)
    (hesGet : ∀ i < cnt + 2, esMod.getD i 0 = fastEdge unit seed (winBase + u0 - 3 * stride3 + i * (3 * stride3)))
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d)
    (t : ℕ) (ht_lt : t < cnt)
    (esTail : List ℕ) (dCur : ℕ) (dLogsTail : List ℕ) (rCur : RegNat)
    (hes : esTail = esMod.drop t)
    (hdl : dLogsTail = dLogList.drop (dCur + 1))
    (hinv : rCur.Inv c420FphiB (bLog - M0v))
    (hcor : Reg.Correct M0v W dCur rCur.toReg)
    (_hcur_le : dCur ≤ dMaxBatch)
    (hok : (leafStrideNode1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t esTail dCur dLogsTail rCur).ok = true) :
    let st := leafStrideNode1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t esTail dCur dLogsTail rCur
    let S := 3 * stride3
    let j := winBase + u0 + t * S
    let xPrev := fastEdge unit seed (j - S)
    let x := fastEdge unit seed j
    let xNext := fastEdge unit seed (j + S)
    let u := u0 + t * S
    let biasLo := B_ref + B_winLo winBase u
    let biasHi := B_ref + B_winHi winBase u
    let rHi := 2 ^ 73 - st.hiDiffW
    st.loW < 2 ^ 72 ∧ rHi < 2 ^ 72 ∧ st.hiDiffW + rHi = 2 ^ 73 ∧ st.loW < 2 ^ 81 ∧ st.hiDiffW < 2 ^ 81 ∧
    st.es = esMod.drop (t + 1) ∧
    st.dLogs = dLogList.drop (st.dCur + 1) ∧
    st.rCur.Inv c420FphiB (bLog - M0v) ∧
    Reg.Correct M0v W st.dCur st.rCur.toReg ∧
    st.dCur ≤ dMaxBatch ∧
    100000 ≤ x ∧ x ≤ 1200000000000 ∧ 100000 ≤ xNext ∧ xPrev ≤ x ∧ x ≤ xNext ∧
    (j = jMin → x ≤ loBound) ∧
    (j = jMax → hiBound ≤ x) ∧
    Reg.Correct M0v W (x / B0) st.rCur.toReg ∧
    nodeCheck1042Stride S M0v B0 bLog wd D q resv xPrev x xNext j st.rCur.toReg
      ((st.loW : ℤ) - biasLo + bias).toNat ((rHi : ℤ) - biasHi + bias).toNat = true := by
  dsimp only
  unfold leafStrideNode1042 at hok ⊢
  dsimp only at hok ⊢
  have hdrop_len : 3 ≤ esTail.length := by rw [hes, List.length_drop, hesLen]; omega
  rcases hes_split : esTail with _ | ⟨xPrev, _ | ⟨x, _ | ⟨xNext, rest⟩⟩⟩
  · rw [hes_split] at hdrop_len; simp at hdrop_len
  · rw [hes_split] at hdrop_len; simp at hdrop_len
  · rw [hes_split] at hdrop_len; simp at hdrop_len
  · simp only [hes_split] at hok ⊢
    have hxPrev_eq : xPrev = fastEdge unit seed (winBase + u0 + t * (3 * stride3) - 3 * stride3) := by
      have h0 : (esMod.drop t).getD 0 0 = xPrev := by rw [← hes, hes_split]; rfl
      have h1 : (esMod.drop t).getD 0 0 = esMod.getD t 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [← h0, h1, hesGet t (by omega)]; congr 1; omega
    have hx_eq : x = fastEdge unit seed (winBase + u0 + t * (3 * stride3)) := by
      have h0 : (esMod.drop t).getD 1 0 = x := by rw [← hes, hes_split]; rfl
      have h1 : (esMod.drop t).getD 1 0 = esMod.getD (t + 1) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [← h0, h1, hesGet (t + 1) (by omega)]; congr 1
      have hmul : (t + 1) * (3 * stride3) = 3 * stride3 + t * (3 * stride3) := by ring
      rw [hmul]; omega
    have hxNext_eq : xNext = fastEdge unit seed (winBase + u0 + t * (3 * stride3) + 3 * stride3) := by
      have h0 : (esMod.drop t).getD 2 0 = xNext := by rw [← hes, hes_split]; rfl
      have h1 : (esMod.drop t).getD 2 0 = esMod.getD (t + 2) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [← h0, h1, hesGet (t + 2) (by omega)]; congr 1
      have hmul : (t + 2) * (3 * stride3) = 3 * stride3 + 3 * stride3 + t * (3 * stride3) := by ring
      rw [hmul]; omega
    by_cases hbad : (Nat.blt (Nat.div x B0) dCur || Nat.blt dMaxBatch (Nat.div x B0)) = true
    · rw [ite_eq_left hbad] at hok; simp at hok
    · have hbad_f : (Nat.blt (Nat.div x B0) dCur || Nat.blt dMaxBatch (Nat.div x B0)) = false :=
        Bool.eq_false_iff.mpr hbad
      rw [ite_eq_right (by simp [hbad_f])] at hok ⊢
      have hd_rng : dCur ≤ x / B0 ∧ x / B0 ≤ dMaxBatch := by
        have hnot : ¬ (x / B0 < dCur ∨ dMaxBatch < x / B0) := fun h => by
          apply hbad; change (Nat.blt (x / B0) dCur || Nat.blt dMaxBatch (x / B0)) = true
          simpa [Bool.or_eq_true, Nat.blt_eq] using h
        omega
      cases hadv : advanceRegNat W c420FphiB (bLog - M0v) (Nat.sub (Nat.div x B0) dCur) dCur dLogsTail rCur with
      | none => rw [hadv] at hok; simp at hok
      | some resAdv =>
        rcases resAdv with ⟨d', dLogs', r'⟩
        rw [hadv] at hok
        dsimp only at hok ⊢
        set S := Nat.mul 3 stride3
        set u := Nat.add u0 (Nat.mul t S)
        set j := Nat.add winBase u
        have hj_eq : j = winBase + u0 + t * (3 * stride3) := by dsimp [j, u, S]; omega
        have hbLo_f : Nat.add (Nat.add B_ref (Nat.mul (Nat.add u 1) wbBABC))
            (Nat.shiftLeft (Nat.shiftRight (Nat.mul u (Nat.add u 1)) 1) 29) = B_ref + B_winLo winBase u := by
          rw [B_winLo_fast_eq winBase u wbBA wbBABC hwb1 hwb2]
          change B_ref + (u + 1) * wbBABC + ((u * (u + 1)) >>> 1 <<< 29) = B_ref + ((u + 1) * wbBABC + ((u * (u + 1)) >>> 1 <<< 29))
          omega
        have hbHi_f : Nat.add (Nat.add B_ref (Nat.mul (Nat.add u 1) wbBA))
            (Nat.shiftLeft (Nat.shiftRight (Nat.mul u (Nat.add u 1)) 1) 29) = B_ref + B_winHi winBase u := by
          rw [B_winHi_fast_eq winBase u wbBA hwb1]
          change B_ref + (u + 1) * wbBA + ((u * (u + 1)) >>> 1 <<< 29) = B_ref + ((u + 1) * wbBA + ((u * (u + 1)) >>> 1 <<< 29))
          omega
        simp only [hbLo_f, hbHi_f] at hok ⊢
        set rp := leafRefHoist1042Fast S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c1042phi xPrev x xNext j
          r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi
          (B_ref + B_winLo winBase u) (B_ref + B_winHi winBase u)
        have hrp_fast : rp = leafRefHoist1042 S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
            r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi
            (B_ref + B_winLo winBase u) (B_ref + B_winHi winBase u) := by
          dsimp [rp]
          exact leafRefHoist1042Fast_eq S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c1042phi resv
            hcw hdm hrp hcp xPrev x xNext j r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi _ _
        rcases hrlp : rp with ⟨okLeaf, rLo, rHi⟩
        simp only [hrlp, Bmor10797aEngine.forceN_eq] at hok ⊢
        have hpair : (okLeaf && leafOkFlagLo loBound jMin jMax hiBound xPrev x xNext j rLo rHi (Nat.shiftLeft 1 72)) = true := by
          cases hcond : (okLeaf && leafOkFlagLo loBound jMin jMax hiBound xPrev x xNext j rLo rHi (Nat.shiftLeft 1 72))
          · rw [hcond] at hok; simp at hok
          · rfl
        rw [ite_eq_left hpair]
        dsimp only
        simp only [Bool.and_eq_true] at hpair
        rcases hpair with ⟨hrp1_b, hlok⟩
        have hrp1 : (leafRefHoist1042 S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
            r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi
            (B_ref + B_winLo winBase u) (B_ref + B_winHi winBase u)).1 = true := by
          rw [← hrp_fast, hrlp]; exact hrp1_b
        unfold leafOkFlagLo at hlok
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hlok
        rcases hlok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx8193, hx12e11⟩, hxn8193⟩, hxp_le⟩, hx_le⟩, hrl0⟩, hrl_pow⟩, hrh0⟩, hrh_pow⟩, hjmin_f⟩, hjmax_f⟩
        have hpow72 : Nat.shiftLeft 1 72 = 2 ^ 72 := by decide
        have hpow73 : Nat.shiftLeft 1 73 = 2 ^ 73 := by decide
        rw [hpow72] at hrl_pow hrh_pow
        rw [hpow73]
        have hrHi_sum : 2 ^ 73 - rHi + rHi = 2 ^ 73 := Nat.sub_add_cancel (hrh_pow.le.trans (by decide))
        have hrHi_eq : 2 ^ 73 - (2 ^ 73 - rHi) = rHi := by omega
        obtain ⟨hd'_eq, hdl'_eq, hinv', hcor'⟩ := advanceRegNat_sound hM hW
          hdMax_lt dLogList hdLen hdGet (x / B0 - dCur) dCur dLogsTail rCur r' d' dLogs'
          (by omega) hdl hinv hcor hadv
        have hcor'' : Reg.Correct M0v W (x / B0) r'.toReg := (by omega : d' = x / B0) ▸ hcor'
        have hrest_drop : x :: xNext :: rest = esMod.drop (t + 1) := by
          have hd1 : esTail.drop 1 = x :: xNext :: rest := by rw [hes_split]; rfl
          rw [← hd1, hes, List.drop_drop]
        have hu_lt : u < 2 ^ 19 := by
          dsimp [u, S]
          have hmul : t * (3 * stride3) ≤ cnt * (3 * stride3) := Nat.mul_le_mul_right _ ht_lt.le
          omega
        have hnc := leafRefHoist1042_sound (S := S) (M0v := M0v) (bLog := bLog) (wd := wd) (D := D) (q := q)
          (phiQ := phiQ) (dDen := dDen) (fWd := fWd) (c420phi := c420phi) (c420FphiB := c420FphiB)
          (resv := resv) hwd hq hphi hdDen hfWd hc1 hc2
          xPrev x xNext j (B_ref + B_winLo winBase u) (B_ref + B_winHi winBase u)
          (by omega) hxp_le hx_le (B_winLo_lt_bias hwb_lt hu_lt) (B_winHi_lt_bias hwb_lt hu_lt) hinv' hbM hrp1
        dsimp only at hnc
        have hrlp' := hrlp
        rw [hrp_fast] at hrlp'
        rw [hrlp'] at hnc
        dsimp only at hnc
        have hrHi_sub : Nat.sub (2 ^ 73) rHi = 2 ^ 73 - rHi := rfl
        simp only [hrHi_sub, hrHi_eq]
        refine ⟨hrl_pow, hrh_pow, hrHi_sum, hrl_pow.trans (by decide), by omega, hrest_drop, hdl'_eq,
          hinv', hcor', by omega, ?_⟩
        have hjm : (j = jMin) → x ≤ loBound := fun h => by
          have hbeq : Nat.beq j jMin = true := Nat.beq_eq.mpr h
          rw [hbeq] at hjmin_f; simpa [Nat.ble_eq] using hjmin_f
        have hjM : (j = jMax) → hiBound ≤ x := fun h => by
          have hbeq : Nat.beq j jMax = true := Nat.beq_eq.mpr h
          rw [hbeq] at hjmax_f; simpa [Nat.ble_eq] using hjmax_f
        rw [← hxPrev_eq, ← hx_eq, ← hxNext_eq, ← hj_eq]
        exact ⟨hx8193, hx12e11, hxn8193, hxp_le, hx_le, hjm, hjM, hcor'', hnc⟩

theorem buildRefTree1042_sound {loBound u0 stride3 M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC W resv winBase jMin jMax hiBound dMaxBatch nCnt : ℕ}
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hcw : c420fWd = Nat.mul 420 fWd) (hdm : dDenPhiM = Nat.mul dDen (Nat.mul phiQ M0v))
    (hrp : resvPhi = Nat.mul resv phiQ) (hcp : c1042phi = Nat.mul 1042 phiQ)
    (hwb1 : wbBA = Nat.mul winBase B_A) (hwb2 : wbBABC = Nat.add wbBA B_C)
    (hdMax_lt : dMaxBatch < 9409)
    (hwb_lt : winBase < 2 ^ 22) (hwinLen_ub : u0 + nCnt * (3 * stride3) < 2 ^ 19) (hM_wb : M0v ≤ winBase)
    (hjFirst_ge : 3 * stride3 ≤ winBase + u0)
    (unit : ℕ × ℕ) (seed : ℕ → ℕ × ℕ)
    (esMod dLogList : List ℕ)
    (hesLen : esMod.length = nCnt + 2)
    (hesGet : ∀ i < nCnt + 2, esMod.getD i 0 = fastEdge unit seed (winBase + u0 - 3 * stride3 + i * (3 * stride3)))
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d) :
    ∀ fuel t0 cnt es dCur dLogs rCur,
      cnt ≤ 2 ^ fuel →
      t0 + cnt ≤ nCnt →
      es = esMod.drop t0 →
      dLogs = dLogList.drop (dCur + 1) →
      rCur.Inv c420FphiB (bLog - M0v) →
      Reg.Correct M0v W dCur rCur.toReg →
      dCur ≤ dMaxBatch →
      (buildRefTree1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel t0 cnt es dCur dLogs rCur).ok = true →
      ∃ loFn hiDiffFn : ℕ → ℕ,
        let st := buildRefTree1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel t0 cnt es dCur dLogs rCur
        (∀ t < cnt, loFn t < 2 ^ 72 ∧ (2 ^ 73 - hiDiffFn t) < 2 ^ 72 ∧ hiDiffFn t + (2 ^ 73 - hiDiffFn t) = 2 ^ 73 ∧
          loFn t < 2 ^ 81 ∧ hiDiffFn t < 2 ^ 81) ∧
        st.loW = word (2 ^ (81 * stride3)) cnt loFn ∧
        st.hiDiffW = word (2 ^ (81 * stride3)) cnt hiDiffFn ∧
        st.es = esMod.drop (t0 + cnt) ∧
        st.dLogs = dLogList.drop (st.dCur + 1) ∧
        st.rCur.Inv c420FphiB (bLog - M0v) ∧
        Reg.Correct M0v W st.dCur st.rCur.toReg ∧
        st.dCur ≤ dMaxBatch ∧
        (∀ t < cnt,
          let S := 3 * stride3
          let idx := t0 + t
          let j := winBase + u0 + idx * S
          let xPrev := fastEdge unit seed (j - S)
          let x := fastEdge unit seed j
          let xNext := fastEdge unit seed (j + S)
          let u := u0 + idx * S
          let lv : ℕ := loFn t
          let hv : ℕ := 2 ^ 73 - hiDiffFn t
          let biasLo : ℕ := B_ref + B_winLo winBase u
          let biasHi : ℕ := B_ref + B_winHi winBase u
          100000 ≤ x ∧ x ≤ 1200000000000 ∧ 100000 ≤ xNext ∧ xPrev ≤ x ∧ x ≤ xNext ∧
          (j = jMin → x ≤ loBound) ∧
          (j = jMax → hiBound ≤ x) ∧
          ∃ rNode : Reg, Reg.Correct M0v W (x / B0) rNode ∧
            nodeCheck1042Stride S M0v B0 bLog wd D q resv xPrev x xNext j rNode
              ((lv : ℤ) - (biasLo : ℤ) + (bias : ℤ)).toNat ((hv : ℤ) - (biasHi : ℤ) + (bias : ℤ)).toNat = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t0 cnt es dCur dLogs rCur hpow htc hes hdl hinv hcor hcur hok
    have hzero : buildRefTree1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) 0 t0 cnt es dCur dLogs rCur =
      if Nat.beq cnt 0 then ⟨true, 0, 0, es, dCur, dLogs, rCur⟩
      else leafStrideNode1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t0 es dCur dLogs rCur := rfl
    rw [hzero] at hok
    by_cases h0 : cnt = 0
    · subst h0
      refine ⟨fun _ => 0, fun _ => 0, fun t ht => by omega,
        by simp [buildRefTree1042, word], by simp [buildRefTree1042, word],
        by simpa [buildRefTree1042] using hes, by simpa [buildRefTree1042] using hdl,
        by simpa [buildRefTree1042] using hinv, by simpa [buildRefTree1042] using hcor,
        by simpa [buildRefTree1042] using hcur, fun t ht => by omega⟩
    · have h1 : cnt = 1 := by simp at hpow; omega
      subst h1
      have hbf : Nat.beq 1 0 = false := by decide
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hok
      have hs := leafStrideNode1042_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hcw hdm hrp hcp hwb1 hwb2
        hdMax_lt hwb_lt hwinLen_ub hM_wb hjFirst_ge unit seed esMod dLogList hesLen hesGet hdLen hdGet t0 (by omega)
        es dCur dLogs rCur hes hdl hinv hcor hcur hok
      set st := leafStrideNode1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t0 es dCur dLogs rCur
      rcases hs with ⟨hs1, hs2, hs3, hs4, hs5, hes', hdl', hinv', hcor', hcur', h100k, hx12, hxn, hxp, hxn', hjmin, hjmax, hrcor, hchk⟩
      have hst_eq : buildRefTree1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
          dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) 0 t0 1 es dCur dLogs rCur = st := by
        change (if Nat.beq 1 0 then _ else st) = st; simp [hbf]
      refine ⟨fun _ => st.loW, fun _ => st.hiDiffW, fun t ht => ⟨hs1, hs2, hs3, hs4, hs5⟩,
        by rw [hst_eq]; simp [word], by rw [hst_eq]; simp [word],
        by rw [hst_eq]; exact hes', by rw [hst_eq]; exact hdl', by rw [hst_eq]; exact hinv',
        by rw [hst_eq]; exact hcor', by rw [hst_eq]; exact hcur', fun t ht => ?_⟩
      have ht0' : t = 0 := by omega
      subst ht0'
      simpa using And.intro h100k (And.intro hx12 (And.intro hxn (And.intro hxp (And.intro hxn'
        (And.intro hjmin (And.intro hjmax ⟨st.rCur.toReg, hrcor, hchk⟩))))))
  | succ fuel ih =>
    intro t0 cnt es dCur dLogs rCur hpow htc hes hdl hinv hcor hcur hok
    have hsucc : buildRefTree1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) (fuel + 1) t0 cnt es dCur dLogs rCur =
      (if Nat.ble cnt 1 then
        if Nat.beq cnt 0 then ⟨true, 0, 0, es, dCur, dLogs, rCur⟩
        else leafStrideNode1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
          dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t0 es dCur dLogs rCur
      else
        let nL := Nat.div cnt 2
        let nR := Nat.sub cnt nL
        match buildRefTree1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
            dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
            (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel t0 nL es dCur dLogs rCur with
        | ⟨okL, loL, hiL, esL, dL, dlL, rL⟩ =>
          if !okL then ⟨false, loL, hiL, esL, dL, dlL, rL⟩
          else
            match buildRefTree1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
                dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
                (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel (Nat.add t0 nL) nR esL dL dlL rL with
            | ⟨okR, loR, hiR, esR, dR, dlR, rR⟩ =>
              if !okR then ⟨false, loR, hiR, esR, dR, dlR, rR⟩
              else
                let sh := Nat.mul (Nat.mul 81 stride3) nL
                let loM := if Nat.beq loR 0 then loL else Nat.add loL (Nat.shiftLeft loR sh)
                let hiM := if Nat.beq hiR 0 then hiL else Nat.add hiL (Nat.shiftLeft hiR sh)
                fBeq loM fun loM' => fBeq hiM fun hiM' => ⟨true, loM', hiM', esR, dR, dlR, rR⟩) := rfl
    rw [hsucc] at hok ⊢
    by_cases hle1 : cnt ≤ 1
    · have hble : Nat.ble cnt 1 = true := Nat.ble_eq.mpr hle1
      simp only [hble, ↓reduceIte] at hok ⊢
      by_cases h0 : cnt = 0
      · subst h0
        refine ⟨fun _ => 0, fun _ => 0, fun t ht => by omega,
          by simp [word], by simp [word], by simpa using hes, hdl, hinv, hcor, hcur, fun t ht => by omega⟩
      · have h1 : cnt = 1 := by omega
        subst h1
        have hbf : Nat.beq 1 0 = false := by decide
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hs := leafStrideNode1042_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hcw hdm hrp hcp hwb1 hwb2
          hdMax_lt hwb_lt hwinLen_ub hM_wb hjFirst_ge unit seed esMod dLogList hesLen hesGet hdLen hdGet t0 (by omega)
          es dCur dLogs rCur hes hdl hinv hcor hcur hok
        set st := leafStrideNode1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
          dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t0 es dCur dLogs rCur
        rcases hs with ⟨hs1, hs2, hs3, hs4, hs5, hes', hdl', hinv', hcor', hcur', h100k, hx12, hxn, hxp, hxn', hjmin, hjmax, hrcor, hchk⟩
        refine ⟨fun _ => st.loW, fun _ => st.hiDiffW, fun t ht => ⟨hs1, hs2, hs3, hs4, hs5⟩,
          by simp [word], by simp [word], hes', hdl', hinv', hcor', hcur', fun t ht => ?_⟩
        have ht0' : t = 0 := by omega
        subst ht0'
        simpa using And.intro h100k (And.intro hx12 (And.intro hxn (And.intro hxp (And.intro hxn'
          (And.intro hjmin (And.intro hjmax ⟨st.rCur.toReg, hrcor, hchk⟩))))))
    · have hble : Nat.ble cnt 1 = false := by rw [Bool.eq_false_iff]; intro h; exact hle1 (Nat.ble_eq.mp h)
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      set nL := Nat.div cnt 2
      set nR := Nat.sub cnt nL
      have hnL_pow : nL ≤ 2 ^ fuel := by change cnt / 2 ≤ 2 ^ fuel; rw [Nat.pow_succ'] at hpow; omega
      have hnR_pow : nR ≤ 2 ^ fuel := by change cnt - cnt / 2 ≤ 2 ^ fuel; rw [Nat.pow_succ'] at hpow; omega
      have hnLR : nL + nR = cnt := by change cnt / 2 + (cnt - cnt / 2) = cnt; omega
      rcases hstL : buildRefTree1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
          dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel t0 nL es dCur dLogs rCur with
        ⟨okL, loL_v, hiL_v, esL_v, dL_v, dlL_v, rL_v⟩
      simp only [hstL] at hok ⊢
      have hLok : okL = true := by cases okL <;> simp at hok ⊢
      subst hLok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨lL, hL, hbL, hwLoL, hwHiL, hesL, hdlL, hinvL, hcorL, hcurL, hnodesL⟩ :=
        ih t0 nL es dCur dLogs rCur hnL_pow (by omega) hes hdl hinv hcor hcur (by rw [hstL])
      simp only [hstL] at hwLoL hwHiL hesL hdlL hinvL hcorL hcurL hnodesL
      have hadd_t0 : Nat.add t0 nL = t0 + nL := rfl
      simp only [hadd_t0] at hok ⊢
      rcases hstR : buildRefTree1042 loBound u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
          dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel (t0 + nL) nR esL_v dL_v dlL_v rL_v with
        ⟨okR, loR_v, hiR_v, esR_v, dR_v, dlR_v, rR_v⟩
      simp only [hstR] at hok ⊢
      have hRok : okR = true := by cases okR <;> simp at hok ⊢
      subst hRok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fBeq_eq, beq_merge_add_3a] at ⊢
      obtain ⟨lR, hR, hbR, hwLoR, hwHiR, hesR, hdlR, hinvR, hcorR, hcurR, hnodesR⟩ :=
        ih (t0 + nL) nR esL_v dL_v dlL_v rL_v hnR_pow (by omega) hesL hdlL hinvL hcorL hcurL (by rw [hstR])
      simp only [hstR] at hwLoR hwHiR hesR hdlR hinvR hcorR hcurR hnodesR
      let fnMerge (fL fR : ℕ → ℕ) : ℕ → ℕ := fun t => if t < nL then fL t else fR (t - nL)
      have hmerge_w (sL sR : ℕ) (fL fR : ℕ → ℕ)
          (hL' : sL = word (2 ^ (81 * stride3)) nL fL) (hR' : sR = word (2 ^ (81 * stride3)) nR fR) :
          Nat.add sL (Nat.shiftLeft sR (Nat.mul (Nat.mul 81 stride3) nL)) =
            word (2 ^ (81 * stride3)) cnt (fnMerge fL fR) := by
        change sL + (sR <<< (81 * stride3 * nL)) = _
        rw [← hnLR, ← word_merge_stride stride3 nL nR (fnMerge fL fR), hL', hR']
        congr 1
        · apply word_congr; intro t ht; dsimp [fnMerge]; rw [ite_eq_left ht]
        · refine congrArg (fun x => x <<< (81 * stride3 * nL)) ?_
          apply word_congr; intro t _; dsimp [fnMerge]; rw [ite_eq_right (by omega), show nL + t - nL = t by omega]
      refine ⟨fnMerge lL lR, fnMerge hL hR, fun t ht => ?_,
        hmerge_w _ _ _ _ hwLoL hwLoR, hmerge_w _ _ _ _ hwHiL hwHiR,
        by rw [← hnLR, ← Nat.add_assoc]; exact hesR, hdlR, hinvR, hcorR, hcurR, fun t ht => ?_⟩
      · dsimp [fnMerge]; by_cases htL : t < nL
        · simp [htL]; exact hbL t htL
        · simp [htL]; exact hbR (t - nL) (by omega)
      · by_cases htL : t < nL
        · simpa [fnMerge, htL] using hnodesL t htL
        · have hidx : t0 + nL + (t - nL) = t0 + t := by omega
          simpa [fnMerge, htL, hidx] using hnodesR (t - nL) (by omega)

def ZoneNodeOk1042 (loBound M0v bLog wd D q resv W winBase jMin jMax hiBound : ℕ)
    (edge loFn hiDiffFn : ℕ → ℕ) (j m s : ℕ) : Prop :=
  j = winBase + (3 * m + 2) ∧
  let S := 3 * s
  let u := 3 * m + 2
  let xPrev := edge (j - S)
  let x := edge j
  let xNext := edge (j + S)
  let lv : ℕ := loFn m
  let hv : ℕ := 2 ^ 73 - hiDiffFn m
  let biasLo : ℕ := B_ref + B_winLo winBase u
  let biasHi : ℕ := B_ref + B_winHi winBase u
  100000 ≤ x ∧ x ≤ 1200000000000 ∧ 100000 ≤ xNext ∧ xPrev ≤ x ∧ x ≤ xNext ∧
  (j = jMin → x ≤ loBound) ∧ (j = jMax → hiBound ≤ x) ∧
  ∃ rNode : Reg, Reg.Correct M0v W (x / B0) rNode ∧
    nodeCheck1042Stride S M0v B0 bLog wd D q resv xPrev x xNext j rNode
      ((lv : ℤ) - (biasLo : ℤ) + (bias : ℤ)).toNat ((hv : ℤ) - (biasHi : ℤ) + (bias : ℤ)).toNat = true

private theorem aux_branch_ok_1042 (rest : List (ℕ × ℕ)) (stepS mStart s n : ℕ)
    (acc : RefZonesAcc) (st : RefTreeStateStride)
    (F : List (ℕ × ℕ) → RefZonesAcc → RefZonesAcc)
    (hres : (if !st.ok then ⟨false, 0, 0, 0, 0, s, st.dCur, st.dLogs, st.rCur⟩ else
      @fBeq RefZonesAcc (Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart))) fun loW' =>
      @fBeq RefZonesAcc (Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart))) fun hiDiffW' =>
      F rest ⟨true, loW', hiDiffW', Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
        s, st.dCur, st.dLogs, st.rCur⟩).ok = true) :
    st.ok = true ∧
    (if !st.ok then ⟨false, 0, 0, 0, 0, s, st.dCur, st.dLogs, st.rCur⟩ else
      @fBeq RefZonesAcc (Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart))) fun loW' =>
      @fBeq RefZonesAcc (Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart))) fun hiDiffW' =>
      F rest ⟨true, loW', hiDiffW', Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
        s, st.dCur, st.dLogs, st.rCur⟩) =
    F rest ⟨true, Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart)),
      Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart)),
      Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
      s, st.dCur, st.dLogs, st.rCur⟩ := by
  cases hst : st.ok with
  | false => simp only [hst, Bool.not_false, ↓reduceIte] at hres; cases hres
  | true => refine ⟨rfl, ?_⟩; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fBeq_eq]

private theorem buildRefZonesAux1042_sound
    {loBound fuel M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC
      W resv winBase mBlk jMin jMax hiBound dMaxBatch b0 nMax winTileLo nTilesWin s0 : ℕ}
    (hfuel : 2 ^ 19 ≤ 2 ^ fuel)
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hc3 : c420fWd = Nat.mul 420 fWd) (hdDenPhiM : dDenPhiM = dDen.mul (phiQ.mul M0v))
    (hresvPhi : resvPhi = resv.mul phiQ) (hc1042 : c1042phi = Nat.mul 1042 phiQ)
    (hwbBA : wbBA = winBase.mul B_A) (hwbBABC : wbBABC = wbBA.add B_C)
    (hdMax_lt : dMaxBatch < 9409) (hwb_lt : winBase < 2 ^ 22) (hM_wb : M0v ≤ winBase)
    (hjMin : jMin = winBase + 8) (hs0_pos : 0 < s0) (hs0_jMin : 3 * s0 ≤ jMin)
    (hwinLen_ub : 3 * mBlk + 3 * s0 < 2 ^ 19) (hjMax_ub : jMax + 1 ≤ winBase + 3 * mBlk)
    {unit : ℕ × ℕ} (hu : Covers M0v 1 unit) {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (hb : b0 ≤ winTileLo) (hw : winTileLo + nTilesWin ≤ b0 + nMax) (h16 : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (ewinTiles dLogList : List ℕ)
    (hewin : ewinTiles = buildTileWords loWord (atIndex unit 256) winTileLo nTilesWin)
    (htLo_le : winTileLo ≤ (jMin - 3 * s0) / 256)
    (htHi_lt : (jMax + 3 * s0) / 256 < winTileLo + nTilesWin)
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d) :
    ∀ (zones : List (ℕ × ℕ)) (acc : RefZonesAcc) (loFnIn hiDiffFnIn : ℕ → ℕ) (nodesIn : List (ℕ × ℕ × ℕ)),
      acc.ok = true →
      acc.loW = word (2 ^ 81) mBlk loFnIn →
      acc.hiDiffW = word (2 ^ 81) mBlk hiDiffFnIn →
      (∀ m, acc.mEnd < m → loFnIn m = 0 ∧ hiDiffFnIn m = 0) →
      (∀ m < mBlk, loFnIn m < 2 ^ 72 ∧ hiDiffFnIn m ≤ 2 ^ 73) →
      acc.uEnd = 3 * acc.mEnd + 2 →
      acc.mEnd < mBlk →
      jMin ≤ winBase + acc.uEnd →
      0 < acc.prevS → acc.prevS ≤ s0 →
      acc.dLogs = dLogList.drop (acc.dCur + 1) →
      acc.rCur.Inv c420FphiB (bLog - M0v) →
      Reg.Correct M0v W acc.dCur acc.rCur.toReg →
      acc.dCur ≤ dMaxBatch →
      checkZonesTail (winBase + acc.uEnd) acc.prevS jMax zones = true →
      nodesIn ≠ [] →
      (nodesIn.getLast!).1 = winBase + acc.uEnd →
      (nodesIn.getLast!).2.2 = acc.prevS →
      (∀ t, t + 1 < nodesIn.length →
        let nA := nodesIn.getD t (0, 0, 0)
        let nB := nodesIn.getD (t + 1) (0, 0, 0)
        nB.1 = nA.1 + 3 * nB.2.2 ∧ 0 < nB.2.2 ∧ nB.2.2 ≤ nA.2.2) →
      (∀ nd ∈ nodesIn, nd.2.1 ≤ acc.mEnd ∧ nd.2.1 < mBlk ∧
        ZoneNodeOk1042 loBound M0v bLog wd D q resv W winBase jMin jMax hiBound
          (fun j => fastEdge unit (atIndex (atIndex unit 256)) j) loFnIn hiDiffFnIn nd.1 nd.2.1 nd.2.2) →
      (buildRefZonesAux1042 loBound fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
        ewinTiles dLogList zones acc).ok = true →
      ∃ loFnOut hiDiffFnOut : ℕ → ℕ, ∃ nodesOut : List (ℕ × ℕ × ℕ),
        have res := buildRefZonesAux1042 loBound fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
          dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
          ewinTiles dLogList zones acc
        res.loW = word (2 ^ 81) mBlk loFnOut ∧
        res.hiDiffW = word (2 ^ 81) mBlk hiDiffFnOut ∧
        (∀ m < mBlk, loFnOut m < 2 ^ 72 ∧ hiDiffFnOut m ≤ 2 ^ 73) ∧
        (∀ m < mBlk, m ≤ acc.mEnd → loFnOut m = loFnIn m ∧ hiDiffFnOut m = hiDiffFnIn m) ∧
        nodesOut.head! = nodesIn.head! ∧
        (nodesOut.getLast!).1 = jMax ∧
        nodesOut.length = nodesIn.length + (zones.map Prod.snd).sum ∧
        (∀ t, t + 1 < nodesOut.length →
          let nA := nodesOut.getD t (0, 0, 0)
          let nB := nodesOut.getD (t + 1) (0, 0, 0)
          nB.1 = nA.1 + 3 * nB.2.2 ∧ 0 < nB.2.2 ∧ nB.2.2 ≤ nA.2.2) ∧
        (∀ nd ∈ nodesOut, nd.2.1 < mBlk ∧
          ZoneNodeOk1042 loBound M0v bLog wd D q resv W winBase jMin jMax hiBound
            (fun j => fastEdge unit (atIndex (atIndex unit 256)) j) loFnOut hiDiffFnOut nd.1 nd.2.1 nd.2.2)
  | [], acc, loFnIn, hiDiffFnIn, nodesIn, _, hloW, hhiW, _, hbdIn, _, _, _, _, _, _, _, _, _, hchk, _, hlast1, _, hadj, hnodesIn, _ => by
    simp only [checkZonesTail, Nat.beq_eq] at hchk
    exact ⟨loFnIn, hiDiffFnIn, nodesIn, hloW, hhiW, hbdIn, fun _ _ _ => ⟨rfl, rfl⟩, rfl,
      hlast1.trans hchk, by simp, hadj, fun nd hnd => ⟨(hnodesIn nd hnd).2.1, (hnodesIn nd hnd).2.2⟩⟩
  | (s, n) :: rest, acc, loFnIn, hiDiffFnIn, nodesIn, hacc_ok, hloW, hhiW, hzeroIn, hbdIn,
      huEnd, hmEnd_lt, hjMin_le, _, hprevS_le, hdLogs, hinv, hcor, hdCur, hchk, hne, hlast1, hlastS, hadj, hnodesIn, hres_ok => by
    unfold checkZonesTail at hchk
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, nat_add_eq, nat_mul_eq] at hchk
    rcases hchk with ⟨⟨⟨hs_pos, hn_pos⟩, hs_le⟩, hchk_rest⟩
    have hjEnd_le : winBase + acc.uEnd + n * (3 * s) ≤ jMax := checkZonesTail_j_mono rest _ s jMax hchk_rest
    let stepS := Nat.mul 3 s
    let u0 := Nat.add acc.uEnd stepS
    let mStart := Nat.add acc.mEnd s
    let es := extractZoneEdges (Nat.sub (Nat.shiftLeft 1 288) 1) winTileLo ewinTiles (Nat.add winBase acc.uEnd) stepS (Nat.add n 2)
    let st := buildRefTree1042 loBound u0 s M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel 0 n es acc.dCur acc.dLogs acc.rCur
    unfold buildRefZonesAux1042 at hres_ok ⊢
    rw [hacc_ok] at hres_ok ⊢
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres_ok ⊢
    obtain ⟨hst_ok, heq_aux⟩ := aux_branch_ok_1042 rest stepS mStart s n acc st
      (buildRefZonesAux1042 loBound fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1) ewinTiles dLogList) hres_ok
    have hes_sp := extractZoneEdges_spec hu hm b0 nMax winTileLo nTilesWin hb hw h16 hp ewinTiles hewin
      (winBase + acc.uEnd) stepS (n + 2) (by omega)
      (le_trans htLo_le (Nat.div_le_div_right (by omega)))
      (lt_of_le_of_lt (Nat.div_le_div_right (by
        have hstep_le : 3 * s ≤ 3 * s0 := Nat.mul_le_mul_left 3 (le_trans hs_le hprevS_le)
        have h1 : (n + 2 - 1) * stepS = n * (3 * s) + 3 * s := by dsimp [stepS]; ring
        omega)) htHi_lt)
    have hwinLen_z : u0 + n * (3 * s) < 2 ^ 19 := by dsimp [u0, stepS]; omega
    have hn_fuel : n ≤ 2 ^ fuel := by have : n ≤ n * (3 * s) := Nat.le_mul_of_pos_right n (by omega); omega
    have hmEnd'_lt : acc.mEnd + n * s < mBlk := by
      have : 3 * (acc.mEnd + n * s) + 2 = acc.uEnd + n * (3 * s) := by rw [huEnd]; ring
      omega
    have htree := buildRefTree1042_sound (loBound := loBound) hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hc3
      hdDenPhiM hresvPhi hc1042 hwbBA hwbBABC hdMax_lt hwb_lt hwinLen_z hM_wb
      (by dsimp [u0, stepS]; omega) unit (atIndex (atIndex unit 256)) es dLogList hes_sp.1
      (fun i hi => (hes_sp.2 i hi).trans (congrArg _ (by dsimp [u0, stepS]; omega)))
      hdLen hdGet fuel 0 n es acc.dCur acc.dLogs acc.rCur hn_fuel (by omega) (by simp) hdLogs hinv hcor hdCur hst_ok
    rcases htree with ⟨loFnZ, hiDiffFnZ, hbdZ, hloZ, hhiZ, _, hdLogs', hinv', hcor', hdCur', hnodesZ⟩
    have hfitZ : mStart + (n - 1) * s < mBlk := by
      have h1 : (n - 1) * s + s = n * s := by calc (n - 1) * s + s = ((n - 1) + 1) * s := by ring
        _ = n * s := by rw [Nat.sub_add_cancel hn_pos]
      dsimp [mStart]; omega
    let embLo : ℕ → ℕ := fun m => if mStart ≤ m ∧ (m - mStart) % s = 0 ∧ (m - mStart) / s < n then loFnZ ((m - mStart) / s) else 0
    let embHi : ℕ → ℕ := fun m => if mStart ≤ m ∧ (m - mStart) % s = 0 ∧ (m - mStart) / s < n then hiDiffFnZ ((m - mStart) / s) else 0
    have hshLo : Nat.shiftLeft st.loW (Nat.mul 81 mStart) = word (2 ^ 81) mBlk embLo := by
      rw [hloZ]; exact word_shift_stride_embed mStart s n mBlk hs_pos hn_pos hfitZ loFnZ (fun t ht => (hbdZ t ht).2.2.2.1)
    have hshHi : Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart) = word (2 ^ 81) mBlk embHi := by
      rw [hhiZ]; exact word_shift_stride_embed mStart s n mBlk hs_pos hn_pos hfitZ hiDiffFnZ (fun t ht => (hbdZ t ht).2.2.2.2)
    let loFnNext : ℕ → ℕ := fun m => if m ≤ acc.mEnd then loFnIn m else embLo m
    let hiFnNext : ℕ → ℕ := fun m => if m ≤ acc.mEnd then hiDiffFnIn m else embHi m
    have hlo_next_w : Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart)) = word (2 ^ 81) mBlk loFnNext := by
      change acc.loW + Nat.shiftLeft st.loW (Nat.mul 81 mStart) = _
      rw [hloW, hshLo, word_add]; apply word_congr; intro m _
      dsimp [loFnNext, embLo]; by_cases hmle : m ≤ acc.mEnd
      · rw [ite_eq_left hmle, ite_eq_right (by dsimp [mStart]; omega), Nat.add_zero]
      · rw [ite_eq_right hmle, (hzeroIn m (by omega)).1, Nat.zero_add]
    have hhi_next_w : Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart)) = word (2 ^ 81) mBlk hiFnNext := by
      change acc.hiDiffW + Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart) = _
      rw [hhiW, hshHi, word_add]; apply word_congr; intro m _
      dsimp [hiFnNext, embHi]; by_cases hmle : m ≤ acc.mEnd
      · rw [ite_eq_left hmle, ite_eq_right (by dsimp [mStart]; omega), Nat.add_zero]
      · rw [ite_eq_right hmle, (hzeroIn m (by omega)).2, Nat.zero_add]
    have hzero_next : ∀ m, acc.mEnd + n * s < m → loFnNext m = 0 ∧ hiFnNext m = 0 := fun m hm_gt => by
      have h1 : ¬ m ≤ acc.mEnd := by omega
      have h2 : ¬ (mStart ≤ m ∧ (m - mStart) % s = 0 ∧ (m - mStart) / s < n) := by
        intro ⟨hm1, hmod, hdiv⟩
        have hmul : (m - mStart) / s * s ≤ (n - 1) * s := Nat.mul_le_mul_right _ (by omega)
        have hdiv_eq : m - mStart = (m - mStart) / s * s := by
          have := Nat.div_add_mod (m - mStart) s; rw [hmod, add_zero, mul_comm] at this; exact this.symm
        have hns : (n - 1) * s + s = n * s := by calc (n - 1) * s + s = ((n - 1) + 1) * s := by ring
          _ = n * s := by rw [Nat.sub_add_cancel hn_pos]
        dsimp [mStart] at hm1 hdiv_eq hmul; omega
      simp [loFnNext, hiFnNext, embLo, embHi, h1, h2]
    have hbd_next : ∀ m < mBlk, loFnNext m < 2 ^ 72 ∧ hiFnNext m ≤ 2 ^ 73 := fun m hm_lt => by
      dsimp [loFnNext, hiFnNext]; by_cases hmle : m ≤ acc.mEnd
      · rw [ite_eq_left hmle, ite_eq_left hmle]; exact hbdIn m hm_lt
      · rw [ite_eq_right hmle, ite_eq_right hmle]; dsimp [embLo, embHi]; split_ifs with hcond
        · exact ⟨(hbdZ _ hcond.2.2).1, Nat.le.intro (hbdZ _ hcond.2.2).2.2.1⟩
        · exact ⟨by positivity, by positivity⟩
    let newNodes : List (ℕ × ℕ × ℕ) := (List.range n).map fun t => (winBase + u0 + t * stepS, mStart + t * s, s)
    let nodesNext := nodesIn ++ newNodes
    have hnew_ne : newNodes ≠ [] := by dsimp [newNodes]; simp [Nat.ne_of_gt hn_pos]
    have hne_next : nodesNext ≠ [] := List.append_ne_nil_of_right_ne_nil nodesIn hnew_ne
    have hlast_next : (nodesNext.getLast!).1 = winBase + (acc.uEnd + n * stepS) ∧ (nodesNext.getLast!).2.2 = s := by
      have hlast_new : newNodes.getLast? = some (winBase + u0 + (n - 1) * stepS, mStart + (n - 1) * s, s) := by
        dsimp [newNodes]
        have hsuc : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
        rw [hsuc, List.range_succ, List.map_append, List.map_singleton, List.getLast?_append_of_ne_nil _ (by simp)]
        simp
      rw [List.getLast!_eq_getLast?_getD, List.getLast?_append_of_ne_nil _ hnew_ne, hlast_new, Option.getD_some]
      have hu0_eq : u0 + (n - 1) * stepS = acc.uEnd + n * stepS := by
        dsimp [u0]; calc acc.uEnd + stepS + (n - 1) * stepS = acc.uEnd + (1 + (n - 1)) * stepS := by ring
          _ = acc.uEnd + n * stepS := by rw [show 1 + (n - 1) = n by omega]
      exact ⟨by dsimp only; omega, rfl⟩
    have hadj_next : ∀ t, t + 1 < nodesNext.length →
        let nA := nodesNext.getD t (0, 0, 0)
        let nB := nodesNext.getD (t + 1) (0, 0, 0)
        nB.1 = nA.1 + 3 * nB.2.2 ∧ 0 < nB.2.2 ∧ nB.2.2 ≤ nA.2.2 := by
      intro t ht
      by_cases ht1 : t + 1 < nodesIn.length
      · have heq1 : nodesNext.getD t (0, 0, 0) = nodesIn.getD t (0, 0, 0) := by
          simp [nodesNext, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : t < nodesIn.length)]
        have heq2 : nodesNext.getD (t + 1) (0, 0, 0) = nodesIn.getD (t + 1) (0, 0, 0) := by
          simp [nodesNext, List.getD_eq_getElem?_getD, List.getElem?_append_left ht1]
        dsimp only; rw [heq1, heq2]; exact hadj t ht1
      · by_cases hbd : t + 1 = nodesIn.length
        · have heq1 : nodesNext.getD t (0, 0, 0) = nodesIn.getLast! := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : t < nodesIn.length),
              List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, show nodesIn.length - 1 = t by omega]; rfl
          have heq2 : nodesNext.getD (t + 1) (0, 0, 0) = newNodes.getD 0 (0, 0, 0) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hbd, Nat.sub_self, List.getD_eq_getElem?_getD]
          have hn0 : newNodes.getD 0 (0, 0, 0) = (winBase + u0, mStart, s) := by
            simp [newNodes, List.getD_eq_getElem?_getD, hn_pos]
          dsimp only; rw [heq1, heq2, hn0, hlast1, hlastS]
          exact ⟨by dsimp [u0, stepS]; omega, hs_pos, hs_le⟩
        · have hk : t - nodesIn.length + 1 < newNodes.length := by rw [List.length_append] at ht; omega
          have heq1 : nodesNext.getD t (0, 0, 0) = newNodes.getD (t - nodesIn.length) (0, 0, 0) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD]
          have heq2 : nodesNext.getD (t + 1) (0, 0, 0) = newNodes.getD (t - nodesIn.length + 1) (0, 0, 0) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show t + 1 - nodesIn.length = t - nodesIn.length + 1 by omega, List.getD_eq_getElem?_getD]
          let k := t - nodesIn.length
          have hk1 : k + 1 < n := by simp [newNodes] at hk; exact hk
          have hgetA : newNodes.getD k (0, 0, 0) = (winBase + u0 + k * stepS, mStart + k * s, s) := by
            simp [newNodes, List.getD_eq_getElem?_getD, show k < n by omega]
          have hgetB : newNodes.getD (k + 1) (0, 0, 0) = (winBase + u0 + (k + 1) * stepS, mStart + (k + 1) * s, s) := by
            simp [newNodes, List.getD_eq_getElem?_getD, hk1]
          dsimp only; rw [heq1, heq2, hgetA, hgetB]
          exact ⟨by dsimp [stepS]; ring, hs_pos, le_rfl⟩
    have hnodes_next : ∀ nd ∈ nodesNext, nd.2.1 ≤ acc.mEnd + n * s ∧ nd.2.1 < mBlk ∧
        ZoneNodeOk1042 loBound M0v bLog wd D q resv W winBase jMin jMax hiBound
          (fun j => fastEdge unit (atIndex (atIndex unit 256)) j) loFnNext hiFnNext nd.1 nd.2.1 nd.2.2 := by
      intro nd hnd
      rcases List.mem_append.mp hnd with h1 | h2
      · obtain ⟨hm_le, hm_lt, hzn⟩ := hnodesIn nd h1
        refine ⟨by omega, hm_lt, ?_⟩
        unfold ZoneNodeOk1042 at hzn ⊢
        simp only [loFnNext, hiFnNext, ite_eq_left hm_le]; exact hzn
      · rcases List.mem_map.mp h2 with ⟨t, ht_mem, rfl⟩
        have ht_lt : t < n := List.mem_range.mp ht_mem
        have hm_val : mStart + t * s ≤ acc.mEnd + n * s := by
          have h1 : t * s ≤ (n - 1) * s := Nat.mul_le_mul_right _ (by omega)
          have h2 : s + (n - 1) * s = n * s := by
            calc s + (n - 1) * s = (1 + (n - 1)) * s := by ring
              _ = n * s := by rw [show 1 + (n - 1) = n by omega]
          dsimp [mStart]; omega
        have hlo_e : loFnNext (mStart + t * s) = loFnZ t := by
          dsimp [loFnNext, embLo]
          rw [ite_eq_right (by dsimp [mStart]; omega),
            ite_eq_left ⟨by omega, by simp [Nat.add_sub_cancel_left], by simp [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs_pos, ht_lt]⟩]
          simp [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs_pos]
        have hhi_e : hiFnNext (mStart + t * s) = hiDiffFnZ t := by
          dsimp [hiFnNext, embHi]
          rw [ite_eq_right (by dsimp [mStart]; omega),
            ite_eq_left ⟨by omega, by simp [Nat.add_sub_cancel_left], by simp [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs_pos, ht_lt]⟩]
          simp [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs_pos]
        have hndZ := hnodesZ t ht_lt; dsimp only at hndZ; rw [Nat.zero_add] at hndZ
        have hj_eq : winBase + u0 + t * stepS = winBase + (3 * (mStart + t * s) + 2) := by
          dsimp [u0, mStart, stepS]; rw [huEnd]; ring
        have hu_eq : u0 + t * (3 * s) = 3 * (mStart + t * s) + 2 := by
          dsimp [u0, mStart, stepS]; rw [huEnd]; ring
        refine ⟨hm_val, hm_val.trans_lt hmEnd'_lt, ?_⟩
        unfold ZoneNodeOk1042
        refine ⟨hj_eq, ?_⟩
        rw [show winBase + u0 + t * stepS = winBase + u0 + t * (3 * s) from rfl, hlo_e, hhi_e, ← hu_eq]
        exact hndZ
    have hrec_ok : (buildRefZonesAux1042 loBound fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
        ewinTiles dLogList rest
        ⟨true, Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart)),
          Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart)),
          Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
          s, st.dCur, st.dLogs, st.rCur⟩).ok = true := by rw [← heq_aux]; exact hres_ok
    have hrec := buildRefZonesAux1042_sound hfuel hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hc3
      hdDenPhiM hresvPhi hc1042 hwbBA hwbBABC hdMax_lt hwb_lt hM_wb hjMin hs0_pos hs0_jMin
      hwinLen_ub hjMax_ub hu hm hb hw h16 hp ewinTiles dLogList hewin htLo_le htHi_lt hdLen hdGet
      rest ⟨true, Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart)),
        Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart)),
        Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
        s, st.dCur, st.dLogs, st.rCur⟩
      loFnNext hiFnNext nodesNext rfl hlo_next_w hhi_next_w hzero_next hbd_next
      (by dsimp only; rw [huEnd]; dsimp [stepS]; ring) hmEnd'_lt
      (hjMin_le.trans (Nat.add_le_add_left (Nat.le_add_right _ _) winBase))
      hs_pos (le_trans hs_le hprevS_le) hdLogs' hinv' hcor' hdCur'
      (by rw [nat_add_eq, nat_mul_eq]; dsimp [stepS]; rw [← add_assoc]; exact hchk_rest)
      hne_next hlast_next.1 hlast_next.2 hadj_next hnodes_next hrec_ok
    rcases hrec with ⟨loFnOut, hiFnOut, nodesOut, hloOut, hhiOut, hbdOut, hpresOut, hheadOut, hlastOut, hlenOut, hadjOut, hnodesOut⟩
    rw [← heq_aux] at hloOut hhiOut
    have hhead_same : nodesOut.head! = nodesIn.head! := by
      rw [hheadOut]; cases nodesIn with | nil => exact absurd rfl hne | cons _ _ => rfl
    refine ⟨loFnOut, hiFnOut, nodesOut, hloOut, hhiOut, hbdOut, fun m hm_lt hm_le => ?_,
      hhead_same, hlastOut, ?_, hadjOut, hnodesOut⟩
    · have hp1 := hpresOut m hm_lt (by dsimp only; rw [nat_add_eq, nat_mul_eq]; omega)
      dsimp [loFnNext, hiFnNext] at hp1; simpa [ite_eq_left hm_le] using hp1
    · rw [hlenOut, List.length_append]; simp [newNodes, List.map_cons, List.sum_cons]; ring

theorem buildRefZones1042_sound
    {loBound fuel M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC
      W resv winBase mBlk jMin jMax hiBound dMaxBatch b0 nMax winTileLo nTilesWin : ℕ}
    {zones : List (ℕ × ℕ)}
    (hfuel : 2 ^ 19 ≤ 2 ^ fuel)
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hc3 : c420fWd = Nat.mul 420 fWd) (hdDenPhiM : dDenPhiM = dDen.mul (phiQ.mul M0v))
    (hresvPhi : resvPhi = resv.mul phiQ) (hc1042 : c1042phi = Nat.mul 1042 phiQ)
    (hwbBA : wbBA = winBase.mul B_A) (hwbBABC : wbBABC = wbBA.add B_C)
    (hdMax_lt : dMaxBatch < 9409) (hwb_lt : winBase < 2 ^ 22) (hM_wb : M0v ≤ winBase)
    (hjMin : jMin = winBase + 8) (hjLt : jMin < jMax)
    (hchkZ : checkZonesValid jMin jMax zones = true)
    (hs0_jMin : 3 * firstZoneStride zones ≤ jMin)
    (hwinLen_ub : 3 * mBlk + 3 * firstZoneStride zones < 2 ^ 19)
    (hjMax_ub : jMax + 1 ≤ winBase + 3 * mBlk)
    {unit : ℕ × ℕ} (hu : Covers M0v 1 unit) {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (hb : b0 ≤ winTileLo) (hw : winTileLo + nTilesWin ≤ b0 + nMax) (h16 : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (ewinTiles dLogList : List ℕ)
    (hewin : ewinTiles = buildTileWords loWord (atIndex unit 256) winTileLo nTilesWin)
    (htLo_le : winTileLo ≤ (jMin - 3 * firstZoneStride zones) / 256)
    (htHi_lt : (jMax + 3 * firstZoneStride zones) / 256 < winTileLo + nTilesWin)
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d)
    (dCur : ℕ) (rCur : RegNat) (hinv : rCur.Inv c420FphiB (bLog - M0v))
    (hcor : Reg.Correct M0v W dCur rCur.toReg) (hdCur : dCur ≤ dMaxBatch)
    (hres_ok : (buildRefZones1042 loBound fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
      ewinTiles dLogList zones dCur (dLogList.drop (dCur + 1)) rCur).ok = true) :
    ∃ loFn hiDiffFn : ℕ → ℕ, ∃ nodes : List (ℕ × ℕ × ℕ),
      have res := buildRefZones1042 loBound fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
        ewinTiles dLogList zones dCur (dLogList.drop (dCur + 1)) rCur
      res.loW = word (2 ^ 81) mBlk loFn ∧
      res.hiDiffW = word (2 ^ 81) mBlk hiDiffFn ∧
      (∀ m < mBlk, loFn m < 2 ^ 72 ∧ hiDiffFn m ≤ 2 ^ 73) ∧
      2 ≤ nodes.length ∧
      (nodes.head!).1 = jMin ∧
      (nodes.head!).2.2 = firstZoneStride zones ∧
      (nodes.getLast!).1 = jMax ∧
      (∀ t, t + 1 < nodes.length →
        let nA := nodes.getD t (0, 0, 0)
        let nB := nodes.getD (t + 1) (0, 0, 0)
        nB.1 = nA.1 + 3 * nB.2.2 ∧ 0 < nB.2.2 ∧ nB.2.2 ≤ nA.2.2) ∧
      (∀ nd ∈ nodes, nd.2.1 < mBlk ∧
        ZoneNodeOk1042 loBound M0v bLog wd D q resv W winBase jMin jMax hiBound
          (fun j => fastEdge unit (atIndex (atIndex unit 256)) j) loFn hiDiffFn nd.1 nd.2.1 nd.2.2) := by
  cases zones with
  | nil => simp [checkZonesValid] at hchkZ
  | cons p0 rest =>
    rcases p0 with ⟨s0, n0⟩
    dsimp only [firstZoneStride] at hs0_jMin hwinLen_ub htLo_le htHi_lt hres_ok ⊢
    unfold checkZonesValid at hchkZ
    simp only [Bool.and_eq_true, Nat.blt_eq, nat_add_eq, nat_mul_eq] at hchkZ
    rcases hchkZ with ⟨⟨hs0_pos, hn0_pos⟩, hchk_rest⟩
    have hjEnd0_le : jMin + n0 * (3 * s0) ≤ jMax := checkZonesTail_j_mono rest _ s0 jMax hchk_rest
    let stepS0 := Nat.mul 3 s0
    let es0 := extractZoneEdges (Nat.sub (Nat.shiftLeft 1 288) 1) winTileLo ewinTiles (Nat.sub jMin stepS0) stepS0 (Nat.add n0 3)
    let st0 := buildRefTree1042 loBound 8 s0 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73)
      fuel 0 (Nat.add n0 1) es0 dCur (dLogList.drop (dCur + 1)) rCur
    unfold buildRefZones1042 at hres_ok ⊢
    obtain ⟨hst0_ok, heq_fast⟩ := fast_branch_ok rest stepS0 s0 n0 st0
      (buildRefZonesAux1042 loBound fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1) ewinTiles dLogList) hres_ok
    have hes0_sp := extractZoneEdges_spec hu hm b0 nMax winTileLo nTilesWin hb hw h16 hp ewinTiles hewin
      (jMin - stepS0) stepS0 (n0 + 3) (by omega) htLo_le
      (lt_of_le_of_lt (Nat.div_le_div_right (by
        have h1 : jMin - stepS0 + (n0 + 3 - 1) * stepS0 = jMin + n0 * stepS0 + stepS0 := by
          dsimp [stepS0]; rw [add_mul]; omega
        rw [h1]; exact Nat.add_le_add_right hjEnd0_le (3 * s0))) htHi_lt)
    have hwinLen0 : 8 + (n0 + 1) * (3 * s0) < 2 ^ 19 := by
      have h1 : 8 + (n0 + 1) * (3 * s0) = 8 + n0 * (3 * s0) + 3 * s0 := by ring
      omega
    have hn0_fuel : n0 + 1 ≤ 2 ^ fuel := by
      have : n0 + 1 ≤ (n0 + 1) * (3 * s0) := Nat.le_mul_of_pos_right _ (by omega); omega
    have hfit0 : 2 + n0 * s0 < mBlk := by
      have : winBase + (8 + n0 * (3 * s0)) = jMin + n0 * (3 * s0) := by rw [hjMin]; ring
      have : 8 + n0 * (3 * s0) = 3 * (2 + n0 * s0) + 2 := by ring
      omega
    have htree0 := buildRefTree1042_sound (loBound := loBound) hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hc3
      hdDenPhiM hresvPhi hc1042 hwbBA hwbBABC hdMax_lt hwb_lt hwinLen0 hM_wb (by rw [← hjMin]; exact hs0_jMin)
      unit (atIndex (atIndex unit 256)) es0 dLogList hes0_sp.1
      (fun i hi => (hes0_sp.2 i hi).trans (congrArg _ (by rw [← hjMin]; rfl)))
      hdLen hdGet fuel 0 (n0 + 1) es0 dCur (dLogList.drop (dCur + 1)) rCur hn0_fuel (by omega) (by simp) rfl hinv hcor hdCur hst0_ok
    rcases htree0 with ⟨loFn0, hiDiffFn0, hbd0, hst0_lo, hst0_hi, _, hdLogs0, hinv0, hcor0, hdCur0, hnodes0⟩
    let loEmb0 : ℕ → ℕ := fun m => if 2 ≤ m ∧ (m - 2) % s0 = 0 ∧ (m - 2) / s0 < n0 + 1 then loFn0 ((m - 2) / s0) else 0
    let hiEmb0 : ℕ → ℕ := fun m => if 2 ≤ m ∧ (m - 2) % s0 = 0 ∧ (m - 2) / s0 < n0 + 1 then hiDiffFn0 ((m - 2) / s0) else 0
    have hlo0_w : Nat.shiftLeft st0.loW 162 = word (2 ^ 81) mBlk loEmb0 := by
      rw [show (162 : ℕ) = Nat.mul 81 2 by decide, hst0_lo]
      exact word_shift_stride_embed 2 s0 (n0 + 1) mBlk hs0_pos (Nat.succ_pos n0) hfit0 loFn0 (fun t ht => (hbd0 t ht).2.2.2.1)
    have hhi0_w : Nat.shiftLeft st0.hiDiffW 162 = word (2 ^ 81) mBlk hiEmb0 := by
      rw [show (162 : ℕ) = Nat.mul 81 2 by decide, hst0_hi]
      exact word_shift_stride_embed 2 s0 (n0 + 1) mBlk hs0_pos (Nat.succ_pos n0) hfit0 hiDiffFn0 (fun t ht => (hbd0 t ht).2.2.2.2)
    have hzero0 : ∀ m, 2 + n0 * s0 < m → loEmb0 m = 0 ∧ hiEmb0 m = 0 := fun m hm_gt => by
      have hnot : ¬ (2 ≤ m ∧ (m - 2) % s0 = 0 ∧ (m - 2) / s0 < n0 + 1) := by
        intro ⟨h2, hmod, hdiv⟩
        have hmul : (m - 2) / s0 * s0 ≤ n0 * s0 := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hdiv)
        have hdiv_eq : m - 2 = (m - 2) / s0 * s0 := by
          have := Nat.div_add_mod (m - 2) s0; rw [hmod, add_zero, mul_comm] at this; exact this.symm
        omega
      dsimp only [loEmb0, hiEmb0]; rw [ite_eq_right hnot, ite_eq_right hnot]; exact ⟨rfl, rfl⟩
    have hbd0_w : ∀ m < mBlk, loEmb0 m < 2 ^ 72 ∧ hiEmb0 m ≤ 2 ^ 73 := fun m _ => by
      dsimp [loEmb0, hiEmb0]; split_ifs with hcond
      · exact ⟨(hbd0 _ hcond.2.2).1, Nat.le.intro (hbd0 _ hcond.2.2).2.2.1⟩
      · exact ⟨by positivity, by positivity⟩
    let nodes0 : List (ℕ × ℕ × ℕ) := (List.range (n0 + 1)).map fun t => (jMin + t * stepS0, 2 + t * s0, s0)
    have hnodes0_ne : nodes0 ≠ [] := by dsimp [nodes0]; simp
    have hlast0 : (nodes0.getLast!).1 = winBase + (8 + n0 * stepS0) ∧ (nodes0.getLast!).2.2 = s0 := by
      dsimp [nodes0]; rw [List.range_succ, List.map_append, List.map_singleton, List.getLast!_eq_getLast?_getD,
        List.getLast?_append_of_ne_nil _ (by simp)]; simp [hjMin, add_assoc]
    have hadj0 : ∀ t, t + 1 < nodes0.length →
        let nA := nodes0.getD t (0, 0, 0)
        let nB := nodes0.getD (t + 1) (0, 0, 0)
        nB.1 = nA.1 + 3 * nB.2.2 ∧ 0 < nB.2.2 ∧ nB.2.2 ≤ nA.2.2 := fun t ht => by
      have ht' : t + 1 < n0 + 1 := by simp [nodes0] at ht; exact Nat.add_lt_add_right ht 1
      have hgetA : nodes0.getD t (0, 0, 0) = (jMin + t * stepS0, 2 + t * s0, s0) := by
        simp [nodes0, List.getD_eq_getElem?_getD, show t < n0 + 1 by omega]
      have hgetB : nodes0.getD (t + 1) (0, 0, 0) = (jMin + (t + 1) * stepS0, 2 + (t + 1) * s0, s0) := by
        simp [nodes0, List.getD_eq_getElem?_getD, ht']
      dsimp only; rw [hgetA, hgetB]; exact ⟨by dsimp [stepS0]; ring, hs0_pos, le_rfl⟩
    have hnodes0_ok : ∀ nd ∈ nodes0, nd.2.1 ≤ 2 + n0 * s0 ∧ nd.2.1 < mBlk ∧
        ZoneNodeOk1042 loBound M0v bLog wd D q resv W winBase jMin jMax hiBound
          (fun j => fastEdge unit (atIndex (atIndex unit 256)) j) loEmb0 hiEmb0 nd.1 nd.2.1 nd.2.2 := by
      intro nd hnd
      rcases List.mem_map.mp hnd with ⟨t, ht_mem, rfl⟩
      have ht_lt : t < n0 + 1 := List.mem_range.mp ht_mem
      have hm_val : 2 + t * s0 ≤ 2 + n0 * s0 := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      have hlo_e : loEmb0 (2 + t * s0) = loFn0 t := by
        dsimp [loEmb0]; rw [ite_eq_left ⟨by omega, by simp, by simp [Nat.mul_div_cancel _ hs0_pos, ht_lt]⟩]
        simp [Nat.mul_div_cancel _ hs0_pos]
      have hhi_e : hiEmb0 (2 + t * s0) = hiDiffFn0 t := by
        dsimp [hiEmb0]; rw [ite_eq_left ⟨by omega, by simp, by simp [Nat.mul_div_cancel _ hs0_pos, ht_lt]⟩]
        simp [Nat.mul_div_cancel _ hs0_pos]
      have hndZ := hnodes0 t ht_lt; dsimp only at hndZ; rw [Nat.zero_add] at hndZ
      have hj_eq : jMin + t * stepS0 = winBase + (3 * (2 + t * s0) + 2) := by rw [hjMin]; dsimp [stepS0]; ring
      have hj_eq0 : jMin + t * stepS0 = winBase + 8 + t * (3 * s0) := by rw [hjMin]; rfl
      have hu_eq0 : 8 + t * (3 * s0) = 3 * (2 + t * s0) + 2 := by ring
      refine ⟨hm_val, hm_val.trans_lt hfit0, ?_⟩
      unfold ZoneNodeOk1042; refine ⟨hj_eq, ?_⟩; rw [hj_eq0, hlo_e, hhi_e, ← hu_eq0]; exact hndZ
    have hrec_ok : (buildRefZonesAux1042 loBound fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
        ewinTiles dLogList rest
        ⟨true, Nat.shiftLeft st0.loW 162, Nat.shiftLeft st0.hiDiffW 162,
          Nat.add 8 (Nat.mul n0 stepS0), Nat.add 2 (Nat.mul n0 s0),
          s0, st0.dCur, st0.dLogs, st0.rCur⟩).ok = true := by rw [← heq_fast]; exact hres_ok
    have haux := buildRefZonesAux1042_sound hfuel hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hc3
      hdDenPhiM hresvPhi hc1042 hwbBA hwbBABC hdMax_lt hwb_lt hM_wb hjMin hs0_pos hs0_jMin
      hwinLen_ub hjMax_ub hu hm hb hw h16 hp ewinTiles dLogList hewin htLo_le htHi_lt hdLen hdGet
      rest ⟨true, Nat.shiftLeft st0.loW 162, Nat.shiftLeft st0.hiDiffW 162,
        Nat.add 8 (Nat.mul n0 stepS0), Nat.add 2 (Nat.mul n0 s0),
        s0, st0.dCur, st0.dLogs, st0.rCur⟩
      loEmb0 hiEmb0 nodes0 rfl hlo0_w hhi0_w hzero0 hbd0_w
      (by dsimp [stepS0]; ring) hfit0 (hjMin ▸ Nat.add_le_add_left (Nat.le_add_right 8 _) winBase) hs0_pos le_rfl
      hdLogs0 hinv0 hcor0 hdCur0
      (by rw [nat_add_eq, nat_mul_eq]; dsimp [stepS0]; rw [← add_assoc, ← hjMin]; exact hchk_rest)
      hnodes0_ne hlast0.1 hlast0.2 hadj0 hnodes0_ok hrec_ok
    rcases haux with ⟨loFnOut, hiFnOut, nodesOut, hloOut, hhiOut, hbdOut, _, hheadOut, hlastOut, hlenOut, hadjOut, hnodesOut⟩
    rw [← heq_fast] at hloOut hhiOut
    have hhead0 : (nodes0.head!).1 = jMin ∧ (nodes0.head!).2.2 = s0 := by
      dsimp [nodes0]; rw [List.range_succ_eq_map]; simp
    have hlen_ge2 : 2 ≤ nodesOut.length := by
      have h0 : nodes0.length = n0 + 1 := by simp [nodes0]
      omega
    exact ⟨loFnOut, hiFnOut, nodesOut, hloOut, hhiOut, hbdOut, hlen_ge2, by rw [hheadOut, hhead0.1],
      by rw [hheadOut, hhead0.2], hlastOut, hadjOut, hnodesOut⟩

end Conjectures.Goldbach.BmorPsiPerQSmall
end
