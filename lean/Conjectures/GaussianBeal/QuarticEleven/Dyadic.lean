import Conjectures.GaussianBeal.QuarticEleven.Contact

-- The short chart at two follows rtchou67's QuarticSevenHigh.DEven.
-- At exponent eleven the first contact is 15/4, with derivative order 5/4.
noncomputable section

namespace G347D
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open PairN

open GaussDSharp (pair_split Estimate)

open OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal.Jets

private lemma bid15 {p : Nat.Primes} :
    Bid p (Shape.hex.weightLog true) (15/4) (5/4) 0.62256 := by
  refine Neighbours.Bid.of_income (w:=5/2*(3933/10000)) (by norm_num) ?_
  change 11/9*0.62256 ≤ income (fee true) (5/2*(3933/10000)) (15/4) (5/4)
  rw [show (15:ℝ)/4=5/2*(3/2) by norm_num,show (5:ℝ)/4=5/2*(1/2) by norm_num,
      income_scale _ _ _ _ _ (by norm_num)]
  linarith only [Neighbours.baseS3]

section
open OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Spectral

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma chart11 {p : ℕ} [Fact p.Prime] {w z : PadicAlgCl p}
    (hw : hex.Root w) (hp : p = 2) {c d : ℝ} (hd : 0 ≤ d) (hdc : d+1 ≤ c)
    (hz : JBound (z ^ 3 - 1) c d) :
    Chart w z (hex.weightLog true) c d 0 := by
  have h3 : p ≠ 3 := by omega
  have hu := VExact.one.add_of_lt hz.val (by linarith)
  rw [add_sub_cancel] at hu
  have huv : VExact p z 0 := by simpa using hu.of_pow (by decide)
  obtain ⟨x,F,M,h,hnear⟩ := Neighbours.near_short hw h3 huv hz.val
  have hwild : hex.wild p = 0 := by simp [wild,n,h3]
  have ht : hex.vd p < d+1 - hex.wild p := by
    rw [hwild,show hex.vd p = 0 by simp [vd,wild,n,h3]]
    linarith
  have hpow : JBound (z^hex.n - x^hex.n) (d+1) (d+1-1) := by
    rw [h.pow]
    change JBound (z^3-1) (d+1) (d+1-1)
    exact hz.mono hdc (by linarith)
  have hx := hpow.peel (exact_target h.pow) (hex.val_n p) (hex.wild_le p)
    (hnear.mono (by rw [hwild]; linarith)) (by rw [hwild]; linarith)
  have hme : VExact p M 0 := by simpa [vf,vd,wild,n,h3] using h.content.jet.val
  have he := h.pivot_err hw hx
  have hpiv := hme.add_of_lt he.val (by rw [hwild]; linarith)
  rw [add_sub_cancel] at hpiv
  have hcross : VBound p (F.cross (hex.row w z)) c := by
    apply hme.cancel_left
    rw [zero_add,h.cross_eq]
    exact (hw.val_det.bound.mul hnear).mono (by simp [vd,wild,n,h3])
  have hs := h.slope hw hx ht
  have hval : VBound p (F.slope (hex.row w z)) c := by
    rw [Flag.slope]
    simpa using hcross.div hpiv
  rw [← h.penalty]
  apply Neighbours.chart huv le_rfl (by linarith) hpiv
  exact (hs.tighten hval).mono le_rfl (by simp [depth,vf,vd,wild,n,h3])
end

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_D_two_c11 {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m : ℕ} (hmn : m = 11 ∨ 22 ≤ m)
    {D : ℝ} (hD : 1 ≤ D) (hDu : D ≤ 3/2)
    (hx : JExact (x ^ 2) 0 (-1))
    (hy : JExact (y ^ 2) ((m:ℝ) / 2) ((m:ℝ) / 2 - D)) :
    LocalPN p w (x + y) (x - y) (0.07286 * (m:ℝ) - 0.18) := by
  have hm : 5 ≤ m := by omega
  have hmR : (5:ℝ) ≤ m := by exact_mod_cast hm
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y ((m:ℝ) / 4) := by
    have h := hy.val.of_pow (by decide : 2 ≠ 0)
    rwa [Nat.cast_ofNat, div_div, show (2:ℝ)*2 = 4 by norm_num] at h
  have ha : VExact p.val (x + y) 0 := hvx.add_of_lt hvy.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound (by linarith)
  have hr2 : JExact ((y / x)^2) ((m:ℝ) / 2) ((m:ℝ) / 2 - D) := by
    rw [div_pow]
    have h := hy.div_loss (hx.mono (show (0:ℝ)-D ≤ -1 by linarith))
    rwa [sub_zero] at h
  have hr : JExact (y / x) ((m:ℝ) / 4) ((m:ℝ) / 4 - D - 1) := by
    have h := hr2.of_pow (show VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
    rwa [Nat.cast_ofNat, div_div, show (2:ℝ)*2 = 4 by norm_num] at h
  have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
  have h2r : JExact (2 * (y / x)) ((m:ℝ) / 4 + 1) ((m:ℝ) / 4 - D) := by
    have h := h2J.mul hr
    rw [show (1:ℝ) + (m:ℝ)/4 = (m:ℝ)/4 + 1 by ring] at h
    exact h.mono (le_min (by linarith) (by linarith))
  have hden : JExact (1 - y / x) 0 (min 0 ((m:ℝ)/4 - D - 1)) :=
    JExact.one.sub_of_lt hr.bound (by linarith)
  have hfrac : JExact (2 * (y / x) / (1 - y / x)) ((m:ℝ)/4 + 1) ((m:ℝ)/4 - D) := by
    have h := h2r.div hden
    simp only [sub_zero, neg_zero, zero_add] at h
    have hmin : -D - 1 ≤ min 0 ((m:ℝ)/4 - D - 1) :=
      le_min (by linarith) (by linarith)
    exact h.mono (le_min (by linarith) le_rfl)
  apply localPN_zeros ha hb
  intro z hz

  have he : z ^ 3 - 1 = 2 * (y / x) / (1 - y / x) := by
    rw [hz]
    have h1ne : 1 - y / x ≠ 0 := hden.val.ne
    field_simp [hb.ne, hvx.ne, h1ne]; ring
  rcases hmn with hm11|hm22
  · have h11 : (m:ℝ) = 11 := by exact_mod_cast hm11
    have hzb : JBound (z ^ 3 - 1) (15/4) (5/4) := by
      rw [he]
      exact hfrac.bound.mono (by linarith) (by linarith)
    have hc := chart11 hw hp (by norm_num) (by norm_num) hzb
    exact hc.net (by norm_num) (by norm_num) bid15 (by linarith)
  · have h22 : (22:ℝ) ≤ m := by exact_mod_cast hm22
    let t := (m:ℝ)/4 + 1
    have hzb : JBound (z ^ 3 - 1) t (t - 5/2) := by
      rw [he]
      exact hfrac.bound.mono le_rfl (by dsimp [t]; linarith)
    have ht : 25/4 ≤ t := by dsimp [t]; linarith
    have hc := chart11 hw hp (by linarith) (by linarith) hzb
    exact hc.net (by linarith) (by linarith) (bid_short_large ht)
      (by dsimp [t]; linarith)

end G347D
end
