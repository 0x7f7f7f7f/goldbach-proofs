import Conjectures.GaussianBeal.FourthSum.Common

/-! Dyadic fourth-root orbits with valuation two.
Adapted from the even valuation argument in CubeLargePair.PairX. -/


noncomputable section
namespace FourthSumHeight
open GaussCross (cross_two cross_three cross_away two w2 j2 f2 r2)
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma orbitFour {p : Nat.Primes} (hp : p.val = 2)
    {w i r : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    (h1mr4 : JExact (r ^ 4 - 1) 2 (2 - 3 / 2)) :
    orbitPN (p := p) w i r (4 * (0.051875 * 4 - 0.45)) := by
  have hr4_unit : JExact (r ^ 4) 0 0 := by
    have h := JExact.one.add_of_lt h1mr4.bound (by norm_num : (0 : ℝ) < 2)
    rw [add_sub_cancel] at h
    exact h.mono (by norm_num)
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have h4val : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 2 := by
    simpa [hp] using (OrderTriple.four_val (p := p.val))
  have h1i : VExact p.val (1 + i) (1 / 2) := OrderTriple.val_one_i hi h2val
  have h1ni : VExact p.val (1 - i) (1 / 2) := by
    have := OrderTriple.val_one_i (i := -i) (by rw [neg_sq]; exact hi) h2val
    simpa [sub_eq_add_neg] using this
  have hall_half : ∀ s : PadicAlgCl p.val, s ^ 4 = r ^ 4 → VExact p.val (1 - s) (1 / 2) := by
    intro s hs4
    have hprod : VExact p.val ((1 - s) * (1 + s) * (1 - i * s) * (1 + i * s)) (2) := by
      have heq : (1 - s) * (1 + s) * (1 - i * s) * (1 + i * s) = -(r ^ 4 - 1) := by
        rw [← hs4]; linear_combination -(1 - s ^ 2) * s ^ 2 * hi
      rw [heq]; exact h1mr4.val.neg
    have hne0 : 1 - s ≠ 0 := fun e => hprod.ne (by simp [e])
    obtain ⟨v, hv⟩ := VExact.exists (p := p.val) hne0
    by_cases hlt_half : v < 1 / 2
    case neg =>
      have hge : 1 / 2 ≤ v := le_of_not_gt hlt_half
      have hb1 : VBound p.val (1 - s) (1 / 2) := hv.bound.mono hge
      have hb2 : VBound p.val (1 + s) (1 / 2) := by
        rw [show 1 + s = 2 - (1 - s) by ring]
        exact (h2val.bound.mono (by norm_num)).sub hb1
      have hb3 : VBound p.val (1 - i * s) (1 / 2) := by
        rw [show 1 - i * s = (1 - i) + i * (1 - s) by ring]
        exact h1ni.bound.add (by simpa using (OrderTriple.i_val hi).bound.mul hb1)
      have hb4 : VBound p.val (1 + i * s) (1 / 2) := by
        rw [show 1 + i * s = (1 + i) - i * (1 - s) by ring]
        exact h1i.bound.sub (by simpa using (OrderTriple.i_val hi).bound.mul hb1)
      have htot := (((hv.bound.mul hb2).mul hb3).mul hb4)
      have hle := hprod.bound_iff.mp htot
      rwa [show v = 1 / 2 by linarith] at hv
    have hv2 : VExact p.val (1 + s) v := by
      rw [show 1 + s = -(1 - s) + 2 by ring]
      exact hv.neg.add_of_lt h2val.bound (by linarith)
    have hv3 : VExact p.val (1 - i * s) v := by
      have h3 : VExact p.val (i * (1 - s)) v := by simpa using (OrderTriple.i_val hi).mul hv
      rw [show 1 - i * s = i * (1 - s) + (1 - i) by ring]
      exact h3.add_of_lt h1ni.bound hlt_half
    have hv4 : VExact p.val (1 + i * s) v := by
      have h4 : VExact p.val (-(i * (1 - s))) v := by simpa using ((OrderTriple.i_val hi).mul hv).neg
      rw [show 1 + i * s = -(i * (1 - s)) + (1 + i) by ring]
      exact h4.add_of_lt h1i.bound hlt_half
    have hsum := (((hv.mul hv2).mul hv3).mul hv4).unique hprod
    rwa [show v = 1 / 2 by linarith] at hv
  have hrJ : JExact r 0 (-2) := by
    have := (show JExact (r ^ 4) 0 (0 - 0) by simpa using hr4_unit).of_pow h4val
    simpa using this
  have hpt : ∀ s : PadicAlgCl p.val, s ^ 4 = r ^ 4 → JExact s 0 (-2) →
      LocalPN p w (i * (1 + s)) (1 - s) (1 / 6 - 17 / 44) := by
    intro s hs4 hsJ
    have h1ms := hall_half s hs4
    have h1ps : VExact p.val (1 + s) (1 / 2) := by
      simpa [sub_neg_eq_add] using hall_half (-s) (by rw [neg_pow, show (-1 : PadicAlgCl p.val) ^ 4 = 1 by norm_num, one_mul, hs4])
    have hia : VExact p.val (i * (1 + s)) (1 / 2) := by
      simpa using (OrderTriple.i_val hi).mul h1ps
    refine localPN_given hia h1ms (r := -17 / 44) ?_ (by norm_num)
    intro z hz
    have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
    have h2s : JExact (2 * s) 1 (-1) := by
      have h := h2J.mul hsJ
      rw [add_zero] at h
      exact h.mono (le_min (by norm_num) (by norm_num))
    have h1msJ : JExact (1 - s) (1 / 2) (-2) :=
      ((JExact.one.bound.mono le_rfl (by norm_num)).sub hsJ.bound).exact h1ms
    have hq : JExact (2 * s / (1 - s)) (1 / 2) (-2) := by
      have h := h2s.div h1msJ
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
      exact h.mono (le_min (by norm_num) (by norm_num))
    have h1q : JExact (1 + 2 * s / (1 - s)) 0 (-2) :=
      (JExact.one.add_of_lt hq.bound (by norm_num)).mono (by norm_num)
    have hiJ : JExact i 0 (-1) := by
      simpa using OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
    have hzu : JExact (z ^ 3) 0 (-2) := by
      rw [hz, show i * (1 + s) / (1 - s) = i * (1 + 2 * s / (1 - s)) by
        field_simp [h1ms.ne]; ring]
      simpa using (hiJ.mul h1q).mono (by norm_num)
    have hnet := cross_two hw hp hzu (by norm_num)
    convert hnet using 1; norm_num [GaussCross.two,GaussCross.w2,GaussCross.r2,GaussCross.j2,GaussCross.f2]
  have hiJ : JExact i 0 (-1) := by
    simpa using OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
  have hirJ : JExact (i * r) 0 (-2) := by
    simpa using (hiJ.mul hrJ).mono (by norm_num)
  refine ⟨1 / 6 - 17 / 44, 1 / 6 - 17 / 44, 1 / 6 - 17 / 44, 1 / 6 - 17 / 44,
    hpt r rfl hrJ,
    hpt (i * r) (by calc (i * r) ^ 4 = (i ^ 2) ^ 2 * r ^ 4 := by ring
                         _ = r ^ 4 := by rw [hi]; ring) hirJ,
    hpt (-r) (by rw [neg_pow]; norm_num) hrJ.neg,
    hpt (-(i * r)) (by calc (-(i * r)) ^ 4 = (i ^ 2) ^ 2 * r ^ 4 := by ring
                            _ = r ^ 4 := by rw [hi]; ring) hirJ.neg,
    ?_⟩
  norm_num

end FourthSumHeight
end
