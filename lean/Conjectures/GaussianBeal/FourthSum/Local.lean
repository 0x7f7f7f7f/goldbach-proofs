import Conjectures.GaussianBeal.FourthSum.Common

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
lemma localPN_X_unit {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    (hx : JExact (x ^ 4) 0 0) (hy : JExact (y ^ 4) 0 0) (ht : VExact p.val (x ^ 4 - y ^ 4) 0) :
    LocalPN p w (i * (x + y)) (x - y) (if p.val = 3 then -9 / 110 else 0) := by
  have hu := OrderTriple.fourth_unit hx hp2
  have hv := OrderTriple.fourth_unit hy hp2
  have hu2 : JExact (x ^ 2) 0 0 := by rw [sq]; simpa using hu.mul hu
  have hv2 : JExact (y ^ 2) 0 0 := by rw [sq]; simpa using hv.mul hv
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul] at ht
  obtain ⟨ha, hb⟩ := OrderTriple.unit_add_sub hu2 hv2 ht
  obtain ⟨hc, hd⟩ := OrderTriple.unit_add_sub hu hv hb.val
  have he : JExact (i * x) 0 0 := by simpa using (OrderTriple.i_jet hi hp2).mul hu
  have hf : VExact p.val ((i * x) ^ 2 - y ^ 2) 0 := by
    rw [mul_pow, hi, neg_one_mul, ← neg_add']; exact ha.val.neg
  have hg := (OrderTriple.unit_add_sub he hv hf).1
  apply localPN_zeros (by simpa using (OrderTriple.i_val hi).mul hc.val) hd.val
  intro z hz
  have hzu : JExact (z ^ 3) 0 0 := by
    rw [hz]; simpa using ((OrderTriple.i_jet hi hp2).mul hc).div hd
  by_cases hp3 : p.val = 3
  · simp only [hp3, ↓reduceIte]
    have h1 : VExact p.val (z ^ 3 - 1) 0 := by
      rw [hz, show i * (x + y) / (x - y) - 1 = (1 + i) * (i * x + y) / (x - y) by
        field_simp [hd.val.ne]; linear_combination -x * hi]
      simpa using ((OrderTriple.val_one_i hi (OrderTriple.two_unit hp2)).mul hg.val).div hd.val
    exact cross_three hw hp3 hzu h1
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_X_off_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {m : ℕ} (hm : 4 ≤ m) (hx : JExact (x ^ 4) 0 0) (hy : JExact (y ^ 4) m ((m : ℝ) - 1)) :
    LocalPN p w (i * (x + y)) (x - y) (if p.val = 3 then -9 / 110 else 0) := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy := hy.val.of_pow (by decide)
  have hpos : (0 : ℝ) < (m : ℝ) / ((4 : ℕ) : ℝ) := by norm_num; linarith
  have ha : VExact p.val (i * (x + y)) 0 := by
    simpa using (OrderTriple.i_val hi).mul (hvx.add_of_lt hvy.bound hpos)
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound hpos
  have hr4 : JExact ((y / x) ^ 4) m ((m : ℝ) - 1) := by
    rw [div_pow]
    simpa only [sub_zero] using hy.div_loss (hx.mono (by norm_num))
  have hr : JExact (y / x) ((m : ℝ) / 4) ((m : ℝ) / 4 - 1) := by
    have h4 : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 0 := by
      simpa [hp2] using (OrderTriple.four_val (p := p.val))
    simpa using hr4.of_pow h4
  have hr0 : JExact (y / x) ((m : ℝ) / 4) 0 := hr.mono (by linarith)
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 = i * (1 + y / x) / (1 - y / x) := by
    rw [hz]; field_simp [hvx.ne]
  have hzu : JExact (z ^ 3) 0 0 := by
    have h := OrderTriple.unit_quotient (r := y / x) (t := (m : ℝ) / 4) (d := 0) (v := 0) (L := 0)
      (by linarith) le_rfl hr0 (OrderTriple.two_unit hp2)
      (by simpa using OrderTriple.i_jet hi hp2) le_rfl (by norm_num) hzeq
    simpa using h
  by_cases hp3 : p.val = 3
  · simp only [hp3, ↓reduceIte]
    have h1 : VExact p.val (z ^ 3 - 1) 0 := by
      rw [hzeq, show i * (1 + y / x) / (1 - y / x) - 1 =
          ((i - 1) + (i + 1) * (y / x)) / (1 - y / x) by
        have h1ne : 1 - y / x ≠ 0 := (VExact.one.sub_of_lt hr.val.bound (by linarith)).ne
        field_simp [h1ne]; ring]
      have hi1 : VExact p.val (i - 1) 0 := by
        have := OrderTriple.val_one_i (i := -i) (by rw [neg_sq]; exact hi) (OrderTriple.two_unit hp2)
        have hneg := this.neg
        rw [show -(1 + -i) = i - 1 by ring] at hneg
        simpa using hneg
      have hnum : VExact p.val ((i - 1) + (i + 1) * (y / x)) 0 := by
        have hbd : VBound p.val ((i + 1) * (y / x)) ((m : ℝ) / 4) := by
          have hb1 : VBound p.val (i + 1) 0 :=
            (OrderTriple.i_val hi).bound.add VExact.one.bound
          simpa using hb1.mul hr.val.bound
        exact hi1.add_of_lt hbd (by linarith)
      simpa using hnum.div (VExact.one.sub_of_lt hr.val.bound (by linarith))
    exact cross_three hw hp3 hzu h1
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_X_off_odd_swap {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {m : ℕ} (hm : 4 ≤ m) (hx : JExact (x ^ 4) m ((m : ℝ) - 1)) (hy : JExact (y ^ 4) 0 0) :
    LocalPN p w (i * (x + y)) (x - y) (if p.val = 3 then -9 / 110 else 0) := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hvx := hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have hpos : (0 : ℝ) < (m : ℝ) / ((4 : ℕ) : ℝ) := by norm_num; linarith
  have ha : VExact p.val (i * (x + y)) 0 := by
    rw [add_comm]
    simpa using (OrderTriple.i_val hi).mul (hvy.add_of_lt hvx.bound hpos)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]
    exact (hvy.sub_of_lt hvx.bound hpos).neg
  have hr4 : JExact ((x / y) ^ 4) m ((m : ℝ) - 1) := by
    rw [div_pow]
    simpa only [sub_zero] using hx.div_loss (hy.mono (by norm_num))
  have hr : JExact (x / y) ((m : ℝ) / 4) 0 := by
    have h4 : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 0 := by
      simpa [hp2] using (OrderTriple.four_val (p := p.val))
    exact (by simpa using hr4.of_pow h4 : JExact (x / y) ((m : ℝ) / 4) ((m : ℝ) / 4 - 1)).mono
      (by linarith)
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 = (-i) * (1 + x / y) / (1 - x / y) := by
    have h1ne : 1 - x / y ≠ 0 := (VExact.one.sub_of_lt hr.val.bound (by linarith)).ne
    rw [hz, eq_div_iff h1ne, div_mul_eq_mul_div, div_eq_iff hb.ne]
    field_simp [hvy.ne]; ring
  have hzu : JExact (z ^ 3) 0 0 := by
    have h := OrderTriple.unit_quotient (i := -i) (r := x / y) (t := (m : ℝ) / 4) (d := 0) (v := 0) (L := 0)
      (by linarith) le_rfl hr (OrderTriple.two_unit hp2)
      (by simpa using (OrderTriple.i_jet hi hp2).neg) le_rfl (by norm_num) hzeq
    simpa using h
  by_cases hp3 : p.val = 3
  · simp only [hp3, ↓reduceIte]
    have h1 : VExact p.val (z ^ 3 - 1) 0 := by
      rw [hzeq, show (-i) * (1 + x / y) / (1 - x / y) - 1 =
          ((-i - 1) + (1 - i) * (x / y)) / (1 - x / y) by
        have h1ne : 1 - x / y ≠ 0 := (VExact.one.sub_of_lt hr.val.bound (by linarith)).ne
        field_simp [h1ne]; ring]
      have hi1 : VExact p.val (-i - 1) 0 := by
        have := (OrderTriple.val_one_i hi (OrderTriple.two_unit hp2)).neg
        rw [show -(1 + i) = -i - 1 by ring] at this
        simpa using this
      have hnum : VExact p.val ((-i - 1) + (1 - i) * (x / y)) 0 := by
        have hbd : VBound p.val ((1 - i) * (x / y)) ((m : ℝ) / 4) := by
          have hb1 : VBound p.val (1 - i) 0 :=
            VExact.one.bound.sub (OrderTriple.i_val hi).bound
          simpa using hb1.mul hr.val.bound
        exact hi1.add_of_lt hbd (by linarith)
      simpa using hnum.div (VExact.one.sub_of_lt hr.val.bound (by linarith))
    exact cross_three hw hp3 hzu h1
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma orbitPN_on_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w i r : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {k : ℕ} (hk : 4 ≤ k) (hr4 : JExact (r ^ 4 - 1) (k : ℕ) (((k : ℕ) : ℝ) - 1)) :
    orbitPN (p := p) w i r
      (0.415 * k - (if p.val = 3 then 18 / 55 else 0)) := by
  have hm3 : 3 ≤ k := by omega
  have hk5 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hmR : (3 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hm3
  have h2u : VExact p.val (2 : PadicAlgCl p.val) 0 := OrderTriple.two_unit hp2
  have hchosen : ∀ {r' : PadicAlgCl p.val},
      JExact (r' - 1) (k : ℕ) (((k : ℕ) : ℝ) - 1) →
      JExact (r' + 1) 0 (0 - 1) →
      orbitPN (p := p) w i r' (0.415 * k - (if p.val = 3 then 18 / 55 else 0)) := by
    intro r' hr1 hr2
    have h1m : JExact (1 - r') (k : ℕ) (((k : ℕ) : ℝ) - 1) := by
      rw [← neg_sub]; exact hr1.neg
    have h1p : JExact (1 + r') 0 (0 - 1) := add_comm r' 1 ▸ hr2
    have hfar : ∀ {s : PadicAlgCl p.val} {a b : ℝ},
        JExact (1 + s) a (a - 1) → JExact (1 - s) b (b - 1) →
        min a b = 0 → 3 ≤ |a - b| →
        LocalPN p w (i * (1 + s)) (1 - s) (if p.val = 3 then -9 / 110 else 0) := by
      intro s a b ha hb hmin hab
      have hi' : JExact i 0 (0 - 1) := OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
      have hia : JExact (i * (1 + s)) a (a - 1) := by simpa only [zero_add] using hi'.mul_loss ha
      refine localPN_given hia.val hb.val (r := if p.val = 3 then -9 / 110 else 0) ?_ (by simp [hmin])
      intro z hz
      have hzu : JExact (z ^ 3) (a - b) (a - b - 1) := by rw [hz]; exact hia.div_loss hb
      by_cases hp3 : p.val = 3
      · simp only [hp3, ↓reduceIte]
        exact cross_away hw hp3 hzu hab
      · simp only [hp3, ↓reduceIte]
        have h := net_off_pn (p := p) (m := a - b) (D := 1) (d := 0) hw hzu
          (fun h => (hp3 h).elim)
          (by simp [Shape.vd, Shape.wild, Shape.n, hp3])
          (by simp [Shape.vd, Shape.wild, Shape.n, hp3]; linarith)
        simpa using h
    have hfar0 := hfar h1p h1m (min_eq_left (by linarith))
      (le_trans (by linarith) (neg_le_abs _))
    have hfar2 : LocalPN p w (i * (1 + -r')) (1 - -r') (if p.val = 3 then -9 / 110 else 0) :=
      hfar (s := -r') (a := (k : ℕ)) (b := 0)
        (by rw [← sub_eq_add_neg]; exact h1m) (by rw [sub_neg_eq_add]; exact h1p)
        (min_eq_right (by linarith)) (le_trans (by linarith) (le_abs_self _))
    obtain ⟨haT, hbT, hcT⟩ := OrderTriple.chart_X hi true h2u (by linarith) (by linarith) hr1
    obtain ⟨haF, hbF, hcF⟩ := OrderTriple.chart_X hi false h2u (by linarith) (by linarith) hr1
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg, zero_div] at haT hbT hcT haF hbF hcF
    by_cases hp3 : p.val = 3
    · simp only [hp3, ↓reduceIte]
      have hL3 : Neighbours.Lease3 (Neighbours.Bid p) k
          (0.415 * k - 0.1) := by
        rcases (show k = 4 ∨ 5 ≤ k by omega) with h4|h5
        · subst k
          rw [Nat.cast_ofNat]
          exact Neighbours.tri_four (by norm_num)
        · have hkR : (5 : ℝ) ≤ k := by exact_mod_cast h5
          exact Neighbours.tri_five hkR (by linarith)
      obtain ⟨aS, aL, hbS, hbL, hsum⟩ := hL3
      have hloc3 : LocalPN p w (i * (1 + -(i * r'))) (1 - -(i * r')) (aS + 1 / 2) := by
        apply localPN_zeros haT hbT
        intro z hz
        have hch := Neighbours.chart_three hw hp3 (b := true) (by rwa [hz]) hmR
        rw [show OrderTriple.contact3 true (k : ℕ) = (k : ℕ) - 3 / 2 by
              norm_num [OrderTriple.contact3, OrderTriple.extra]; ring,
            show OrderTriple.extra true = 1 / 2 by rfl] at hch
        exact hch.net (by linarith) (by linarith) hbS le_rfl
      have hloc1 : LocalPN p w (i * (1 + i * r')) (1 - i * r') aL := by
        apply localPN_zeros haF hbF
        intro z hz
        have hzb : JBound (z ^ 3 - Shape.ε false) (k : ℕ) ((k : ℕ) - 1) := by
          rw [hz, Shape.ε]; simpa only [Bool.false_eq_true, ↓reduceIte] using hcF
        have hch := Neighbours.chart_three hw hp3 (b := false) hzb hmR
        rw [show OrderTriple.contact3 false (k : ℕ) = (k : ℕ) - 1 / 2 by
              simp [OrderTriple.contact3, OrderTriple.extra],
            show OrderTriple.extra false = 0 by rfl] at hch
        exact hch.net (by linarith) (by linarith) hbL (by linarith)
      refine ⟨-9 / 110, aL, -9 / 110, aS + 1 / 2, by simpa [hp3] using hfar0, hloc1,
        by simpa [hp3] using hfar2, hloc3, ?_⟩
      linarith
    · simp only [hp3, ↓reduceIte]
      have hL : Neighbours.Lease (Neighbours.Bid p) k (0.415 * k) := by
        rcases (show k = 4 ∨ 5 ≤ k by omega) with h4|h5
        · subst k
          rw [Nat.cast_ofNat]
          exact Neighbours.lease_four (by norm_num)
        · have hkR : (5 : ℝ) ≤ k := by exact_mod_cast h5
          exact Neighbours.lease_five hkR (by linarith)
      obtain ⟨aS, aL, hbS, hbL, hsum⟩ := hL
      have hloc3 : LocalPN p w (i * (1 + -(i * r'))) (1 - -(i * r')) aS := by
        apply localPN_zeros haT hbT
        intro z hz
        have hch := Neighbours.chart_ordinary hw hp3 (b := true) (by rwa [hz]) (by linarith)
        exact hch.net (by linarith) (by linarith) hbS (by linarith)
      have hloc1 : LocalPN p w (i * (1 + i * r')) (1 - i * r') aL := by
        apply localPN_zeros haF hbF
        intro z hz
        have hch := Neighbours.chart_ordinary hw hp3 (b := false)
          (by simpa [Shape.ε] using (by rwa [hz] : JBound (z ^ 3 - (-1)) _ _)) (by linarith)
        exact hch.net (by linarith) (by linarith) hbL (by linarith)
      refine ⟨0, aL, 0, aS, by simpa [hp3] using hfar0, hloc1, by simpa [hp3] using hfar2, hloc3, ?_⟩
      linarith
  have hsq : ∀ {r' : PadicAlgCl p.val},
      JExact (r' ^ 2 - 1) (k : ℕ) (((k : ℕ) : ℝ) - 1) →
      orbitPN (p := p) w i r' (0.415 * k - (if p.val = 3 then 18 / 55 else 0)) := by
    intro r' hr2
    rcases hr2.peel_sq_one h2u (by linarith) (by linarith) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hchosen (by simpa using ha) (by simpa using hb)
    · apply orbitPN_neg
      exact hchosen (by rw [show -r' - 1 = -(r' + 1) by ring]; simpa using ha.neg)
        (by rw [show -r' + 1 = -(r' - 1) by ring]; simpa using hb.neg)
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul] at hr4
  rcases hr4.peel_sq_one h2u (by linarith) (by linarith) with ⟨ha, _⟩ | ⟨ha, _⟩
  · exact hsq (by simpa using ha)
  · apply orbitPN_i hi
    apply hsq
    rw [mul_pow, hi, neg_one_mul, show -r ^ 2 - 1 = -(r ^ 2 + 1) by ring]
    simpa using ha.neg

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_X_two_b {p : Nat.Primes} (hp : p.val = 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {j k : ℕ} (hk : 4 ≤ k) (hx : JExact (x ^ 4) 0 0)
    (hy : JExact (y ^ 4) ((k : ℕ) / 2 : ℝ) ((k : ℕ) / 2 - (if Even j then (1 : ℝ) else 3 / 2))) :
    LocalPN p w (i * (x + y)) (x - y) (-(17 / 44)) := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have h4val : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 2 := by
    simpa [hp] using (OrderTriple.four_val (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y ((k : ℝ) / 8) := by
    have h := hy.val.of_pow (by decide : 4 ≠ 0)
    rwa [Nat.cast_ofNat, div_div, show (2 : ℝ) * 4 = 8 by norm_num] at h
  have hpos : (0 : ℝ) < (k : ℝ) / 8 := by linarith
  have ha : VExact p.val (i * (x + y)) 0 := by
    have h := (OrderTriple.i_val hi).mul (hvx.add_of_lt hvy.bound hpos)
    rwa [zero_add] at h
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound hpos
  let D : ℝ := if Even j then 1 else 3 / 2
  have hD_le : D ≤ 3 / 2 := by dsimp [D]; split <;> norm_num
  have hD_ge : 1 ≤ D := by dsimp [D]; split <;> norm_num
  have hr4 : JExact ((y / x) ^ 4) ((k : ℝ) / 2) ((k : ℝ) / 2 - D) := by
    rw [div_pow]
    have h := hy.div_loss (hx.mono (show (0 : ℝ) - D ≤ 0 by linarith))
    rwa [sub_zero] at h
  have hr : JExact (y / x) ((k : ℝ) / 8) ((k : ℝ) / 8 - D - 2) := by
    have h := hr4.of_pow h4val
    rwa [Nat.cast_ofNat, div_div, show (2 : ℝ) * 4 = 8 by norm_num] at h
  let L : ℝ := 2
  have hL1 : 1 ≤ L := by norm_num [L]
  have hLd : -L ≤ 1 + ((k : ℝ) / 8 - D - 2) := by dsimp [L]; linarith
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 = i * (1 + y / x) / (1 - y / x) := by rw [hz]; field_simp [hvx.ne]
  have hiL : JExact i 0 (0 - L) :=
    (OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).mono (by linarith)
  have hzu : JExact (z ^ 3) 0 (-L) := by
    simpa using OrderTriple.unit_quotient hpos (by norm_num) hr h2val hiL (by linarith) hLd hzeq
  have hnet := cross_two hw hp hzu (by linarith)
  have hval : GaussCross.two (-L) = -(17 / 44) := by
    norm_num [L,GaussCross.two,GaussCross.w2,GaussCross.r2,GaussCross.j2,GaussCross.f2]
  rwa [hval] at hnet

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_X_two_c {p : Nat.Primes} (hp : p.val = 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {m : ℕ} (hm : 4 ≤ m)
    (hx : JExact (x ^ 4) ((m:ℝ) / 2) ((m:ℝ) / 2 - 3 / 2))
    (hy : JExact (y ^ 4) 0 (-1)) :
    LocalPN p w (i * (x + y)) (x - y) (-(17/44)) := by
  have hmR : (4:ℝ) ≤ m := by exact_mod_cast hm
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have h4val : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 2 := by
    simpa [hp] using (OrderTriple.four_val (p := p.val))
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have hvx : VExact p.val x ((m : ℝ) / 8) := by
    have h := hx.val.of_pow (by decide : 4 ≠ 0)
    rwa [Nat.cast_ofNat, div_div, show (2 : ℝ) * 4 = 8 by norm_num] at h
  have hpos : (0 : ℝ) < (m : ℝ) / 8 := by linarith
  have ha : VExact p.val (i * (x + y)) 0 := by
    have h := (OrderTriple.i_val hi).mul (hvy.add_of_lt hvx.bound hpos)
    rwa [zero_add, add_comm y x] at h
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]
    exact (hvy.sub_of_lt hvx.bound hpos).neg
  have hr4 : JExact ((x / y) ^ 4) ((m : ℝ) / 2) ((m:ℝ) / 2 - 3/2) := by
    rw [div_pow]
    have h := hx.div_loss (hy.mono (show (0:ℝ) - 3/2 ≤ -1 by norm_num))
    rwa [sub_zero] at h
  have hr : JExact (x / y) ((m : ℝ) / 8) ((m:ℝ) / 8 - 3/2 - 2) := by
    have h := hr4.of_pow h4val
    rwa [Nat.cast_ofNat, div_div, show (2 : ℝ) * 4 = 8 by norm_num] at h
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 = (-i) * (1 + x / y) / (1 - x / y) := by
    rw [hz]
    have h0 : y - x ≠ 0 := (hvy.sub_of_lt hvx.bound hpos).ne
    have h1 : 1 - x / y ≠ 0 := (VExact.one.sub_of_lt hr.val.bound hpos).ne
    field_simp [hvy.ne, hb.ne, h0, h1]
    <;> ring
  have hiL : JExact (-i) 0 (0 - 2) :=
    ((OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).mono (by norm_num)).neg
  have hzu : JExact (z ^ 3) 0 (-(2)) := by
    have hld : -(2:ℝ) ≤ 1 + ((m:ℝ)/8 - 3/2 - 2) := by linarith
    simpa using OrderTriple.unit_quotient hpos (by norm_num) hr h2val hiL (by norm_num) hld hzeq
  obtain ⟨s, c, d, r, a, hc, h1, h2, h3, h4⟩ := cross_two hw hp hzu (by norm_num)
  exact ⟨s, c, d, r, a, hc, h1, h2, h3, le_trans (by norm_num [GaussCross.two,GaussCross.w2,GaussCross.r2,GaussCross.j2,GaussCross.f2]) h4⟩

end FourthSumHeight
end
