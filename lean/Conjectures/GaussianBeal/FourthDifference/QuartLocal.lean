import Conjectures.GaussianBeal.FourFiveLarge.Height

noncomputable section
namespace QuarticBound
open G45Large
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
lemma orbit_four {p : Nat.Primes} (hp2 : p.val ≠ 2)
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
          (1.5636 + 0.415 * ((k : ℝ) - 4)) := by
        by_cases h4 : k = 4
        · subst k
          push_cast
          exact Neighbours.tri_four (by norm_num)
        have hv : (5:ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
        exact Neighbours.tri_five hv (by linarith)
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
      have paid : Neighbours.Lease (Neighbours.Bid p) k (0.415 * k) := by
        by_cases h4 : k = 4
        · subst k
          push_cast
          exact Neighbours.lease_four (by norm_num)
        have hv : (5:ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
        exact Neighbours.lease_five hv (by linarith)
      obtain ⟨aS,aL,hbS,hbL,hsum⟩ := paid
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
lemma two_four_b {p : Nat.Primes} (hp : p.val = 2)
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

end QuarticBound
