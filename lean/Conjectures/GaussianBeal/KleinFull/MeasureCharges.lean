import Conjectures.GaussianBeal.CubeLargePair.PairMeasure
import Conjectures.GaussianBeal.CubeLargePair.CrossAway
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.DyadicPayments

/- Local numerical bounds for the Gaussian (3,4,5) comparison. The
   construction of the three low bids is adapted from the PN column
   estimates in the DyadicPayments and CubeFiveFive.Measure modules. -/
noncomputable section
namespace G345D
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open Neighbours
open scoped Classical

private lemma price50 : 776528780/1000000000 ≤ log ((50:ℝ)/23) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 50 23 776528780 776528800 (by decide) (by decide +kernel)).1

private lemma price100 : 1469675960/1000000000 ≤ log ((100:ℝ)/23) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 100 23 1469675960 1469675980 (by decide) (by decide +kernel)).1

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma baseL4 : 11/9*0.19872 ≤ income (fee false) (23/50) 2 1 := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=50/23),cut_eval (z:=18/5),cut_eval (z:=100/23)]
      <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_long,price50,price100,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma bid_long4 {p : Nat.Primes} {c : ℝ} (hc : 2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog false) c (c - 1)
      (0.19872 + (c - 2) * 0.141736) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    baseL4 Neighbours.baseL2 (c - 2) (by linarith)
  simpa only [show 2 + (c - 2) = c by ring,show 1 + (c - 2) = c - 1 by ring] using h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma bid_short3 {p : Nat.Primes} {c : ℝ} (hc : 3/2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c - 1)
      (0.249024 + (c - 3/2) * 0.310092) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    Neighbours.baseS3 Neighbours.baseS2 (c - 3/2) (by linarith)
  simpa only [show (3:ℝ)/2 + (c - 3/2) = c by ring,
    show (1:ℝ)/2 + (c - 3/2) = c - 1 by ring] using h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma bid_short5 {p : Nat.Primes} {c : ℝ} (hc : 5/2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c - 1)
      (0.628922 + (c - 5/2) * 0.310092) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    Neighbours.baseS5 Neighbours.baseS2 (c - 5/2) (by linarith)
  simpa only [show (5:ℝ)/2 + (c - 5/2) = c by ring,
    show (3:ℝ)/2 + (c - 5/2) = c - 1 by ring] using h



set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma bid_short8 {p : Nat.Primes} {c : ℝ} (hc : 4 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c - 1)
      (1.151329 + (c - 4) * 0.310092) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    Neighbours.baseS8 Neighbours.baseS2 (c - 4) (by linarith)
  simpa only [show 4 + (c - 4) = c by ring,show 3 + (c - 4) = c - 1 by ring] using h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma bid_short19 {p : Nat.Primes} :
    Neighbours.Bid p (Shape.hex.weightLog true) (19/4) (9/4) 1.002458 := by
  let s := fee true
  let w := (3933:ℝ)/10000
  let w' := (1227:ℝ)/1250
  refine Neighbours.Bid.of_income (w:=w'+3/2*w) (by norm_num [w,w']) ?_
  have ha : 11/9*0.249024 ≤ income s w (3/2) (1/2) := Neighbours.baseS3
  have hb : 11/9*0.628922 ≤ income s w' (5/2) (3/2) := Neighbours.baseS5
  have h := Neighbours.income_add s w' (5/2) (3/2) (3/2*w) (3/2*(3/2)) (3/2*(1/2))
  rw [Neighbours.income_scale s w (3/2) (1/2) (3/2) (by norm_num),
      show (5:ℝ)/2+3/2*(3/2)=19/4 by norm_num,
      show (3:ℝ)/2+3/2*(1/2)=9/4 by norm_num] at h
  change 11/9*1.002458 ≤ income s (w'+3/2*w) (19/4) (9/4)
  linarith only [ha,hb,h]

/- At three the short chart of contact one has a nonzero return at weight zero. -/
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma bid_three_one {p : Nat.Primes} (hp : p.val = 3) (s : ℝ) :
    Neighbours.Bid p s 1 0 (9/110) := by
  intro t hj hc hd
  refine ⟨0, le_rfl, fun C => ?_⟩
  obtain ⟨δ,hl,ht⟩ := choose_deriv C (deriv_val C hj) 1
  have hs := hj.val.coe
  have b₀ : 1/3 ≤ risePay 3 0 1 δ := by
    norm_num [risePay, previousPN, min_def, max_def]
    all_goals split_ifs <;> linarith
  have b₂ : 0 ≤ joint (1/3) 0 1 δ := by
    unfold joint
    exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))
  have b₃ : 0 ≤ min 0 δ := le_min le_rfl hl
  refine ⟨⟨?_⟩, ?_⟩
  · refine coverPlanPN3 hp
      (GaussCross.at_zero (by norm_num) (by norm_num)
        (risePN hs ht le_rfl (by simp) (g:=1/3) (by simpa [hp] using b₀)))
      (GaussCross.at_zero (by norm_num) (by norm_num)
        (twinPN hs hc le_rfl (g:=1/3) (by simp [hp])))
      (GaussCross.at_zero (by norm_num) (by norm_num)
        (pair_singlePN hs ht le_rfl hc (g:=0) (by simpa [hp] using b₂)))
      (GaussCross.at_zero (by norm_num) (by norm_num)
        (single_pairPN hs ht le_rfl hc (g:=0) b₃)) ?_
    rw [amount_read _ _ _ (by norm_num) (by norm_num),
        amount_read _ _ _ (by norm_num) (by norm_num),
        amount_read _ _ _ (by norm_num) (by norm_num),
        amount_read _ _ _ (by norm_num) (by norm_num)]
    norm_num
  · intro r _ hr _
    have hb : (1:ℝ)/10 ≤ scalarPN .D p := by
      norm_num [scalarPN, overlapPN, hp, intersection, LPN, MPN, HPN]
    rw [R_valPN]
    constructor <;> linarith

/- At the other ternary contact the joint reading has gain one half. -/
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma bid_three_long {p : Nat.Primes} (hp : p.val = 3) (s : ℝ) :
    Neighbours.Bid p s (3/2) (1/2) (27/220) := by
  intro t hj hc hd
  refine ⟨0, le_rfl, fun C => ?_⟩
  obtain ⟨δ,hl,ht⟩ := choose_deriv C (deriv_val C hj) (3/2)
  have hs := hj.val.coe
  have b₀ : 1/3 ≤ risePay 3 0 (3/2) δ := by
    norm_num [risePay, previousPN, min_def, max_def]
    all_goals split_ifs <;> linarith
  have b₂ : 1/2 ≤ joint (1/3) 0 (3/2) δ := by
    unfold joint
    exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))
  have b₃ : 0 ≤ min 0 δ := le_min le_rfl (by linarith)
  refine ⟨⟨?_⟩, ?_⟩
  · refine coverPlanPN3 hp
      (GaussCross.at_zero (by norm_num) (by norm_num)
        (risePN hs ht le_rfl (by simp <;> norm_num) (g:=1/3) (by simpa [hp] using b₀)))
      (GaussCross.at_zero (by norm_num) (by norm_num)
        (twinPN (hs.mono (by norm_num : (1:ℝ) ≤ 3/2)) (by norm_num) le_rfl (g:=1/3) (by simp [hp])))
      (GaussCross.at_zero (by norm_num) (by norm_num)
        (pair_singlePN hs ht le_rfl hc (g:=1/2) (by simpa [hp] using b₂)))
      (GaussCross.at_zero (by norm_num) (by norm_num)
        (single_pairPN hs ht le_rfl hc (g:=0) b₃)) ?_
    rw [amount_read _ _ _ (by norm_num) (by norm_num),
        amount_read _ _ _ (by norm_num) (by norm_num),
        amount_read _ _ _ (by norm_num) (by norm_num),
        amount_read _ _ _ (by norm_num) (by norm_num)]
    norm_num
  · intro r _ hr _
    have hb : (3:ℝ)/20 ≤ scalarPN .D p := by
      norm_num [scalarPN, overlapPN, hp, intersection, LPN, MPN, HPN]
    rw [R_valPN]
    constructor <;> linarith

/- For valuation one of the norm of the fifth-power base at 2, keep
   contact 9/4 and independently use the derivative bound -1/4. -/
section
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]} {x δ : ℝ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma k5_wingPN (hd : (-1/4) ≤ δ) (hl : (1/2)*1 ≤ x) (hu : x ≤ (1/2)*(5/4)) :
    (7/8) + (1/2)*x ≤ wingPay 2 x (9/4) δ := by
  have he : wingPay 2 x (9/4) δ =
      previousPN 2 x (9/4) δ - x/2 + joint (1/2) (2*x) (9/4) δ / 2 := by
    rw [wingPay,risePay,← lower_plus_upper _ _ _ _ (by norm_num)]
    ring
  rw [he]
  simp only [previousPN,joint,min_def,max_def]
  grind (splits := 16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma k5_risePN (hd : (-1/4) ≤ δ) (hl : (1/2)*(5/4) ≤ x) (hu : x ≤ (1/2)*(10/7)) :
    (3/8) + (1/2)*x ≤ risePay 2 x (9/4) δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind (splits := 16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma k5_doublePN (hd : (-1/4) ≤ δ) (hl : (1/2)*(10/7) ≤ x) (hu : x ≤ (1/2)*(9/5)) :
    (17/28) + 0*x ≤ doublePay 2 x (9/4) δ := by
  rw [doublePay,lower_plus_upper _ _ _ _ (by norm_num)]
  simp only [diagPN,joint,min_def,max_def]
  grind (splits := 16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma k5_threePN (hd : (-1/4) ≤ δ) (hl : (1/2)*(9/5) ≤ x) (hu : x ≤ (1/2)*2) :
    1/4 + (1/2)*x ≤ joint (1/2) x (9/4) δ := by
  simp only [joint,min_def]
  grind (splits := 16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma pay2_k5 (hp : p.val = 2) (hs : VBound p s (9/4)) (hδ : DerivAt F s (9/4) δ)
    (he : (-1/4) ≤ δ) :
    PayPN F s .D (1/2) (11/9*0.32 + fee true*(1/2)) := by
  have hh := fee_short
  refine envelope_deep hp hs (by norm_num) (by norm_num) (by norm_num) (by linarith) (coverPlanPN2
    (f:=linearRead (7/8) (1/2) (1/2))
    (r:=linearRead (3/8) (1/2) (1/2))
    (u:=linearRead (17/28) 0 (1/2))
    (v:=linearRead (1/4) (1/2) (1/2))
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact wingPN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact k5_wingPN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact risePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact k5_risePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact doublePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact k5_doublePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact pair_singlePN hs hδ (by linarith) (by linarith)
      (by rw [hp,Nat.cast_ofNat]; exact k5_threePN he hx hx')
  rw [amount_read,amount_read,amount_read,amount_read,log54PN,log95PN,log_midPN]
    <;> norm_num
  linarith only [hh,lxPN7.1,lxPN7.2,log_five_gt_d9,log_five_lt_d9,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9]

lemma bid2_k5 (hp : p.val = 2) : Bid p (fee true) (9/4) (-1/4) 0.32 := by
  intro t hj _ _
  refine ⟨(1/2),by norm_num,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) (9/4)
  exact pay2_k5 hp hj.val.coe hδ he


end
end G345D
end
