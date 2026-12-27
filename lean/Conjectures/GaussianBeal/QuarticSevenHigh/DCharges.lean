import Conjectures.GaussianBeal.CubeLargePair.PairMeasure
import Conjectures.GaussianBeal.CubeLargePair.CrossAway
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.DyadicPayments

/- Local numerical bounds for the Gaussian (3,4,7) comparison. The
   construction of the three low bids is adapted from the PN column
   estimates in the DyadicPayments and CubeFiveFive.Measure modules. -/
noncomputable section
namespace G347D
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
lemma bid_short_seven {p : Nat.Primes} {c : ℝ} (hc : 7/2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c-1) (0.983047 + (c-7/2)*0.310092) := by
  have h := Neighbours.bid_increment (p:=p) (by norm_num) (by norm_num)
    Neighbours.baseS7 Neighbours.baseS2 (c - 7/2) (by linarith)
  simpa only [show 7/2 + (c - 7/2) = c by ring,
    show 5/2 + (c - 7/2) = c - 1 by ring] using h


private lemma price53 : 634878264/1000000000 ≤ log ((100:ℝ)/53) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 100 53 634878264 634878281 (by decide) (by decide +kernel)).1

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma bid_long3 {p : Nat.Primes} :
    Neighbours.Bid p (Shape.hex.weightLog false) (3/2) (1/2) 0.10308 := by
  refine Neighbours.Bid.of_income (w:=53/200) (by norm_num) ?_
  change 11/9*0.10308 ≤ income (fee false) (53/200) (3/2) (1/2)
  rw [income,cut_eval (z:=10/7),cut_eval (z:=100/53),cut_eval (z:=18/5),cut_eval (z:=5)]
      <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_long,price53,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma bid_short14 {p : Nat.Primes} :
    Neighbours.Bid p (Shape.hex.weightLog true) (9/2) (5/2) 1.067895 := by
  let s := fee true
  let w := (3933:ℝ)/10000
  let w' := (1227:ℝ)/1250
  refine Neighbours.Bid.of_income (w:=3/2*w'+1/2*w) (by norm_num [w,w']) ?_
  have ha : 11/9*0.249024 ≤ income s w (3/2) (1/2) := Neighbours.baseS3
  have hb : 11/9*0.628922 ≤ income s w' (5/2) (3/2) := Neighbours.baseS5
  have h := Neighbours.income_add s (3/2*w') (3/2*(5/2)) (3/2*(3/2))
    (1/2*w) (1/2*(3/2)) (1/2*(1/2))
  rw [Neighbours.income_scale s w (3/2) (1/2) (1/2) (by norm_num),
      Neighbours.income_scale s w' (5/2) (3/2) (3/2) (by norm_num),
      show (3:ℝ)/2*(5/2)+1/2*(3/2)=9/2 by norm_num,
      show (3:ℝ)/2*(3/2)+1/2*(1/2)=5/2 by norm_num] at h
  change 11/9*1.067895 ≤ income s (3/2*w'+1/2*w) (9/2) (5/2)
  linarith only [ha,hb,h]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma bid_short_large {p : Nat.Primes} {c : ℝ} (hc : 25/4 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c-5/2)
      (1.572305 + (c-25/4)*0.310092) := by
  have hb : 11/9*1.572305 ≤ income (fee true) (5/2*(1227/1250)) (25/4) (15/4) := by
    rw [show (25:ℝ)/4=5/2*(5/2) by norm_num,show (15:ℝ)/4=5/2*(3/2) by norm_num,
        income_scale _ _ _ _ _ (by norm_num)]
    linarith only [Neighbours.baseS5]
  have h := Neighbours.bid_increment (p:=p) (by norm_num) (by norm_num)
    hb Neighbours.baseS2 (c - 25/4) (by linarith)
  simpa only [show 25/4 + (c - 25/4) = c by ring,
    show 15/4 + (c - 25/4) = c - 5/2 by ring] using h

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

section
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]} {x δ : ℝ}

variable {c w g : ℝ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma envelope7 (hp : p.val = 2) (hs : VBound p s c) (hc : 11/4 ≤ c)
    (hw : 0 ≤ w) (hw' : w ≤ 11/16) (hg : g ≤ 3/4)
    (h : PlanPN F s .D w 1 p.val g) : PayPN F s .D w g := by
  refine ⟨⟨h⟩,fun r hr _ _ => ?_⟩
  have hb : scalarPN .D p = 143/180 := by
    norm_num [scalarPN,overlapPN,hp,intersection,LPN,MPN,HPN]
  have hl := hr.bound_iff.mp hs
  rw [hb,R_valPN]
  have ha := mul_le_mul_of_nonneg_right base_upperPN hw
  have ht := mul_nonneg (Mass.base_nonnegPS .D) hw
  constructor <;> linarith

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma k7_wingPN (hd : (1/4) ≤ δ) (hl : (11/16)*1 ≤ x) (hu : x ≤ (11/16)*(5/4)) :
    (25/16) + 0*x ≤ wingPay 2 x (11/4) δ := by
  have he : wingPay 2 x (11/4) δ =
      previousPN 2 x (11/4) δ - x/2 + joint (1/2) (2*x) (11/4) δ / 2 := by
    rw [wingPay,risePay,← lower_plus_upper _ _ _ _ (by norm_num)]
    ring
  rw [he]
  simp only [previousPN,joint,min_def,max_def]
  grind (splits := 16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma k7_risePN (hd : (1/4) ≤ δ) (hl : (11/16)*(5/4) ≤ x) (hu : x ≤ (11/16)*(10/7)) :
    (5/8) + (1/2)*x ≤ risePay 2 x (11/4) δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind (splits := 16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma k7_doublePN (hd : (1/4) ≤ δ) (hl : (11/16)*(10/7) ≤ x) (hu : x ≤ (11/16)*(9/5)) :
    (11/8) + 0*x ≤ doublePay 2 x (11/4) δ := by
  rw [doublePay,lower_plus_upper _ _ _ _ (by norm_num)]
  simp only [diagPN,joint,min_def,max_def]
  grind (splits := 16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma k7_threePN (hd : (1/4) ≤ δ) (hl : (11/16)*(9/5) ≤ x) (hu : x ≤ (11/16)*2) :
    3/4 + (1/2)*x ≤ joint (1/2) x (11/4) δ := by
  simp only [joint,min_def]
  grind (splits := 16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma pay2_k7 (hp : p.val = 2) (hs : VBound p s (11/4)) (hδ : DerivAt F s (11/4) δ)
    (he : (1/4) ≤ δ) :
    PayPN F s .D (11/16) (11/9*0.5301 + fee true*(11/16)) := by
  have hh := fee_short
  refine envelope7 hp hs (by norm_num) (by norm_num) (by norm_num) (by linarith) (coverPlanPN2
    (f:=linearRead (25/16) 0 (11/16))
    (r:=linearRead (5/8) (1/2) (11/16))
    (u:=linearRead (11/8) 0 (11/16))
    (v:=linearRead (3/4) (1/2) (11/16))
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact wingPN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact k7_wingPN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact risePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact k7_risePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact doublePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact k7_doublePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact pair_singlePN hs hδ (by linarith) (by linarith)
      (by rw [hp,Nat.cast_ofNat]; exact k7_threePN he hx hx')
  rw [amount_read,amount_read,amount_read,amount_read,log54PN,log95PN,log_midPN]
    <;> norm_num
  linarith only [hh,lxPN7.1,lxPN7.2,log_five_gt_d9,log_five_lt_d9,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9]

lemma bid2_k7 (hp : p.val = 2) : Bid p (fee true) (11/4) (1/4) 0.5301 := by
  intro t hj _ _
  refine ⟨(11/16),by norm_num,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) (11/4)
  exact pay2_k7 hp hj.val.coe hδ he

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma k3_wingPN (hd : (-3/4) ≤ δ) (hl : (1/4)*1 ≤ x) (hu : x ≤ (1/4)*(5/4)) :
    (5/8) + 0*x ≤ wingPay 2 x 1 δ := by
  have he : wingPay 2 x 1 δ =
      previousPN 2 x 1 δ - x/2 + joint (1/2) (2*x) 1 δ / 2 := by
    rw [wingPay,risePay,← lower_plus_upper _ _ _ _ (by norm_num)]
    ring
  rw [he]
  simp only [previousPN,joint,min_def,max_def]
  grind (splits := 16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma k3_risePN (hd : (-3/4) ≤ δ) (hl : (1/4)*(5/4) ≤ x) (hu : x ≤ (1/4)*(10/7)) :
    (1/8) + (1/2)*x ≤ risePay 2 x 1 δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind (splits := 16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma k3_doublePN (hd : (-3/4) ≤ δ) (hl : (1/4)*(10/7) ≤ x) (hu : x ≤ (1/4)*(9/5)) :
    (-1/8) + 0*x ≤ doublePay 2 x 1 δ := by
  rw [doublePay,lower_plus_upper _ _ _ _ (by norm_num)]
  simp only [diagPN,joint,min_def,max_def]
  grind (splits := 16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma k3_threePN (hd : (-3/4) ≤ δ) (hl : (1/4)*(9/5) ≤ x) (hu : x ≤ (1/4)*2) :
    -1/4 + (1/2)*x ≤ joint (1/2) x 1 δ := by
  simp only [joint,min_def]
  grind (splits := 16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma pay2_k3 (hp : p.val = 2) (hs : VBound p s 1) (hδ : DerivAt F s 1 δ)
    (he : (-3/4) ≤ δ) :
    PayPN F s .D (1/4) (11/9*0.096 + fee true*(1/4)) := by
  have hh := fee_short
  refine envelope2PN hp hs (by norm_num) (by norm_num) (by norm_num) (by linarith) (coverPlanPN2
    (f:=linearRead (5/8) 0 (1/4))
    (r:=linearRead (1/8) (1/2) (1/4))
    (u:=linearRead (-1/8) 0 (1/4))
    (v:=linearRead (-1/4) (1/2) (1/4))
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact wingPN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact k3_wingPN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact risePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact k3_risePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact doublePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact k3_doublePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact pair_singlePN hs hδ (by linarith) (by linarith)
      (by rw [hp,Nat.cast_ofNat]; exact k3_threePN he hx hx')
  rw [amount_read,amount_read,amount_read,amount_read,log54PN,log95PN,log_midPN]
    <;> norm_num
  linarith only [hh,lxPN7.1,lxPN7.2,log_five_gt_d9,log_five_lt_d9,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9]

lemma bid2_k3 (hp : p.val = 2) : Bid p (fee true) 1 (-3/4) 0.096 := by
  intro t hj _ _
  refine ⟨(1/4),by norm_num,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) 1
  exact pay2_k3 hp hj.val.coe hδ he

end
end G347D
end
