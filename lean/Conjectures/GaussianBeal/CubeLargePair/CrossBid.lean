import Conjectures.GaussianBeal.CubeLargePair.PNSevenD

noncomputable section
namespace GaussCross
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open Neighbours SeventeenThreeHighMaster
open scoped Classical

variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]} {c d δ g : ℝ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma at_zero {u v : ℝ} {m : CadencePN} (hu : 0 < u) (hv : 0 < v)
    (h : m.test F s 0 g) :
    Segment (m.test F s) 0 u v (linearRead g 0 0) := by
  apply segment_read le_rfl hu hv
  intro x h₁ h₂
  rw [zero_mul] at h₁ h₂
  rw [le_antisymm h₂ h₁]
  simpa using h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def w2 (d : ℝ) := min 0 ((1.5+d)/2)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def r2 (d : ℝ) := min 0 ((1+d)/2)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def j2 (d : ℝ) := min 0 (d+1/2)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def f2 (d : ℝ) := j2 d + min 0 (d+1)/2

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma two_readings (hd : d ≤ δ) :
    w2 d ≤ wingPay 2 0 0 δ ∧ r2 d ≤ risePay 2 0 0 δ ∧
    f2 d ≤ doublePay 2 0 0 δ ∧ j2 d ≤ joint (1/2) 0 0 δ := by
  have h1 : r2 d ≤ r2 δ := min_le_min le_rfl (by linarith)
  have h2 : w2 d ≤ w2 δ := min_le_min le_rfl (by linarith)
  have h3 : j2 d ≤ j2 δ := min_le_min le_rfl (by linarith)
  have h4 : f2 d ≤ f2 δ := add_le_add h3 (div_le_div_of_nonneg_right
      (min_le_min le_rfl (by linarith)) (by norm_num))
  have e : risePay 2 0 0 δ = r2 δ := by
    norm_num [risePay,previousPN,r2,min_def,max_def]
    split_ifs <;> linarith
  refine ⟨h2.trans ?_,h1.trans e.ge,h4.trans ?_,h3.trans ?_⟩
  · rw [wingPay,e]
    norm_num [w2,r2,upper,min_def,max_def]
    split_ifs <;> linarith
  · rw [doublePay,lower_plus_upper _ _ _ _ (by norm_num)]
    norm_num [f2,j2,joint,diagPN,min_def,max_def]
    split_ifs <;> linarith
  · norm_num [j2,joint,min_def]
    split_ifs <;> linarith

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def two (d : ℝ) := 9/11 * (w2 d/5 + r2 d/10 + 13/90*f2 d + j2 d/18)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma bid_two (hp : p.val = 2) (price : ℝ) (d : ℝ) :
    Bid p price 0 d (two d) := by
  intro t hj hc hd
  refine ⟨0,le_rfl,fun C => ?_⟩
  obtain ⟨δ,hl,ht⟩ := choose_deriv C (deriv_val C hj) 0
  have hs := hj.val.coe
  obtain ⟨b₀,b₁,b₂,b₃⟩ := two_readings hl
  have g : two d ≤ 0 := by
    unfold two w2 r2 f2 j2
    linarith only [min_le_left (0:ℝ) ((1.5+d)/2),min_le_left (0:ℝ) ((1+d)/2),
      min_le_left (0:ℝ) (d+1/2), min_le_left (0:ℝ) (d+1)]
  apply envelope3PN (by linarith)
  refine coverPlanPN2 hp
    (at_zero (by norm_num) (by norm_num)
      (wingPN hs ht le_rfl (by simp) (g:=w2 d) (by simpa [hp] using b₀)))
    (at_zero (by norm_num) (by norm_num)
      (risePN hs ht le_rfl (by simp) (g:=r2 d) (by simpa [hp] using b₁)))
    (at_zero (by norm_num) (by norm_num)
      (doublePN hs ht le_rfl (by simp) (g:=f2 d) (by simpa [hp] using b₂)))
    (at_zero (by norm_num) (by norm_num)
      (pair_singlePN hs ht le_rfl le_rfl (g:=j2 d) (by simpa [hp] using b₃))) ?_
  rw [amount_read _ _ _ (by norm_num) (by norm_num),
      amount_read _ _ _ (by norm_num) (by norm_num),
      amount_read _ _ _ (by norm_num) (by norm_num),
      amount_read _ _ _ (by norm_num) (by norm_num)]
  unfold two
  exact le_of_eq (by ring)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma three_readings (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hd : -1/2 ≤ δ) :
    c/3 ≤ risePay 3 0 c δ ∧ -1/6 ≤ joint (1/3) 0 c δ ∧ -1/2 ≤ min 0 δ := by
  refine ⟨?_,?_,le_min (by norm_num) hd⟩
  · norm_num [risePay,previousPN,min_def,max_def]
    split_ifs <;> linarith
  · unfold joint
    exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def three (c : ℝ) := 9/11 * (c/10 - 3/20)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma bid_three (hp : p.val = 3) (price : ℝ) (hc' : c ≤ 1/2) :
    Bid p price c (-1/2) (three c) := by
  intro t hj hc hd
  refine ⟨0,le_rfl,fun C => ?_⟩
  obtain ⟨δ,hl,ht⟩ := choose_deriv C (deriv_val C hj) c
  have hs := hj.val.coe
  obtain ⟨b₀,b₂,b₃⟩ := three_readings hc hc' hl
  apply envelope3PN (by unfold three; linarith)
  refine coverPlanPN3 hp
    (at_zero (by norm_num) (by norm_num)
      (risePN hs ht le_rfl (by simpa using hc) (g:=c/3) (by simpa [hp] using b₀)))
    (at_zero (by norm_num) (by norm_num)
      (twinPN hs hc (by linarith) (g:=c/3) (by simp [hp])))
    (at_zero (by norm_num) (by norm_num)
      (pair_singlePN hs ht le_rfl hc (g:=-1/6) (by simpa [hp] using b₂)))
    (at_zero (by norm_num) (by norm_num)
      (single_pairPN hs ht le_rfl hc (g:=-1/2) b₃)) ?_
  rw [amount_read _ _ _ (by norm_num) (by norm_num),
      amount_read _ _ _ (by norm_num) (by norm_num),
      amount_read _ _ _ (by norm_num) (by norm_num),
      amount_read _ _ _ (by norm_num) (by norm_num)]
  unfold three
  exact le_of_eq (by ring)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma cross_three {p : Nat.Primes} {w z : PadicAlgCl p.val}
    (hw : Shape.hex.Root w) (hp : p.val = 3) (hz : JExact (z ^ 3) 0 0)
    (h1 : VExact p.val (z ^ 3 - 1) 0) :
    Neighbours.Net (Neighbours.Bid p) w z (-9 / 110) := by
  have hu : JExact z 0 (-1) := by
    have h := (show JExact (z ^ 3) 0 (0 - 0) by simpa using hz).of_pow (Shape.hex.val_n p.val)
    simpa [Shape.wild, Shape.n, hp] using h
  have h1u : VExact p.val (1 - z) 0 := OrderTriple.val_cube_unit hu.val h1
  obtain ⟨s, hch⟩ := Neighbours.chart_shear hw hp (t := 0) (d := -1 / 2)
    (by norm_num; exact hu) le_rfl le_rfl h1u
  exact hch.net (by norm_num) (by norm_num) (bid_three hp s le_rfl) (by norm_num [three])

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma cross_two {p : Nat.Primes} {w z : PadicAlgCl p.val} {d : ℝ}
    (hw : Shape.hex.Root w) (hp : p.val = 2) (hz : JExact (z ^ 3) 0 d) (hd : d ≤ 0) :
    Neighbours.Net (Neighbours.Bid p) w z (two d) := by
  obtain ⟨s,hch⟩ := chart_off (p:=p.val) (m:=0) (D:=-d) (d:=d) hw
    (by simpa using hz : JExact (z^3) 0 (0 - -d))
    (fun h => by omega)
    (by simp [Shape.vd,Shape.wild,Shape.n,hp];exact hd)
    (by simp [Shape.vd,Shape.wild,Shape.n,hp])
  exact hch.net le_rfl hd (bid_two hp s d) (by linarith)

end GaussCross
