import Conjectures.Erdos.Oai14OrderTriple.Integrals

/-
SPDX-License-Identifier: Apache-2.0
The weights are rational, and each of the four integrals is split
where the two arguments of the minimum agree, clipped to the endpoints.
All needed logarithms are enclosed by the kernel-checked tests in
Conjectures.Erdos.Oai14OrderTriple.Integrals.
-/
noncomputable section
namespace CubesFive
open OrderTriple Real

private lemma price39Over35 :
    108213581/1000000000 ≤ log ((39:ℝ)/35) ∧
    log ((39:ℝ)/35) ≤ 108213588/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 39 35 108213581 108213588 (by decide) (by decide +kernel))

private lemma price7Over6 :
    154150676/1000000000 ≤ log ((7:ℝ)/6) ∧
    log ((7:ℝ)/6) ≤ 154150683/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 7 6 154150676 154150683 (by decide) (by decide +kernel))

private lemma price6Over5 :
    182321553/1000000000 ≤ log ((6:ℝ)/5) ∧
    log ((6:ℝ)/5) ≤ 182321560/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 6 5 182321553 182321560 (by decide) (by decide +kernel))

private lemma price49Over40 :
    202940840/1000000000 ≤ log ((49:ℝ)/40) ∧
    log ((49:ℝ)/40) ≤ 202940847/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 49 40 202940840 202940847 (by decide) (by decide +kernel))

private lemma price5Over4 :
    223143548/1000000000 ≤ log ((5:ℝ)/4) ∧
    log ((5:ℝ)/4) ≤ 223143555/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 5 4 223143548 223143555 (by decide) (by decide +kernel))

private lemma price63Over50 :
    231111717/1000000000 ≤ log ((63:ℝ)/50) ∧
    log ((63:ℝ)/50) ≤ 231111724/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 63 50 231111717 231111724 (by decide) (by decide +kernel))

private lemma price9Over7 :
    251314425/1000000000 ≤ log ((9:ℝ)/7) ∧
    log ((9:ℝ)/7) ≤ 251314432/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 9 7 251314425 251314432 (by decide) (by decide +kernel))

private lemma price4Over3 :
    287682069/1000000000 ≤ log ((4:ℝ)/3) ∧
    log ((4:ℝ)/3) ≤ 287682076/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 4 3 287682069 287682076 (by decide) (by decide +kernel))

private lemma price27Over20 :
    300104589/1000000000 ≤ log ((27:ℝ)/20) ∧
    log ((27:ℝ)/20) ≤ 300104596/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 27 20 300104589 300104596 (by decide) (by decide +kernel))

private lemma price11Over8 :
    318453728/1000000000 ≤ log ((11:ℝ)/8) ∧
    log ((11:ℝ)/8) ≤ 318453735/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 11 8 318453728 318453735 (by decide) (by decide +kernel))

private lemma price29Over20 :
    371563553/1000000000 ≤ log ((29:ℝ)/20) ∧
    log ((29:ℝ)/20) ≤ 371563560/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 29 20 371563553 371563560 (by decide) (by decide +kernel))

private lemma price3Over2 :
    405465105/1000000000 ≤ log ((3:ℝ)/2) ∧
    log ((3:ℝ)/2) ≤ 405465112/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 3 2 405465105 405465112 (by decide) (by decide +kernel))

private lemma price189Over125 :
    413433274/1000000000 ≤ log ((189:ℝ)/125) ∧
    log ((189:ℝ)/125) ≤ 413433281/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 189 125 413433274 413433281 (by decide) (by decide +kernel))

private lemma price8Over5 :
    470003626/1000000000 ≤ log ((8:ℝ)/5) ∧
    log ((8:ℝ)/5) ≤ 470003633/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 8 5 470003626 470003633 (by decide) (by decide +kernel))

private lemma price26Over15 :
    550046333/1000000000 ≤ log ((26:ℝ)/15) ∧
    log ((26:ℝ)/15) ≤ 550046340/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 26 15 550046333 550046340 (by decide) (by decide +kernel))

private lemma price7Over4 :
    559615784/1000000000 ≤ log ((7:ℝ)/4) ∧
    log ((7:ℝ)/4) ≤ 559615791/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 7 4 559615784 559615791 (by decide) (by decide +kernel))

private lemma price25Over12 :
    733969172/1000000000 ≤ log ((25:ℝ)/12) ∧
    log ((25:ℝ)/12) ≤ 733969179/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 25 12 733969172 733969179 (by decide) (by decide +kernel))

private lemma price15Over7 :
    762140049/1000000000 ≤ log ((15:ℝ)/7) ∧
    log ((15:ℝ)/7) ≤ 762140056/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 15 7 762140049 762140056 (by decide) (by decide +kernel))

private lemma price87Over40 :
    777028661/1000000000 ≤ log ((87:ℝ)/40) ∧
    log ((87:ℝ)/40) ≤ 777028668/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 87 40 777028661 777028668 (by decide) (by decide +kernel))

private lemma price9Over4 :
    810930213/1000000000 ≤ log ((9:ℝ)/4) ∧
    log ((9:ℝ)/4) ≤ 810930220/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 9 4 810930213 810930220 (by decide) (by decide +kernel))

private lemma price7Over3 :
    847297857/1000000000 ≤ log ((7:ℝ)/3) ∧
    log ((7:ℝ)/3) ≤ 847297864/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 7 3 847297857 847297864 (by decide) (by decide +kernel))

private lemma price143Over60 :
    868500065/1000000000 ≤ log ((143:ℝ)/60) ∧
    log ((143:ℝ)/60) ≤ 868500072/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 143 60 868500065 868500072 (by decide) (by decide +kernel))

private lemma price49Over20 :
    896088021/1000000000 ≤ log ((49:ℝ)/20) ∧
    log ((49:ℝ)/20) ≤ 896088028/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 49 20 896088021 896088028 (by decide) (by decide +kernel))

private lemma price5Over2 :
    916290728/1000000000 ≤ log ((5:ℝ)/2) ∧
    log ((5:ℝ)/2) ≤ 916290735/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 5 2 916290728 916290735 (by decide) (by decide +kernel))

private lemma price63Over25 :
    924258898/1000000000 ≤ log ((63:ℝ)/25) ∧
    log ((63:ℝ)/25) ≤ 924258905/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 63 25 924258898 924258905 (by decide) (by decide +kernel))

private lemma price18Over7 :
    944461605/1000000000 ≤ log ((18:ℝ)/7) ∧
    log ((18:ℝ)/7) ≤ 944461612/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 18 7 944461605 944461612 (by decide) (by decide +kernel))

private lemma price8Over3 :
    980829250/1000000000 ≤ log ((8:ℝ)/3) ∧
    log ((8:ℝ)/3) ≤ 980829257/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 8 3 980829250 980829257 (by decide) (by decide +kernel))

private lemma price11Over4 :
    1011600908/1000000000 ≤ log ((11:ℝ)/4) ∧
    log ((11:ℝ)/4) ≤ 1011600915/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 11 4 1011600908 1011600915 (by decide) (by decide +kernel))

namespace Q2

def income (s w c d : ℝ) :=
  cut 1 (39/35) w c + cut (39/35) (75/35) w d + cut (39/35) (75/35) w (2*c-d) +
  cut (75/35) 3 w c - ((log (39/35) + 2*(log (75/35)-log (39/35)) + (log 3-log (75/35)))/2+s)*w

set_option maxHeartbeats 1500000 in
theorem rawShort80 :
    ∃ w : ℝ, 0 ≤ w ∧ 214/195 * 0.36248 ≤ income 0 w 1 0.8 := by
  refine ⟨3/5,by norm_num,?_⟩
  rw [income,show (75:ℝ)/35 = 15/7 by norm_num]
  rw [cut_eval (z:=39/35),
    cut_eval (z:=4/3),
    cut_eval (z:=2),
    cut_eval (z:=15/7)] <;> norm_num [log_one]
  linarith only [price39Over35.1,price39Over35.2,price4Over3.1,price4Over3.2,
    log_two_gt_d9,log_two_lt_d9,price15Over7.1,price15Over7.2,
    log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawShort75 :
    ∃ w : ℝ, 0 ≤ w ∧ 214/195 * 0.349 ≤ income 0 w 1 0.75 := by
  refine ⟨3/5,by norm_num,?_⟩
  rw [income,show (75:ℝ)/35 = 15/7 by norm_num]
  rw [cut_eval (z:=39/35),
    cut_eval (z:=5/4),
    cut_eval (z:=25/12),
    cut_eval (z:=15/7)] <;> norm_num [log_one]
  linarith only [price39Over35.1,price39Over35.2,price5Over4.1,price5Over4.2,
    price25Over12.1,price25Over12.2,price15Over7.1,price15Over7.2,
    log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawShort72 :
    ∃ w : ℝ, 0 ≤ w ∧ 214/195 * 0.3405 ≤ income 0 w 1 0.72 := by
  refine ⟨4/7,by norm_num,?_⟩
  rw [income,show (75:ℝ)/35 = 15/7 by norm_num]
  rw [cut_eval (z:=39/35),
    cut_eval (z:=63/50),
    cut_eval (z:=15/7),
    cut_eval (z:=15/7)] <;> norm_num [log_one]
  linarith only [price39Over35.1,price39Over35.2,price63Over50.1,price63Over50.2,
    price15Over7.1,price15Over7.2,log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawShort70 :
    ∃ w : ℝ, 0 ≤ w ∧ 214/195 * 0.334 ≤ income 0 w 1 0.7 := by
  refine ⟨4/7,by norm_num,?_⟩
  rw [income,show (75:ℝ)/35 = 15/7 by norm_num]
  rw [cut_eval (z:=39/35),
    cut_eval (z:=49/40),
    cut_eval (z:=15/7),
    cut_eval (z:=15/7)] <;> norm_num [log_one]
  linarith only [price39Over35.1,price39Over35.2,price49Over40.1,price49Over40.2,
    price15Over7.1,price15Over7.2,log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawShort50 :
    ∃ w : ℝ, 0 ≤ w ∧ 214/195 * 0.271 ≤ income 0 w 1 0.5 := by
  refine ⟨3/7,by norm_num,?_⟩
  rw [income,show (75:ℝ)/35 = 15/7 by norm_num]
  rw [cut_eval (z:=39/35),
    cut_eval (z:=7/6),
    cut_eval (z:=15/7),
    cut_eval (z:=7/3)] <;> norm_num [log_one]
  linarith only [price39Over35.1,price39Over35.2,price7Over6.1,price7Over6.2,
    price15Over7.1,price15Over7.2,price7Over3.1,price7Over3.2,
    log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawLong60 :
    ∃ w : ℝ, 0 ≤ w ∧ 214/195 * 0.16670 ≤ income (log 2/2) w 1 0.6 := by
  refine ⟨25/63,by norm_num,?_⟩
  rw [income,show (75:ℝ)/35 = 15/7 by norm_num]
  rw [cut_eval (z:=39/35),
    cut_eval (z:=189/125),
    cut_eval (z:=15/7),
    cut_eval (z:=63/25)] <;> norm_num [log_one]
  linarith only [price39Over35.1,price39Over35.2,price189Over125.1,price189Over125.2,
    log_two_gt_d9,log_two_lt_d9,price15Over7.1,price15Over7.2,
    price63Over25.1,price63Over25.2,log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawLong50 :
    ∃ w : ℝ, 0 ≤ w ∧ 214/195 * 0.146 ≤ income (log 2/2) w 1 0.5 := by
  refine ⟨4/11,by norm_num,?_⟩
  rw [income,show (75:ℝ)/35 = 15/7 by norm_num]
  rw [cut_eval (z:=39/35),
    cut_eval (z:=11/8),
    cut_eval (z:=15/7),
    cut_eval (z:=11/4)] <;> norm_num [log_one]
  linarith only [price39Over35.1,price39Over35.2,price11Over8.1,price11Over8.2,
    log_two_gt_d9,log_two_lt_d9,price15Over7.1,price15Over7.2,
    price11Over4.1,price11Over4.2,log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawLong40 :
    ∃ w : ℝ, 0 ≤ w ∧ 214/195 * 0.118 ≤ income (log 2/2) w 1 0.4 := by
  refine ⟨1/3,by norm_num,?_⟩
  rw [income,show (75:ℝ)/35 = 15/7 by norm_num]
  rw [cut_eval (z:=39/35),
    cut_eval (z:=6/5),
    cut_eval (z:=15/7),
    cut_eval (z:=3)] <;> norm_num [log_one]
  linarith only [price39Over35.1,price39Over35.2,price6Over5.1,price6Over5.2,
    log_two_gt_d9,log_two_lt_d9,price15Over7.1,price15Over7.2,
    log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawLong25 :
    ∃ w : ℝ, 0 ≤ w ∧ 214/195 * 0.074 ≤ income (log 2/2) w 1 0.25 := by
  refine ⟨1/5,by norm_num,?_⟩
  rw [income,show (75:ℝ)/35 = 15/7 by norm_num]
  rw [cut_eval (z:=39/35),
    cut_eval (z:=5/4),
    cut_eval (z:=15/7),
    cut_eval (z:=3)] <;> norm_num [log_one]
  linarith only [price39Over35.1,price39Over35.2,price5Over4.1,price5Over4.2,
    log_two_gt_d9,log_two_lt_d9,price15Over7.1,price15Over7.2,
    log_three_gt_d9,log_three_lt_d9]

end Q2

namespace Q4

def income (s w c d : ℝ) :=
  cut 1 (45/35) w c + cut (45/35) (90/35) w d + cut (45/35) (90/35) w (2*c-d) +
  cut (90/35) 3 w c - ((log (45/35) + 2*(log (90/35)-log (45/35)) + (log 3-log (90/35)))/2+s)*w

set_option maxHeartbeats 1500000 in
theorem rawShort80 :
    ∃ w : ℝ, 0 ≤ w ∧ 19/18 * 0.36188 ≤ income 0 w 1 0.8 := by
  refine ⟨16/29,by norm_num,?_⟩
  rw [income,show (45:ℝ)/35 = 9/7 by norm_num,show (90:ℝ)/35 = 18/7 by norm_num]
  rw [cut_eval (z:=9/7),
    cut_eval (z:=29/20),
    cut_eval (z:=87/40),
    cut_eval (z:=18/7)] <;> norm_num [log_one]
  linarith only [price9Over7.1,price9Over7.2,price29Over20.1,price29Over20.2,
    price87Over40.1,price87Over40.2,price18Over7.1,price18Over7.2,
    log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawShort75 :
    ∃ w : ℝ, 0 ≤ w ∧ 19/18 * 0.349 ≤ income 0 w 1 0.75 := by
  refine ⟨5/9,by norm_num,?_⟩
  rw [income,show (45:ℝ)/35 = 9/7 by norm_num,show (90:ℝ)/35 = 18/7 by norm_num]
  rw [cut_eval (z:=9/7),
    cut_eval (z:=27/20),
    cut_eval (z:=9/4),
    cut_eval (z:=18/7)] <;> norm_num [log_one]
  linarith only [price9Over7.1,price9Over7.2,price27Over20.1,price27Over20.2,
    price9Over4.1,price9Over4.2,price18Over7.1,price18Over7.2,
    log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawShort70 :
    ∃ w : ℝ, 0 ≤ w ∧ 19/18 * 0.334 ≤ income 0 w 1 0.7 := by
  refine ⟨6/11,by norm_num,?_⟩
  rw [income,show (45:ℝ)/35 = 9/7 by norm_num,show (90:ℝ)/35 = 18/7 by norm_num]
  rw [cut_eval (z:=9/7),
    cut_eval (z:=9/7),
    cut_eval (z:=143/60),
    cut_eval (z:=18/7)] <;> norm_num [log_one]
  linarith only [price9Over7.1,price9Over7.2,price143Over60.1,price143Over60.2,
    price18Over7.1,price18Over7.2,log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawShort60 :
    ∃ w : ℝ, 0 ≤ w ∧ 19/18 * 0.299 ≤ income 0 w 1 0.6 := by
  refine ⟨4/7,by norm_num,?_⟩
  rw [income,show (45:ℝ)/35 = 9/7 by norm_num,show (90:ℝ)/35 = 18/7 by norm_num]
  rw [cut_eval (z:=9/7),
    cut_eval (z:=9/7),
    cut_eval (z:=49/20),
    cut_eval (z:=18/7)] <;> norm_num [log_one]
  linarith only [price9Over7.1,price9Over7.2,price49Over20.1,price49Over20.2,
    price18Over7.1,price18Over7.2,log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawShort50 :
    ∃ w : ℝ, 0 ≤ w ∧ 19/18 * 0.264 ≤ income 0 w 1 0.5 := by
  refine ⟨3/5,by norm_num,?_⟩
  rw [income,show (45:ℝ)/35 = 9/7 by norm_num,show (90:ℝ)/35 = 18/7 by norm_num]
  rw [cut_eval (z:=9/7),
    cut_eval (z:=9/7),
    cut_eval (z:=5/2),
    cut_eval (z:=18/7)] <;> norm_num [log_one]
  linarith only [price9Over7.1,price9Over7.2,price5Over2.1,price5Over2.2,
    price18Over7.1,price18Over7.2,log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawShort25 :
    ∃ w : ℝ, 0 ≤ w ∧ 19/18 * 0.176 ≤ income 0 w 1 0.25 := by
  refine ⟨5/7,by norm_num,?_⟩
  rw [income,show (45:ℝ)/35 = 9/7 by norm_num,show (90:ℝ)/35 = 18/7 by norm_num]
  rw [cut_eval (z:=9/7),
    cut_eval (z:=9/7),
    cut_eval (z:=49/20),
    cut_eval (z:=18/7)] <;> norm_num [log_one]
  linarith only [price9Over7.1,price9Over7.2,price49Over20.1,price49Over20.2,
    price18Over7.1,price18Over7.2,log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawLong80 :
    ∃ w : ℝ, 0 ≤ w ∧ 19/18 * 0.19545 ≤ income (log 2/2) w 1 0.8 := by
  refine ⟨6/13,by norm_num,?_⟩
  rw [income,show (45:ℝ)/35 = 9/7 by norm_num,show (90:ℝ)/35 = 18/7 by norm_num]
  rw [cut_eval (z:=9/7),
    cut_eval (z:=26/15),
    cut_eval (z:=18/7),
    cut_eval (z:=18/7)] <;> norm_num [log_one]
  linarith only [price9Over7.1,price9Over7.2,price26Over15.1,price26Over15.2,
    log_two_gt_d9,log_two_lt_d9,price18Over7.1,price18Over7.2,
    log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawLong70 :
    ∃ w : ℝ, 0 ≤ w ∧ 19/18 * 0.177 ≤ income (log 2/2) w 1 0.7 := by
  refine ⟨2/5,by norm_num,?_⟩
  rw [income,show (45:ℝ)/35 = 9/7 by norm_num,show (90:ℝ)/35 = 18/7 by norm_num]
  rw [cut_eval (z:=9/7),
    cut_eval (z:=7/4),
    cut_eval (z:=18/7),
    cut_eval (z:=18/7)] <;> norm_num [log_one]
  linarith only [price9Over7.1,price9Over7.2,price7Over4.1,price7Over4.2,
    log_two_gt_d9,log_two_lt_d9,price18Over7.1,price18Over7.2,
    log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawLong60 :
    ∃ w : ℝ, 0 ≤ w ∧ 19/18 * 0.158 ≤ income (log 2/2) w 1 0.6 := by
  refine ⟨3/8,by norm_num,?_⟩
  rw [income,show (45:ℝ)/35 = 9/7 by norm_num,show (90:ℝ)/35 = 18/7 by norm_num]
  rw [cut_eval (z:=9/7),
    cut_eval (z:=8/5),
    cut_eval (z:=18/7),
    cut_eval (z:=8/3)] <;> norm_num [log_one]
  linarith only [price9Over7.1,price9Over7.2,price8Over5.1,price8Over5.2,
    log_two_gt_d9,log_two_lt_d9,price18Over7.1,price18Over7.2,
    price8Over3.1,price8Over3.2,log_three_gt_d9,log_three_lt_d9]

set_option maxHeartbeats 1500000 in
theorem rawLong50 :
    ∃ w : ℝ, 0 ≤ w ∧ 19/18 * 0.134 ≤ income (log 2/2) w 1 0.5 := by
  refine ⟨1/3,by norm_num,?_⟩
  rw [income,show (45:ℝ)/35 = 9/7 by norm_num,show (90:ℝ)/35 = 18/7 by norm_num]
  rw [cut_eval (z:=9/7),
    cut_eval (z:=3/2),
    cut_eval (z:=18/7),
    cut_eval (z:=3)] <;> norm_num [log_one]
  linarith only [price9Over7.1,price9Over7.2,price3Over2.1,price3Over2.2,
    log_two_gt_d9,log_two_lt_d9,price18Over7.1,price18Over7.2,
    log_three_gt_d9,log_three_lt_d9]

end Q4

end CubesFive
end
