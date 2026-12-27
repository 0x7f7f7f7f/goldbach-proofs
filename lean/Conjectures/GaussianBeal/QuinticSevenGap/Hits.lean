import Conjectures.GaussianBeal.QuinticSevenGap.TableProof0
import Conjectures.GaussianBeal.QuinticSevenGap.TableProof1
import Conjectures.GaussianBeal.QuinticSevenGap.TableProof2

namespace QSG

theorem hit0 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v0 x y) (Nat.mod (pre0 a b) 37)).testBit (420*j+i) = true := by
  rw [v0,cg0_0,cg0_1,cg0_2]
  exact gate_bit (p := 37) (e := 6) (t := 17) (r := 3592981676809929) (s := 5217558744851549) (o := 5623225403882350)
    (by unfold params; decide) tabProof37 hi hj surv

theorem hit1 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v1 x y) (Nat.mod (pre1 a b) 37)).testBit (420*j+i) = true := by
  rw [v1,cg1_0,cg1_1,cg1_2]
  exact gate_bit (p := 37) (e := 31) (t := 17) (r := 3592981676809929) (s := 4336506168483944) (o := 6952210464952174)
    (by unfold params; decide) tabProof37 hi hj surv

theorem hit2 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v2 x y) (Nat.mod (pre0 a b) 61)).testBit (420*j+i) = true := by
  rw [v2,cg2_0,cg2_1,cg2_2]
  exact gate_bit (p := 61) (e := 11) (t := 11) (r := 3592981676809929) (s := 5217558744851549) (o := 5623225403882350)
    (by unfold params; decide) tabProof61 hi hj surv

theorem hit3 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v3 x y) (Nat.mod (pre1 a b) 61)).testBit (420*j+i) = true := by
  rw [v3,cg3_0,cg3_1,cg3_2]
  exact gate_bit (p := 61) (e := 50) (t := 11) (r := 3592981676809929) (s := 4336506168483944) (o := 6952210464952174)
    (by unfold params; decide) tabProof61 hi hj surv

theorem hit4 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v4 x y) (Nat.mod (pre0 a b) 73)).testBit (420*j+i) = true := by
  rw [v4,cg4_0,cg4_1,cg4_2]
  exact gate_bit (p := 73) (e := 27) (t := 9) (r := 3592981676809929) (s := 5217558744851549) (o := 5623225403882350)
    (by unfold params; decide) tabProof73 hi hj surv

theorem hit5 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v5 x y) (Nat.mod (pre1 a b) 73)).testBit (420*j+i) = true := by
  rw [v5,cg5_0,cg5_1,cg5_2]
  exact gate_bit (p := 73) (e := 46) (t := 9) (r := 3592981676809929) (s := 4336506168483944) (o := 6952210464952174)
    (by unfold params; decide) tabProof73 hi hj surv

theorem hit6 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v6 x y) (Nat.mod (pre0 a b) 97)).testBit (420*j+i) = true := by
  rw [v6,cg6_0,cg6_1,cg6_2]
  exact gate_bit (p := 97) (e := 22) (t := 7) (r := 3592981676809929) (s := 5217558744851549) (o := 5623225403882350)
    (by unfold params; decide) tabProof97 hi hj surv

theorem hit7 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v7 x y) (Nat.mod (pre1 a b) 97)).testBit (420*j+i) = true := by
  rw [v7,cg7_0,cg7_1,cg7_2]
  exact gate_bit (p := 97) (e := 75) (t := 7) (r := 3592981676809929) (s := 4336506168483944) (o := 6952210464952174)
    (by unfold params; decide) tabProof97 hi hj surv

theorem hit8 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v8 x y) (Nat.mod (pre0 a b) 109)).testBit (420*j+i) = true := by
  rw [v8,cg8_0,cg8_1,cg8_2]
  exact gate_bit (p := 109) (e := 33) (t := 6) (r := 3592981676809929) (s := 5217558744851549) (o := 5623225403882350)
    (by unfold params; decide) tabProof109 hi hj surv

theorem hit9 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v9 x y) (Nat.mod (pre1 a b) 109)).testBit (420*j+i) = true := by
  rw [v9,cg9_0,cg9_1,cg9_2]
  exact gate_bit (p := 109) (e := 76) (t := 6) (r := 3592981676809929) (s := 4336506168483944) (o := 6952210464952174)
    (by unfold params; decide) tabProof109 hi hj surv

theorem hit10 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v10 x y) (Nat.mod (pre0 a b) 157)).testBit (420*j+i) = true := by
  rw [v10,cg10_0,cg10_1,cg10_2]
  exact gate_bit (p := 157) (e := 28) (t := 4) (r := 3592981676809929) (s := 5217558744851549) (o := 5623225403882350)
    (by unfold params; decide) tabProof157 hi hj surv

theorem hit11 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v11 x y) (Nat.mod (pre1 a b) 157)).testBit (420*j+i) = true := by
  rw [v11,cg11_0,cg11_1,cg11_2]
  exact gate_bit (p := 157) (e := 129) (t := 4) (r := 3592981676809929) (s := 4336506168483944) (o := 6952210464952174)
    (by unfold params; decide) tabProof157 hi hj surv

theorem hit12 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v12 x y) (Nat.mod (pre0 a b) 181)).testBit (420*j+i) = true := by
  rw [v12,cg12_0,cg12_1,cg12_2]
  exact gate_bit (p := 181) (e := 19) (t := 4) (r := 3592981676809929) (s := 5217558744851549) (o := 5623225403882350)
    (by unfold params; decide) tabProof181 hi hj surv

theorem hit13 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v13 x y) (Nat.mod (pre1 a b) 181)).testBit (420*j+i) = true := by
  rw [v13,cg13_0,cg13_1,cg13_2]
  exact gate_bit (p := 181) (e := 162) (t := 4) (r := 3592981676809929) (s := 4336506168483944) (o := 6952210464952174)
    (by unfold params; decide) tabProof181 hi hj surv

theorem hit14 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v14 x y) (Nat.mod (pre0 a b) 193)).testBit (420*j+i) = true := by
  rw [v14,cg14_0,cg14_1,cg14_2]
  exact gate_bit (p := 193) (e := 81) (t := 4) (r := 3592981676809929) (s := 5217558744851549) (o := 5623225403882350)
    (by unfold params; decide) tabProof193 hi hj surv

theorem hit15 {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight (v15 x y) (Nat.mod (pre1 a b) 193)).testBit (420*j+i) = true := by
  rw [v15,cg15_0,cg15_1,cg15_2]
  exact gate_bit (p := 193) (e := 112) (t := 4) (r := 3592981676809929) (s := 4336506168483944) (o := 6952210464952174)
    (by unfold params; decide) tabProof193 hi hj surv

theorem joinHits {u v n : Nat} (hu : u.testBit n = true) (hv : v.testBit n = true) :
    (Nat.land u v).testBit n = true := by
  change (u &&& v).testBit n = true
  rw [Nat.testBit_and,hu,hv]; rfl

theorem screen1_hit {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (screen1 x y a b).testBit (420*j+i) = true :=
  (joinHits (joinHits (joinHits (joinHits (joinHits (joinHits (joinHits (joinHits (joinHits (joinHits (joinHits (joinHits (joinHits (start_bit hi hj)
    (hit0 hi hj surv))
    (hit1 hi hj surv))
    (hit2 hi hj surv))
    (hit3 hi hj surv))
    (hit4 hi hj surv))
    (hit5 hi hj surv))
    (hit6 hi hj surv))
    (hit7 hi hj surv))
    (hit8 hi hj surv))
    (hit9 hi hj surv))
    (hit10 hi hj surv))
    (hit11 hi hj surv))
    (hit12 hi hj surv))

theorem screen2_hit {x y a b i j old : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j))
    (prev : old.testBit (420*j+i) = true) :
    (screen2 x y a b old).testBit (420*j+i) = true :=
  (joinHits (joinHits (joinHits prev
    (hit13 hi hj surv))
    (hit14 hi hj surv))
    (hit15 hi hj surv))


end QSG
