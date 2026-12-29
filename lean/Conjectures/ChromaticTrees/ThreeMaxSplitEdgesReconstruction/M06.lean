import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M05
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

noncomputable section

-- === StanleyM3.HFT.Row6 ===
section
/-! Explicit identities for the eight unordered trees in the small-index table. -/
namespace StanleyM3.HFT.Small
open RTree Polynomial

open Cert

set_option maxHeartbeats 2000000 in
def l6 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + z 3 0 (by decide) * z 3 1 (by decide)) * X ^ 1 + C (2 * z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 2 + C (2 * z 3 0 (by decide)) * X ^ 3 + C (1) * X ^ 4
set_option maxHeartbeats 2000000 in
def f6_1 : Polynomial (Low 3) := C (z 3 0 (by decide)) + C (1) * X ^ 1
set_option maxHeartbeats 2000000 in
def f6_2 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) + C (z 3 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
set_option maxHeartbeats 2000000 in
def f6_3 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (2 * z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
set_option maxHeartbeats 2000000 in
def f6_4 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 1 + C (z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
set_option maxHeartbeats 2000000 in
def f6_5 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 2 (by decide) + -1 * z 3 1 (by decide) * z 3 1 (by decide)) + C (-1 * z 3 0 (by decide) * z 3 1 (by decide)) * X ^ 1 + C (z 3 0 (by decide) * z 3 0 (by decide) + -1 * z 3 1 (by decide)) * X ^ 2 + C (z 3 0 (by decide)) * X ^ 3
set_option maxHeartbeats 2000000 in
def f6_7 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 2 (by decide) + -1 * z 3 1 (by decide) * z 3 1 (by decide)) + C (z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) * X ^ 1 + C (-1 * z 3 0 (by decide) * z 3 0 (by decide) + -1 * z 3 1 (by decide)) * X ^ 2
set_option maxHeartbeats 2000000 in
def f6_8 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (-1 * z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (-1 * z 3 0 (by decide)) * X ^ 2
set_option maxHeartbeats 2000000 in
def b6 : Polynomial (Low 3) := f6_1 * f6_2 * f6_3 * f6_4 * f6_5 * f6_7 * f6_8

set_option maxHeartbeats 2000000 in
theorem core6 : l6.map (inc 3) = t6.L := by
  rw [L6]
  simp (config := {decide := true}) only [l6,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

set_option maxHeartbeats 2000000 in
theorem monic6 : l6.Monic :=
  monic_of_injective (inc_injective 3) (by rw [core6]; exact L_monic _)

set_option maxHeartbeats 2000000 in
theorem deg6 : l6.natDegree = 4 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 3),core6,L_degree,order6]

set_option maxHeartbeats 2000000 in
theorem partners6 (y : RTree) (hy : y.order ≤ 4) (hne : y ≠ t6) :
    Supplies t6.D y.D (b6.map (inc 3)) := by
  rcases class4 y hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hv : (f6_1.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _
    left
    have e : t1.D = f6_1.map (inc 3) := by
      rw [D1]
      simp (config := {decide := true}) only [f6_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f6_2.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
    left
    have e : t2.D = f6_2.map (inc 3) := by
      rw [D2]
      simp (config := {decide := true}) only [f6_2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f6_3.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    left
    have e : t3.D = f6_3.map (inc 3) := by
      rw [D3]
      simp (config := {decide := true}) only [f6_3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f6_4.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    left
    have e : t4.D = f6_4.map (inc 3) := by
      rw [D4]
      simp (config := {decide := true}) only [f6_4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f6_5.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D5,D6]
    simp (config := {decide := true}) only [f6_5,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · exact (hne rfl).elim
  · have hv : (f6_7.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D7,D6]
    simp (config := {decide := true}) only [f6_7,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · have hv : (f6_8.map (inc 3)) ∣ b6.map (inc 3) := by
      unfold b6
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_left _ _
    refine Or.inr ⟨_,1,?_,hv⟩
    rw [D8,D6]
    simp (config := {decide := true}) only [f6_8,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring

set_option maxHeartbeats 2000000 in
theorem bound6 : (derivative l6 * b6).natDegree ≤ 19 := by
  have ha : b6.natDegree ≤ 16 := by
    unfold b6 f6_1 f6_2 f6_3 f6_4 f6_5 f6_7 f6_8
    compute_degree!
  have hb := natDegree_derivative_le l6
  rw [deg6] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

set_option maxHeartbeats 2000000 in
def c6 : F[X] := C (18) * X ^ 1 + C (13) * X ^ 2 + C (4) * X ^ 3 + C (1) * X ^ 4
set_option maxHeartbeats 2000000 in
def h6_0 : F[X] := C (79) * X ^ 0 + C (29) * X ^ 1 + C (40) * X ^ 2 + C (10) * X ^ 3
set_option maxHeartbeats 2000000 in
def h6_1 : F[X] := C (77) * X ^ 0 + C (91) * X ^ 2 + C (93) * X ^ 3
set_option maxHeartbeats 2000000 in
def h6_2 : F[X] := C (37) * X ^ 0 + C (70) * X ^ 1 + C (51) * X ^ 2 + C (59) * X ^ 3
set_option maxHeartbeats 2000000 in
def h6_3 : F[X] := C (48) * X ^ 0 + C (91) * X ^ 1 + C (58) * X ^ 2 + C (26) * X ^ 3
set_option maxHeartbeats 2000000 in
def h6_4 : F[X] := C (28) * X ^ 0 + C (69) * X ^ 1 + C (54) * X ^ 2 + C (43) * X ^ 3

set_option maxHeartbeats 2000000 in
theorem specL6 : l6.map (sample 3) = c6 := by
  simp (config := {decide := true}) only [l6,c6,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

set_option maxHeartbeats 2000000 in
theorem specB6 : (derivative l6 * b6).map (sample 3) = h6_0 + c6 * (h6_1 + c6 * (h6_2 + c6 * (h6_3 + c6 * (h6_4)))) := by
  rw [Polynomial.map_mul, ← derivative_map, specL6]
  calc
    _ = (h6_0 + c6 * (h6_1 + c6 * (h6_2 + c6 * (h6_3 + c6 * (h6_4))))) + 101 * (922177 + -1251541 * X + -24168423 * X ^ 2 + -42485172 * X ^ 3 + -25823105 * X ^ 4 + -3268133 * X ^ 5 + 4833792 * X ^ 6 + 3733499 * X ^ 7 + 852267 * X ^ 8 + -420740 * X ^ 9 + -538659 * X ^ 10 + -335347 * X ^ 11 + -139028 * X ^ 12 + -43695 * X ^ 13 + -10476 * X ^ 14 + -1676 * X ^ 15 + -148 * X ^ 16 + 19 * X ^ 17 + 10 * X ^ 18 + X ^ 19) := by
      simp (config := {decide := true}) only [b6,f6_1,f6_2,f6_3,f6_4,f6_5,f6_7,f6_8,c6,h6_0,h6_1,h6_2,h6_3,h6_4,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

set_option maxHeartbeats 2000000 in
theorem degree_preserved6 :
    (derivative l6 * b6).natDegree = 19 ∧
    ((derivative l6 * b6).map (sample 3)).natDegree = 19 := by
  have h : ((derivative l6 * b6).map (sample 3)).coeff 19 = 43 := by
    have e : (derivative l6 * b6).map (sample 3) = C (79) * X ^ 0 + C (1) * X ^ 1 + C (1) * X ^ 3 + C (74) * X ^ 4 + C (70) * X ^ 5 + C (70) * X ^ 6 + C (62) * X ^ 7 + C (41) * X ^ 8 + C (71) * X ^ 9 + C (51) * X ^ 10 + C (8) * X ^ 11 + C (50) * X ^ 12 + C (71) * X ^ 13 + C (87) * X ^ 14 + C (99) * X ^ 15 + C (65) * X ^ 16 + C (25) * X ^ 17 + C (35) * X ^ 18 + C (43) * X ^ 19 := by
      rw [specB6]
      calc
        (h6_0 + c6 * (h6_1 + c6 * (h6_2 + c6 * (h6_3 + c6 * (h6_4))))) = (C (79) * X ^ 0 + C (1) * X ^ 1 + C (1) * X ^ 3 + C (74) * X ^ 4 + C (70) * X ^ 5 + C (70) * X ^ 6 + C (62) * X ^ 7 + C (41) * X ^ 8 + C (71) * X ^ 9 + C (51) * X ^ 10 + C (8) * X ^ 11 + C (50) * X ^ 12 + C (71) * X ^ 13 + C (87) * X ^ 14 + C (99) * X ^ 15 + C (65) * X ^ 16 + C (25) * X ^ 17 + C (35) * X ^ 18 + C (43) * X ^ 19) + 101 * (14 * X + 129 * X ^ 2 + 3187 * X ^ 3 + 40993 * X ^ 4 + 177417 * X ^ 5 + 405460 * X ^ 6 + 622365 * X ^ 7 + 700928 * X ^ 8 + 602785 * X ^ 9 + 408030 * X ^ 10 + 222285 * X ^ 11 + 98692 * X ^ 12 + 35924 * X ^ 13 + 10707 * X ^ 14 + 2585 * X ^ 15 + 495 * X ^ 16 + 72 * X ^ 17 + 7 * X ^ 18) := by
          simp (config := {decide := true}) only [c6,h6_0,h6_1,h6_2,h6_3,h6_4,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 3) (p := derivative l6 * b6)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound6) (h.symm ▸ (by decide : (43 : F) ≠ 0))
  exact ⟨le_antisymm bound6 (hb.ge.trans ha),hb⟩

set_option maxHeartbeats 2000000 in
theorem columns6 :
    column c6 (h6_0 + c6 * (h6_1 + c6 * (h6_2 + c6 * (h6_3 + c6 * (h6_4))))) 0 = left6 ∧
    column c6 (h6_0 + c6 * (h6_1 + c6 * (h6_2 + c6 * (h6_3 + c6 * (h6_4))))) 1 = right6 := by
  have hm : c6.Monic := specL6 ▸ monic6.map _
  have hd : c6.natDegree = 4 := by rw [← specL6,monic6.natDegree_map,deg6]
  have h0 : h6_0.natDegree < c6.natDegree := by rw [hd]; unfold h6_0; compute_degree!
  have h1 : h6_1.natDegree < c6.natDegree := by rw [hd]; unfold h6_1; compute_degree!
  have h2 : h6_2.natDegree < c6.natDegree := by rw [hd]; unfold h6_2; compute_degree!
  have h3 : h6_3.natDegree < c6.natDegree := by rw [hd]; unfold h6_3; compute_degree!
  have h4 : h6_4.natDegree < c6.natDegree := by rw [hd]; unfold h6_4; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1,column_low hm h2,column_low hm h3,column_low hm h4]
  simp (config := {decide := true}) only [h6_0,h6_1,h6_2,h6_3,h6_4,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left6,right6]
  all_goals constructor <;> ring

set_option maxHeartbeats 2000000 in
theorem row6 : Row t6 3 l6 b6 4 0 1 := by
  refine ⟨order6,core6,monic6,deg6,partners6,bound6.trans_lt (by decide),?_,?_⟩
  · rw [specL6,specB6,columns6.1]
    have e : left6 = C (79) * X ^ 0 + C (77) * X ^ 1 + C (37) * X ^ 2 + C (48) * X ^ 3 + C (28) * X ^ 4 := by simp (config := {decide := true}) only [left6,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL6,specB6,columns6.1,columns6.2]
    exact coprime6

end StanleyM3.HFT.Small
end

-- === StanleyM3.HFT.Row7 ===
section
/-! Explicit identities for the eight unordered trees in the small-index table. -/
namespace StanleyM3.HFT.Small
open RTree Polynomial

open Cert

set_option maxHeartbeats 2000000 in
def l7 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) * X ^ 1 + C (z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 2 + C (2 * z 3 0 (by decide)) * X ^ 3 + C (1) * X ^ 4
set_option maxHeartbeats 2000000 in
def f7_1 : Polynomial (Low 3) := C (z 3 0 (by decide)) + C (1) * X ^ 1
set_option maxHeartbeats 2000000 in
def f7_2 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) + C (z 3 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
set_option maxHeartbeats 2000000 in
def f7_3 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (2 * z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
set_option maxHeartbeats 2000000 in
def f7_4 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 1 + C (z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
set_option maxHeartbeats 2000000 in
def f7_5 : Polynomial (Low 3) := C (-2 * z 3 0 (by decide) * z 3 1 (by decide) + -1 * z 3 2 (by decide)) + C (2 * z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (z 3 0 (by decide)) * X ^ 2
set_option maxHeartbeats 2000000 in
def f7_6 : Polynomial (Low 3) := C (-1 * z 3 0 (by decide) * z 3 2 (by decide) + z 3 1 (by decide) * z 3 1 (by decide)) + C (-1 * z 3 0 (by decide) * z 3 1 (by decide) + -1 * z 3 2 (by decide)) * X ^ 1 + C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 2
set_option maxHeartbeats 2000000 in
def f7_8 : Polynomial (Low 3) := C (-1 * z 3 0 (by decide) * z 3 2 (by decide) + z 3 1 (by decide) * z 3 1 (by decide)) + C (z 3 1 (by decide)) * X ^ 2 + C (-1 * z 3 0 (by decide)) * X ^ 3
set_option maxHeartbeats 2000000 in
def b7 : Polynomial (Low 3) := f7_1 * f7_2 * f7_3 * f7_4 * f7_5 * f7_6 * f7_8

set_option maxHeartbeats 2000000 in
theorem core7 : l7.map (inc 3) = t7.L := by
  rw [L7]
  simp (config := {decide := true}) only [l7,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

set_option maxHeartbeats 2000000 in
theorem monic7 : l7.Monic :=
  monic_of_injective (inc_injective 3) (by rw [core7]; exact L_monic _)

set_option maxHeartbeats 2000000 in
theorem deg7 : l7.natDegree = 4 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 3),core7,L_degree,order7]

set_option maxHeartbeats 2000000 in
theorem partners7 (y : RTree) (hy : y.order ≤ 4) (hne : y ≠ t7) :
    Supplies t7.D y.D (b7.map (inc 3)) := by
  rcases class4 y hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hv : (f7_1.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _
    left
    have e : t1.D = f7_1.map (inc 3) := by
      rw [D1]
      simp (config := {decide := true}) only [f7_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f7_2.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
    left
    have e : t2.D = f7_2.map (inc 3) := by
      rw [D2]
      simp (config := {decide := true}) only [f7_2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f7_3.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    left
    have e : t3.D = f7_3.map (inc 3) := by
      rw [D3]
      simp (config := {decide := true}) only [f7_3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f7_4.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    left
    have e : t4.D = f7_4.map (inc 3) := by
      rw [D4]
      simp (config := {decide := true}) only [f7_4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f7_5.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    refine Or.inr ⟨_,1,?_,hv⟩
    rw [D5,D7]
    simp (config := {decide := true}) only [f7_5,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · have hv : (f7_6.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D6,D7]
    simp (config := {decide := true}) only [f7_6,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · exact (hne rfl).elim
  · have hv : (f7_8.map (inc 3)) ∣ b7.map (inc 3) := by
      unfold b7
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_left _ _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D8,D7]
    simp (config := {decide := true}) only [f7_8,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring

set_option maxHeartbeats 2000000 in
theorem bound7 : (derivative l7 * b7).natDegree ≤ 19 := by
  have ha : b7.natDegree ≤ 16 := by
    unfold b7 f7_1 f7_2 f7_3 f7_4 f7_5 f7_6 f7_8
    compute_degree!
  have hb := natDegree_derivative_le l7
  rw [deg7] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

set_option maxHeartbeats 2000000 in
def c7 : F[X] := C (39) * X ^ 1 + C (4) * X ^ 2 + C (4) * X ^ 3 + C (1) * X ^ 4
set_option maxHeartbeats 2000000 in
def h7_0 : F[X] := C (88) * X ^ 0 + C (66) * X ^ 1 + C (66) * X ^ 2 + C (67) * X ^ 3
set_option maxHeartbeats 2000000 in
def h7_1 : F[X] := C (69) * X ^ 0 + C (6) * X ^ 1 + C (38) * X ^ 2 + C (85) * X ^ 3
set_option maxHeartbeats 2000000 in
def h7_2 : F[X] := C (59) * X ^ 0 + C (65) * X ^ 1 + C (97) * X ^ 2 + C (32) * X ^ 3
set_option maxHeartbeats 2000000 in
def h7_3 : F[X] := C (98) * X ^ 0 + C (70) * X ^ 1 + C (11) * X ^ 2 + C (31) * X ^ 3
set_option maxHeartbeats 2000000 in
def h7_4 : F[X] := C (77) * X ^ 0 + C (24) * X ^ 1 + C (47) * X ^ 2 + C (58) * X ^ 3

set_option maxHeartbeats 2000000 in
theorem specL7 : l7.map (sample 3) = c7 := by
  simp (config := {decide := true}) only [l7,c7,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

set_option maxHeartbeats 2000000 in
theorem specB7 : (derivative l7 * b7).map (sample 3) = h7_0 + c7 * (h7_1 + c7 * (h7_2 + c7 * (h7_3 + c7 * (h7_4)))) := by
  rw [Polynomial.map_mul, ← derivative_map, specL7]
  calc
    _ = (h7_0 + c7 * (h7_1 + c7 * (h7_2 + c7 * (h7_3 + c7 * (h7_4))))) + 101 * (-2949506 + 17689278 * X + 4649967 * X ^ 2 + 36997228 * X ^ 3 + 5517967 * X ^ 4 + 1035999 * X ^ 5 + -1320917 * X ^ 6 + -6027227 * X ^ 7 + -2346652 * X ^ 8 + -1256604 * X ^ 9 + -494684 * X ^ 10 + -132321 * X ^ 11 + -59200 * X ^ 12 + -18789 * X ^ 13 + -6947 * X ^ 14 + -2637 * X ^ 15 + -625 * X ^ 16 + -144 * X ^ 17 + -27 * X ^ 18 + -2 * X ^ 19) := by
      simp (config := {decide := true}) only [b7,f7_1,f7_2,f7_3,f7_4,f7_5,f7_6,f7_8,c7,h7_0,h7_1,h7_2,h7_3,h7_4,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

set_option maxHeartbeats 2000000 in
theorem degree_preserved7 :
    (derivative l7 * b7).natDegree = 19 ∧
    ((derivative l7 * b7).map (sample 3)).natDegree = 19 := by
  have h : ((derivative l7 * b7).map (sample 3)).coeff 19 = 58 := by
    have e : (derivative l7 * b7).map (sample 3) = C (88) * X ^ 0 + C (30) * X ^ 1 + C (21) * X ^ 2 + C (48) * X ^ 3 + C (90) * X ^ 4 + C (36) * X ^ 5 + C (65) * X ^ 6 + C (80) * X ^ 7 + C (75) * X ^ 8 + C (31) * X ^ 9 + C (18) * X ^ 10 + C (59) * X ^ 11 + C (18) * X ^ 12 + C (62) * X ^ 13 + C (14) * X ^ 14 + C (37) * X ^ 15 + C (54) * X ^ 16 + C (66) * X ^ 18 + C (58) * X ^ 19 := by
      rw [specB7]
      calc
        (h7_0 + c7 * (h7_1 + c7 * (h7_2 + c7 * (h7_3 + c7 * (h7_4))))) = (C (88) * X ^ 0 + C (30) * X ^ 1 + C (21) * X ^ 2 + C (48) * X ^ 3 + C (90) * X ^ 4 + C (36) * X ^ 5 + C (65) * X ^ 6 + C (80) * X ^ 7 + C (75) * X ^ 8 + C (31) * X ^ 9 + C (18) * X ^ 10 + C (59) * X ^ 11 + C (18) * X ^ 12 + C (62) * X ^ 13 + C (14) * X ^ 14 + C (37) * X ^ 15 + C (54) * X ^ 16 + C (66) * X ^ 18 + C (58) * X ^ 19) + 101 * (27 * X + 894 * X ^ 2 + 58736 * X ^ 3 + 1824422 * X ^ 4 + 1313001 * X ^ 5 + 2179741 * X ^ 6 + 2458279 * X ^ 7 + 1383169 * X ^ 8 + 1028041 * X ^ 9 + 480815 * X ^ 10 + 212468 * X ^ 11 + 85741 * X ^ 12 + 26984 * X ^ 13 + 8029 * X ^ 14 + 2038 * X ^ 15 + 403 * X ^ 16 + 72 * X ^ 17 + 9 * X ^ 18) := by
          simp (config := {decide := true}) only [c7,h7_0,h7_1,h7_2,h7_3,h7_4,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 3) (p := derivative l7 * b7)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound7) (h.symm ▸ (by decide : (58 : F) ≠ 0))
  exact ⟨le_antisymm bound7 (hb.ge.trans ha),hb⟩

set_option maxHeartbeats 2000000 in
theorem columns7 :
    column c7 (h7_0 + c7 * (h7_1 + c7 * (h7_2 + c7 * (h7_3 + c7 * (h7_4))))) 0 = left7 ∧
    column c7 (h7_0 + c7 * (h7_1 + c7 * (h7_2 + c7 * (h7_3 + c7 * (h7_4))))) 1 = right7 := by
  have hm : c7.Monic := specL7 ▸ monic7.map _
  have hd : c7.natDegree = 4 := by rw [← specL7,monic7.natDegree_map,deg7]
  have h0 : h7_0.natDegree < c7.natDegree := by rw [hd]; unfold h7_0; compute_degree!
  have h1 : h7_1.natDegree < c7.natDegree := by rw [hd]; unfold h7_1; compute_degree!
  have h2 : h7_2.natDegree < c7.natDegree := by rw [hd]; unfold h7_2; compute_degree!
  have h3 : h7_3.natDegree < c7.natDegree := by rw [hd]; unfold h7_3; compute_degree!
  have h4 : h7_4.natDegree < c7.natDegree := by rw [hd]; unfold h7_4; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1,column_low hm h2,column_low hm h3,column_low hm h4]
  simp (config := {decide := true}) only [h7_0,h7_1,h7_2,h7_3,h7_4,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left7,right7]
  all_goals constructor <;> ring

set_option maxHeartbeats 2000000 in
theorem row7 : Row t7 3 l7 b7 4 0 1 := by
  refine ⟨order7,core7,monic7,deg7,partners7,bound7.trans_lt (by decide),?_,?_⟩
  · rw [specL7,specB7,columns7.1]
    have e : left7 = C (88) * X ^ 0 + C (69) * X ^ 1 + C (59) * X ^ 2 + C (98) * X ^ 3 + C (77) * X ^ 4 := by simp (config := {decide := true}) only [left7,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL7,specB7,columns7.1,columns7.2]
    exact coprime7

end StanleyM3.HFT.Small
end

-- === StanleyM3.HFT.Row8 ===
section
/-! Explicit identities for the eight unordered trees in the small-index table. -/
namespace StanleyM3.HFT.Small
open RTree Polynomial

open Cert

set_option maxHeartbeats 2000000 in
def l8 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) * X ^ 1 + C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 2 + C (z 3 0 (by decide)) * X ^ 3 + C (1) * X ^ 4
set_option maxHeartbeats 2000000 in
def f8_1 : Polynomial (Low 3) := C (z 3 0 (by decide)) + C (1) * X ^ 1
set_option maxHeartbeats 2000000 in
def f8_2 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) + C (z 3 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
set_option maxHeartbeats 2000000 in
def f8_3 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (2 * z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
set_option maxHeartbeats 2000000 in
def f8_4 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 1 + C (z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
set_option maxHeartbeats 2000000 in
def f8_5 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 2 (by decide) + -1 * z 3 1 (by decide) * z 3 1 (by decide)) + C (-2 * z 3 0 (by decide) * z 3 1 (by decide) + -1 * z 3 2 (by decide)) * X ^ 1 + C (2 * z 3 0 (by decide) * z 3 0 (by decide) + -1 * z 3 1 (by decide)) * X ^ 2 + C (2 * z 3 0 (by decide)) * X ^ 3
set_option maxHeartbeats 2000000 in
def f8_6 : Polynomial (Low 3) := C (-1 * z 3 0 (by decide) * z 3 1 (by decide) + -1 * z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (z 3 0 (by decide)) * X ^ 2
set_option maxHeartbeats 2000000 in
def f8_7 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 2 (by decide) + -1 * z 3 1 (by decide) * z 3 1 (by decide)) + C (-1 * z 3 1 (by decide)) * X ^ 2 + C (z 3 0 (by decide)) * X ^ 3
set_option maxHeartbeats 2000000 in
def b8 : Polynomial (Low 3) := f8_1 * f8_2 * f8_3 * f8_4 * f8_5 * f8_6 * f8_7

set_option maxHeartbeats 2000000 in
theorem core8 : l8.map (inc 3) = t8.L := by
  rw [L8]
  simp (config := {decide := true}) only [l8,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

set_option maxHeartbeats 2000000 in
theorem monic8 : l8.Monic :=
  monic_of_injective (inc_injective 3) (by rw [core8]; exact L_monic _)

set_option maxHeartbeats 2000000 in
theorem deg8 : l8.natDegree = 4 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 3),core8,L_degree,order8]

set_option maxHeartbeats 2000000 in
theorem partners8 (y : RTree) (hy : y.order ≤ 4) (hne : y ≠ t8) :
    Supplies t8.D y.D (b8.map (inc 3)) := by
  rcases class4 y hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hv : (f8_1.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _
    left
    have e : t1.D = f8_1.map (inc 3) := by
      rw [D1]
      simp (config := {decide := true}) only [f8_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f8_2.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
    left
    have e : t2.D = f8_2.map (inc 3) := by
      rw [D2]
      simp (config := {decide := true}) only [f8_2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f8_3.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    left
    have e : t3.D = f8_3.map (inc 3) := by
      rw [D3]
      simp (config := {decide := true}) only [f8_3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f8_4.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    left
    have e : t4.D = f8_4.map (inc 3) := by
      rw [D4]
      simp (config := {decide := true}) only [f8_4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f8_5.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D5,D8]
    simp (config := {decide := true}) only [f8_5,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · have hv : (f8_6.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    refine Or.inr ⟨_,1,?_,hv⟩
    rw [D6,D8]
    simp (config := {decide := true}) only [f8_6,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · have hv : (f8_7.map (inc 3)) ∣ b8.map (inc 3) := by
      unfold b8
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_left _ _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D7,D8]
    simp (config := {decide := true}) only [f8_7,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · exact (hne rfl).elim

set_option maxHeartbeats 2000000 in
theorem bound8 : (derivative l8 * b8).natDegree ≤ 20 := by
  have ha : b8.natDegree ≤ 17 := by
    unfold b8 f8_1 f8_2 f8_3 f8_4 f8_5 f8_6 f8_7
    compute_degree!
  have hb := natDegree_derivative_le l8
  rw [deg8] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

set_option maxHeartbeats 2000000 in
def c8 : F[X] := C (39) * X ^ 1 + C (9) * X ^ 2 + C (2) * X ^ 3 + C (1) * X ^ 4
set_option maxHeartbeats 2000000 in
def h8_0 : F[X] := C (14) * X ^ 0 + C (11) * X ^ 1 + C (81) * X ^ 2 + C (91) * X ^ 3
set_option maxHeartbeats 2000000 in
def h8_1 : F[X] := C (2) * X ^ 0 + C (82) * X ^ 1 + C (23) * X ^ 2 + C (62) * X ^ 3
set_option maxHeartbeats 2000000 in
def h8_2 : F[X] := C (88) * X ^ 0 + C (17) * X ^ 1 + C (26) * X ^ 2 + C (44) * X ^ 3
set_option maxHeartbeats 2000000 in
def h8_3 : F[X] := C (28) * X ^ 0 + C (38) * X ^ 2 + C (8) * X ^ 3
set_option maxHeartbeats 2000000 in
def h8_4 : F[X] := C (23) * X ^ 0 + C (88) * X ^ 1 + C (23) * X ^ 2 + C (11) * X ^ 3
set_option maxHeartbeats 2000000 in
def h8_5 : F[X] := C (64) * X ^ 0

set_option maxHeartbeats 2000000 in
theorem specL8 : l8.map (sample 3) = c8 := by
  simp (config := {decide := true}) only [l8,c8,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

set_option maxHeartbeats 2000000 in
theorem specB8 : (derivative l8 * b8).map (sample 3) = h8_0 + c8 * (h8_1 + c8 * (h8_2 + c8 * (h8_3 + c8 * (h8_4 + c8 * (h8_5))))) := by
  rw [Polynomial.map_mul, ← derivative_map, specL8]
  calc
    _ = (h8_0 + c8 * (h8_1 + c8 * (h8_2 + c8 * (h8_3 + c8 * (h8_4 + c8 * (h8_5)))))) + 101 * (-1998052 + -23297188 * X + -30516297 * X ^ 2 + -51744313 * X ^ 3 + -35917049 * X ^ 4 + -66081247 * X ^ 5 + -67559825 * X ^ 6 + -43932715 * X ^ 7 + -26643487 * X ^ 8 + -13673191 * X ^ 9 + -5806190 * X ^ 10 + -2276629 * X ^ 11 + -767851 * X ^ 12 + -219621 * X ^ 13 + -56876 * X ^ 14 + -11874 * X ^ 15 + -1951 * X ^ 16 + -280 * X ^ 17 + -19 * X ^ 18 + X ^ 19) := by
      simp (config := {decide := true}) only [b8,f8_1,f8_2,f8_3,f8_4,f8_5,f8_6,f8_7,c8,h8_0,h8_1,h8_2,h8_3,h8_4,h8_5,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

set_option maxHeartbeats 2000000 in
theorem degree_preserved8 :
    (derivative l8 * b8).natDegree = 20 ∧
    ((derivative l8 * b8).map (sample 3)).natDegree = 20 := by
  have h : ((derivative l8 * b8).map (sample 3)).coeff 20 = 64 := by
    have e : (derivative l8 * b8).map (sample 3) = C (14) * X ^ 0 + C (89) * X ^ 1 + C (88) * X ^ 2 + C (66) * X ^ 3 + C (95) * X ^ 4 + C (1) * X ^ 5 + C (70) * X ^ 6 + C (17) * X ^ 7 + C (74) * X ^ 8 + C (24) * X ^ 9 + C (4) * X ^ 10 + C (58) * X ^ 11 + C (42) * X ^ 12 + C (47) * X ^ 13 + C (90) * X ^ 14 + C (6) * X ^ 15 + C (70) * X ^ 16 + C (61) * X ^ 17 + C (97) * X ^ 18 + C (45) * X ^ 19 + C (64) * X ^ 20 := by
      rw [specB8]
      calc
        (h8_0 + c8 * (h8_1 + c8 * (h8_2 + c8 * (h8_3 + c8 * (h8_4 + c8 * (h8_5)))))) = (C (14) * X ^ 0 + C (89) * X ^ 1 + C (88) * X ^ 2 + C (66) * X ^ 3 + C (95) * X ^ 4 + C (1) * X ^ 5 + C (70) * X ^ 6 + C (17) * X ^ 7 + C (74) * X ^ 8 + C (24) * X ^ 9 + C (4) * X ^ 10 + C (58) * X ^ 11 + C (42) * X ^ 12 + C (47) * X ^ 13 + C (90) * X ^ 14 + C (6) * X ^ 15 + C (70) * X ^ 16 + C (61) * X ^ 17 + C (97) * X ^ 18 + C (45) * X ^ 19 + C (64) * X ^ 20) + 101 * (1357 * X ^ 2 + 17329 * X ^ 3 + 538951 * X ^ 4 + 59702204 * X ^ 5 + 68654460 * X ^ 6 + 47067708 * X ^ 7 + 29058471 * X ^ 8 + 14321935 * X ^ 9 + 5875473 * X ^ 10 + 2218939 * X ^ 11 + 716528 * X ^ 12 + 202935 * X ^ 13 + 53214 * X ^ 14 + 11776 * X ^ 15 + 2301 * X ^ 16 + 411 * X ^ 17 + 54 * X ^ 18 + 6 * X ^ 19) := by
          simp (config := {decide := true}) only [c8,h8_0,h8_1,h8_2,h8_3,h8_4,h8_5,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 3) (p := derivative l8 * b8)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound8) (h.symm ▸ (by decide : (64 : F) ≠ 0))
  exact ⟨le_antisymm bound8 (hb.ge.trans ha),hb⟩

set_option maxHeartbeats 2000000 in
theorem columns8 :
    column c8 (h8_0 + c8 * (h8_1 + c8 * (h8_2 + c8 * (h8_3 + c8 * (h8_4 + c8 * (h8_5)))))) 0 = left8 ∧
    column c8 (h8_0 + c8 * (h8_1 + c8 * (h8_2 + c8 * (h8_3 + c8 * (h8_4 + c8 * (h8_5)))))) 1 = right8 := by
  have hm : c8.Monic := specL8 ▸ monic8.map _
  have hd : c8.natDegree = 4 := by rw [← specL8,monic8.natDegree_map,deg8]
  have h0 : h8_0.natDegree < c8.natDegree := by rw [hd]; unfold h8_0; compute_degree!
  have h1 : h8_1.natDegree < c8.natDegree := by rw [hd]; unfold h8_1; compute_degree!
  have h2 : h8_2.natDegree < c8.natDegree := by rw [hd]; unfold h8_2; compute_degree!
  have h3 : h8_3.natDegree < c8.natDegree := by rw [hd]; unfold h8_3; compute_degree!
  have h4 : h8_4.natDegree < c8.natDegree := by rw [hd]; unfold h8_4; compute_degree!
  have h5 : h8_5.natDegree < c8.natDegree := by rw [hd]; unfold h8_5; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1,column_low hm h2,column_low hm h3,column_low hm h4,column_low hm h5]
  simp (config := {decide := true}) only [h8_0,h8_1,h8_2,h8_3,h8_4,h8_5,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left8,right8]
  all_goals constructor <;> ring

set_option maxHeartbeats 2000000 in
theorem row8 : Row t8 3 l8 b8 5 0 1 := by
  refine ⟨order8,core8,monic8,deg8,partners8,bound8.trans_lt (by decide),?_,?_⟩
  · rw [specL8,specB8,columns8.1]
    have e : left8 = C (14) * X ^ 0 + C (2) * X ^ 1 + C (88) * X ^ 2 + C (28) * X ^ 3 + C (23) * X ^ 4 + C (64) * X ^ 5 := by simp (config := {decide := true}) only [left8,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL8,specB8,columns8.1,columns8.2]
    exact coprime8

end StanleyM3.HFT.Small
end

-- === StanleyM3.HFT.SmallIndices ===
section
namespace StanleyM3.HFT
open StanleyM3.HFT.Small RTree

theorem Bags.swap {f : R} {r : ℕ} {s t : Multiset RTree} (h : Bags f r s t) :
    Bags f r t s where
  left_ne := h.right_ne
  right_ne := h.left_ne
  disjoint := h.disjoint.symm
  same := h.same.symm
  bound := by rw [add_comm]; exact h.bound
  occurs := by rw [add_comm]; exact h.occurs
  eq := h.eq.symm
  product := h.product.symm
  nonzero := h.nonzero

theorem small_left {f : R} {r : ℕ} (hf : Factor f r) (hr : r ≤ 4)
    {s t : Multiset RTree} (h : Bags f r s t) (x : RTree) (hx : x ∈ s)
    (ho : x.order = r) : False := by
  subst r
  rcases class4 x hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [order1] at hf h
    exact row1.exclude hf h hx
  · rw [order2] at hf h
    exact row2.exclude hf h hx
  · rw [order3] at hf h
    exact row3.exclude hf h hx
  · rw [order4] at hf h
    exact row4.exclude hf h hx
  · rw [order5] at hf h
    exact row5.exclude hf h hx
  · rw [order6] at hf h
    exact row6.exclude hf h hx
  · rw [order7] at hf h
    exact row7.exclude hf h hx
  · rw [order8] at hf h
    exact row8.exclude hf h hx

/-- HFT, Lemma 'Small indices'. -/
theorem small {f : R} {r : ℕ} (hf : Factor f r) (hr : r ≤ 4)
    {s t : Multiset RTree} (h : Bags f r s t) : False := by
  obtain ⟨x,hx,ho⟩ := h.occurs
  rcases Multiset.mem_add.mp hx with h1|h2
  · exact small_left hf hr h x h1 ho
  · exact small_left hf hr h.swap x h2 ho

/-- Homogeneous Factor Theorem for every factor of largest index at most four. -/
theorem hft_small {f : R} {r : ℕ} (hf : Factor f r) (hr : r ≤ 4) {x y : RTree}
    (hne : x ≠ y) (he : x.order = y.order) (hd : f ∣ x.P - y.P) :
    ∃ z : RTree, z.order = r ∧ Associated f z.U := by
  by_contra! fail
  obtain ⟨s,t,h⟩ := bags hf hne he hd fail
  exact small hf hr h

end StanleyM3.HFT
end

-- === StanleyM3.HFT.InitialForm ===
section
open Polynomial
namespace StanleyM3.HFT.Unused
variable {K E : Type} [Field K] [Field E] {r h : ℕ}

/-- In K[T][S], substitute S = ZT, taking T as the outer variable. -/
def scale : K[X][X] →+* K[X][X] := eval₂RingHom (mapRingHom C) (C X * X)

theorem scale_C (P : K[X]) : scale (C P) = P.map C := eval₂_C _ _

theorem scale_S (P : K[X]) : scale (P.map C) = (P.map C).comp (C X * X) := by
  have e : scale.comp (mapRingHom C) =
      (eval₂RingHom C (C X * X)).comp (mapRingHom (C : K →+* K[X])) := by
    apply Polynomial.ringHom_ext
    · intro a
      change scale ((C a).map C) = eval₂ C (C X * X) ((C a).map C)
      rw [Polynomial.map_C,scale_C,Polynomial.map_C,eval₂_C]
    · change scale (X.map (C : K →+* K[X])) = eval₂ C (C X * X) (X.map C)
      rw [Polynomial.map_X,eval₂_X]
      exact eval₂_X _ _
  exact DFunLike.congr_fun e P

def top (P : K[X][X]) := (scale P).leadingCoeff

theorem top_mul (P Q : K[X][X]) : top (P * Q) = top P * top Q := by
  rw [top,map_mul,leadingCoeff_mul]; rfl

theorem top_dvd {P Q : K[X][X]} (hd : P ∣ Q) : top P ∣ top Q := by
  obtain ⟨B,rfl⟩ := hd
  rw [top_mul]; exact dvd_mul_right _ _

theorem top_formula (P Q : K[X]) (hp : P.natDegree ≤ h) (hq : Q.natDegree ≤ h)
    (hn : C (P.coeff h) * X^h + C (Q.coeff h) ≠ 0) :
    top (P.map C + C Q) = C (P.coeff h) * X^h + C (Q.coeff h) := by
  have he (n : ℕ) : (scale (P.map C + C Q)).coeff n =
      C (P.coeff n)*X^n + C (Q.coeff n) := by
    rw [map_add,scale_S,scale_C,coeff_add,comp_C_mul_X_coeff,coeff_map,coeff_map]
  have hd : (scale (P.map C + C Q)).natDegree ≤ h := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hlt
    rw [he,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt hlt),map_zero,zero_mul,zero_add]
  exact (congrArg _ (natDegree_eq_of_le_of_coeff_ne_zero hd
    (fun e => hn ((he h).symm.trans e)))).trans (he h)

theorem top_difference {P : K[X]} (hm : P.Monic) (hr : 0 < P.natDegree) :
    top (P.map C - C P) = X^P.natDegree - 1 := by
  have hn : (X : K[X])^P.natDegree - 1 ≠ 0 := by
    intro he
    have := congrArg natDegree (sub_eq_zero.mp he)
    simp [hr.ne'] at this
  rw [sub_eq_add_neg,← map_neg,top_formula P (-P) le_rfl (by simp)]
  all_goals simp only [coeff_neg,hm.coeff_natDegree,map_neg,map_one,one_mul,← sub_eq_add_neg]
  exact hn

/-- The obstruction at infinity: every factor on the right has a
nonvanishing initial form at the chosen direction. -/
theorem no_product (P : K[X]) (hm : P.Monic) (hr : 0 < P.natDegree)
    (φ : K →+* E) (ζ : E) (hζ : ζ^P.natDegree = 1) (s : Multiset K[X][X])
    (hs : ∀ q ∈ s, eval₂ φ ζ (top q) ≠ 0) (hd : P.map C - C P ∣ s.prod) : False := by
  have hn : eval₂ φ ζ (top s.prod) ≠ 0 := by
    clear hd
    induction s using Multiset.induction_on with
    | empty => simp [top]
    | cons a b ih =>
      rw [Multiset.prod_cons,top_mul,eval₂_mul]
      exact mul_ne_zero (hs a (by simp)) (ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq)))
  obtain ⟨w,hw⟩ := top_dvd hd
  apply hn
  rw [hw,top_difference hm hr,eval₂_mul,eval₂_sub,eval₂_pow,eval₂_X,hζ,eval₂_one,sub_self,zero_mul]


/-- A smaller partner, or a maximal partner after subtracting the
chosen maximal polynomial. The second component multiplies p_h. -/
def Good (h : ℕ) (a : K[X] × K) : Prop :=
  a.1 ≠ 0 ∧ (a.2 = 0 ∨ (a.1.natDegree ≤ h ∧ a.1.coeff h = a.2))

def liftPartner (u : K[X]) (a : K[X] × K) : K[X][X] :=
  a.1.map C + C (C a.2 * u)

theorem nonvanishing (φ : K →+* E) (ζ : E) (hζ : ζ ≠ 0)
    (hh : ζ^h ≠ 1) (u : K[X]) (hu : u.natDegree ≤ h) (he : u.coeff h = -1)
    (a : K[X] × K) (ha : Good h a) : eval₂ φ ζ (top (liftPartner u a)) ≠ 0 := by
  obtain ⟨ha,hcase⟩ := ha
  by_cases h0 : a.2 = 0
  · have hn : C (a.1.coeff a.1.natDegree) * X^a.1.natDegree +
        C ((C a.2 * u).coeff a.1.natDegree) ≠ 0 := by
      simp [h0,ha]
    rw [liftPartner,top_formula _ _ le_rfl (by simp [h0]) hn]
    simp [h0,eval₂_mul,eval₂_pow,eval₂_C,ha,hζ]
  · obtain ⟨hd,hc⟩ := hcase.resolve_left h0
    have hn : eval₂ φ ζ (C (a.1.coeff h) * X^h +
        C ((C a.2 * u).coeff h)) ≠ 0 := by
      rw [coeff_C_mul,he,hc,eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_C,
        mul_neg_one,map_neg,← sub_eq_add_neg,← mul_sub_one]
      exact mul_ne_zero ((map_ne_zero_iff φ φ.injective).mpr h0) (sub_ne_zero.mpr hh)
    rw [liftPartner,top_formula _ _ hd ((natDegree_C_mul_le _ _).trans hu)
      (fun e => hn (by rw [e,eval₂_zero]))]
    exact hn

end StanleyM3.HFT.Unused
end

-- === StanleyM3.HFT.UnusedStep ===
section
open Polynomial
namespace StanleyM3.HFT.Unused
variable {K E : Type} [Field K] [Field E] [Algebra K E] {h : ℕ}

def partner (q : E) (a : K[X] × K) : E[X] :=
  a.1.map (algebraMap K E) + C (algebraMap K E a.2 * q)

theorem algebraic_eval {t : E} (ht : IsAlgebraic K t) (P : K[X]) :
    IsAlgebraic K (aeval t P) := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact isAlgebraic_algebraMap _
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | monomial n a _ =>
    rw [map_mul,map_pow,aeval_C,aeval_X]
    exact (isAlgebraic_algebraMap _).mul (ht.pow _)

theorem solve_parameter {q t : E} (ht : Transcendental K t)
    {a : K[X] × K} (ha : Good h a) (he : (partner q a).eval t = 0) :
    ∃ u : K[X], u.natDegree ≤ h ∧ u.coeff h = -1 ∧ aeval t u = q := by
  rw [partner,eval_add,eval_map,eval_C,← aeval_def] at he
  have hn : a.2 ≠ 0 := by
    intro e
    rw [e,map_zero,zero_mul,add_zero] at he
    exact ha.1 (transcendental_iff_injective.mp ht (he.trans (map_zero _).symm))
  obtain ⟨hd,hc⟩ := ha.2.resolve_left hn
  refine ⟨C (-a.2⁻¹)*a.1,(natDegree_C_mul_le _ _).trans hd,?_,?_⟩
  · rw [coeff_C_mul,hc,neg_mul,inv_mul_cancel₀ hn]
  · rw [map_mul,aeval_C,eq_neg_of_add_eq_zero_left he,map_neg,map_inv₀,neg_mul_neg,
      inv_mul_cancel_left₀ ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hn)]

theorem lift_dvd {P : K[X]} (hm : P.Monic) (hr : 0 < P.natDegree)
    {t : E} (ht : Transcendental K t) (u : K[X]) (s : Multiset (K[X] × K))
    (hd : P.map (algebraMap K E) - C (aeval t P) ∣ (s.map (partner (aeval t u))).prod) :
    P.map C - C P ∣ (s.map (liftPartner u)).prod := by
  let φ : K[X] →+* E := (aeval t).toRingHom
  have e : φ.comp C = algebraMap K E := RingHom.ext (aeval_C t)
  have hm' : (P.map C - C P).Monic := (hm.map C).sub_of_left (degree_lt_degree
    (by rw [hm.natDegree_map,natDegree_C]; exact hr))
  rw [← modByMonic_eq_zero_iff_dvd hm']
  apply Polynomial.map_injective φ (transcendental_iff_injective.mp ht)
  rw [map_modByMonic φ hm',Polynomial.map_zero,modByMonic_eq_zero_iff_dvd (hm'.map φ),
    Polynomial.map_sub,Polynomial.map_map,e,Polynomial.map_C,Polynomial.map_multiset_prod,
    Multiset.map_map]
  have hh : Polynomial.map φ ∘ liftPartner u = partner (aeval t u) := by
    funext a
    rw [Function.comp_apply,liftPartner,partner,Polynomial.map_add,Polynomial.map_C,
      Polynomial.map_map,e,map_mul,← RingHom.comp_apply φ C,e]
    rfl
  rw [hh]
  exact hd

/-- Descend one index. A translated constant that were transcendental
would give a transcendental root t. A single partner then expresses
the unused parameter as u(t), with top term -t^h. -/
theorem step [CharZero E] [IsAlgClosed E] {P : K[X]} (hm : P.Monic)
    (hh : 0 < h) (hr : h < P.natDegree) (q w : E) (s : Multiset (K[X] × K))
    (hs : ∀ a ∈ s, Good h a)
    (hd : P.map (algebraMap K E) + C w ∣ (s.map (partner q)).prod) :
    IsAlgebraic K w := by
  by_contra hw
  have hn : 0 < P.natDegree := hh.trans hr
  have he : (P.map (algebraMap K E) + C w).degree ≠ 0 := by
    intro h0
    have e : (P.map (algebraMap K E) + C w).natDegree = 0 := by rw [natDegree,h0]; rfl
    rw [natDegree_add_C,hm.natDegree_map] at e
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ he
  rw [IsRoot.def,eval_add,eval_map,eval_C,← aeval_def] at ht
  have ew : w = -aeval t P := eq_neg_of_add_eq_zero_right ht
  have htr : Transcendental K t := fun h0 => hw (ew.symm ▸ (algebraic_eval h0 P).neg)
  have hz : ((s.map (partner q)).prod).eval t = 0 := by
    obtain ⟨B,hB⟩ := hd
    rw [hB,eval_mul,eval_add,eval_map,eval_C,← aeval_def,ht,zero_mul]
  change evalRingHom t _ = _ at hz
  rw [map_multiset_prod,Multiset.map_map,Multiset.prod_eq_zero_iff] at hz
  obtain ⟨a,ha,ea⟩ := Multiset.mem_map.mp hz
  obtain ⟨u,hu,eu,rfl⟩ := solve_parameter htr (hs a ha) ea
  rw [ew,map_neg,← sub_eq_add_neg] at hd
  have hd' := lift_dvd hm hn htr u s hd
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_root (cyclotomic P.natDegree E)
    (by rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.mpr hn).ne')
  let _ : NeZero (P.natDegree : E) := ⟨by exact_mod_cast hn.ne'⟩
  have hζ' := isRoot_cyclotomic_iff.mp hζ
  apply no_product P hm hn (algebraMap K E) ζ hζ'.pow_eq_one _ _ hd'
  intro b hb
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
  exact nonvanishing _ ζ (hζ'.ne_zero hn.ne') (hζ'.pow_ne_one_of_pos_of_lt hh.ne' hr)
    u hu eu a (hs a ha)

end StanleyM3.HFT.Unused
end

-- === StanleyM3.HFT.LowerFields ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Unused
open RTree
variable {E : Type} [Field E] [CharZero E] {r j n h : ℕ} {π : R →+* E}

abbrev lower (π : R →+* E) (n : ℕ) := IntermediateField.adjoin ℚ ((π ∘ p) '' Set.Icc 1 n)

/-- Injectivity on the unlocalized low-variable polynomial rings. -/
def Independent (π : R →+* E) (r : ℕ) : Prop :=
  ∀ n < r, ∀ a b : R, cut n a = a → cut n b = b → π a = π b → a = b

omit [CharZero E] in
theorem independent_of_factor {f : R} (hf : Factor f r)
    (he : ∀ a, π a = 0 ↔ f ∣ cut r a) : Independent π r := by
  intro n hn a b ha hb h
  have fixed (φ : R →ₐ[ℚ] R) (hp : ∀ i < r, φ (p i) = p i) :
      φ.comp (cut n) = cut n := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    by_cases hi : 1 ≤ i ∧ i ≤ n
    · rw [cut_p hi.1 hi.2,hp i (by omega)]
    · simp [cut,p,hi]
  have e : cut n (a-b) = a-b := by rw [map_sub,ha,hb]
  have hl : Below r (a-b) := by
    intro φ hp
    have hu := DFunLike.congr_fun (fixed φ hp) (a-b)
    rwa [AlgHom.comp_apply,e] at hu
  have hv : (cut r).comp (cut n) = cut n := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    by_cases hi : 1 ≤ i ∧ i ≤ n
    · rw [cut_p hi.1 hi.2,cut_p hi.1 (by omega)]
    · simp [cut,p,hi]
  have hh := DFunLike.congr_fun hv (a-b)
  rw [AlgHom.comp_apply,e] at hh
  rw [← sub_eq_zero,← map_sub,he,hh] at h
  exact sub_eq_zero.mp (hf.lower hl h)

theorem low_mem (π : R →+* E) (n : ℕ) (a : R) : π (cut n a) ∈ lower π n := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,RingHom.map_rat_algebraMap]
    exact (lower π n).algebraMap_mem _
  | add a b ha hb => rw [map_add,map_add]; exact add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul,map_mul]
    apply mul_mem ha
    by_cases hi : 1 ≤ i ∧ i ≤ n
    · rw [cut_p hi.1 hi.2]
      exact IntermediateField.subset_adjoin _ _ ⟨i,hi,rfl⟩
    · simp [cut,p,hi]

def coord (π : R →+* E) (n : ℕ) : R →+* lower π n :=
  (π.comp (cut n).toRingHom).codRestrict (lower π n) (low_mem π n)

theorem coord_apply (π : R →+* E) (n : ℕ) (a : R) :
    algebraMap (lower π n) E (coord π n a) = π (cut n a) := rfl

theorem independent_variable (hi : Independent π r) (hn : 1 ≤ h) (hr : h < r) :
    Transcendental (lower π (h-1)) (π (p h)) := by
  let s := Set.Icc 1 (h-1)
  let t := insert h s
  have ht (i : t) : 1 ≤ i.val ∧ i.val ≤ h := by
    rcases i.property with e|e
    · rw [e]; omega
    · change 1 ≤ i.val ∧ i.val ≤ h-1 at e; omega
  have hf (a : MvPolynomial t ℚ) :
      cut h (MvPolynomial.rename Subtype.val a) = MvPolynomial.rename Subtype.val a := by
    have : (cut h).comp (MvPolynomial.rename (Subtype.val : t → ℕ)) =
        MvPolynomial.rename Subtype.val := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,MvPolynomial.rename_X]
      exact cut_p (ht i).1 (ht i).2
    exact DFunLike.congr_fun this a
  have hind : AlgebraicIndepOn ℚ (π ∘ p) t := by
    rw [AlgebraicIndepOn,algebraicIndependent_iff_injective_aeval]
    let φ : R →ₐ[ℚ] E := ⟨π,π.map_rat_algebraMap⟩
    have hh : MvPolynomial.aeval (fun i : t => (π ∘ p) i.val) =
        φ.comp (MvPolynomial.rename Subtype.val) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X,AlgHom.comp_apply,MvPolynomial.rename_X]
      rfl
    rw [hh]
    intro a b e
    exact MvPolynomial.rename_injective _ Subtype.val_injective
      (hi h hr _ _ (hf a) (hf b) e)
  have hh : h ∉ s := by simp [s]; omega
  exact IntermediateField.transcendental_adjoin_iff.mpr
    ((AlgebraicIndepOn.insert_iff hh).mp hind).2

end StanleyM3.HFT.Unused
end

-- === StanleyM3.HFT.UnusedTrees ===
section
open Polynomial

namespace StanleyM3.HFT.Unused
open RTree
variable {E : Type} [Field E] [CharZero E] {r j n h : ℕ} {π : R →+* E}

def Short (n : ℕ) (x : RTree) := ∀ z ∈ x.children, z.order ≤ n

theorem cut_core {x : RTree} (hx : Short n x) : x.L.map (cut n).toRingHom = x.L := by
  have hp : cut n x.P = x.P := by
    rw [P_eq,map_multiset_prod,Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro y hy
    have e := cut_P y (hx y hy)
    change cut n y.Q = y.Q
    rw [Q_eq,map_add,e,U,cut_complete e (hx y hy)]
  rw [L,← reflect_map,← cut_wt,hp]

theorem cut_tree {x : RTree} (hx : x.order ≤ n) : x.D.map (cut n).toRingHom = x.D := by
  rw [D_eq,Polynomial.map_add,Polynomial.map_C,
    cut_core (fun y hy => (child_lt hy).le.trans hx)]
  change _ + C (cut n x.U) = _
  rw [U,cut_complete (cut_P x hx) hx]

theorem cut_coeff {x : RTree} (hx : Short n x) (i : ℕ) :
    cut n (x.L.coeff i) = x.L.coeff i := by
  have e := congrArg (fun Q : R[X] => Q.coeff i) (cut_core hx)
  rw [coeff_map] at e
  exact e

theorem core_inj {x y : RTree} (h : y.order = x.order) (e : y.L = x.L) : y = x := by
  rw [L,L,h] at e
  have e' := congrArg (reflect x.order) e
  rw [reflect_reflect,reflect_reflect] at e'
  apply P_injective
  rw [← wt_one y.P,← wt_one x.P,e']

theorem core_zero (x : RTree) : x.L.coeff 0 = 0 := by simp [L_eq]

theorem U_range {x : RTree} (hx : x.order = r) :
    x.U = ∑ i ∈ Finset.range r, p (r-i) * x.L.coeff (r-i) := by
  rw [StanleyM3.HFT.Small.U_of_L,hx]

/-- Delete just the highest still unequal index in the completion. -/
theorem split_completion {x y : RTree} (hx : x.order = r) (hy : y.order = r)
    (hsx : Short (h-1) x) (hsy : Short (h-1) y) (hh : 0 < h) (hr : h ≤ r)
    (ht : ∀ i, h < i → y.L.coeff i = x.L.coeff i) :
    y.U - x.U = cut (h-1) (y.U - x.U) + (y.L.coeff h - x.L.coeff h)*p h := by
  rw [← sub_eq_iff_eq_add',U_range hy,U_range hx,← Finset.sum_sub_distrib,map_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem (r-h) (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_sub_self hr,map_sub,map_mul,map_mul,cut_coeff hsx,cut_coeff hsy,
      show cut (h-1) (p h) = 0 by simp [cut,p,show ¬ h ≤ h-1 by omega]]
    ring
  · intro i hi ne
    have := Finset.mem_range.mp hi
    by_cases a : h < r-i
    · rw [ht _ a,sub_self,map_zero,sub_zero]
    · rw [map_sub,map_mul,map_mul,cut_coeff hsx,cut_coeff hsy,cut_p (by omega) (by omega),sub_self]

theorem core_coord {x : RTree} (π : R →+* E) (hx : Short n x) :
    (x.L.map (coord π n)).map (algebraMap (lower π n) E) = x.L.map π := by
  ext i
  rw [coeff_map,coeff_map,coeff_map,coord_apply,cut_coeff hx]

theorem core_diff_ne (hi : Independent π r) {x y : RTree} (he : y.order = x.order)
    (hx : Short n x) (hy : Short n y) (hn : n < r) (hne : y ≠ x) :
    (y.D - x.D).map (coord π n) ≠ 0 := by
  intro e
  apply hne
  apply core_inj he
  ext i : 2
  by_cases h0 : i = 0
  · rw [h0,core_zero,core_zero]
  have heq := congrArg (fun P : Polynomial (lower π n) => P.coeff i) e
  simp only [D_eq,coeff_map,coeff_sub,coeff_add,coeff_C,h0,↓reduceIte, add_zero,coeff_zero,map_sub,sub_eq_zero] at heq
  have eq := congrArg (algebraMap (lower π n) E) heq
  rw [coord_apply,coord_apply,cut_coeff hx,cut_coeff hy] at eq
  exact hi n hn _ _ (cut_coeff hy i) (cut_coeff hx i) eq


def pair (π : R →+* E) (r h : ℕ) (x y : RTree) :
    Polynomial (lower π (h-1)) × lower π (h-1) :=
  if y.order = r then
    ((y.D-x.D).map (coord π (h-1)),coord π (h-1) (y.L.coeff h-x.L.coeff h))
  else (y.D.map (coord π (h-1)),0)

def Eligible (r h : ℕ) (x y : RTree) : Prop :=
  (y.order = r ∧ y ≠ x ∧ Short (h-1) y ∧ ∀ i, h < i → y.L.coeff i = x.L.coeff i) ∨
  y.order ≤ h-1

theorem pair_good (hi : Independent π r) {x y : RTree} (hx : x.order = r)
    (hsx : Short (h-1) x) (hh : 0 < h) (hr : h ≤ r) (he : Eligible r h x y) :
    Good (min h (r-1)) (pair π r h x y) := by
  rcases he with ⟨hy,hne,hsy,ht⟩|hy
  · simp only [pair,hy,↓reduceIte,Good]
    refine ⟨core_diff_ne hi (hy.trans hx.symm) hsx hsy (by omega) hne,?_⟩
    rcases hr.eq_or_lt with e|e
    · left
      have ey : y.L.coeff h = 1 := by rw [e,← hy,← L_degree y]; exact y.L_monic.coeff_natDegree
      have ex : x.L.coeff h = 1 := by rw [e,← hx,← L_degree x]; exact x.L_monic.coeff_natDegree
      rw [ey,ex,sub_self,map_zero]
    · right
      rw [min_eq_left (by omega)]
      constructor
      · apply natDegree_map_le.trans
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro i hlt
        have hn : i ≠ 0 := by omega
        simp only [D_eq,coeff_sub,coeff_add,coeff_C,hn,↓reduceIte,ht i hlt,sub_self]
      · simp only [coeff_map,coeff_sub,D_eq,coeff_add,coeff_C,hh.ne',↓reduceIte,add_zero]
  · have hne : y.order ≠ r := by omega
    simp only [pair,hne,↓reduceIte,Good]
    exact ⟨(y.D_monic.map _).ne_zero,Or.inl trivial⟩

theorem pair_eval (π : R →+* E) {x y : RTree} (hx : x.order = r)
    (hsx : Short (h-1) x) (hh : 0 < h) (hr : h ≤ r) (he : Eligible r h x y) :
    partner (π (p h)) (pair π r h x y) =
      if y.order = r then y.D.map π - x.D.map π else y.D.map π := by
  rcases he with ⟨hy,_,hsy,ht⟩|hy
  · simp only [pair,hy,↓reduceIte,partner]
    rw [D_eq,D_eq,add_sub_add_comm,Polynomial.map_add,← map_sub,Polynomial.map_C,
      Polynomial.map_sub,Polynomial.map_add,Polynomial.map_sub,core_coord π hsy,core_coord π hsx,Polynomial.map_C,
      coord_apply,coord_apply,map_sub (cut _) (y.L.coeff h),cut_coeff hsx,cut_coeff hsy]
    rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_C,Polynomial.map_C, add_sub_add_comm,add_assoc,← map_add,← map_mul π,← map_add π,
      ← split_completion hx hy hsx hsy hh hr ht,map_sub π,map_sub]
  · have hne : y.order ≠ r := by omega
    simp only [pair,hne,↓reduceIte,partner,map_zero,zero_mul,add_zero]
    ext i
    rw [coeff_map,coeff_map,coeff_map,coord_apply]
    have e := congrArg (fun Q : R[X] => Q.coeff i) (cut_tree hy)
    rw [coeff_map] at e
    exact congrArg π e


theorem pair_product {x : RTree} (hx : x.order = r) (hsx : Short (h-1) x)
    (hh : 0 < h) (hr : h ≤ r) (s : Multiset RTree) (hs : ∀ y ∈ s, Eligible r h x y)
    (hd : x.D.map π ∣ (s.map D).prod.map π) :
    x.D.map π ∣ ((s.map (pair π r h x)).map (partner (π (p h)))).prod := by
  let φ := Ideal.Quotient.mk (Ideal.span ({x.D.map π} : Set E[X]))
  have he (a : E[X]) : φ a = 0 ↔ x.D.map π ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  rw [← he]
  rw [← he,Polynomial.map_multiset_prod] at hd
  rw [← hd,map_multiset_prod,map_multiset_prod]
  simp only [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro y hy
  simp only [Function.comp_apply,pair_eval π hx hsx hh hr (hs y hy)]
  split
  · rw [map_sub,(he _).mpr (dvd_refl _),sub_zero]
  · rfl

theorem tree_step [IsAlgClosed E] (hi : Independent π r) (hr2 : 1 < r)
    {x : RTree} (hx : x.order = r) (hsx : Short (h-1) x)
    (hh : 0 < h) (hr : h ≤ r) (s : Multiset RTree) (hs : ∀ y ∈ s, Eligible r h x y)
    (hd : x.D.map π ∣ (s.map D).prod.map π) :
    IsAlgebraic (lower π (h-1)) (π x.U) := by
  have hc : (x.L.map (coord π (h-1))).natDegree = r := by
    rw [x.L_monic.natDegree_map,L_degree,hx]
  refine step (x.L_monic.map (coord π (h-1))) (show 0 < min h (r-1) by omega)
    (by omega) (π (p h)) (π x.U) (s.map (pair π r h x)) ?_ ?_
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp ha
    exact pair_good hi hx hsx hh hr (hs y hy)
  · rw [core_coord π hsx,← Polynomial.map_C,← Polynomial.map_add,← D_eq]
    exact pair_product hx hsx hh hr s hs hd

end StanleyM3.HFT.Unused
end

-- === StanleyM3.HFT.Descent ===
section
open Polynomial

namespace StanleyM3.HFT.Unused
open RTree
variable {E : Type} [Field E] [CharZero E] {r j n h : ℕ} {π : R →+* E}

variable {s t : Multiset RTree} {x y : RTree}

/-- Only an upper bound j is needed for smaller trees and children. -/
structure Sizes (r j : ℕ) (s t : Multiset RTree) : Prop where
  pos : 0 < j
  lt : j < r
  split : ∀ x ∈ s+t, x.order = r ∧ Short j x ∨ x.order ≤ j

structure Data (π : R →+* E) (r j : ℕ) (s t : Multiset RTree) : Prop extends Sizes r j s t where
  ind : Independent π r
  disj : Disjoint s t
  eq : (s.map D).prod.map π = (t.map D).prod.map π

def Agree (r h : ℕ) (s t : Multiset RTree) : Prop :=
  ∀ x ∈ s+t, x.order = r → ∀ y ∈ s+t, y.order = r →
    ∀ i, h < i → y.L.coeff i = x.L.coeff i

omit [CharZero E] in
theorem data_swap (d : Data π r j s t) : Data π r j t s where
  pos := d.pos
  lt := d.lt
  split := by rw [add_comm]; exact d.split
  ind := d.ind
  disj := d.disj.symm
  eq := d.eq.symm

theorem short_of_max (d : Sizes r j s t) (hx : x ∈ s+t) (ho : x.order = r)
    (hj : j ≤ n) : Short n x := by
  rcases d.split x hx with ⟨_,h⟩|h
  · exact fun z hz => (h z hz).trans hj
  · have := d.lt; omega

variable [IsAlgClosed E]

theorem alg_left (d : Data π r j s t) (hj : j < h) (hr : h ≤ r) (ha : Agree r h s t)
    (hx : x ∈ s) (ho : x.order = r) : IsAlgebraic (lower π (h-1)) (π x.U) := by
  have hx' : x ∈ s+t := Multiset.mem_add.mpr (.inl hx)
  have := d.pos
  have := d.lt
  apply tree_step d.ind (by omega) ho (short_of_max d.toSizes hx' ho (by omega))
    (by omega) hr t
  · intro y hy
    have hy' : y ∈ s+t := Multiset.mem_add.mpr (.inr hy)
    rcases d.split y hy' with ⟨he,_⟩|he
    · exact Or.inl ⟨he,fun e => Multiset.disjoint_left.mp d.disj hx (e ▸ hy),
        short_of_max d.toSizes hy' he (by omega),ha x hx' ho y hy' he⟩
    · exact Or.inr (by omega)
  · rw [← d.eq]
    obtain ⟨s',e⟩ := Multiset.exists_cons_of_mem hx
    rw [e,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul]
    exact dvd_mul_right _ _

theorem alg_max (d : Data π r j s t) (hj : j < h) (hr : h ≤ r) (ha : Agree r h s t)
    (hx : x ∈ s+t) (ho : x.order = r) : IsAlgebraic (lower π (h-1)) (π x.U) := by
  rcases Multiset.mem_add.mp hx with hx|hx
  · exact alg_left d hj hr ha hx ho
  · exact alg_left (data_swap d) hj hr (by unfold Agree; rw [add_comm]; exact ha) hx ho

theorem descend_one (d : Data π r j s t) (hj : j < h) (hr : h < r) (ha : Agree r h s t) :
    Agree r (h-1) s t := by
  intro x hx ho y hy he i hi
  by_cases h' : h < i
  · exact ha x hx ho y hy he i h'
  have ei : i = h := by omega
  subst i
  have hsx := short_of_max d.toSizes hx ho (show j ≤ h-1 by omega)
  have hsy := short_of_max d.toSizes hy he (show j ≤ h-1 by omega)
  let c := y.L.coeff h - x.L.coeff h
  let b := y.U - x.U
  let K := lower π (h-1)
  have hb : IsAlgebraic K (π b) := by
    dsimp only [b]
    rw [map_sub]
    exact (alg_max d hj hr.le ha hy he).sub (alg_max d hj hr.le ha hx ho)
  have hc : cut (h-1) c = c := by unfold c; rw [map_sub,cut_coeff hsx,cut_coeff hsy]
  have hs : b = cut (h-1) b + c*p h :=
    split_completion ho he hsx hsy (by omega) hr.le (ha x hx ho y hy he)
  have h0 : π c = 0 := by
    by_contra hn
    have ev : π (p h) =
        algebraMap K E ((coord π (h-1) c)⁻¹) *
          (π b - algebraMap K E (coord π (h-1) b)) := by
      rw [map_inv₀,coord_apply,coord_apply,hc]
      have h1 := congrArg π hs
      rw [map_add,map_mul] at h1
      rw [sub_eq_of_eq_add' h1,inv_mul_cancel_left₀ hn]
    apply independent_variable d.ind (by omega : 1 ≤ h) hr
    rw [ev]
    exact (isAlgebraic_algebraMap _).mul (hb.sub (isAlgebraic_algebraMap _))
  exact sub_eq_zero.mp (d.ind _ (show h-1 < r by omega) c 0 hc (map_zero _)
    (h0.trans (map_zero π).symm))

/-- Downward induction starts strictly below the common monic term. -/
theorem common (d : Data π r j s t) : Agree r j s t := by
  have hbase : Agree r (r-1) s t := by
    intro x _ ho y _ he i hi
    rcases lt_or_eq_of_le (show r ≤ i by omega) with h|h
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [L_degree,he]; exact h),
        coeff_eq_zero_of_natDegree_lt (by rw [L_degree,ho]; exact h)]
    · have hx : x.L.natDegree = i := (L_degree _).trans (ho.trans h)
      have hy : y.L.natDegree = i := (L_degree _).trans (he.trans h)
      exact (hy ▸ y.L_monic.coeff_natDegree : y.L.coeff i = 1).trans
        (hx ▸ x.L_monic.coeff_natDegree : x.L.coeff i = 1).symm
  have aux (k : ℕ) (hk : j ≤ r-1-k) : Agree r (r-1-k) s t := by
    induction k with
    | zero => exact hbase
    | succ k ih =>
      have := d.pos
      exact descend_one d (h := r-1-k) (by omega) (by omega) (ih (by omega))
  have := d.lt
  simpa only [show r-1-(r-1-j) = j by omega] using aux (r-1-j) (by omega)

end StanleyM3.HFT.Unused
end

-- === StanleyM3.HFT.Unused ===
section
open Polynomial

namespace StanleyM3.HFT.Unused
open RTree
variable {E : Type} [Field E] [CharZero E] {r j n h : ℕ} {π : R →+* E}

variable {s t : Multiset RTree} {x y : RTree}

/-- The translated variable exactly as in the paper. -/
def translated (r j : ℕ) (x : RTree) :=
  p r + ∑ i ∈ Finset.Ico (j+1) r, p i * layer x.P (r-i)

theorem core_coeff (ho : x.order = r) (hi : n ≤ r) :
    x.L.coeff n = layer x.P (r-n) := by
  rw [L,ho,coeff_reflect,revAt_le hi]; rfl

theorem translated_eq (ho : x.order = r) (hs : Short j x) (hj : j < r) :
    translated r j x = x.U - cut j x.U := by
  have e : x.U = ∑ i ∈ Finset.Ico 1 (r+1), p i * x.L.coeff i := by
    rw [U_range ho,show Finset.range r = Finset.Ico 0 r by ext; simp]
    simpa using (Finset.sum_Ico_reflect (fun i => p i * x.L.coeff i) 0
      (m := r) (n := r) (by omega))
  have he : x.U - cut j x.U = ∑ i ∈ Finset.Ico (j+1) (r+1), p i * x.L.coeff i := by
    rw [e,map_sum,← Finset.sum_sub_distrib]
    have hf : Finset.Ico (j+1) (r+1) =
        (Finset.Ico 1 (r+1)).filter (fun i => j < i) := by
      ext i
      simp only [Finset.mem_Ico,Finset.mem_filter]; omega
    rw [hf,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    rw [map_mul,cut_coeff hs]
    split
    · next h => rw [show cut j (p i) = 0 by simp [cut,p,h.not_ge],zero_mul,sub_zero]
    · next h => rw [cut_p hi'.1 (by omega),sub_self]
  rw [he,Finset.sum_Ico_succ_top hj,core_coeff ho le_rfl,Nat.sub_self,P_zero,mul_one,add_comm]
  unfold translated
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [core_coeff ho (Finset.mem_Ico.mp hi).2.le]

structure Conclusion (π : R →+* E) (r j : ℕ) (s t : Multiset RTree) : Prop where
  common_layers : ∀ x ∈ s+t, x.order = r → ∀ y ∈ s+t, y.order = r →
    ∀ b < r-j, layer x.P b = layer y.P b
  u_trans : Transcendental (lower π (j-1)) (π (p j))
  v_alg : ∀ x ∈ s+t, x.order = r → IsAlgebraic (lower π j) (π (translated r j x))

theorem conclude [IsAlgClosed E] (d : Data π r j s t) : Conclusion π r j s t := by
  have ha := common d
  refine ⟨?_, independent_variable d.ind d.pos d.lt,?_⟩
  · intro x hx ho y hy he b hb
    have e := ha y hy he x hx ho (r-b) (by omega)
    rwa [core_coeff ho (Nat.sub_le _ _),core_coeff he (Nat.sub_le _ _),
      Nat.sub_sub_self (by omega : b ≤ r)] at e
  · intro x hx ho
    have hl : Agree r (j+1) s t := fun a h1 h2 b h3 h4 i hi =>
      ha a h1 h2 b h3 h4 i (by omega)
    have hu := alg_max d (Nat.lt_succ_self j) d.lt hl hx ho
    rw [translated_eq ho (short_of_max d.toSizes hx ho le_rfl) d.lt,map_sub]
    exact hu.sub (isAlgebraic_algebraMap (coord π j x.U))

omit [CharZero E] in
theorem from_bags {f : R} (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (φ : Kf f r →+* E) (hinj : Function.Injective φ) :
    Data (φ.comp (toK f r)) r j s t where
  toSizes := hs
  disj := b.disjoint
  ind := independent_of_factor hf (by
    intro a
    rw [RingHom.comp_apply,← map_zero φ,hinj.eq_iff,hf.toK_zero])
  eq := by rw [← Polynomial.map_map,← Polynomial.map_map,b.product]

theorem char_zero {f : R} (hf : Factor f r) : CharZero (Kf f r) := by
  let _ := hf.base_domain
  exact RingHom.charZero_iff ((toK f r).comp (algebraMap ℚ R)).injective |>.mp inferInstance

end StanleyM3.HFT.Unused

namespace StanleyM3.HFT

/-- Paper §3, Lemma 'Unused indices'. We allow any upper bound j below
r for both smaller trees and children. Work in the algebraic closure
of the quotient field with its canonical embedding. -/
theorem unused {f : R} {r j : ℕ} {s t : Multiset RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Unused.Sizes r j s t) :
    let _ := hf.base_domain
    let _ := Unused.char_zero hf
    let π := (algebraMap (Kf f r) (AlgebraicClosure (Kf f r))).comp (toK f r)
    Unused.Conclusion π r j s t := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  exact Unused.conclude (Unused.from_bags hf b hs φ φ.injective)

end StanleyM3.HFT
end

-- === StanleyM3.HFT.Unbalanced ===
section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

def A (j : ℕ) (x : RTree) := x.D.map (cut (j-1)).toRingHom
def core (j : ℕ) (x : RTree) := x.L.map (cut (j-1)).toRingHom
def theta (j : ℕ) (x : RTree) := x.L.coeff j
def Missing (j : ℕ) (x : RTree) := ∀ z ∈ x.children, z.order ≠ j
def WithChild (j : ℕ) (x z v : RTree) :=
  z.order = j ∧ x.children = z ::ₘ v.children

theorem shape (x : RTree) (j : ℕ) : Missing j x ∨ ∃ z v, WithChild j x z v := by
  by_cases h : Missing j x
  · exact .inl h
  unfold Missing at h
  push Not at h
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hz
  exact .inr ⟨z,node s,he,by rw [children_node,hs]⟩

theorem short_missing (hs : Short j x) (hm : Missing j x) : Short (j-1) x :=
  fun z hz => Nat.le_sub_one_of_lt (lt_of_le_of_ne (hs z hz) (hm z hz))

theorem upper_order (h : WithChild j x z v) : x.order = j+v.order := by
  have hx := order_node x.children
  have hv := order_node v.children
  rw [node_children,h.2,total_cons,h.1] at hx
  rw [node_children] at hv
  omega

theorem unique_child (h : WithChild j x z v) (hb : x.order < 2*j)
    (hy : y ∈ x.children) (ho : y.order = j) : y = z := by
  rw [h.2,Multiset.mem_cons] at hy
  rcases hy with e|e
  · exact e
  · have := upper_order h
    have := child_lt e
    omega

theorem cut_nested {n r : ℕ} (h : n ≤ r) (a : R) : cut n (cut r a) = cut n a := by
  have he : (cut n).comp (cut r) = cut n := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    by_cases hi : 1 ≤ i ∧ i ≤ r
    · rw [cut_p hi.1 hi.2]
    · have hi' : ¬(1 ≤ i ∧ i ≤ n) := by omega
      simp [cut,p,hi,hi']
  exact DFunLike.congr_fun he a

theorem monic_A (j : ℕ) (x : RTree) : (A j x).Monic := x.D_monic.map _
theorem deg_A (j : ℕ) (x : RTree) : (A j x).natDegree = x.order :=
  (x.D_monic.natDegree_map _).trans x.D_degree

theorem completion_sum (x : RTree) (hr : x.order ≤ r) :
    x.U = ∑ i ∈ Finset.Ico 1 (r+1), p i * x.L.coeff i := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [U_range rfl,show Finset.range x.order = Finset.Ico 0 x.order by ext; simp]
    simpa using (Finset.sum_Ico_reflect (fun i => p i * x.L.coeff i) 0
      (m := x.order) (n := x.order) (by omega))
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top (by omega),← ih,
      coeff_eq_zero_of_natDegree_lt (by rw [L_degree]; omega),mul_zero,add_zero]

theorem remove_top {x : RTree} (ho : x.order = j) :
    x.D = A j x + C (p j) := by
  have he : Short (j-1) x := fun y hy =>
    Nat.le_sub_one_of_lt ((child_lt hy).trans_eq ho)
  have ht := translated_eq ho he (show j-1 < j by have := x.order_pos; omega)
  rw [translated,Nat.sub_add_cancel (show 1 ≤ j by have := x.order_pos; omega),
    Finset.Ico_self,Finset.sum_empty,add_zero] at ht
  unfold A
  rw [D_eq,Polynomial.map_add,Polynomial.map_C,cut_core he,add_assoc,← map_add]
  exact congrArg (x.L + C ·) (by change x.U = cut (j-1) x.U + p j; rw [ht]; ring)

theorem split_core (h : WithChild j x z v) (hb : x.order < 2*j) :
    x.L = core j x + C (p j) * v.L := by
  have hd : v.order ≤ j-1 := by have := upper_order h; omega
  have e : x.L = v.L * z.D := by
    rw [L_eq,h.2,Multiset.map_cons,Multiset.prod_cons,L_eq]; ring
  unfold core
  rw [e,Polynomial.map_mul,cut_core (fun y hy => (child_lt hy).le.trans hd),
    show z.D.map (cut (j-1)).toRingHom = A j z from rfl,remove_top h.1]
  ring


/-- The j component can meet the root, or be the entire j-child. -/
theorem split_U (hsx : Short j x) {J : R[X]} (hj : j ≤ x.order) (hj0 : 0 < j)
    (he : x.L = core j x + C (p j) * J) :
    cut j x.U = cut (j-1) x.U + p j *
      (theta j x + ∑ i ∈ Finset.Ico 1 j, p i * J.coeff i) := by
  have hc (i : ℕ) : x.L.coeff i = cut (j-1) (x.L.coeff i) + p j * J.coeff i := by
    have := congrArg (fun Q : R[X] => Q.coeff i) he
    rw [coeff_add,core,coeff_map,coeff_C_mul] at this
    exact this
  have ht := cut_coeff hsx
  have hs : Finset.Ico 1 (x.order+1) =
      Finset.Ico 1 (j+1) ∪ Finset.Ico (j+1) (x.order+1) := by
    ext i; simp only [Finset.mem_union,Finset.mem_Ico]; omega
  rw [completion_sum x le_rfl,hs,Finset.sum_union (by
    rw [Finset.disjoint_left]; simp only [Finset.mem_Ico]; omega),
    Finset.sum_Ico_succ_top hj0,map_add,map_add,map_add,map_add]
  have hz (n : ℕ) (hn : n ≤ j) :
      cut n (∑ i ∈ Finset.Ico (j+1) (x.order+1), p i * x.L.coeff i) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_Ico.mp hi
    rw [map_mul,show cut n (p i) = 0 by simp [cut,p,show ¬ i ≤ n by omega],zero_mul]
  have hl :
      cut j (∑ i ∈ Finset.Ico 1 j, p i * x.L.coeff i) =
      cut (j-1) (∑ i ∈ Finset.Ico 1 j, p i * x.L.coeff i) +
      p j * (∑ i ∈ Finset.Ico 1 j, p i * J.coeff i) := by
    rw [map_sum,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_Ico.mp hi
    rw [map_mul,map_mul,cut_p this.1 (by omega),cut_p this.1 (by omega),ht]
    exact (congrArg (p i * ·) (hc i)).trans (by ring)
  rw [hz _ le_rfl,hz _ (Nat.sub_le _ _),hl,map_mul,map_mul,cut_p hj0 le_rfl,ht,
    show cut (j-1) (p j) = 0 by simp [cut,p,show ¬ j ≤ j-1 by omega],theta]
  ring

theorem splitD (hs : Short j x) (hj : j < x.order) (hj0 : 0 < j)
    {J : R[X]} (he : x.L = core j x + C (p j) * J) :
    x.D = A j x + C (p j) *
      (J + C (theta j x + ∑ i ∈ Finset.Ico 1 j, p i * J.coeff i)) +
      C (translated x.order j x) := by
  have eq := split_U hs hj.le hj0 he
  rw [translated_eq rfl hs hj,A,D_eq,Polynomial.map_add,Polynomial.map_C,eq]
  change _ = core j x + C (cut (j-1) x.U) + _ + _
  rw [he]
  simp only [map_add,map_mul,map_sub]; ring

theorem missing_form (hs : Short j x) (hj : j < x.order) (hj0 : 0 < j)
    (hm : Missing j x) :
    x.D = A j x + C (p j) * C (theta j x) + C (translated x.order j x) := by
  have eq : x.L = core j x + C (p j) * 0 := by
    rw [core,cut_core (short_missing hs hm),mul_zero,add_zero]
  simpa using splitD hs hj hj0 eq

theorem child_form (hs : Short j x) (h : WithChild j x z v) (hb : x.order < 2*j) :
    x.D = A j x + C (p j) * (v.D + C (theta j x)) + C (translated x.order j x) := by
  have hvo := upper_order h
  have := v.order_pos
  rw [splitD hs (by omega) (by omega) (split_core h hb),D_eq (x := v),
    show (∑ i ∈ Finset.Ico 1 j, p i * v.L.coeff i) = v.U by
      simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using (completion_sum v (show v.order ≤ j-1 by omega)).symm]
  simp only [map_add]; ring

end StanleyM3.HFT.High
end

end
