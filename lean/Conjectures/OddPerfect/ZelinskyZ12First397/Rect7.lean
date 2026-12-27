import Conjectures.OddPerfect.ZelinskyZ12First397.Root397
import Conjectures.OddPerfect.ZelinskyZ12First397.Pair

namespace Conjectures.OddPerfect.ZelinskyZ12First397

/-! For the seventh rectangle, the lower bound on R forces u to be the
first integer above A/h. Its corresponding value of W = h*u-A must both
be small and divide A*(u-1)-1. -/

namespace Z12Root397

open Z12Pair

/-- Test a single odd y = 2*i+1. -/
def checkSeventh (i : ℕ) : Bool :=
  let y := 2*i+1
  let h := y-24262656
  let A := 24262656*(y-1)
  let w := h - A % h
  1716 < w || (A*(A/h)-1) % w != 0

set_option maxHeartbeats 6000000 in
theorem checked_seventh : allBetween checkSeventh 18 12226000 12269000 = true := by
  decide +kernel

end Z12Root397

namespace Z12Root397

open Z12Pair

private theorem short_step {A h u v : ℕ} (hu : 2 ≤ u) (huv : u < v)
    (hmin : 189344 ≤ h) (hA : 1 < A) (hmax : A ≤ 595357028665344)
    (hs : A*(u+v) = h*(u*v)+A+1)
    (hl : 24500000000000000000000000000000000000000000000 ≤
      72787965*24538000*u*v) :
    h - A % h ≤ 1716 ∧ (A*(A/h)-1) % (h-A % h) = 0 := by
  obtain ⟨hlow,hup⟩ := broad hA hu huv hs
  have hU : u ≤ 6288628408 := by
    have hu' := Nat.mul_le_mul_right u hmin
    omega
  have hv : 2181279970145371134862 ≤ v := by
    have hm := Nat.mul_le_mul_right v (Nat.mul_le_mul_left (72787965*24538000) hU)
    omega
  have he : (h*u-A)*v+1 = A*(u-1) := by
    zify [hlow.le,show 1 ≤ u by omega] at hs ⊢
    linarith only [hs]
  have hw : h*u-A ≤ 1716 := by
    have ht := Nat.mul_le_mul_left (h*u-A) hv
    have hcap := Nat.mul_le_mul hmax (show u-1 ≤ 6288628408 by omega)
    omega
  have hq : A/h = u-1 := by
    have hi : A/h < u := Nat.div_lt_of_lt_mul hlow
    have hlo : u-1 ≤ A/h := by
      rw [Nat.le_div_iff_mul_le (by omega),mul_comm,Nat.mul_sub_one]
      omega
    omega
  have hw' : h - A % h = h*u-A := by
    have hdiv := Nat.mod_add_div A h
    have hhu : h ≤ h*u := Nat.le_mul_of_pos_right h (by omega)
    rw [hq,Nat.mul_sub_one] at hdiv
    omega
  rw [hw',hq,← he,Nat.add_sub_cancel,Nat.mul_mod_right]
  exact ⟨hw,rfl⟩

/-- No completion in rectangle 7. The sole parity assumption is on y.
Neither the upper bound on R nor a primality assumption is needed. -/
theorem no_seventh {y u v : ℕ}
    (hy0 : 24452000 ≤ y) (hy1 : y ≤ 24538000) (hyo : Odd y)
    (hyu : y < u) (huv : u < v)
    (he : 72787965*y*u*v = 72787968*(y-1)*(u-1)*(v-1)+3)
    (hlo : 24500000000000000000000000000000000000000000000 ≤ 72787965*y*u*v) :
    False := by
  have hs : (24262656*(y-1))*(u+v) = (y-24262656)*(u*v)+24262656*(y-1)+1 := by
    zify [show 1 ≤ y by omega,show 1 ≤ u by omega,show 1 ≤ v by omega,
      show 24262656 ≤ y by omega] at he ⊢
    linarith only [he]
  have hl := hlo.trans
    (Nat.mul_le_mul_right v (Nat.mul_le_mul_right u (Nat.mul_le_mul_left 72787965 hy1)))
  obtain ⟨hw,hmod⟩ := short_step (by omega) huv (by omega) (by omega) (by omega) hs hl
  obtain ⟨i,hi⟩ := hyo
  have ha := allBetween_sound (i := i) checked_seventh (by omega) (by omega)
  unfold checkSeventh at ha
  dsimp only at ha
  rw [← hi] at ha
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at ha
  exact ha.elim (not_lt.mpr hw) (fun h => h hmod)

end Z12Root397

end Conjectures.OddPerfect.ZelinskyZ12First397
