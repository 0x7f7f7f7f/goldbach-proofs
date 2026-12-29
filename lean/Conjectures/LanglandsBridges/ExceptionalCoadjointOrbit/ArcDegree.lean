import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Move

noncomputable section
open scoped Classical
open Polynomial

namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {S : Type} [CommRing S]

theorem arc_zero (ha : Good p a) (c : Fin n → S) (i : Fin n) :
    eval 0 (arc a p c i) = 0 := by
  by_cases hi : p + 1 ∣ wt a i
  · have hp := Nat.div_pos (Nat.le_of_dvd (wt_pos ha i) hi) (Nat.succ_pos p)
    simp [arc, hi, zero_pow hp.ne']
  · simp [arc, hi]

theorem vel_tall (ha : Good p a) (c : Fin n → S) :
    Tall a p (vel a p c) := by
  intro i hi
  have hn : ¬p + 1 ∣ wt a i := fun hd => hi.not_ge (Nat.le_of_dvd (wt_pos ha i) hd)
  simp [vel, arc, hn]

private def GradedSpeed (p d : ℕ) (u : S) (v : Polynomial S) : Prop :=
  (¬p + 1 ∣ d → u = 0) ∧ v = C u * X ^ (d / (p + 1) - 1)

private theorem GradedSpeed.zero (p d : ℕ) :
    GradedSpeed p d (0 : S) 0 := by
  simp [GradedSpeed]

private theorem GradedSpeed.add {d : ℕ} {u u' : S} {v v' : Polynomial S}
    (h : GradedSpeed p d u v) (h' : GradedSpeed p d u' v') :
    GradedSpeed p d (u + u') (v + v') := by
  refine ⟨fun hn => ?_, ?_⟩
  · rw [h.1 hn, h'.1 hn, add_zero]
  · rw [h.2, h'.2, map_add, add_mul]

private theorem GradedSpeed.sum {d : ℕ} (u : Fin n → S) (v : Fin n → Polynomial S)
    (h : ∀ j, GradedSpeed p d (u j) (v j)) :
    GradedSpeed p d (∑ j, u j) (∑ j, v j) := by
  refine ⟨fun hn => Finset.sum_eq_zero fun j _ => (h j).1 hn, ?_⟩
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => (h j).2

private theorem arc_cvs (a : Fin n → Vec r) (p : ℕ) (c : Fin n → S) (i : Fin n) :
    arc a p c i = C (cvs a p c i) * X ^ (wt a i / (p + 1)) := by
  by_cases hi : p + 1 ∣ wt a i <;> simp [arc, cvs, hi]

private theorem vel_graded (a : Fin n → Vec r) (p : ℕ) (c : Fin n → S) (i : Fin n) :
    GradedSpeed p (wt a i) (dvs a p c i) (vel a p c i) := by
  refine ⟨fun hn => ?_, ?_⟩
  · simp [dvs, cvs, hn]
  · rw [vel, arc_cvs, derivative_C_mul, derivative_X_pow, dvs, map_mul]
    ring

private theorem GradedSpeed.term (ha : Good p a) (c : Fin n → S)
    (i j l : Fin n) {u : S} {v : Polynomial S} (h : GradedSpeed p (wt a j) u v) :
    GradedSpeed p (wt a l)
      (cvs a p c i * (u * (br a p i j l : S)))
      (arc a p c i * (v * (br a p i j l : Polynomial S))) := by
  by_cases hb : br a p i j l = 0
  · simpa [hb] using (GradedSpeed.zero (S := S) p (wt a l))
  by_cases hi : p + 1 ∣ wt a i
  swap
  · simpa [arc, cvs, hi] using (GradedSpeed.zero (S := S) p (wt a l))
  by_cases hj : p + 1 ∣ wt a j
  swap
  · simpa [h.2, h.1 hj] using (GradedSpeed.zero (S := S) p (wt a l))
  have he := br_wt ha hb
  have hl : p + 1 ∣ wt a l := he.symm ▸ dvd_add hi hj
  have hp := Nat.div_pos (Nat.le_of_dvd (wt_pos ha j) hj) (Nat.succ_pos p)
  have hd : wt a l / (p + 1) - 1 = wt a i / (p + 1) + (wt a j / (p + 1) - 1) := by
    rw [he, Nat.add_div_of_dvd_left hj, Nat.add_sub_assoc hp]
  refine ⟨fun hn => (hn hl).elim, ?_⟩
  rw [hd, pow_add, h.2, arc_cvs, map_mul, map_mul, map_intCast]
  ring

private theorem speed_graded (ha : Good p a) (c : Fin n → S) (L : List (Fin n))
    (l : Fin n) :
    GradedSpeed p (wt a l) (speed a p (cvs a p c) (dvs a p c) L l)
      (speed a p (arc a p c) (vel a p c) L l) := by
  induction L generalizing l with
  | nil => exact GradedSpeed.zero _ _
  | cons i L ih =>
      rw [speed, speed, Pi.add_apply, Pi.add_apply]
      apply GradedSpeed.add
      · rw [Pi.single_apply, Pi.single_apply]
        by_cases he : l = i
        · subst l
          simpa using vel_graded a p c i
        · simpa [he] using (GradedSpeed.zero (S := S) p (wt a l))
      · unfold move
        refine (ih l).add ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact GradedSpeed.sum _ _ fun j => (ih j).term ha c i j l

theorem speed_arc (ha : Good p a) (c : Fin n → S) {b : Fin n → S}
    (hb : Supported a (p + 1) b)
    (he : speed a p (cvs a p c) (dvs a p c) (order n) = b) :
    speed a p (arc a p c) (vel a p c) (order n) = fun i => C (b i) := by
  funext i
  rw [(speed_graded ha c (order n) i).2, he]
  by_cases hi : wt a i = p + 1
  · simp [hi, Nat.div_self (Nat.succ_pos p)]
  · simp [hb i hi]

end ECO
