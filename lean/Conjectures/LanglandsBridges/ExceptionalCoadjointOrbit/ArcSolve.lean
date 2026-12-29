import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Tri
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Move

noncomputable section
open scoped Classical
namespace ECO

variable {r n p : ℕ} {a : Fin n → Vec r} {S : Type} [CommRing S]

private theorem arc_speed_zero (ha : Good p a) (c : Fin n → S)
    (L : List (Fin n)) (l : Fin n) (hl : ¬ p + 1 ∣ wt a l) :
    speed a p (cvs a p c) (dvs a p c) L l = 0 := by
  induction L generalizing l with
  | nil => rfl
  | cons i L ih =>
    have hi : (if l = i then dvs a p c i else 0) = 0 := by
      split
      · subst i
        simp [dvs, cvs, hl]
      · rfl
    rw [speed, Pi.add_apply, Pi.single_apply, hi, move, ih l hl, zero_add, zero_add]
    by_cases hd : p+1 ∣ wt a i
    · apply mul_eq_zero_of_right
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hb : br a p i j l = 0
      · simp [hb]
      · have hj : ¬ p+1 ∣ wt a j := by
          intro hj
          apply hl
          rw [br_wt ha hb]
          exact Nat.dvd_add hd hj
        rw [ih j hj, zero_mul]
    · rw [cvs, ite_eq_right hd, zero_mul]

private theorem arc_fill (ha : Good p a) (u : Fin n → S) :
    Fill (wt a) (fun c : Fin n → S => fun i =>
      c i + u i * (speed a p (cvs a p c) (dvs a p c) (order n) i - dvs a p c i)) := by
  intro c d i h
  rw [add_sub_cancel_left, add_sub_cancel_left]
  apply congrArg (fun t => u i * t)
  apply speed_diff ha
  · intro j hj
    rw [cvs, cvs, h j hj]
  · intro j hj
    rw [dvs, dvs, cvs, cvs, h j hj]

theorem arc_solve (ha : Good p a) (hh : ∀ i, wt a i < p*(p+1))
    (hu : ∀ d : ℕ, 0 < d → d < p → IsUnit (d : S))
    {b : Fin n → S} (hb : Supported a (p+1) b) :
    ∃ c : Fin n → S, speed a p (cvs a p c) (dvs a p c) (order n) = b := by
  let m (i : Fin n) : S := ((wt a i / (p+1) : ℕ) : S)
  let u (i : Fin n) := Ring.inverse (m i)
  obtain ⟨c, hc⟩ := (fill_bijective (arc_fill ha u)).2 (fun i => u i * b i)
  refine ⟨c, ?_⟩
  funext i
  by_cases hd : p+1 ∣ wt a i
  · have hm : IsUnit (m i) :=
      hu _ (Nat.div_pos (Nat.le_of_dvd (wt_pos ha i) hd) (Nat.succ_pos _))
        ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (hh i))
    have hmu : m i * u i = 1 := Ring.mul_inverse_cancel _ hm
    have hdv : dvs a p c i = m i * c i := by rw [dvs, cvs, ite_eq_left hd]
    have he := congrArg (fun t => m i * t) (congrFun hc i)
    simp only [mul_add, ← mul_assoc, hmu, one_mul, hdv, add_sub_cancel] at he
    exact he
  · rw [arc_speed_zero ha _ _ _ hd, hb i (fun h => hd (h ▸ dvd_refl _))]

theorem speed_solve (ha : Good p a) {b : Fin n → S} (hb : Supported a (p+1) b)
    (x : Fin n → S) :
    ∃ v : Fin n → S, Tall a p v ∧ (∀ i, wt a i = p+1 → v i = b i) ∧
      speed a p x v (order n) = b := by
  let f (v : Fin n → S) (i : Fin n) :=
    if wt a i ≤ p+1 then v i else speed a p x v (order n) i
  have hf : Fill (wt a) f := by
    intro v u i h
    unfold f
    split
    · rw [sub_self, sub_self]
    · exact speed_diff ha x v x u i (fun _ _ => rfl) h
  obtain ⟨v, hv⟩ := (fill_bijective hf).2 b
  have hlow (i : Fin n) (hi : wt a i ≤ p+1) : v i = b i := by
    simpa only [f, ite_eq_left hi] using congrFun hv i
  have ht : Tall a p v := fun i hi => (hlow i hi.le).trans (hb i hi.ne)
  refine ⟨v, ht, fun i hi => hlow i hi.le, ?_⟩
  funext i
  by_cases hi : wt a i ≤ p+1
  · have h := speed_diff ha x v x 0 i (fun _ _ => rfl) (fun j hj => ht j (hj.trans_le hi))
    rw [speed_zero, Pi.zero_apply, sub_zero, sub_eq_zero] at h
    exact h.trans (hlow i hi)
  · simpa only [f, ite_eq_right hi] using congrFun hv i

end ECO
