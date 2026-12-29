import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Brackets
import Mathlib.Tactic.LinearCombination

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data)

lemma B_sub_self (u v : D.V) : D.B (u-v) (u-v) = D.B u u - 2 * D.B u v + D.B v v := by
  rw [B_sub,B_comm D u,B_sub,B_comm D v (u-v),B_sub,B_comm D v u]
  ring

lemma B_sq (m : ℤ) (u : D.V) : D.B (m • u) (m • u) = m^2 * D.B u u := by
  rw [B_mul,B_comm D u,B_mul]
  ring

lemma B_neg (u : D.V) : D.B (-u) (-u) = D.B u u := by simp [B,form]

lemma cs (u v : D.V) (hv : 0 < D.B v v) : D.B u v ^ 2 ≤ D.B u u * D.B v v := by
  apply le_of_mul_le_mul_left _ hv
  let z := D.B v v • u - D.B u v • v
  have hz : 0 ≤ D.B z z := by
    by_cases h : z = 0
    · simp [h,B,form]
    · exact (D.pos _ h).le
  dsimp only [z] at hz
  rw [B_sub_self,B_sq,B_sq,B_mul,D.B_comm u (D.B u v • v),B_mul,D.B_comm v u] at hz
  linarith

lemma pair_bound {u v : D.V} (hu : D.Rt u) (hv : D.Rt v) :
    -3 ≤ D.pair u v ∧ D.pair u v ≤ 3 := by
  have hp := D.rt_pos hu
  have hq := D.rt_pos hv
  have a := D.pair_eq hu hv
  have b := D.pair_eq hv hu
  rw [D.B_comm v u] at b
  rcases (D.cs u v hq).eq_or_lt with h|h
  · rcases (D.roots _ _ hu hv).2.2 h with rfl|rfl
    · have hc : D.pair u u = 2 := mul_right_cancel₀ hp.ne' a
      omega
    · have hc : D.B (-v) v = -D.B v v := by simp [B,form]
      rw [hc] at a
      have he : D.pair (-v) v = -2 := mul_right_cancel₀ hq.ne' (by rw [a];ring)
      omega
  have hlt : D.pair u v * D.pair v u < 4 := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hq hp).le
    calc
      _ = (D.pair u v * D.B v v) * (D.pair v u * D.B u u) := by ring
      _ = 4 * D.B u v ^ 2 := by rw [a,b]; ring
      _ < _ := by rw [mul_comm (D.B v v)]; linarith
  rcases lt_trichotomy (D.pair v u) 0 with hn|hz|hp'
  · have hh : D.pair u v < 0 :=
      neg_of_mul_neg_left (by rw [a,← b];exact mul_neg_of_neg_of_pos hn hp) hq.le
    have he := mul_le_mul_of_nonpos_left (show D.pair v u ≤ -1 by omega) hh.le
    omega
  · rw [hz,zero_mul] at b
    have := (mul_eq_zero.mp (a.trans b.symm)).resolve_right hq.ne'
    omega
  · have hh : 0 < D.pair u v :=
      pos_of_mul_pos_left (by rw [a,← b];exact mul_pos hp' hp) hq.le
    have he := mul_le_mul_of_nonneg_left (show 1 ≤ D.pair v u by omega) hh.le
    omega

lemma refl_length (i : D.H) (u : D.V) : D.B (D.refl i u) (D.refl i u) = D.B u u := by
  rw [refl,B_sub_self,B_sq,D.B_comm u (D.w u i • D.e i),B_mul,D.B_comm (D.e i)]
  linear_combination D.w u i * D.w_eq u i

lemma cor_dvd_pos {u : D.V} (hu : D.Rt u) (hp : 0 < D.ht u) (q : D.H) :
    D.B u u ∣ u q * D.B (D.e q) (D.e q) := by
  obtain ⟨i,hi⟩ := D.refl_descend hu hp
  by_cases he : u = D.e i
  · subst u
    by_cases h : i = q
    · subst q; exact dvd_mul_left _ _
    · simp [e,unitVec,h]
  have hpos := D.refl_positive i hu hp he
  have ha := cor_dvd_pos (D.rt_refl i hu) hpos q
  rw [D.refl_length] at ha
  have hb : D.B u u ∣ (D.w u i • D.e i) q * D.B (D.e q) (D.e q) := by
    by_cases h : i = q
    · subst q
      rw [Pi.smul_apply,smul_eq_mul,show D.e i i = 1 by simp [e,unitVec],mul_one,
        D.w_eq,D.B_comm u (D.e i)]
      exact (D.roots _ _ (D.rt_e i) hu).1
    · simp [e,unitVec,h]
  have hc := dvd_add ha hb
  rwa [refl,Pi.sub_apply,← add_mul,sub_add_cancel] at hc
termination_by (D.ht u).toNat
decreasing_by omega

lemma cor_eq {u : D.V} (hu : D.Rt u) (q : D.H) :
    D.cor u q * D.B u u = u q * D.B (D.e q) (D.e q) := by
  apply Int.ediv_mul_cancel
  rcases lt_or_gt_of_ne (D.ht_ne hu) with hn|hp
  · simpa [B_neg] using D.cor_dvd_pos (D.rt_neg hu) (by rw [ht_neg];omega) q
  · exact D.cor_dvd_pos hu hp q

lemma cor_neg {u : D.V} (hu : D.Rt u) (q : D.H) : D.cor (-u) q = -D.cor u q := by
  apply mul_right_cancel₀ (D.rt_pos hu).ne'
  conv_lhs => rhs; rw [← D.B_neg u]
  rw [D.cor_eq (D.rt_neg hu),neg_mul,D.cor_eq hu,Pi.neg_apply,neg_mul]

lemma cor_w {u : D.V} (hu : D.Rt u) : ∑ q, D.cor u q * D.w u q = 2 := by
  apply mul_right_cancel₀ (D.rt_pos hu).ne'
  rw [Finset.sum_mul]
  conv_rhs => rw [D.B_sum' u u,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_right_comm,D.cor_eq hu,mul_assoc,mul_comm (D.B _ _),D.w_eq,mul_left_comm]

lemma br_skew (i j l : D.J) : D.br i j l = -D.br j i l := by
  rcases i with i|i <;> rcases j with j|j
  · simp [br]
  · simp [br]; split <;> simp
  · simp [br]; split <;> simp
  · by_cases he : D.root (.inr j) = -D.root (.inr i)
    · have he' : D.root (.inr i) = -D.root (.inr j) := by rw [he,neg_neg]
      unfold br
      dsimp only
      rw [ite_eq_left he,ite_eq_left he']
      cases l with
      | inl q => simp [he,D.cor_neg (D.rt_root i)]
      | inr k => simp
    have he' : D.root (.inr i) ≠ -D.root (.inr j) := fun h => he (by rw [h,neg_neg])
    unfold br
    dsimp only
    rw [ite_eq_right he,ite_eq_right he',add_comm (D.root (.inr j))]
    split
    · rename_i h
      have hr : D.Rt (D.root (.inr i) + D.root (.inr j)) := by
        rw [← h]
        cases l with
        | inr k => exact D.rt_root k
        | inl q =>
          rw [root_cart] at h
          exact False.elim (he' (eq_neg_of_add_eq_zero_left h.symm))
      exact (D.normN _ _ (D.rt_root i) (D.rt_root j) hr).1
    · simp

end WJS.Data
