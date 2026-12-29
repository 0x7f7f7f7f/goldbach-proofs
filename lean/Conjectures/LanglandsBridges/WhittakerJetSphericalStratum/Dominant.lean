import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Roots

/-!
A nonzero integral combination of coroots cannot have all root values
at most one. Reflecting in a suitable simple root reduces its coefficient norm.
-/
noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data)

lemma get_pair (l : D.H → ℤ) (hl : l ≠ 0) :
    ∃ q, 0 < l q * D.deg l (D.e q) := by
  let d := fun i => D.B (D.e i) (D.e i)
  let M := ∏ i, d i
  let u := fun i => l i * (M / d i)
  have hp (i : D.H) : 0 < d i := D.rt_pos (D.rt_e i)
  have hM : 0 < M := Finset.prod_pos fun i _ => hp i
  have hd (i : D.H) : M / d i * d i = M :=
    Int.ediv_mul_cancel (Finset.dvd_prod_of_mem d (Finset.mem_univ _))
  have hq (i : D.H) : 0 < M / d i :=
    pos_of_mul_pos_left (by rw [hd]; exact hM) (hp i).le
  have hu : u ≠ 0 := by
    intro he
    apply hl
    funext i
    exact (mul_eq_zero.mp (show l i * (M / d i) = 0 from congrFun he i)).resolve_right (hq i).ne'
  have he (v : D.V) : D.deg l v * M = 2 * D.B v u := by
    rw [deg,Finset.sum_mul,D.B_sum' v,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = l i * (M / d i) * (D.w v i * d i) := by
        conv_lhs => rhs; rw [← hd i]
        ring
      _ = _ := by rw [show D.w v i * d i = _ from D.w_eq v i]; unfold u;ring
  by_contra! hn
  have h := mul_pos (show (0:ℤ) < 2 by omega) (D.pos u hu)
  change 0 < 2 * D.B u u at h
  rw [D.B_sum u,Finset.mul_sum] at h
  apply h.not_ge
  refine Finset.sum_nonpos fun i _ => ?_
  rw [mul_left_comm,← he]
  change l i * (M / d i) * _ ≤ _
  rw [← mul_assoc, mul_right_comm (l i)]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (hn i) (hq i).le) hM.le

lemma reflect_l (l : D.H → ℤ) (q : D.H) (v : D.V) :
    D.deg (fun i => l i - if i = q then D.deg l (D.e q) else 0) v =
      D.deg l (D.refl q v) := by
  rw [deg,deg]
  simp only [sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [deg,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [D.w_refl]; ring

lemma large_value (l : D.H → ℤ) (hl : l ≠ 0) : ∃ u, D.Rt u ∧ 2 ≤ D.deg l u := by
  by_contra! hn
  obtain ⟨q,hq⟩ := D.get_pair l hl
  have ha := hn _ (D.rt_e q)
  have hb := hn _ (D.rt_neg (D.rt_e q))
  rw [deg_neg] at hb
  have hd : D.deg l (D.e q) = 1 ∨ D.deg l (D.e q) = -1 := by
    have := right_ne_zero_of_mul hq.ne'
    omega
  let m := fun i => l i - if i = q then D.deg l (D.e q) else 0
  have hm : m ≠ 0 := by
    intro h
    have h' := D.reflect_l l q (D.e q)
    change D.deg m (D.e q) = _ at h'
    rw [h,refl_e,deg_neg,show D.deg 0 (D.e q) = 0 by simp [deg]] at h'
    omega
  have hlt : (∑ i, (m i).natAbs) < ∑ i, (l i).natAbs := by
    have hs : (m q).natAbs < (l q).natAbs := by
      rw [show m q = l q - D.deg l (D.e q) by simp [m]]
      rcases hd with hd|hd <;> rw [hd] at hq ⊢ <;> simp only [mul_neg,mul_one] at hq <;> omega
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨q,Finset.mem_univ _,hs⟩
    by_cases h : i = q
    · subst i; exact hs.le
    · simp [m,h]
  obtain ⟨v,hv,hval⟩ := large_value m hm
  exact (hn _ (D.rt_refl q hv)).not_ge ((D.reflect_l l q v) ▸ hval)
termination_by ∑ i, (l i).natAbs
decreasing_by exact hlt

lemma two_le (l : D.H → ℤ) (hl : l ≠ 0) (M : ℕ)
    (hp : ∀ i, 0 ≤ D.deg l (D.e i)) (hm : ∀ i, D.deg l (D.a i) ≤ (M : ℤ)) : 2 ≤ M := by
  obtain ⟨u,hu,he⟩ := D.large_value l hl
  rcases hu with ⟨i,rfl⟩|⟨i,hi⟩
  · have := hm i; omega
  · have h := D.deg_pos l hp (D.rt_a i) (D.ht_a i)
    rw [hi,deg_neg] at h
    omega

end WJS.Data
