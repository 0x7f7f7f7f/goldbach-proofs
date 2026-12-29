import Conjectures.Collatz.InverseUniformGrowth.G071
import Conjectures.Collatz.InverseUniformGrowth.G084
section
 



noncomputable section

namespace Ternary.Critical.Observation

open Ternary.Sync Filter Finset

variable {ι : Type*} {w : ι → ℝ} {c : ι → ℤ} {h : ℕ} {u : ℤ}

private theorem gain_bound {G H v s L Z : ℝ}
    (hH : 0 < H) (hv : v ≤ H) (hs : 0 ≤ s) (hG : 0 ≤ G)
    (he : Z-L*v ≤ -(s*G)) :
    Z ≤ (L-s/H*G)*v := by
  have hi := mul_le_mul_of_nonneg_left hv (show 0 ≤ s/H*G by positivity)
  rw [show s/H*G*H = s*G by field_simp] at hi
  linarith only [he,hi]


 
theorem forced_step (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) (hm : MeanBounds) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (m l : ℕ) (E : ℝ), (∀ x : ℤ, x ≡ u [ZMOD (3:ℤ)^h] →
        |average w c (m+1+l) x - average w c (m+1) x| ≤ E) →
        lag (m+d) l ≤ ρ*lag m l + C*E := by
  obtain ⟨a,H,ha,hbox⟩ := hm
  have hH : 0 < H := (hbox 0).upper_pos ha
  have hAH : a ≤ H := ((hbox 0 ⟨1,by decide⟩).1).trans (hbox 0 _).2
  obtain ⟨d,R,hg⟩ := route_gain hw hh hc ha hH hbox
  let C := q^R/H
  have hq := q_pos
  have hC : 0 < C := by unfold C; positivity
  have hc' : C*H ≤ 1 := by
    rw [show C = q^R/H from rfl,div_mul_cancel₀ _ hH.ne']
    exact pow_le_one₀ hq.le q_lt.le
  have hr : 0 ≤ 1-C*(a/2) := by
    linarith only [hc',mul_le_mul_of_nonneg_left hAH hC.le]
  refine ⟨1+d,by omega,1-C*(a/2),C,hr,sub_lt_self _ (by positivity),hC,?_⟩
  intro m l E he
  have hE := (abs_nonneg _).trans (he u (Int.ModEq.refl _))
  have hbase : lag (m+(1+d)) l ≤ lag m l :=
    lag_antitone l (by omega : m ≤ m+(1+d))
  by_cases hsmall : E < lag m l*(a/2)
  case neg =>
    apply hbase.trans
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) hC.le]
  have hL := pos_of_mul_pos_left (hE.trans_lt hsmall) (show 0 ≤ a/2 by positivity)
  have hstep (u : Target) :
      |W (m+1+l) u - W (m+1) u| ≤ lag m l * W (m+1) u :=
    (lag_diff (m+1) l u).trans (mul_le_mul_of_nonneg_right
      (lag_antitone l (by omega : m ≤ m+1)) (W_pos _ _).le)
  have hsi (t : Target) (σ : ℝ) (hs : σ=1 ∨ σ = -1) :
      σ*(W (m+1+d+l) t-W (m+1+d) t) ≤
        ((1-C*(a/2))*lag m l+C*E)*W (m+1+d) t := by
    obtain ⟨k,y,hk,ht,hd,hg'⟩ := hg (m+1) l (lag m l) E hL hsmall.le hstep he t σ hs
    have hL' (j : ℕ) (hj : m+1-1 ≤ j) (z : Target) :
        σ*(W (j+l) z-W j z) ≤ lag m l*W j z :=
      (signed_le hs (lag_diff j l z)).1.trans (mul_le_mul_of_nonneg_right
        (lag_antitone l (by omega : m ≤ j)) (W_pos j z).le)
    have hp := gap_path (m := m+1) (x := y) (t := t) (by omega) ht hd hL'
    have hg0 := sub_nonneg.mpr hsmall.le
    have ht' := mul_le_mul (pow_le_pow_of_le_one hq.le q_lt.le hk) hg' hg0
      (pow_nonneg hq.le k)
    rw [show (1-C*(a/2))*lag m l+C*E = lag m l-q^R/H*(lag m l*(a/2)-E) by
      unfold C; ring]
    apply gain_bound hH (hbox _ _).2 (pow_nonneg hq.le _) hg0
    linarith only [hp,ht']
  rw [← Nat.add_assoc]
  apply lag_le
  intro t
  exact abs_le.mpr ⟨by linarith only [hsi t (-1) (Or.inr rfl)],
    by simpa only [one_mul] using hsi t 1 (Or.inl rfl)⟩

end Ternary.Critical.Observation
end
end
