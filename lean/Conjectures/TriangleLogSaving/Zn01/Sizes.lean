import Conjectures.TriangleLogSaving.Zk03.Defs

/- Adapted from the fourth-moment estimates of allezgavin, ZK03.Sizes. -/
noncomputable section
open MeasureTheory ZE Filter
open scoped Real
open QuartZ
namespace LogGridSharp

private lemma b_budget {b ε : ℝ} (hb : 2/5 ≤ b) (he : 0 < ε) (he1 : ε ≤ 1)
    (hb' : b = (1-ε/100)/2) (hp : π^2 ≤ 16) :
    π^2/(32*b^2) + ε/100 ≤ (π^2/8+ε/2)*(1-ε/50) := by
  have hsq : 4/25 ≤ b^2 := by nlinarith
  have hdef : 1 - 4*b^2 ≤ ε/50 := by rw [hb']; nlinarith [sq_nonneg ε]
  have aux : π^2/(32*b^2) ≤ π^2/8 + ε/8 := by
    rw [div_le_iff₀ (by linarith : 0 < 32*b^2)]
    linarith only [mul_le_mul_of_nonneg_left hdef (sq_nonneg π),
      mul_le_mul_of_nonneg_right hp he.le, mul_le_mul_of_nonneg_left hsq he.le, he]
  linarith only [aux, mul_le_mul_of_nonneg_right hp he.le,
    mul_le_mul_of_nonneg_left he1 he.le, he]

private lemma d_budget {b d ε : ℝ} (hb : 2/5 ≤ b) (he : 0 < ε) (he1 : ε ≤ 1)
    (hd : d = ε/500) (hp : π^2 ≤ 16) :
    π^2*d^2/b^2 ≤ ε/100 := by
  have hsq : 4/25 ≤ b^2 := by nlinarith
  rw [div_le_iff₀ (by linarith : 0 < b^2), hd]
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg ε),
    mul_le_mul_of_nonneg_left he1 he.le, mul_le_mul_of_nonneg_left hsq he.le, he]

theorem sizesU (M K₀ : ℝ) (hM : 0 < M) (hK : 0 < K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 < H → ∀ᶠ T : ℝ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    200000*Real.log T ≤ ε*T →
    ∃ b d : ℝ, 0 < b ∧ 0 < d ∧ 2*(b*T)+2*(d*T) ≤ T-1000*Real.log T ∧ ∀ m : ℝ,
      (1 - π^2/(4*(b*T)^2) - π^2*(d*T)^2/(b*T)^2)*(M/(b*T)) ≤ m →
      0 < m ∧
      (∀ y : ℝ, y*m ≤ (π^2/(32*(b*T)^2))*(M/(b*T))+H/T^6 → T^2*y ≤ π^2/8+ε/2) ∧
      (∀ z : ℝ, z*m ≤ K₀/((b*T)^4*(d*T))+H/T^6 → ε*(T^4*z) ≤ C) := by
  refine ⟨10^6*(K₀+1)/M, by positivity, ?_⟩

  intro H hH
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop H,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (H/M))] with T hT hTH hl hg
  intro ε he he1 hclose
  let b := (1-ε/100)/2
  let d := ε/500
  have hb : 2/5 ≤ b := by unfold b; linarith
  have hb1 : b ≤ 1 := by unfold b; linarith
  have hb0 : 0 < b := by linarith
  have hd : 0 < d := by unfold d; positivity
  refine ⟨b,d,hb0,hd,by unfold b d; linarith,?_⟩
  have hTE : H/(M*(ε/100)) ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    have hm := (div_le_iff₀ hM).mp hg
    linarith only [hm,mul_le_mul_of_nonneg_left hclose hM.le,mul_pos hM (show 0 < Real.log T by linarith)]
  have hTB : (π^2/(4*b^2))/(ε/100) ≤ T := by
    have hpi : π^2 ≤ 16 := by nlinarith only [Real.pi_pos,Real.pi_lt_four]
    have hb2 : 4/25 ≤ b^2 := by nlinarith only [hb]
    have hq : π^2/(4*b^2) ≤ 25 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ht : 0 < T := by linarith
  have hts : T ≤ T^2 := by nlinarith
  have herr : H/T ≤ M*(ε/100) := (div_le_iff₀ ht).mpr
    (by linarith only [(div_le_iff₀ (by positivity)).mp hTE])
  have hfirst : π^2/(4*(b*T)^2) ≤ ε/100 := by
    rw [show π^2/(4*(b*T)^2) = π^2/(4*b^2)/T^2 by field_simp,
      div_le_iff₀ (by positivity : 0 < T^2)]
    linarith only [(div_le_iff₀ (by positivity)).mp (hTB.trans hts)]
  have hp : π^2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hsecond : π^2*(d*T)^2/(b*T)^2 ≤ ε/100 := by
    rw [show π^2*(d*T)^2/(b*T)^2 = π^2*d^2/b^2 by field_simp]
    exact d_budget hb he he1 rfl hp
  intro m hm
  have hl : (1-ε/50)*M ≤ m*(b*T) := by
    rw [← div_le_iff₀ (by positivity : 0 < b*T), mul_div_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hfirst,hsecond])
      (show 0 ≤ M/(b*T) by positivity)) hm
  have hl' : M/2 ≤ m*(b*T) := by
    linarith only [hl, mul_le_mul_of_nonneg_right he1 hM.le, hM]
  have hm' : 0 < m*(b*T) := by linarith
  refine ⟨pos_of_mul_pos_left hm' (by positivity), ?_, ?_⟩
  · intro y hy
    apply le_of_mul_le_mul_right _ hm'
    have hbt : b/T^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    calc
      _ = (y*m)*(T^2*(b*T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ T^2*(b*T))
      _ = π^2/(32*b^2)*M + (H/T)*(b/T^2) := by field_simp
      _ ≤ (π^2/(32*b^2)+ε/100)*M := by
        linarith only [(mul_le_of_le_one_right (by positivity : 0 ≤ H/T) hbt).trans herr]
      _ ≤ ((π^2/8+ε/2)*(1-ε/50))*M :=
        mul_le_mul_of_nonneg_right (b_budget hb he he1 rfl hp) hM.le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl (by positivity)
  · intro z hz
    apply le_of_mul_le_mul_right _ hm'
    have hcube : (2/5 : ℝ)^3 ≤ b^3 := pow_le_pow_left₀ (by norm_num) hb 3
    have hk : 500*K₀/b^3 ≤ 10000*K₀ := by
      rw [div_le_iff₀ (by positivity : 0 < b^3)]
      linarith only [mul_le_mul_of_nonneg_right hcube hK.le, hK]
    have htail : ε*b*(H/T) ≤ 1 := by
      have hh : H/T ≤ 1 := (div_le_iff₀ ht).mpr (by linarith)
      exact (mul_le_of_le_one_right (by positivity : 0 ≤ ε*b) hh).trans
        ((mul_le_of_le_one_right he.le hb1).trans he1)
    calc
      _ = (z*m)*(ε*T^4*(b*T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ ε*T^4*(b*T))
      _ = 500*K₀/b^3 + ε*b*(H/T) := by unfold d; field_simp
      _ ≤ 10^6*(K₀+1)/M*(M/2) := by
        rw [show 10^6*(K₀+1)/M*(M/2) = 10^6*(K₀+1)/2 by field_simp]
        linarith only [hk, htail, hK]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl' (by positivity)

end LogGridSharp
