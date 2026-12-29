import Conjectures.TriangleLogSaving.Zk02.Fejer
import Conjectures.TriangleLogSaving.Zk02.High
import Conjectures.TriangleLogSaving.Zk02.Interp
import Conjectures.TriangleLogSaving.Zk02.Shift

noncomputable section
open MeasureTheory Filter ZE
open scoped Real
namespace StableZ

private lemma sample_abs {f : ℝ → ℝ} (hp : prob f) (y : ℝ) : |cf f y| ≤ 1 := by
  unfold cf
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ hp.2.2.le
  apply integral_mono (cfInt hp y).abs hp.2.1
  intro s
  simp only [abs_mul, abs_of_nonneg (hp.1 s)]
  exact mul_le_of_le_one_left (hp.1 s) (Real.abs_cos_le_one _)

theorem sample : ∀ B : ℝ, 1 ≤ B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ L : ℕ, 6 ≤ L → (L:ℝ) ≤ Real.log T →
    ∀ f : ℝ → ℝ, Tail T f → Y T f ≤ π^2/8+B/(L:ℝ) → ∀ t : ℝ, |t| ≤ 1 →
    |cf f (t*T) - G t| ≤ C / Real.sqrt (L:ℝ) := by
  intro B hB
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B+2 := by linarith
  obtain ⟨C,hC,hinterp⟩ := interp (B+2) hb'
  refine ⟨5000*B+C, by positivity, ?_⟩
  filter_upwards [high (B+2) hb', eventually_gt_atTop (0:ℝ)] with T hhigh hT
  intro L hL hlog f hf hy t ht
  have hL' : (6:ℝ) ≤ L := by exact_mod_cast hL
  have hLp : 0 < (L:ℝ)-1 := by linarith
  have hy' : Y T f ≤ B+2 := by
    have hdiv : B/(L:ℝ) ≤ B := div_le_self hb.le (by linarith)
    have hp : π^2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    linarith
  let d := T / ((L:ℝ)-1)
  let u := fun k : ℕ => if k = L-1 then 0 else cf f (k*d)
  have hu (k : ℕ) : |u k| ≤ 1 := by
    unfold u
    split
    · norm_num
    · exact sample_abs hf.2.1 _
  have hz : u (L-1) = 0 := by simp [u]
  have he (k : ℕ) (hk : k ≤ L-2) : u k = cf f (k*d) :=
    ite_eq_right (by omega)
  have hlo : 1 - 4*(π^2/8+B/(L:ℝ))/((L:ℝ)-1)^2 ≤ u 1 := by
    rw [he 1 (by omega), Nat.cast_one, one_mul]
    apply le_trans _ (cfLow hf d)
    apply sub_le_sub_left
    calc
      4*d^2*(cost f-1) = 4 * Y T f / ((L:ℝ)-1)^2 := by
        unfold d Y
        rw [div_pow]
        ring
      _ ≤ _ := by gcongr
  have hfar (k : ℕ) (hk : L-1 ≤ k) : |cf f (k*d)| ≤ 1/(L:ℝ)^16 := by
    apply hhigh L hL hlog f hf hy'
    have hk' : (L:ℝ)-1 ≤ k := by
      have h : ((L-1:ℕ):ℝ) ≤ k := by exact_mod_cast hk
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
    calc
      T = ((L:ℝ)-1) * d := (mul_div_cancel₀ _ hLp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hk' (div_nonneg hT.le hLp.le)
  have hpoly := fejer L hL f hf.2.1 d hfar u (fun k hk => he k (Finset.mem_Icc.mp hk).2)
  have hgrid := shift L hL B hB u hu hz hlo hpoly
  have hbound := hinterp T f hT hf hy' L hL (5000*B/Real.sqrt (L:ℝ))
  apply le_trans (hbound (fun k hk hkl => by
    rw [← show u k = cf f (k*(T/((L:ℝ)-1))) from he k hkl]
    exact hgrid k hk hkl) t ht)
  rw [add_div]
  have hroot : Real.sqrt (L:ℝ) ≤ L := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hpos : 0 < (L:ℝ) := by linarith
  gcongr

end StableZ
