import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseModRatio
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockTargets

open Finset

namespace P61.Base
noncomputable section

open Seed

variable {B : Base} {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {δ κ T H J K M : ℝ}
  {W : ℕ → ℝ → ℝ} {A : ℕ → ℝ}

theorem Initial.kappa_le_one (h : B.Initial v p δ κ) : κ ≤ 1 := by
  refine (h.inside true 0 (by constructor <;> norm_num)).trans ?_
  rw [← h.total 0, Fintype.sum_bool]
  exact le_add_of_nonneg_right (h.nonneg _ _)

theorem Initial.normalized_majorant (h : B.Initial v p δ κ)
    (s : SmallBlocks W δ κ A) {n : ℕ} (hn : 0 < n) : 2*A n/δ ≤ 1 := by
  have hκ := h.κpos
  have hδ := h.δpos
  have ha (i : ℕ) : 0 ≤ A i := (abs_nonneg _).trans (s.majorant i 0)
  have hc : 1 ≤ 2/κ := by
    rw [le_div_iff₀ hκ]
    linarith [h.kappa_le_one]
  have hm : A n ≤ κ*δ/2 := by
    calc
      A n ≤ (2/κ)^n * A n := le_mul_of_one_le_left (ha n) (one_le_pow₀ hc)
      _ = (2/κ)^(n-1+1) * A (n-1+1) := by rw [Nat.sub_add_cancel hn]
      _ ≤ _ := le_trans (single_le_sum (f := fun i => (2/κ)^(i+1) * A (i+1))
          (fun i _ => mul_nonneg (by positivity) (ha _))
          (mem_range.mpr (show n-1 < n by omega))) (s.budget n)
  rw [div_le_iff₀ hδ]
  linarith only [hm, mul_le_of_le_one_left hδ.le h.kappa_le_one]

theorem Initial.long_gevrey (h : B.Initial v p δ κ) (s : SmallBlocks W δ κ A)
    (hv : realGevrey H v M) (hw : ∀ n, realGevrey K (W n) (A n))
    (hJ : H ≤ J) (hK : B.q*K ≤ J) (hs : (H/J)*M ≤ δ/2)
    (a : Bool) (u : List Bool) (hu : u ≠ []) :
    realGevrey J ((B.alternating v p W).K a u) 1 := by
  have hj := hv.pos.trans_le hJ
  have he : realGevrey J (fun x => W u.length (B.advance a x)) (A u.length) :=
    gevrey.affine (hw _) (-B.q) ((1+B.q)*(bit a-1/2)) hj
      (by rw [abs_neg, abs_of_pos B.q_pos]; exact hK)
  have hd : gevrey J (fun x => (W u.length (B.advance a x) : ℂ) / (v x : ℂ))
      (2*A u.length/δ) := by
    apply gevrey.div_supported he hv hJ h.δpos hs
      (S := {x : ℝ | |x| ≤ 2}) (isClosed_le continuous_abs continuous_const)
    · intro x hx
      have hne : W u.length (B.advance a x) ≠ 0 := fun hz => hx (by simp [hz])
      exact B.enter_bound a x (s.support _ _ hne)
    · intro x hx
      simpa using (h.v_lower x hx).trans (le_abs_self _)
  let z := Blocks.sign a * Blocks.mask u * B.q
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_mul, abs_mul, Blocks.abs_sign, one_mul, abs_of_pos B.q_pos]
    by_cases hm : Blocks.mask u = 0
    · simp [hm]
    · rw [Blocks.abs_mask hm, one_mul]
      exact B.q_lt_one.le
  have hm := (gevrey.const hj (z:ℂ)).mul hd
  have hu' : 0 < u.length := List.length_pos_iff.mpr hu
  have hb : ‖(z : ℂ)‖ * (2*A u.length/δ) ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left hd.nonneg hz).trans (h.normalized_majorant s hu')
  have heq : (fun x => ((B.alternating v p W).K a u x : ℂ)) =
      fun x => (z:ℂ) * ((W u.length (B.advance a x) : ℂ) / (v x : ℂ)) := by
    funext x
    simp only [alternating, z, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  unfold realGevrey
  rw [heq]
  exact hm.mono hb

theorem Initial.factorBounds (h : B.Initial v p δ κ) (s : SmallBlocks W δ κ A)
    (hv : realGevrey H v M) (hp : ∀ a, realGevrey H (p a) M)
    (hw : ∀ n, realGevrey K (W n) (A n))
    (hJ : H ≤ J) (hK : B.q*K ≤ J) (hs : (H/J)*M ≤ δ/2)
    (hT : 1 ≤ T) (hM : M ≤ T) :
    (B.alternating v p W).FactorBounds (gevrey J) T where
  pos := zero_lt_one.trans_le hT
  single a := ((hp a).mono_parameter hJ).mono hM
  long a u hu := (h.long_gevrey s hv hw hJ hK hs a u hu).mono (one_le_pow₀ hT)

end
end P61.Base
