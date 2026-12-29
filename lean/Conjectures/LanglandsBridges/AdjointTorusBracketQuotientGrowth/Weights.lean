import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Survivors
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Witt

noncomputable section
open scoped Classical
open ACG EIC Module
namespace ATQ

def width : ℝ := 1 + ∑ a : Letter, |(wtL a 0 : ℝ)|

theorem width_pos : 0 < width := by unfold width; positivity

theorem word_bound (t : ℝ) (w : List Letter) :
    tilt t (weight w) ≤ Real.exp (width * |t|) ^ w.length := by
  induction w with
  | nil => simp [tilt,weight_nil]
  | cons a w ih =>
    have hw : tilt t (wtL a) ≤ Real.exp (width * |t|) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ |t * (wtL a 0 : ℝ)| := le_abs_self _
        _ = |(wtL a 0 : ℝ)| * |t| := by rw [abs_mul,mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          unfold width
          exact (Finset.single_le_sum (f := fun b : Letter => |(wtL b 0 : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
            (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _)
    rw [weight_cons,tilt_add,List.length_cons,pow_succ']
    exact mul_le_mul hw ih (Real.exp_pos _).le (Real.exp_pos _).le

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
  (hf : Model K f)

theorem mu_bound (t : ℝ) (j : ℕ) (a : Idx K j) :
    tilt t (μ hf j a) ≤ Real.exp (width * |t|) ^ (j+1) := by
  have h : ∃ w : List Letter, w.length = j+1 ∧ weight w = μ hf j a := by
    by_contra h
    have hb : part hf (j+1) (μ hf j a) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,hw,he,_⟩
      exact (h ⟨w,hw,he⟩).elim
    have hz : basisLetter hf j a = 0 := hb (basisLetter_part hf j a)
    exact (lBasis hf j).ne_zero a (Subtype.ext hz)
  obtain ⟨w,hw,he⟩ := h
  rw [← he,← hw]
  exact word_bound t w

namespace Representation

variable {hf} {S : Alg K →ₐ[K] Alg K}

theorem scaled_coordinate (hS : Scales hf S) {n : ℕ} {z : Alg K} (hz : z ∈ layers K n)
    (a : Idx K n) :
    dualLetter hf n a (S z) = scale K (μ hf n a) * dualLetter hf n a z := by
  have h (b : Idx K n) : dualLetter hf n a (S (basisLetter hf n b)) =
      scale K (μ hf n a) * dualLetter hf n a (basisLetter hf n b) := by
    rw [hS.2 _ _ _ (basisLetter_part hf n b),map_smul,smul_eq_mul,basisLetter,
      dualLetter_mem,Basis.repr_self_apply]
    split <;> simp_all only [mul_zero]
  conv_lhs => rw [← sum_layer hf hz]
  conv_rhs => rw [← sum_layer hf hz]
  simp only [map_sum,map_smul,smul_eq_mul,h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

theorem transport (hS : Scales hf S) {k j : ℕ} {u : Alg K}
    (hu : u ∈ stable hf S k) (b : Idx K j) (i : Idx K (k+j))
    (he : dualLetter hf (k+j) i (operate (k+j+1) u (basisLetter hf j b)) ≠ 0) :
    μ hf (k+j) i 0 = μ hf j b 0 := by
  obtain ⟨h1,h2⟩ := (stable_iff hf S).mp hu
  have h := scaled_coordinate hS (operate_mem h1 (basisLetter_mem hf j b)) i
  rw [show k+j+1=k+(j+1) by omega,operate_map _ hS.1 h1,h2,
    hS.2 _ _ _ (basisLetter_part hf j b)] at h
  have e : operate (k+(j+1)) u (scale K (μ hf j b) • basisLetter hf j b) =
      scale K (μ hf j b) • operate (k+(j+1)) u (basisLetter hf j b) :=
    map_smul (byElement (k+(j+1)) u) _ _
  rw [e,map_smul,smul_eq_mul] at h
  exact scale_inj (mul_right_cancel₀ he h.symm)

theorem coordinate_bound (hS : Scales hf S) (t : ℝ) {k j : ℕ} {u y : Alg K}
    (hu : u ∈ stable hf S k) (hy : y ∈ layers K j) (i : Idx K (k+j))
    (he : dualLetter hf (k+j) i (operate (k+j+1) u y) ≠ 0) :
    tilt t (μ hf (k+j) i) ≤ Real.exp (width * |t|) ^ (j+1) := by
  let L := (dualLetter hf (k+j) i).comp (byElement (k+j+1) u)
  change L y ≠ 0 at he
  rw [← sum_layer hf hy,map_sum] at he
  obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [map_smul,smul_eq_mul] at hb
  have h := transport hS hu b i (right_ne_zero_of_mul hb)
  simpa only [tilt,h] using (show tilt t (μ hf j b) ≤ _ from mu_bound hf t j b)

theorem coordinate_bound' (hS : Scales hf S) (t : ℝ) {k j n : ℕ} {u y : Alg K}
    (hk : k + j = n) (hu : u ∈ stable hf S k) (hy : y ∈ layers K j) (i : Idx K n)
    (he : dualLetter hf n i (operate (n+1) u y) ≠ 0) :
    tilt t (μ hf n i) ≤ Real.exp (width * |t|) ^ (j+1) := by
  subst n
  exact coordinate_bound hS t hu hy i he

theorem source_bound (hS : Scales hf S) (t : ℝ) (n : ℕ) (i : Idx K n) (a : Source hf S n)
    (he : (lBasis hf n).repr (generator hf S n a) i ≠ 0) :
    tilt t (μ hf n i) ≤ Real.exp (width * |t|) ^ (a.1.val+1) := by
  rw [← dualLetter_mem hf] at he
  obtain ⟨j,b,c⟩ := a
  let u := sBasis hf S (n-j.val) b
  let m := j.val
  have hm : m ≤ n := Nat.le_of_lt_succ j.isLt
  exact coordinate_bound' hS t (Nat.sub_add_cancel hm) u.property (survivor_mem S m c) i he

end Representation
end ATQ
