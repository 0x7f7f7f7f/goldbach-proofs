import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Scale
import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Expand
open Finset
open scoped ComplexConjugate
noncomputable section
namespace FWL

def apTerm (n q x a : ℕ) (g : ℕ → ℂ) : ℂ :=
  ∑ b ∈ range q, (err q b (x / a) : ℂ) * g (a * b)

theorem div_floor (x a : ℕ) :
    (x:ℝ) / a ≤ ((x / a : ℕ):ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp
  apply (div_le_iff₀ (by positivity : (0:ℝ)<a)).mpr
  have ht := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (x / a))
  exact_mod_cast ht.le

theorem div_round (x a : ℕ) :
    ‖(((x / a : ℕ) : ℂ) - (x : ℂ) / a)‖ ≤ 1 := by
  have h := div_floor x a
  have h1 : ((x/a : ℕ) : ℝ) ≤ (x:ℝ) / a := Nat.cast_div_le
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast x, ← Complex.ofReal_natCast a,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith only [h1])]
  linarith only [h]

theorem blockErr_le {n : ℕ} (h : Good n) (q x a : ℕ) (g : ℕ → ℂ) (c : ℂ)
    (V : ℝ) (hc : ‖c‖ ≤ V) (hg : ∀ k, ‖g k‖ ≤ V) :
    ‖blockErr n q x a g c‖ ≤ ‖apTerm n q x a g‖ + 2 * U n * L n * V := by
  have hV := (norm_nonneg _).trans hc
  have hT := h.nonneg
  have hU := h.upos
  have hUn := h.u_b.trans (h.b_q.trans h.q_n)
  unfold blockErr apTerm
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(((x / a : ℕ) : ℂ) - (x:ℂ) / a) * c‖ ≤ V := by
    rw [norm_mul]
    exact (mul_le_mul (div_round _ _) hc (norm_nonneg _) zero_le_one).trans (one_mul _).le
  have h2 : ‖∑ k ∈ Icc 1 (min (U n) (x / a)), (Mang k : ℂ) * g (a * k)‖ ≤
      U n * L n * V := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ Icc 1 (min (U n) (x / a)), L n * V := by
        refine sum_le_sum fun k hk => ?_
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul (h.mang (((mem_Icc.mp hk).2.trans (min_le_left _ _)).trans hUn))
          (hg _) (norm_nonneg _) hT
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)
  have h3 := one_le_mul_of_one_le_of_one_le
    (show 1 ≤ (U n:ℝ) by exact_mod_cast hU) h.one
  exact (add_le_add h1 h2).trans (by nlinarith only [mul_le_mul_of_nonneg_right h3 hV])

theorem sq_norm_sum {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    ‖∑ x ∈ s, v x‖ ^ 2 ≤ s.card * ∑ x ∈ s, ‖v x‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using (sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun x => ‖v x‖))

theorem norm_add_sq_le {x y z : ℝ} (hx : 0 ≤ x) (h : x ≤ y + z) :
    x^2 ≤ 2 * y^2 + 2 * z^2 :=
  (pow_le_pow_left₀ hx h 2).trans (by nlinarith only [sq_nonneg (y-z)])

end FWL
