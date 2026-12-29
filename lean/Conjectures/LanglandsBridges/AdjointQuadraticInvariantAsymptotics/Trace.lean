import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Euler
import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Psi

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ

instance normWordFintype (n : ℕ) : Fintype (NormWord n) := by
  let _ := normWord_finite n
  exact Fintype.ofFinite _

def H (t : Ang) (n : ℕ) : ℂ := ∑ w : NormWord n, psi t (weight w.val)

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}

def character (hf : Model K f) (n : ℕ) (t : Ang) : ℂ :=
  ∑ a : Idx K (n-1), psi t (μ hf (n-1) a)

theorem character_zero (hf : Model K f) (n : ℕ) :
    character hf n 0 = (Module.finrank K (ell K n) : ℂ) := by
  simp [character,psi_at_zero,Idx,ell]
  rfl

theorem continuous_character (hf : Model K f) (n : ℕ) : Continuous (character hf n) := by
  unfold character
  exact continuous_finsetSum _ fun _ _ => continuous_psi _

namespace Dynkin

/-- The trace identities only require an additive functional taking one to one.
This avoids choosing any complex embedding of the base field. -/
def readout (K : Type) [Field K] [CharZero K] : K →+ ℂ :=
  (Rat.castHom ℂ).toAddMonoidHom.comp
    (Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:K) ≠ 0)).choose.toAddMonoidHom

theorem readout_one (K : Type) [Field K] [CharZero K] : readout K 1 = 1 := by
  change (↑((Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:K) ≠ 0)).choose 1) : ℂ) = 1
  rw [(Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:K) ≠ 0)).choose_spec, Rat.cast_one]

theorem readout_nat (K : Type) [Field K] [CharZero K] (n : ℕ) :
    readout K (n:K) = (n:ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,map_add,readout_one,ih,Nat.cast_succ]

theorem readout_sign (n : ℕ) (x : K) :
    readout K (((-1:K)^n)*x) = ((-1:ℂ)^n) * readout K x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_neg_one, neg_mul, map_neg, ih, pow_succ, mul_neg_one, neg_mul]

variable (hf : Model K f)

def tracePart (t : Ang) (j : ℕ) (a : Idx K j) (n : ℕ) : ℂ :=
  ∑ w : NormWord n, psi t (weight w.val) * readout K
    (coordN hf n w (basisLetter hf j a * D j (dualLetter hf j a) (valWord hf w.val)))

theorem tracePart_zero (t : Ang) (j : ℕ) (a : Idx K j) {n : ℕ} (hn : n ≤ j) :
    tracePart hf t j a n = 0 := by
  apply Finset.sum_eq_zero
  intro w _
  rw [high_D (normWord_mem hf n w) hn, mul_zero, map_zero, map_zero, mul_zero]

theorem sum_tracePart (t : Ang) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ a, tracePart hf t j a n = (n:ℂ) * H t n := by
  have h (w : NormWord n) := congrArg (coordN hf n w) (euler hf (normWord_mem hf n w))
  simp only [term,map_sum,map_smul,smul_eq_mul,coordN_self,mul_one] at h
  unfold tracePart H
  rw [Finset.mul_sum]
  simp_rw [show ∀ j, (∑ a : Idx K j, ∑ w : NormWord n,
      psi t (weight w.val) * readout K
        (coordN hf n w (basisLetter hf j a * D j (dualLetter hf j a) (valWord hf w.val)))) =
    ∑ w : NormWord n, ∑ a : Idx K j, psi t (weight w.val) * readout K
        (coordN hf n w (basisLetter hf j a * D j (dualLetter hf j a) (valWord hf w.val))) from
    fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [← Finset.mul_sum,← map_sum (readout K),h w,readout_nat,mul_comm (n:ℂ)]

private theorem switch_trace (t : Ang) (j : ℕ) (a : Idx K j) (m : ℕ) :
    tracePart hf t j a (j+1+m) = psi t (μ hf j a) *
      ∑ u : NormWord m, psi t (weight u.val) * readout K
        (coordN hf m u (D j (dualLetter hf j a) (basisLetter hf j a * valWord hf u.val))) := by
  let n := j+1+m
  let e := basisLetter hf j a
  let d := D j (dualLetter hf j a)
  let b := fun k (w : NormWord k) => valWord hf w.val
  have hd (w : NormWord n) : d (b n w) ∈ graded hf m := by
    have h := graded_D (normWord_mem hf n w) j (dualLetter hf j a)
    rw [show n-(j+1)=m by unfold n; omega] at h
    exact h
  have he (u : NormWord m) : e * b m u ∈ part hf n (μ hf j a + weight u.val) :=
    part_mul (basisLetter_part hf j a) (normWord_part hf m u)
  let r := fun (w : NormWord n) (u : NormWord m) =>
    readout K (coordN hf m u (d (b n w)) * coordN hf n w (e * b m u))
  have hw (w : NormWord n) :
      readout K (coordN hf n w (e * d (b n w))) = ∑ u, r w u := by
    conv_lhs => rw [← sum_graded hf (hd w)]
    simp only [Finset.mul_sum, mul_smul_comm,map_sum,map_smul,smul_eq_mul,r,b]
  have hu (u : NormWord m) :
      readout K (coordN hf m u (d (e * b m u))) = ∑ w, r w u := by
    conv_lhs => rw [← sum_graded hf (part_le hf _ _ (he u))]
    simp only [map_sum,map_smul,smul_eq_mul,r,b]
    exact Finset.sum_congr rfl fun w _ => congrArg (readout K) (mul_comm _ _)
  change (∑ w : NormWord n, psi t (weight w.val) *
      readout K (coordN hf n w (e * d (b n w)))) =
    psi t (μ hf j a) * ∑ u : NormWord m, psi t (weight u.val) *
      readout K (coordN hf m u (d (e * b m u)))
  simp only [hw,hu,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hn : coordN hf n w (e*b m u) = 0
  · simp [r,hn]
  rw [coordN_weight hf w (he u) hn, psi_add, mul_assoc]

theorem tracePart_next (t : Ang) (j : ℕ) (a : Idx K j) (m : ℕ) :
    tracePart hf t j a (j+1+m) = psi t (μ hf j a) *
      (((-1:ℂ)^(j+1)) * tracePart hf t j a m + ((j+1:ℕ) : ℂ) * H t m) := by
  rw [switch_trace]
  congr 1
  unfold H tracePart
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [D_mul_layer (normWord_mem hf m u) (basisLetter_mem hf j a),
    dualLetter_self, mul_one, map_add, map_smul, map_smul, coordN_self, smul_eq_mul,
    smul_eq_mul, mul_one, map_add, readout_sign, readout_nat]
  ring

end Dynkin
end AQ
