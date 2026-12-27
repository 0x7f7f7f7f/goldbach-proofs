import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Extract
import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Cross
import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.CloudSq
import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Estimate
import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Cap

/- For an arbitrary finite sum the height cutoff can be chosen after applying the triangular correspondences. Both norms use this same cutoff. -/
noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm

private lemma cancel_bound {x y C r : ℝ} (hr : 0 < r) (hc : 0 ≤ C)
    {z w : ℂ} (hx : (x : ℂ) = r * z) (hy : (y : ℂ) = r * w)
    (h : ‖(r : ℂ) * z‖ ^ 2 ≤ C * x * y) :
    |z.re| ≤ C * |w.re| := by
  have hx' : |x| = r * |z.re| := by
    have he := congrArg Complex.re hx
    rw [Complex.ofReal_re,Complex.re_ofReal_mul] at he
    rw [he,abs_mul,abs_of_pos hr]
  have hy' : |y| = r * |w.re| := by
    have he := congrArg Complex.re hy
    rw [Complex.ofReal_re,Complex.re_ofReal_mul] at he
    rw [he,abs_mul,abs_of_pos hr]
  rw [← hx,Complex.norm_real,Real.norm_eq_abs,pow_two] at h
  have h' := h.trans ((le_abs_self _).trans_eq (by
    rw [abs_mul,abs_mul,abs_of_nonneg hc] : |C * x * y| = C * |x| * |y|))
  by_cases hx0 : x = 0
  · have := (mul_eq_zero.mp (hx'.symm.trans (by simp [hx0]))).resolve_left hr.ne'
    rw [this]
    positivity
  rw [mul_comm C,mul_assoc] at h'
  have ht := le_of_mul_le_mul_left h' (abs_pos.mpr hx0)
  rw [hx',hy',mul_left_comm C] at ht
  exact le_of_mul_le_mul_left ht hr

theorem poly (K : Type) [Field K] [Fintype K] (ho : Odd (Fintype.card K))
    (ε : ℝ) (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ PolyBound K ε C := by
  obtain ⟨C,hC,h⟩ := estimate ho he
  refine ⟨C,hC,?_⟩
  intro Q hQ I _ A z hA hz d H hn hc hd
  obtain ⟨b,hb,hbA⟩ := hA
  let B : I × Ix H → Arr K[X] := fun p => tri H p.2 * A p.1
  let w : I × Ix H → ℂ := fun p => z p.1
  have hbB (p : I × Ix H) : (B p).det = H*b := by simp [B,tri_det,hbA]
  have hw : ∑ p, w p = 0 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [w,hz,sum_const_zero]
  choose Y hY using (fun i => at_exists (show (A i).det ≠ 0 by rwa [hbA]))
  choose X hX using (fun i => at_exists (show (B i).det ≠ 0 by rw [hbB]; exact mul_ne_zero hn hb))
  let n := (univ.sup (fun i => (X i).ht)) + (univ.sup (fun j => (Y j).ht)) + 1
  have hx (i) : (X i).ht < n :=
    Nat.lt_succ_of_le (le_add_right (le_sup (f:=fun i => (X i).ht) (mem_univ i)))
  have hy (j) : (Y j).ht < n :=
    Nat.lt_succ_of_le (le_add_left (le_sup (f:=fun j => (Y j).ht) (mem_univ j)))
  let := Plane.fin hQ.ne_zero
  let π := AdjoinRoot.mk Q
  have nx := nice_at π hX hbB hx hw
  have ny := nice_at π hY hbA hy hz
  have ht := h (Q:=Q) n d hn hd _ _ nx ny (cap ho hQ hn hc hb)
  have hf : coeff Q H X Y w z = coeff Q 1 X X w w := corr_fold hX hY hbA hn hc z
  rw [cloud_cross hc X Y w z hx hy,hf] at ht
  change Energy Q B w ≤ _
  rw [corr_energy hX hbB, corr_energy hY hbA]
  exact cancel_bound (copies_pos (AdjoinRoot Q)) (by positivity)
    (cloud_sq Q X w hx) (cloud_sq Q Y z hy) ht

end Herm
end
