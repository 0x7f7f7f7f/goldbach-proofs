import Conjectures.LanglandsBridges.TenParameterContactChart.PrepareExtract

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Prepare

variable {R : Type} [CommRing R] {wt : I → ℕ} {p s : A R} {n : ℕ}

private theorem shift_terms (hs : Good wt 6 s) (v : ℕ) :
    ∀ (u k : ℕ) (c : A R) (j : ℕ), Good wt k c → 0 < k → u+j < 4 →
      k + 6*(u+j) + 10*v = 30 →
      SumForm wt (X xi + s) (c * X xi^u * (X xi+s)^j * X yi^v) := by
  intro u
  induction u with
  | zero =>
    intro k c j hc hk hj he
    rw [pow_zero,mul_one]
    exact SumForm.term _ hc hk j v (by omega) (by omega)
  | succ u ih =>
    intro k c j hc hk hj he
    have left := ih k c (j+1) hc hk (by omega) (by omega)
    have right := ih (k+6) (-(c*s)) j (hc.mul hs).neg (by omega) (by omega) (by omega)
    convert left.add right using 1
    rw [pow_succ,pow_succ]
    ring

theorem SumForm.translate (hp : SumForm wt (X xi) p) (hs : Good wt 6 s) :
    SumForm wt (X xi + s) p := by
  obtain ⟨q,hq,rfl⟩ := hp
  apply SumForm.sum
  intro i _
  have hm : ∀ i, a i < 4 := by decide +kernel
  have he := deg_eq i
  simpa only [pow_zero,mul_one] using shift_terms hs (b i) (a i) (deg i) (q i) 0
    (hq i) (deg_pos i) (hm i) (by omega)

private theorem quintic {T : Type} [CommRing T] (x s : T) :
    -x^5 + -(5*s)*x^4 + (x+s)^5 =
      10*s^2*(x+s)^3 + -(20*s^3)*(x+s)^2 + 15*s^4*(x+s) + -(4*s^5) := by
  ring

private theorem scale_nat (hp : Good wt n p) (k : ℕ) : Good wt n ((k : A R) * p) := by
  simpa only [map_natCast,zero_add] using (Good.const wt (k : R)).mul hp

theorem shift_leading (hs : Good wt 6 s) :
    SumForm wt (X xi+s) (-X xi^5 + -(5*s)*X xi^4 + (X xi+s)^5) := by
  rw [quintic]
  have h3 := SumForm.term (X xi+s) (scale_nat (hs.pow 2) 10) (by decide) 3 0 (by decide) rfl
  have h2 := SumForm.term (X xi+s) (scale_nat (hs.pow 3) 20).neg (by decide) 2 0 (by decide) rfl
  have h1 := SumForm.term (X xi+s) (scale_nat (hs.pow 4) 15) (by decide) 1 0 (by decide) rfl
  have h0 := SumForm.term (X xi+s) (scale_nat (hs.pow 5) 4).neg (by decide) 0 0 (by decide) rfl
  simpa using ((h3.add h2).add h1).add h0

theorem shift_exists (hp : Good wt 6 p) (h5 : IsUnit (5 : R)) :
    ∃ s : A R, Good wt 6 s ∧ p = -(5*s) := by
  obtain ⟨u,hu⟩ := h5
  refine ⟨-(p * C (↑u⁻¹ : R)),(hp.mul (Good.const wt _)).neg,?_⟩
  have h : (5 : A R) * C (↑u⁻¹ : R) = 1 := by
    rw [← map_ofNat (C : R →+* A R),← hu,← map_mul,Units.mul_inv,map_one]
  rw [mul_neg,neg_neg,mul_left_comm,h,mul_one]

end TC.Prepare
