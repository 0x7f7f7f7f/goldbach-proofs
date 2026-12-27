import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Kernel
import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Line
import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Scalar
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup109EpValues

/- We use quietsmile's DSWBlock prime and framed operator estimates
on the congruence blocks arising from wuyichao71's CGU setting. -/
noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm
variable {K : Type} [Field K] [Fintype K] {Q H b : K[X]}

private theorem block_frame {p q : Key K} (hp : FitsAt (H*b) p) (hq : FitsAt b q)
    (hb : b ≠ 0) :
    ∃ D : Arr K, D.det = H.leadingCoeff ∧
      blockSet H p q =
        framed (p.1+drift q.1 p.1 H) (drift q.1 p.1 H) q.1 0 H D := by
  have hu : q.2.det ≠ 0 := hq.2.symm ▸ leadingCoeff_ne_zero.mpr hb
  let D := p.2*q.2.adj*Arr.scalar q.2.det⁻¹
  have he : D*q.2 = p.2 := by
    unfold D
    rw [mul_assoc, Arr.scalar_comm, ← mul_assoc, mul_assoc p.2 q.2.adj q.2,
      Arr.adj_mul, mul_assoc, Arr.scalar_mul, mul_inv_cancel₀ hu, Arr.scalar_one, mul_one]
  have hd := congrArg Arr.det he
  rw [Arr.det_mul, hp.2, leadingCoeff_mul, ← hq.2] at hd
  refine ⟨D, mul_right_cancel₀ hu hd, ?_⟩
  ext M
  rw [blockSet, framed, mem_filter, mem_filter]
  refine and_congr_right fun _ => ?_
  change face q.1 p.1 H M * q.2 = p.2 ↔ face q.1 p.1 H M = D
  exact ⟨fun h => Arr.mul_cancel _ _ hu (h.trans he.symm), fun h => h.symm ▸ he⟩

private theorem remove_volume {s t A x y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 ≤ A) (hy : 0 ≤ y) (h : s * (t*x)^2 ≤ A^2 * (t*y^2)) :
    Real.sqrt s * Real.sqrt t * x ≤ A * y := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hy)
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt ht.le, mul_pow]
  convert h using 1 <;> ring

omit [Fintype K] in
private theorem zero_case [Fintype (AdjoinRoot Q)] (hq : Q.Monic)
    (hr : ¬ 1 ≤ Q.natDegree) {f : Vec (AdjoinRoot Q)} (hf : total f = 0) : f = 0 := by
  have h : (0 : AdjoinRoot Q) = 1 := by
    rw [← map_one (AdjoinRoot.mk Q)]
    exact (AdjoinRoot.mk_eq_zero.mpr (show Q ∣ 1 by
      rw [hq.natDegree_eq_zero.mp (by omega)])).symm
  have hs := subsingleton_of_zero_eq_one h
  refine PiLp.ext fun z => ?_
  change f z = 0
  rw [← hf, DSWBlock.Plane.total_def, sum_eq_single z]
  · intro w _ hw
    exact (hw (Subsingleton.elim _ _)).elim
  · simp

private theorem pinned [Fintype (AdjoinRoot Q)]
    (ho : Odd (Fintype.card K)) (hQ : Q.Monic) (hn : H ≠ 0) (hc : IsCoprime Q H)
    {f : Vec (AdjoinRoot Q)} (hf : Regular f) (hf₀ : total f = 0)
    (s t : ℕ) (D : Arr K) :
    Real.sqrt (volume K s) * Real.sqrt (volume K t) *
      ‖hecke (AdjoinRoot.mk Q) (t+drift s t H) (drift s t H) s 0 H D f‖ ≤
      ((OddEulerRemoval.divs H).card : ℝ) * rootSize H * ‖f‖ := by
  by_cases hr : 1 ≤ Q.natDegree
  · have ht : TameAt Q H :=
      AllPrimes.at_determinant (Cover.all_primes ho (AllInfinite.rational Phase.Design.allRoutes.infinite) hQ hr) hc
    exact remove_volume (volume_pos K s) (volume_pos K t)
      (mul_nonneg (Nat.cast_nonneg _) (rootSize_pos H).le) (norm_nonneg _)
      (cap_pin ht hn (unit_mk hc) hf hf₀ s t D)
  rw [zero_case hQ hr hf₀]
  simp [hecke]

private theorem on_center [Fintype (AdjoinRoot Q)]
    (ho : Odd (Fintype.card K)) (hQ : Q.Monic) (hn : H ≠ 0) (hc : IsCoprime Q H)
    (p q : Key K) (D : Arr K)
    (he : blockSet H p q =
        framed (p.1+drift q.1 p.1 H) (drift q.1 p.1 H) q.1 0 H D)
    {f : Vec (AdjoinRoot Q)} (hf : Regular f) (hf₀ : total f = 0)
    (G : Vec (AdjoinRoot Q)) :
    Real.sqrt (siteWeight p) * Real.sqrt (siteWeight q) *
      ‖kernel (AdjoinRoot.mk Q) H p q f G‖ ≤
      ((OddEulerRemoval.divs H).card : ℝ) * rootSize H *
        decay K H.natDegree p q * ‖f‖ * ‖G‖ := by
  by_cases hb : (blockSet H p q).Nonempty
  · obtain ⟨M,hM⟩ := hb
    have hl : M ∈ links q.1 p.1 H := (mem_filter.mp hM).1
    obtain ⟨hp,hq⟩ := (link_deg hl).2.2
    rw [decay, Nat.sub_eq_zero_of_le hq, Nat.sub_eq_zero_of_le hp, zero_add,
      pow_zero, mul_one, kernel, he, ← sum_inner, siteWeight, siteWeight, mul_comm (Real.sqrt (volume K p.1))]
    refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pinned ho hQ hn hc hf hf₀ q.1 p.1 D) (norm_nonneg _)
  rw [kernel, not_nonempty_iff_eq_empty.mp hb, sum_empty, norm_zero, mul_zero]
  have := rootSize_pos H
  unfold decay
  positivity

private theorem split_sum {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R)
    (hu : IsUnit (π H)) (p q : Key K) (F f G : Vec R) (c : ℝ)
    (he : ∀ M : Arr K[X], IsUnit (π M.det) →
      ⟪op π M F,G⟫_ℂ = ⟪op π M f,G⟫_ℂ + (projC R : ℂ) * starRingEnd ℂ (total F) * total G) :
    kernel π H p q F G - (c : ℂ) * (projC R : ℂ) * starRingEnd ℂ (total F) * total G =
      kernel π H p q f G + (((blockSet H p q).card : ℝ) - c : ℝ) *
        ((projC R : ℂ) * starRingEnd ℂ (total F) * total G) := by
  have hs : kernel π H p q F G = ∑ M ∈ blockSet H p q,
      (⟪op π M f,G⟫_ℂ + (projC R : ℂ) * starRingEnd ℂ (total F) * total G) := by
    refine sum_congr rfl fun M hM => he M ?_
    have hl : M ∈ links q.1 p.1 H := (mem_filter.mp hM).1
    rwa [link_det hl]
  rw [hs, sum_add_distrib, sum_const, nsmul_eq_mul, kernel,
    Complex.ofReal_sub, Complex.ofReal_natCast]
  ring

private theorem join_cap {w a d b x y : ℝ} {Z E : ℂ} {r : ℝ}
    (hw : 0 ≤ w)
    (hz : w * ‖Z‖ ≤ a * d * x * y)
    (hr : w * |r| ≤ b * a * d) (he : ‖E‖ ≤ x * y) :
    w * ‖Z + (r : ℂ) * E‖ ≤ (1+b)*a*d*x*y := by
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans ?_
  rw [mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc w |r|]
  refine (add_le_add hz (mul_le_mul hr he (norm_nonneg _) (by
    exact (mul_nonneg hw (abs_nonneg r)).trans hr))).trans ?_
  exact le_of_eq (by ring)

theorem cap {K : Type} [Field K] [Fintype K] {Q H b : K[X]} [Fintype (AdjoinRoot Q)]
    (ho : Odd (Fintype.card K)) (hQ : Q.Monic) (hn : H ≠ 0) (hc : IsCoprime Q H) (hb : b ≠ 0) :
    ∃ c : ℂ, ∀ (p q : Key K), FitsAt (H*b) p → FitsAt b q →
      ∀ (F G : Vec (AdjoinRoot Q)), Regular F → Regular G →
        Real.sqrt (siteWeight p) * Real.sqrt (siteWeight q) *
          ‖kernel (AdjoinRoot.mk Q) H p q F G - c * starRingEnd ℂ (total F) * total G‖ ≤
        rate H * decay K H.natDegree p q * ‖F‖ * ‖G‖ := by
  obtain ⟨c,hs⟩ := scalar H hn
  refine ⟨(c : ℂ) * (projC (AdjoinRoot Q) : ℂ), ?_⟩
  intro p q hp hq F G hF hG
  obtain ⟨D,hd,hset⟩ := block_frame hp hq hb
  have hpar : (H.natDegree + q.1) % 2 = p.1 % 2 := by
    rw [hp.1, natDegree_mul hn hb, Nat.add_mod, hq.1, ← Nat.add_mod]
  have hsc := hs q.1 p.1 D hd hpar
  obtain ⟨f,hf,hf₀,hfn,he,hm⟩ := centered (AdjoinRoot.mk Q) hF hG
  have hz := on_center ho hQ hn hc p q D hset hf hf₀ G
  have ha : 0 ≤ ((OddEulerRemoval.divs H).card : ℝ) * rootSize H :=
    mul_nonneg (Nat.cast_nonneg _) (rootSize_pos H).le
  have hd₀ : 0 ≤ decay K H.natDegree p q := by unfold decay; positivity
  rw [split_sum _ (unit_mk hc) p q F f G c hm, rate, mul_assoc _ _ (rootSize H)]
  apply join_cap (by positivity) _ _ he
  · exact hz.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfn (mul_nonneg ha hd₀)) (norm_nonneg _))
  · rw [hset, siteWeight, siteWeight, mul_comm (Real.sqrt (volume K p.1)), ← mul_assoc _ _ (rootSize H)]
    exact hsc

end Herm
end
