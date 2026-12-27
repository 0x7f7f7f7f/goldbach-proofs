import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Core

/- Polynomial matrices use quietsmile's DSWBlock. The Hermite decomposition
and its coefficient encoding use wuyichao71's CGU, especially Phi_surj. -/
noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical

namespace Herm

theorem tri_det {K : Type} [Field K] {H : K[X]} (e : Ix H) : (tri H e).det = H := by
  simp only [tri, Arr.det, mul_zero, sub_zero]
  exact EuclideanDomain.mul_div_cancel' (CGU.mkM_monic _ e.val.2.1).1.ne_zero e.property

variable {K : Type} [Field K] {Q H : K[X]}

private theorem encode (hn : H ≠ 0) (a b : K[X]) (ha : a.Monic) (hd : a ∣ H)
    (hb : b ∈ degreeLT K (H / a).natDegree) :
    ∃ e : Ix H, mat (tri H e) = !![a, b; 0, H / a] := by
  have hr := Nat.lt_succ_of_le (natDegree_le_of_dvd hd hn)
  have hma := CGU.mkM_toV _ a (CGU.monic_sub_LT a ha)
  let e : Ix H := ⟨⟨⟨a.natDegree, hr⟩,
    (CGU.toV a.natDegree a, CGU.toV (H.natDegree - a.natDegree) b)⟩,
    by simp only; rw [hma]; exact hd⟩
  have hm : a * (H / a) = H := EuclideanDomain.mul_div_cancel' ha.ne_zero hd
  have hq : H / a ≠ 0 := by intro hz; rw [hz, mul_zero] at hm; exact hn hm.symm
  have hdeg : (H / a).natDegree = H.natDegree - a.natDegree := by
    have := natDegree_mul ha.ne_zero hq
    rw [hm] at this
    omega
  have hea : CGU.mkM _ e.val.2.1 = a := hma
  have heb : CGU.mkV _ e.val.2.2 = b := CGU.mkV_toV _ b (by rw [← hdeg]; exact hb)
  refine ⟨e, ?_⟩
  simp only [mat, tri, hea, heb]

private theorem upper (hn : H ≠ 0) (m : Mat K[X]) (hd : m.det = H) (hz : m 1 0 = 0) :
    ∃ (e : Ix H) (g : Mat K[X]), g.det = 1 ∧ g * mat (tri H e) = m := by
  rw [Matrix.det_fin_two, hz, mul_zero, sub_zero] at hd
  have hn' : m 0 0 ≠ 0 := left_ne_zero_of_mul (hd ▸ hn : m 0 0 * m 1 1 ≠ 0)
  have hl := leadingCoeff_ne_zero.mpr hn'
  let r := C (m 0 0).leadingCoeff
  let s := C (m 0 0).leadingCoeff⁻¹
  have hrs : r * s = 1 := by unfold r s; rw [← C_mul, mul_inv_cancel₀ hl, C_1]
  let a := m 0 0 * s
  let h := r * m 1 1
  have ha : a.Monic := monic_mul_leadingCoeff_inv hn'
  have hah : H = a * h := by
    rw [← hd]
    unfold a h
    linear_combination -(m 0 0 * m 1 1) * hrs
  have hq : H / a = h := by rw [hah, mul_div_cancel_left₀ _ ha.ne_zero]
  have hh : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hah; exact hn hah
  let v := s * m 0 1
  have hb : v % h ∈ degreeLT K (H / a).natDegree := by
    rw [hq, mem_degreeLT, ← degree_eq_natDegree hh]
    exact EuclideanDomain.mod_lt v hh
  obtain ⟨e, he⟩ := encode hn a _ ha ⟨h, hah⟩ hb
  refine ⟨e, !![r, r * (v / h); 0, s], ?_, ?_⟩
  · rw [Matrix.det_fin_two_of, mul_zero, sub_zero, hrs]
  rw [he, hq]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hz]
  · unfold a
    linear_combination m 0 0 * hrs
  · have hv : r * v = m 0 1 := by unfold v; rw [← mul_assoc, hrs, one_mul]
    linear_combination r * EuclideanDomain.div_add_mod v h + hv
  · unfold h
    linear_combination m 1 1 * hrs

private theorem split_mat (hn : H ≠ 0) (hc : IsCoprime Q H)
    (m : Mat K[X]) (hd : m.det = H) (hQ : Q ∣ m 1 0) :
    ∃ (e : Ix H) (g : Mat K[X]), g.det = 1 ∧ g * mat (tri H e) = m := by
  by_cases hz : m 1 0 = 0
  · exact upper hn m hd hz
  rw [Matrix.det_fin_two] at hd
  have hdiv : -m 1 0 ∣ m 1 1 * m 0 0 - H := by
    refine ⟨-m 0 1, ?_⟩
    linear_combination hd
  obtain ⟨g, a, b, ha, had, hb, hg, -, h00, h10, h11⟩ :=
    CGU.herm_exists Q H _ _ _ hn (neg_ne_zero.mpr hz) (dvd_neg.mpr hQ) hc hdiv
  obtain ⟨e, he⟩ := encode hn a b ha had hb
  refine ⟨e, g.adjugate, by simp [Matrix.det_adjugate, hg], ?_⟩
  rw [neg_neg] at h10
  have heq := CGU.det_Mof H hn e g hg
  change g.adjugate * mat (tri H e) = m
  change (g.adjugate * mat (tri H e)) 0 0 * (g.adjugate * mat (tri H e)) 1 1 -
    (g.adjugate * mat (tri H e)) 0 1 * (g.adjugate * mat (tri H e)) 1 0 = H at heq
  rw [he, h00, h11, h10] at heq
  rw [he]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h00
  · change (g.adjugate * !![a, b; 0, H / a]) 0 1 = m 0 1
    apply mul_right_cancel₀ hz
    linear_combination hd - heq
  · exact h10
  · exact h11

private theorem adj_adj (g : Mat K[X]) : g.adjugate.adjugate = g := by
  rw [Matrix.adjugate_adjugate _ (by simp)]
  simp

private theorem unique_mat (hn : H ≠ 0) {e f : Ix H} {g u : Mat K[X]}
    (hg : g.det = 1) (hu : u.det = 1)
    (heq : g * mat (tri H e) = u * mat (tri H f)) : e = f ∧ g = u := by
  have p := CGU.e_props H hn e
  have q := CGU.e_props H hn f
  obtain ⟨hgu, ha, hb⟩ := CGU.herm_unique g.adjugate u.adjugate _ _ _ _ _ _
    (by simp [Matrix.det_adjugate, hg]) (by simp [Matrix.det_adjugate, hu])
    p.1 q.1 p.2.2.1 p.2.2.2 q.2.2.2 (by rw [adj_adj, adj_adj]; exact heq)
  refine ⟨CGU.e_ext H e f ha hb, ?_⟩
  simpa only [adj_adj] using congrArg Matrix.adjugate hgu

private theorem bot (g : Mat K[X]) (e : Ix H) :
    (g * mat (tri H e)) 1 0 = g 1 0 * CGU.mkM _ e.val.2.1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, mat, tri]

private theorem meets_mul (A B : Mat (RatFunc K)) (g : Mat K[X]) (e : Ix H) :
    Meets A B (g * mat (tri H e)) ↔ Meets A (rat (tri H e) * B) g := by
  simp only [Meets, rat, Matrix.map_mul, Matrix.mul_assoc]

private def foldMap (Q H : K[X]) (A B : Mat (RatFunc K)) :
    (Σ e : Ix H, Corr Q 1 A (rat (tri H e) * B)) → Corr Q H A B :=
  fun ⟨e, g⟩ => ⟨g.val * mat (tri H e), by
    rw [Matrix.det_mul, mat_det, tri_det, g.property.1, one_mul],
    by rw [bot]; exact dvd_mul_of_dvd_left g.property.2.1 _,
    (meets_mul A B g.val e).mpr g.property.2.2⟩

private theorem fold_bij (hn : H ≠ 0) (hc : IsCoprime Q H) (A B : Mat (RatFunc K)) :
    Function.Bijective (foldMap Q H A B) := by
  constructor
  · rintro ⟨e, g⟩ ⟨f, u⟩ h
    have hmat : g.val * mat (tri H e) = u.val * mat (tri H f) := congrArg Subtype.val h
    obtain ⟨hef, hgu⟩ := unique_mat hn g.property.1 u.property.1 hmat
    subst f
    exact congrArg (Sigma.mk e) (Subtype.ext hgu)
  · rintro ⟨m, hd, hQ, hp⟩
    obtain ⟨e, g, hg, he⟩ := split_mat hn hc m hd hQ
    rw [← he, bot] at hQ
    rw [← he, meets_mul] at hp
    have hQg := (hc.of_isCoprime_of_dvd_right e.property).dvd_of_dvd_mul_right hQ
    exact ⟨⟨e, ⟨g, hg, hQg, hp⟩⟩, Subtype.ext he⟩

theorem fold_count {K : Type} [Field K] [Fintype K] {Q H : K[X]} (hn : H ≠ 0)
    (hc : IsCoprime Q H) (A B : Mat (RatFunc K)) (hf : Finite (Corr Q H A B)) :
    (∑ e : Ix H, Nat.card (Corr Q 1 A (rat (tri H e) * B))) = Nat.card (Corr Q H A B) := by
  let equiv := Equiv.ofBijective _ (fold_bij hn hc A B)
  have : Finite (Σ e : Ix H, Corr Q 1 A (rat (tri H e) * B)) :=
    Finite.of_equiv _ equiv.symm
  have : ∀ e : Ix H, Finite (Corr Q 1 A (rat (tri H e) * B)) := fun e =>
    Finite.of_injective (Sigma.mk (β := fun e : Ix H => Corr Q 1 A (rat (tri H e) * B)) e)
      sigma_mk_injective
  rw [← Nat.card_sigma]
  exact Nat.card_congr equiv

end Herm
end
