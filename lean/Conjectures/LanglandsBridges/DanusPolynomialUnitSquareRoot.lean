import Mathlib

open Polynomial in
set_option maxHeartbeats 2200000 in
theorem Conjectures.LanglandsBridges.DanusPolynomialUnitSquareRoot : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (f : Polynomial k),
      f.eval 0 ≠ 0 →
      ∃ p : Polynomial k, f ∣ p^2 - Polynomial.X ∧ IsCoprime f p) := by
  classical
  intro k _ _ _ f hf
  have sq (g : Polynomial k) (hg : g.eval 0 ≠ 0) : ∃ p : Polynomial k, g ∣ p^2 - X := by
    induction g using WellFounded.induction (measure Polynomial.natDegree).wf with
    | h g ih =>
      by_cases hu : g.degree = 0
      · exact ⟨0,(isUnit_iff_degree_eq_zero.mpr hu).dvd⟩
      obtain ⟨a,ha⟩ := IsAlgClosed.exists_root g hu
      obtain ⟨r,rfl⟩ := dvd_iff_isRoot.mpr ha
      rw [eval_mul] at hg
      have hr : r.eval 0 ≠ 0 := right_ne_zero_of_mul hg
      have az : a ≠ 0 := by rintro rfl; simp at hg
      have lt : r.natDegree < ((X-C a)*r).natDegree := by
        rw [natDegree_mul (X_sub_C_ne_zero _) (by rintro rfl; simp at hr),natDegree_X_sub_C]
        omega
      obtain ⟨p,h,hp⟩ := ih r lt hr
      have ex : (p.eval a)^2 - a = r.eval a * h.eval a := by
        simpa using congrArg (eval a) hp
      obtain ⟨t,ht⟩ : ∃ t : k, h.eval a + 2*t*p.eval a + t^2*r.eval a = 0 := by
        by_cases e : r.eval a = 0
        · have nz : p.eval a ≠ 0 := by
            intro z
            rw [e,z] at ex
            simp at ex
            exact az ex
          refine ⟨-h.eval a / (2*p.eval a),?_⟩
          rw [e]
          field_simp
          <;> ring
        obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
        refine ⟨(b-p.eval a)/r.eval a,?_⟩
        field_simp
        linear_combination hb - ex
      let u := h + 2*C t*p + C t^2*r
      have dvd : X - C a ∣ u := by
        apply dvd_iff_isRoot.mpr
        simpa [IsRoot,u] using ht
      obtain ⟨w,ew⟩ := dvd
      refine ⟨p+C t*r,w,?_⟩
      rw [mul_comm (X-C a), mul_assoc, ← ew]
      unfold u
      linear_combination hp
  obtain ⟨p,hp⟩ := sq f hf
  refine ⟨p,hp,?_⟩
  have co : IsCoprime f X := by
    apply (irreducible_X.coprime_iff_not_dvd.mpr _).symm
    intro d
    obtain ⟨w,rfl⟩ := d
    simp at hf
  obtain ⟨u,hu⟩ := hp
  have e : p^2 = X + f*u := by rw [← hu]; ring
  have cop : IsCoprime f (p^2) := e.symm ▸ co.add_mul_left_right u
  exact cop.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide))
