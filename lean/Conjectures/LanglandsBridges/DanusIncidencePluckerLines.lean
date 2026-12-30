import Mathlib

theorem Conjectures.LanglandsBridges.DanusIncidencePluckerLines : (by
  classical
  exact
    ∀ (k : Type) [Field k] (x y : Fin 7 → k),
      let W := fun a b : Fin 7 → k => Matrix.of fun i j => a i*b j - a j*b i
      W x y ≠ 0 →
      ∀ l : Fin 7 → k, l ≠ 0 →
        ((∃ w, W l w = W x y) ↔ (l ∈ Submodule.span k ({x,y} : Set (Fin 7 → k)))) ∧
        ∀ w, W l w = W x y →
          ∀ u, (W l u = W x y ↔ (∃! c : k, u = w + c • l))) := by
  classical
  intro k _ x y W ne l hl
  obtain ⟨i,j,hij⟩ : ∃ i j, W x y i j ≠ 0 := by
    by_contra! he
    exact ne (by ext u v; exact he u v)
  obtain ⟨r,hr⟩ : ∃ r, l r ≠ 0 := by
    by_contra! he
    exact hl (funext he)
  constructor
  · rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨w,hw⟩
      refine ⟨(l i*y j-l j*y i)/(W x y i j),(x i*l j-x j*l i)/(W x y i j),?_⟩
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have eq : l i * W x y z j - l j * W x y z i = l z * W x y i j := by
        rw [← hw]
        simp only [W,Matrix.of_apply]
        ring
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hij,← eq]
      simp only [W,Matrix.of_apply]
      ring
    · rintro ⟨a,b,rfl⟩
      by_cases ha : a = 0
      · have hb : b ≠ 0 := by
          intro he
          exact hl (by rw [ha,he,zero_smul,zero_smul,zero_add])
        refine ⟨(-b⁻¹) • x,?_⟩
        ext i j
        simp only [W,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ha]
        field_simp
        <;> ring
      · refine ⟨a⁻¹ • y,?_⟩
        ext i j
        simp only [W,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        field_simp
        <;> ring
  · intro w hw u
    constructor
    · intro hu
      refine ⟨(u r-w r)/l r,?_,?_⟩
      · funext j
        have e := congrArg (fun M => M r j) (hu.trans hw.symm)
        simp only [W,Matrix.of_apply] at e
        simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul]
        rw [div_mul_eq_mul_div,← sub_eq_iff_eq_add',eq_div_iff hr]
        linear_combination e
      · intro c he
        rw [eq_div_iff hr]
        have e := congrFun he r
        simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul] at e
        linear_combination -e
    · rintro ⟨c,rfl,_⟩
      rw [← hw]
      ext i j
      simp only [W,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
