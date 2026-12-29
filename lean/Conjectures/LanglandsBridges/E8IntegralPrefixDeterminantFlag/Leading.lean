import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Minor

noncomputable section
namespace Flag8
open Matrix HahnSeries
variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {k : Type} [Field k] {p q P : Matrix V V (F k)} {I w : U → V}
  {s : k} {n : ℤ} {D : Matrix U U (F k)}

structure Leading (Y : Matrix V U (F k)) (q : Matrix V V (F k)) (w : U → V) (s : k) (n : ℤ) : Prop where
  results :
    let lead := fun I : U → V => (q.submatrix I w).det.coeff 0
    (∃ I, lead I ≠ 0) ∧
      ∀ (C : Matrix U U (F k)), C.det ≠ 0 → ∀ I : U → V,
        let y := mono (-n) * ((Y * C).submatrix I id).det / C.det
        y ∈ reg k ∧ y.coeff 0 = s * lead I

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem sub_over (hq : Over (reg k) q) (I w : U → V) : Over (reg k) (q.submatrix I w) :=
  fun i j => hq (I i) (w j)

omit [Fintype V] [DecidableEq V] in
theorem lead_initial (hq : Over (reg k) q) (I w : U → V) :
    (q.submatrix I w).det.coeff 0 = ((initial q).submatrix I w).det :=
  (over_det (sub_over hq I w)).2

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem extract_det {U V R : Type} [Fintype U] [DecidableEq U] [Field R]
    (q : Matrix V V R) (I w : U → V) (D C : Matrix U U R) :
    ((q.submatrix id w * D * C).submatrix I id).det =
      (q.submatrix I w).det * D.det * C.det := by
  have h : (q.submatrix id w * D * C).submatrix I id = q.submatrix I w * D * C := by
    rw [Matrix.submatrix_mul _ C I id id Function.bijective_id,
        Matrix.submatrix_mul _ D I id id Function.bijective_id]
    simp only [Matrix.submatrix_id_id,Matrix.submatrix_submatrix,Function.comp_id,Function.id_comp]
  rw [h,det_mul,det_mul]

omit [Fintype V] [DecidableEq V] in
theorem cancel_basis (X : F k) (e : D.det = single n s)
    (C : Matrix U U (F k)) (hc : C.det ≠ 0) :
    mono (-n) * (X * D.det * C.det) / C.det = single (0:ℤ) s * X := by
  rw [← mul_assoc, mul_div_cancel_right₀ _ hc,e, mul_comm X,← mul_assoc,mono,
    single_mul_single,neg_add_cancel,one_mul]

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem constant_eval {x : F k} (hx : x ∈ reg k) (s : k) :
    single (0:ℤ) s * x ∈ reg k ∧ (single (0:ℤ) s * x).coeff 0 = s * x.coeff 0 := by
  have h0 : single (0:ℤ) s ∈ reg k := by
    intro m hm
    rw [coeff_single,ite_eq_right (show m ≠ 0 by omega)]
  exact ⟨(reg k).mul_mem h0 hx, by rw [coeff_mul_zero h0 hx,coeff_single_same]⟩

theorem leading (hp : Over (reg k) p) (hq : Over (reg k) q) (eq : p*q = 1)
    (hP : Over (reg k) P ∧ initial P = 1) (hw : Function.Injective w) (e : D.det = single n s) :
    Leading ((q*P).submatrix id w * D) q w s n := by
  refine ⟨?_⟩
  have hq' := hq.mul hP.1
  have hi : initial (q*P) = initial q := by rw [initial_mul hq hP.1,hP.2,mul_one]
  constructor
  · have he : initial p * initial q = 1 := by rw [← initial_mul hp hq,eq,initial_one]
    obtain ⟨I,hI⟩ := prod_minor _ _ he hw
    exact ⟨I,by dsimp only; rw [lead_initial hq]; exact hI⟩
  intro C hc I
  dsimp only
  rw [extract_det,cancel_basis _ e C hc]
  rw [lead_initial hq I w,← hi,← lead_initial hq' I w]
  have hh := (over_det (sub_over hq' I w)).1
  exact constant_eval hh s

end Flag8
