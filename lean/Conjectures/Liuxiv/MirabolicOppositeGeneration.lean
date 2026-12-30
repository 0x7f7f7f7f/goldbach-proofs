import Mathlib
open Matrix

theorem Conjectures.Liuxiv.MirabolicOppositeGeneration : (∀ (F : Type) [Field F] (n : ℕ), 2 ≤ n → ∀ i : Fin n,
  let G := Matrix.GeneralLinearGroup (Fin n) F
  let R := {g : G | ∀ j, g.val i j = if i = j then 1 else 0}
  let C := {g : G | ∀ j, g.val j i = if j = i then 1 else 0}
  let Z := {g : G | ∃ a : Fˣ, g.val = a.val • (1 : Matrix (Fin n) (Fin n) F)}
  (∀ g : G, ∃ r₁ ∈ R, ∃ c₁ ∈ C, ∃ r₂ ∈ R, ∃ c₂ ∈ C, g = r₁ * c₁ * r₂ * c₂) ∧
  (∀ g : G, (∃ r ∈ R, ∃ c ∈ C, g = r * c) ↔ g.val i i = 1) ∧
  Subgroup.closure (R ∪ C) = ⊤ ∧ Subgroup.closure (R ∪ C ∪ Z) = ⊤) := by
  intro F _ n hn i G R C Z
  classical
  have fac (g : G) : (∃ r ∈ R, ∃ c ∈ C, g = r * c) ↔ g.val i i = 1 := by
    constructor
    · rintro ⟨r,hr,c,hc,rfl⟩
      change (r.val * c.val) i i = 1
      change ∀ j, r.val i j = if i = j then 1 else 0 at hr
      change ∀ j, c.val j i = if j = i then 1 else 0 at hc
      simp [Matrix.mul_apply,hr,hc]
    intro hg
    let T : Matrix (Fin n) (Fin n) F := of fun j k =>
      if k = i then g.val j i - (1 : Matrix (Fin n) (Fin n) F) j i else 0
    have ht (j) : T i j = 0 := by simp [T,hg]
    have h2 : T * T = 0 := by
      ext j k
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases h : l = i
      · rw [h,ht,mul_zero]
      simp [T,h]
    let r : G := ⟨1+T,1-T,by rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h2]; abel,
      by rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,h2]; abel⟩
    have hc (j) : r.val j i = g.val j i := by simp [r,T]
    refine ⟨r,fun j => ?_,r⁻¹ * g, fun j => ?_,(mul_inv_cancel_left r g).symm⟩
    · change (1 + T) i j = _
      simp [ht,Matrix.one_apply]
    · change ((r⁻¹).val * g.val) j i = _
      rw [Matrix.mul_apply]
      simp_rw [← hc]
      rw [← Matrix.mul_apply, show (r⁻¹).val * r.val = 1 from r.inv_val,Matrix.one_apply]
  have step (g : G) : ∃ r ∈ R, ∃ j, j ≠ i ∧ (r⁻¹*g).val j i ≠ 0 := by
    by_cases h : ∃ j, j ≠ i ∧ g.val j i ≠ 0
    · exact ⟨1,fun j => Matrix.one_apply,by simpa using h⟩
    push Not at h
    have h0 : g.val i i ≠ 0 := by
      intro e
      have hh := congrArg (fun x : Matrix (Fin n) (Fin n) F => x i i) g.inv_val
      simp only [Matrix.mul_apply,Matrix.one_apply_eq] at hh
      apply zero_ne_one (α := F)
      refine Eq.trans ?_ hh
      symm
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j = i
      · simp [hj,e]
      simp [h j hj]
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j,hj⟩ := exists_ne i
    let a := GeneralLinearGroup.transvection j i hj (1:F)
    refine ⟨a⁻¹,fun l => ?_,j,hj,?_⟩
    · change Matrix.transvection j i (-(1:F)) i l = _
      simp [Matrix.transvection,Matrix.one_apply,hj]
    · rw [inv_inv]
      change (Matrix.transvection j i (1:F) * g.val) j i ≠ 0
      rw [transvection_mul_apply_same,h j hj]
      simpa using h0
  have four (g : G) : ∃ r₁ ∈ R, ∃ c₁ ∈ C, ∃ r₂ ∈ R, ∃ c₂ ∈ C, g = r₁*c₁*r₂*c₂ := by
    obtain ⟨r,hr,j,hj,hv⟩ := step g
    let b := r⁻¹ * g
    let x := (1-b.val i i) / b.val j i
    let a := GeneralLinearGroup.transvection i j hj.symm x
    have hh : (a*b).val i i = 1 := by
      change (Matrix.transvection i j x * b.val) i i = 1
      rw [transvection_mul_apply_same]
      unfold x
      rw [div_mul_cancel₀ _ hv]; ring
    obtain ⟨s,hs,t,ht,he⟩ := (fac _).2 hh
    refine ⟨r,hr,a⁻¹,fun l => ?_,s,hs,t,ht,?_⟩
    · change Matrix.transvection i j (-x) l i = _
      simp [Matrix.transvection,Matrix.one_apply,hj]
    · rw [mul_assoc _ s t,← he]
      unfold b
      group
  have cl : Subgroup.closure (R ∪ C) = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨r,hr,a,ha,b,hb,c,hc,rfl⟩ := four g
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.subset_closure (.inl hr)) (Subgroup.subset_closure (.inr ha)))
      (Subgroup.subset_closure (.inl hb))) (Subgroup.subset_closure (.inr hc))
  exact ⟨four,fac,cl,top_unique (cl ▸ Subgroup.closure_mono (Set.subset_union_left (s := R ∪ C) (t := Z)))⟩
