import Mathlib

theorem Conjectures.LanglandsBridges.DanusMixedResidueSections : (by
  classical
  exact
    ∀ (k V A B : Type) [Field k] [AddCommGroup V] [Module k V]
      [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      (p : V →ₗ[k] A) (q : V →ₗ[k] B) (i : A →ₗ[k] V) (j : B →ₗ[k] V),
      p.comp i = LinearMap.id → q.comp j = LinearMap.id → q.comp i = 0 →
      let J := j - i.comp (p.comp j)
      let N := LinearMap.ker p ⊓ LinearMap.ker q
      ∃ e : V ≃ₗ[k] (A × B × N),
        (∀ x, (e x).1 = p x ∧ (e x).2.1 = q x) ∧
        (∀ a b n, e.symm (a,b,n) = i a + J b + n.val)) := by
  intro k V A B _ _ _ _ _ _ _ p q i j hpi hqj hqi J N
  have pi (a) : p (i a) = a := LinearMap.congr_fun hpi a
  have qi (a) : q (i a) = 0 := LinearMap.congr_fun hqi a
  have pj (b) : p (J b) = 0 := by simp [J, pi]
  have qj (b) : q (J b) = b := by
    have h : q (j b) = b := LinearMap.congr_fun hqj b
    simp [J, qi, h]
  let r := LinearMap.id (R := k) (M := V) - (i.comp p + J.comp q)
  let u := r.codRestrict N (by
    intro x
    exact ⟨LinearMap.mem_ker.mpr (by simp [r, pi, pj]),
      LinearMap.mem_ker.mpr (by simp [r, qi, qj])⟩)
  let f := p.prod (q.prod u)
  let g : A × B × N → V := fun (a,b,n) => i a + J b + n.val
  have h : Function.LeftInverse g f := by
    intro x
    change i (p x) + J (q x) + (x - (i (p x) + J (q x))) = x
    abel
  have t : Function.RightInverse g f := by
    rintro ⟨a,b,n⟩
    let x := i a + J b + n.val
    have px : p x = a := by simp [x, pi, pj, LinearMap.mem_ker.mp n.property.1]
    have qx : q x = b := by simp [x, qi, qj, LinearMap.mem_ker.mp n.property.2]
    refine Prod.ext px (Prod.ext qx (Subtype.ext ?_))
    change x - (i (p x) + J (q x)) = n.val
    rw [px, qx]
    exact add_sub_cancel_left _ _
  exact ⟨LinearEquiv.ofBijective f ⟨h.injective,t.surjective⟩, fun _ => ⟨rfl,rfl⟩, by
    intro a b n
    apply h.injective
    exact (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective f ⟨h.injective,t.surjective⟩)
      (a,b,n)).trans (t (a,b,n)).symm⟩
