import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.DanusCartierParameterInvariance : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (t A B : k),
      B ≠ 0 → (∀ x y : k, x^2+t*y^2 = 0 → x = 0 ∧ y = 0) →
      (∀ z : k, ∃ x y : k, z = x^2+t*y^2) →
      let s := A^2+t*B^2
      (∀ z : k, ∃! p : k × k, z = p.1^2+s*p.2^2) ∧
      (∀ a b x y : k, (a^2+s*b^2)*B^2 = x^2+t*y^2 → y = b*B^2)) := by
  classical
  intro k _ _ t A B hB hi he s
  have inj (a b x y : k) (h : a^2+t*b^2 = x^2+t*y^2) : a = x ∧ b = y := by
    have hz : (a+x)^2 + t*(b+y)^2 = 0 := by
      rw [CharTwo.add_sq,CharTwo.add_sq,mul_add,add_add_add_comm,h,CharTwo.add_self_eq_zero]
    obtain ⟨hu,hv⟩ := hi _ _ hz
    exact ⟨(eq_neg_of_add_eq_zero_left hu).trans (CharTwo.neg_eq _),
      (eq_neg_of_add_eq_zero_left hv).trans (CharTwo.neg_eq _)⟩
  have form (a b : k) : a^2+s*b^2 = (a+A*b)^2+t*(B*b)^2 := by
    rw [CharTwo.add_sq]
    unfold s
    ring
  constructor
  · intro z
    obtain ⟨x,y,hz⟩ := he z
    let b := y / B
    have hb : B*b = y := mul_div_cancel₀ _ hB
    refine ⟨(x - A*b,b),?_,?_⟩
    · change z = (x-A*b)^2 + s*b^2
      rw [form,sub_add_cancel,hb,hz]
    rintro ⟨u,v⟩ huv
    change z = u^2 + s*v^2 at huv
    rw [form] at huv
    obtain ⟨hu,hv⟩ := inj _ _ _ _ (huv.symm.trans hz)
    have eq : v = b := mul_left_cancel₀ hB (hv.trans hb.symm)
    subst v
    exact Prod.ext (eq_sub_iff_add_eq.mpr hu) rfl
  · intro a b x y h
    have hh : ((a+A*b)*B)^2 + t*(b*B^2)^2 = x^2 + t*y^2 := by
      rw [←h,form]
      ring
    exact (inj _ _ _ _ hh).2.symm
