import Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration.StringSpan
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
variable (E H F : Module.End ℂ V)
  (ef : ∀ v, E (F v) = F (E v) + H v)
  (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
  (hf : ∀ v, H (F v) = F (H v) - (2 : ℂ) • F v)

include ef hf in
theorem lowerLast (v : V) (m : ℕ) (hv : E v = 0) (hm : H v = (m : ℂ) • v) :
    (F ^ (m+1)) v = 0 := by
  have stop : ∃ k : ℕ, (F ^ k) v = 0 := by
    by_contra! h
    have hi : Function.Injective (fun i : ℕ => (m : ℂ) - 2*i) := by
      intro i j hij
      simpa using hij
    let : Finite ℕ := (H.eigenvectors_linearIndependent' _ hi (fun i => (F ^ i) v)
      (fun i => ⟨Module.End.mem_eigenspace_iff.mpr (lowerWeight H F hf v m hm i),h i⟩)).finite
    exact not_finite ℕ
  obtain ⟨k,hk⟩ := stop
  have aux (d : ℕ) (h : (F ^ (m+1+d)) v = 0) : (F ^ (m+1)) v = 0 := by
    induction d with
    | zero => exact h
    | succ i ih =>
      have he := lowerFormula E H F ef hf v m hv hm (m+1+i)
      rw [← Nat.add_assoc] at h
      rw [h,map_zero] at he
      have h1 : (↑(m+1+i) : ℂ) + 1 ≠ 0 := by exact_mod_cast (show m+1+i+1 ≠ 0 by omega)
      have h2 : (m : ℂ) - ↑(m+1+i) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ m+1+i by omega))
      exact ih ((smul_eq_zero_iff_right (mul_ne_zero h1 h2)).mp he.symm)
  exact aux k (by rw [pow_add,mul_apply_eq_comp,hk,map_zero])

def dividedString (F : Module.End ℂ V) (v : V) (i : ℕ) : V :=
  (i.factorial : ℂ)⁻¹ • (F ^ i) v

include ef hf in
theorem stringRules (v : V) (m : ℕ) (hv : E v = 0) (hm : H v = (m : ℂ) • v) :
    let w := dividedString F v
    E (w 0) = 0 ∧ (∀ i < m, E (w (i+1)) = ((m-i : ℕ) : ℂ) • w i) ∧
    F (w m) = 0 ∧ (∀ i < m, F (w i) = ((i+1 : ℕ) : ℂ) • w (i+1)) := by
  have hs (i : ℕ) : (i : ℂ)+1 ≠ 0 := by exact_mod_cast (show i+1 ≠ 0 by omega)
  refine ⟨by simp [dividedString,hv],?_,?_,?_⟩
  · intro i hi
    simp only [dividedString,map_smul,lowerFormula E H F ef hf v m hv hm i,smul_smul,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi.le]
    congr 1
    rw [mul_inv_rev]
    field_simp [hs i]
  · unfold dividedString
    rw [map_smul, ← mul_apply_eq_comp, ← pow_succ', lowerLast E H F ef hf v m hv hm,smul_zero]
  · intro i _
    simp only [dividedString,map_smul,pow_succ',mul_apply_eq_comp,smul_smul,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    congr 1
    rw [mul_inv_rev]
    field_simp [hs i]

end
end ResearchSupport.Defs.Ramanujan
