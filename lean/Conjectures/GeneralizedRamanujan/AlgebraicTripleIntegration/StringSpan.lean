import Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration.PrimitiveFiltration
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (E H F : Module.End ℂ V)
  (ef : ∀ v, E (F v) = F (E v) + H v)
  (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
  (hf : ∀ v, H (F v) = F (H v) - (2 : ℂ) • F v)

include hf in
theorem lowerWeight (v : V) (m : ℕ) (hm : H v = (m : ℂ) • v) (i : ℕ) :
    H ((F ^ i) v) = ((m : ℂ) - 2*i) • (F ^ i) v := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, hf, ih, map_smul, Nat.cast_succ]
    module

include ef hf in
theorem lowerFormula (v : V) (m : ℕ) (hv : E v = 0) (hm : H v = (m : ℂ) • v) (k : ℕ) :
    E ((F ^ (k+1)) v) = (((k : ℂ)+1) * ((m : ℂ)-k)) • (F ^ k) v := by
  have wt := lowerWeight H F hf v m hm
  induction k with
  | zero => simp [ef,hv,hm]
  | succ k ih =>
    rw [pow_succ' F (k+1), mul_apply_eq_comp, ef, ih, map_smul, wt,
      pow_succ' F k, mul_apply_eq_comp, Nat.cast_succ]
    module

include ef hf in
theorem recoverPrimitive (v : V) (m : ℕ) (hv : E v = 0) (hm : H v = (m : ℂ) • v)
    (k : ℕ) (hk : k ≤ m) : ∃ c : ℂ, c ≠ 0 ∧ (E ^ k) ((F ^ k) v) = c • v := by
  induction k with
  | zero => exact ⟨1,one_ne_zero,by simp⟩
  | succ k ih =>
    obtain ⟨c,hc,he⟩ := ih (by omega)
    have h1 : (k : ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
    have h2 : (m : ℂ)-k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ k by omega))
    exact ⟨_,mul_ne_zero (mul_ne_zero h1 h2) hc,by
      rw [pow_succ E, mul_apply_eq_comp, lowerFormula E H F ef hf v m hv hm k, map_smul, he,
        smul_smul]⟩

include ef eh hf in
theorem stringSpan (n : ℕ) (hn : E ^ n = 0) :
    Submodule.span ℂ {x : V | ∃ (m : ℕ) (v : V) (k : ℕ),
      m < n ∧ E v = 0 ∧ H v = (m : ℂ) • v ∧ k ≤ m ∧ x = (F ^ k) v} = ⊤ := by
  let S := Submodule.span ℂ {x : V | ∃ (m : ℕ) (v : V) (k : ℕ),
      m < n ∧ E v = 0 ∧ H v = (m : ℂ) • v ∧ k ≤ m ∧ x = (F ^ k) v}
  have lift (k : ℕ) (u : V) (hu : u ∈ primitiveSpan E H k) :
      ∃ y ∈ S, (E ^ k) y = u := by
    unfold primitiveSpan at hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨he,m,hk,hm⟩ := hv
      by_cases h : m < n
      · obtain ⟨c,hc,heq⟩ := recoverPrimitive E H F ef hf v m he hm k hk
        have hmem : (F ^ k) v ∈ S := Submodule.subset_span ⟨m,v,k,h,he,hm,hk,rfl⟩
        exact ⟨c⁻¹ • (F ^ k) v, S.smul_mem _ hmem, by rw [map_smul,heq,inv_smul_smul₀ hc]⟩
      · obtain ⟨c,hc,heq⟩ := recoverPrimitive E H F ef hf v m he hm n (by omega)
        rw [hn,LinearMap.zero_apply] at heq
        have hv0 := (smul_eq_zero_iff_right hc).mp heq.symm
        exact ⟨0,S.zero_mem,by simp [hv0]⟩
    | zero => exact ⟨0,S.zero_mem,map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨v,hv,he⟩ := hx
      obtain ⟨w,hw,hf⟩ := hy
      exact ⟨v+w,S.add_mem hv hw,by rw [map_add,he,hf]⟩
    | smul a x _ hx =>
      obtain ⟨v,hv,he⟩ := hx
      exact ⟨a • v,S.smul_mem _ hv,by rw [map_smul,he]⟩
  have mem (k : ℕ) (x : V) (hx : (E ^ k) x = 0) : x ∈ S := by
    induction k generalizing x with
    | zero => simp [show x = 0 by simpa using hx]
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp] at hx
      obtain ⟨y,hy,he⟩ := lift k _ (primitiveFiltration E H F ef eh ⟨n,hn⟩ k _ hx ⟨x,rfl⟩)
      have hd := ih (x-y) (by rw [map_sub,he,sub_self])
      simpa using S.add_mem hd hy
  exact top_unique fun x _ => mem n x (by rw [hn]; rfl)

end
end ResearchSupport.Defs.Ramanujan
