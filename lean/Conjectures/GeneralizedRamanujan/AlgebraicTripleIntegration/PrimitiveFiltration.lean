import Conjectures.GeneralizedRamanujan.InertiaCompatibleTriple.RaisingExpansion
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def primitiveSpan (E H : Module.End ℂ V) (m : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {v | E v = 0 ∧ ∃ k : ℕ, m ≤ k ∧ H v = (k : ℂ) • v}

theorem shiftOnHigher (E H : Module.End ℂ V) (m : ℕ) (u : V)
    (hu : u ∈ primitiveSpan E H (m+1)) :
    ∃ v ∈ primitiveSpan E H m, E v = 0 ∧ H v - (m : ℂ) • v = u := by
  unfold primitiveSpan at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨he,k,hk,h⟩ := hx
    have hc : (k : ℂ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k ≠ m by omega))
    have hm : x ∈ primitiveSpan E H m := Submodule.subset_span ⟨he,k,by omega,h⟩
    refine ⟨((k : ℂ) - m)⁻¹ • x, (primitiveSpan E H m).smul_mem _ hm, by rw [map_smul,he,smul_zero],?_⟩
    rw [map_smul, h, smul_comm (m : ℂ), ← smul_sub, ← sub_smul, inv_smul_smul₀ hc]
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨v,hv,he,h⟩ := hx
    obtain ⟨w,hw,hf,g⟩ := hy
    exact ⟨v+w,Submodule.add_mem _ hv hw,by simp [he,hf],by
      rw [map_add,smul_add,add_sub_add_comm,h,g]⟩
  | smul a x _ hx =>
    obtain ⟨v,hv,he,h⟩ := hx
    exact ⟨a • v,Submodule.smul_mem _ _ hv,by simp [he],by
      rw [map_smul,smul_comm (m : ℂ), ← smul_sub,h]⟩

theorem primitiveFiltration (E H F : Module.End ℂ V)
    (ef : ∀ v, E (F v) = F (E v) + H v)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
    (hn : IsNilpotent E) (m : ℕ) (v : V)
    (hv : E v = 0) (hm : ∃ w, (E ^ m) w = v) :
    v ∈ primitiveSpan E H m := by
  obtain ⟨n,hn⟩ := hn
  suffices ∀ d m : ℕ, n ≤ d + m → ∀ v : V, E v = 0 → (∃ w, (E ^ m) w = v) →
      v ∈ primitiveSpan E H m from this n m (by omega) v hv hm
  intro d
  induction d with
  | zero =>
    rintro m h v _ ⟨w,rfl⟩
    rw [pow_eq_zero_of_le (by simpa using h : n ≤ m) hn]
    exact Submodule.zero_mem _
  | succ d ih =>
    rintro m h v hv ⟨w,hw⟩
    let u := H v - (m : ℂ) • v
    have hu : E u = 0 := by simp [u,eh,hv]
    have hpow : (E ^ (m+1)) w = 0 := by rw [pow_succ',mul_apply_eq_comp,hw,hv]
    have hx := raisingExpansion E H F ef eh m w
    rw [hw,hpow,map_zero,zero_add] at hx
    have hc : (m : ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
    have hm' : ∃ a, (E ^ (m+1)) a = u :=
      ⟨((m : ℂ)+1)⁻¹ • F w, by rw [map_smul,hx,inv_smul_smul₀ hc]⟩
    obtain ⟨b,hb,heb,heq⟩ := shiftOnHigher E H m u (ih (m+1) (by omega) u hu hm')
    have hsub : v - b ∈ primitiveSpan E H m := by
      refine Submodule.subset_span ⟨by simp [hv,heb],m,le_rfl,?_⟩
      unfold u at heq
      rw [map_sub,smul_sub]
      rw [show H v = (H b - (m : ℂ) • b) + (m : ℂ) • v from (sub_eq_iff_eq_add.mp heq.symm)]
      abel
    simpa using (primitiveSpan E H m).add_mem hsub hb

end
end ResearchSupport.Defs.Ramanujan
