import Mathlib

theorem Conjectures.LanglandsBridges.DanusOppositeCasimirProjector : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      (B : Module.End k V),
      B * (B - 6) * (B - 18) = 0 →
      let P := (108 : k)⁻¹ • ((B - 6) * (B - 18))
      P * P = P ∧ LinearMap.range P = LinearMap.ker B ∧
        LinearMap.ker P = LinearMap.range B ∧
        LinearMap.range B = LinearMap.ker (B - 6) ⊔ LinearMap.ker (B - 18)) := by
  classical
  intro k V _ _ _ _ B h P
  have hn : (108:k) ≠ 0 := by norm_num
  have h1 : B * ((B-6)*(B-18)) = 0 := by rw [← mul_assoc,h]
  have h2 : (B-6)*(B-18)*B = 0 := by
    rw [← h]
    noncomm_ring
  have h3 : (B-18)*(B-6)*B = 0 := by
    rw [← h]
    noncomm_ring
  have bp (x : V) : B (P x) = 0 := by
    change (B * P) x = 0
    rw [show B*P = 0 by unfold P; rw [mul_smul_comm,h1,smul_zero]]
    rfl
  have pb (x : V) : P (B x) = 0 := by
    change (P * B) x = 0
    rw [show P*B = 0 by unfold P; rw [smul_mul_assoc,h2,smul_zero]]
    rfl
  have aux (x : V) : (108:k) • P x = (108:k) • x - B ((24:k) • x - B x) := by
    unfold P
    rw [LinearMap.smul_apply,smul_inv_smul₀ hn]
    simp only [mul_apply_eq_comp,LinearMap.sub_apply,Module.End.ofNat_apply,map_sub,map_smul,
      ← Nat.cast_smul_eq_nsmul k,Nat.cast_ofNat]
    module
  have fixed (x : V) (hx : B x = 0) : P x = x := by
    apply smul_right_injective V hn
    dsimp only
    rw [aux,map_sub,map_smul,hx,map_zero,smul_zero,sub_zero,sub_zero]
  refine ⟨LinearMap.ext fun x => fixed _ (bp x),le_antisymm ?_ ?_,le_antisymm ?_ ?_,
    le_antisymm ?_ (sup_le ?_ ?_)⟩
  · rintro _ ⟨y,rfl⟩
    exact bp y
  · intro x hx
    exact ⟨x,fixed x hx⟩
  · intro x hx
    apply ((LinearMap.range B).smul_mem_iff hn).mp
    have he := aux x
    rw [LinearMap.mem_ker.mp hx,smul_zero,eq_comm,sub_eq_zero] at he
    exact ⟨_,he.symm⟩
  · rintro _ ⟨y,rfl⟩
    exact pb y
  · rintro _ ⟨y,rfl⟩
    apply (Submodule.smul_mem_iff _ (show (12:k) ≠ 0 by norm_num)).mp
    refine Submodule.mem_sup.mpr ⟨-((B-18) (B y)),?_,(B-6) (B y),?_,?_⟩
    · apply Submodule.neg_mem
      exact DFunLike.congr_fun h2 y
    · exact DFunLike.congr_fun h3 y
    · simp only [LinearMap.sub_apply,Module.End.ofNat_apply,← Nat.cast_smul_eq_nsmul k,Nat.cast_ofNat]
      module
  · intro x hx
    apply ((LinearMap.range B).smul_mem_iff (show (6:k) ≠ 0 by norm_num)).mp
    have he := LinearMap.mem_ker.mp hx
    rw [LinearMap.sub_apply,sub_eq_zero,Module.End.ofNat_apply,← Nat.cast_smul_eq_nsmul k,Nat.cast_ofNat] at he
    exact ⟨x,he⟩
  · intro x hx
    apply ((LinearMap.range B).smul_mem_iff (show (18:k) ≠ 0 by norm_num)).mp
    have he := LinearMap.mem_ker.mp hx
    rw [LinearMap.sub_apply,sub_eq_zero,Module.End.ofNat_apply,← Nat.cast_smul_eq_nsmul k,Nat.cast_ofNat] at he
    exact ⟨x,he⟩
