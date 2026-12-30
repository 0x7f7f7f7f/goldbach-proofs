import Mathlib

theorem Conjectures.LanglandsBridges.DanusCompactCharacterTest : (by
  classical
  exact
    ∀ (Q V : Type) [CommGroup Q] [Fintype Q] [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ Q V),
      (∀ (χ : Q →* ℂˣ) (x : V), x ≠ 0 → (∀ q, ρ q x = (χ q).val • x) → χ = 1) →
      ∀ q x, ρ q x = x) := by
  classical
  intro Q V _ _ _ _ _ ρ h q x
  have hs (g : Q) : Module.End.IsSemisimple (ρ g) := by
    have hn : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : ℂ) hn one_ne_zero).squarefree ?_
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one (Polynomial.C : ℂ →+* Polynomial ℂ), map_one, ← map_pow, pow_card_eq_one, map_one, sub_self]
  have hd : (⨆ χ : Q → ℂ, ⨅ g : Q, Module.End.eigenspace (ρ g) (χ g)) = ⊤ := by
    have hgen := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      (fun g : Q => ρ g) (fun i j _ => (Commute.all i j).map ρ)
      (fun i => Module.End.iSup_maxGenEigenspace_eq_top (ρ i))
    simpa only [fun g μ => (hs g).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ] using hgen
  have hh : ⊤ ≤ Module.End.eigenspace (ρ q) 1 := by
    rw [← hd]
    apply iSup_le
    intro χ v hv
    by_cases hz : v = 0
    · rw [hz]; exact Submodule.zero_mem _
    have he (g : Q) : ρ g v = χ g • v :=
      Module.End.mem_eigenspace_iff.mp ((iInf_le (fun j => Module.End.eigenspace (ρ j) (χ j)) g : (⨅ j, Module.End.eigenspace (ρ j) (χ j)) ≤ _) hv)
    let ψ : Q →* ℂ := {
      toFun := χ
      map_one' := by
        apply smul_left_injective ℂ hz
        change χ 1 • v = (1:ℂ) • v
        rw [← he,map_one,one_smul]
        rfl
      map_mul' := by
        intro a b
        apply smul_left_injective ℂ hz
        change χ (a*b) • v = (χ a * χ b) • v
        rw [← he,map_mul,Module.End.mul_apply,he b,map_smul,he a,smul_smul,mul_comm] }
    have hψ : χ q = 1 := congrArg Units.val (DFunLike.congr_fun (h ψ.toHomUnits v hz he) q)
    exact Module.End.mem_eigenspace_iff.mpr (by rw [he,hψ])
  simpa using Module.End.mem_eigenspace_iff.mp (hh (show x ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top))
