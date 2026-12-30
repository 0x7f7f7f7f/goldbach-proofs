import Mathlib.RepresentationTheory.Basic
import Mathlib.Basic.Real.Basic

theorem Conjectures.LanglandsBridges.DanusWeylDescentGeneration : (by
  classical
  exact
    ∀ (W V I : Type) [Group W] [AddCommGroup V] [Module ℝ V]
      (ρ : Representation ℝ W V) (s : I → W) (β : I → Module.Dual ℝ V)
      (len : W → ℕ) (x : V),
      (∀ i, 0 ≤ β i x) →
      (∀ i, s i * s i = 1) →
      (∀ i y, β i y = 0 → ρ (s i) y = y) →
      (∀ w : W, w ≠ 1 → ∃ i, len (s i * w) < len w ∧ β i (ρ w x) ≤ 0) →
      let S := {g : W | ∃ i, β i x = 0 ∧ s i = g}
      (∀ w, ρ w x = x ↔ w ∈ Subgroup.closure S) ∧
      ∀ w, ρ w x = x → ∃ l : List W, l.prod = w ∧ l.length ≤ len w ∧
        ∀ g ∈ l, g ∈ S) := by
  classical
  intro W V I _ _ _ ρ s β len x hdom hinv hfix hdesc
  dsimp only
  let S : Set W := {g : W | ∃ i, β i x = 0 ∧ s i = g}
  have hword : ∀ n : ℕ, ∀ w : W, len w = n → ρ w x = x →
      ∃ l : List W, l.prod = w ∧ l.length ≤ len w ∧ ∀ g ∈ l, g ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hlenw hwx
      by_cases hw1 : w = 1
      · exact ⟨[], by simp [hw1]⟩
      · obtain ⟨i, hlt, hle⟩ := hdesc w hw1
        have hβ0 : β i x = 0 := by
          rw [hwx] at hle
          exact le_antisymm hle (hdom i)
        have hsS : s i ∈ S := ⟨i, hβ0, rfl⟩
        have hswx : ρ (s i * w) x = x := by
          rw [map_mul, mul_apply_eq_comp, hwx, hfix i x hβ0]
        have hlt' : len (s i * w) < n := by omega
        obtain ⟨l, hprod, hlenl, hmeml⟩ := ih (len (s i * w)) hlt' (s i * w) rfl hswx
        refine ⟨s i :: l, ?_, ?_, ?_⟩
        · rw [List.prod_cons, hprod, ← mul_assoc, hinv i, one_mul]
        · simp only [List.length_cons]
          omega
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact hsS
          · exact hmeml g hg'
  refine ⟨?_, fun w hwx => hword (len w) w rfl hwx⟩
  intro w
  constructor
  · intro hwx
    obtain ⟨l, rfl, _, hmem⟩ := hword (len w) w rfl hwx
    exact Subgroup.list_prod_mem _ (fun g hg => Subgroup.subset_closure (hmem g hg))
  · intro hwcl
    let H : Subgroup W :=
      { carrier := {g : W | ρ g x = x}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          show ρ (a * b) x = x
          rw [map_mul, mul_apply_eq_comp, hb, ha]
        inv_mem' := fun {a} ha => by
          show ρ a⁻¹ x = x
          have h1 : ρ a⁻¹ (ρ a x) = x := by
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
            rfl
          rwa [ha] at h1 }
    have hSH : S ⊆ (H : Set W) := by
      rintro _ ⟨i, hβ0, rfl⟩
      exact hfix i x hβ0
    exact (Subgroup.closure_le H).mpr hSH hwcl
