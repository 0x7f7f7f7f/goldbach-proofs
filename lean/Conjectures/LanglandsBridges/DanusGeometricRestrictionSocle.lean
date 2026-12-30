import Mathlib

theorem Conjectures.LanglandsBridges.DanusGeometricRestrictionSocle : (by
  classical
  exact
    ∀ (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (ρ : Representation k G V) (H : Subgroup G) [H.Normal],
      (∀ U : Submodule k V, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) →
      let stable := fun U : Submodule k V => ∀ h : H, ∀ x ∈ U, ρ h.val x ∈ U
      let atom := fun U : Submodule k V => U ≠ ⊥ ∧ stable U ∧
        ∀ W : Submodule k V, W ≤ U → stable W → W = ⊥ ∨ W = U
      (⨆ U : {U : Submodule k V // atom U}, U.val) = ⊤) := by
  classical
  intro k G V _ _ _ _ _ ρ H hn hirr stable atom
  by_cases ht : (⊤ : Submodule k V) = ⊥
  · apply top_unique
    rw [ht]
    exact bot_le
  obtain ⟨U, ⟨hu, hs⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun W : Submodule k V => W ≠ ⊥ ∧ stable W) ⟨⊤, ht, fun _ _ _ => Submodule.mem_top⟩
  have ha : atom U := by
    refine ⟨hu, hs, ?_⟩
    intro W hw sw
    exact or_iff_not_imp_left.mpr fun nw => le_antisymm hw (hmin ⟨nw, sw⟩ hw)
  have trans : ∀ (g : G) (W : Submodule k V), stable W → stable (W.map (ρ g)) := by
    intro g W sw h x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hm := hn.conj_mem' h.val h.property g
    refine ⟨_, sw ⟨_, hm⟩ y hy, ?_⟩
    simp only [map_mul, mul_apply_eq_comp, Representation.self_inv_apply]
  have undo (g : G) (W : Submodule k V) : (W.map (ρ g)).map (ρ g⁻¹) = W := by
    have hcomp : (ρ g⁻¹).comp (ρ g) = LinearMap.id := by
      ext x
      exact ρ.inv_self_apply g x
    rw [← Submodule.map_comp, hcomp, Submodule.map_id]
  have move (g : G) (W : Submodule k V) (hw : atom W) : atom (W.map (ρ g)) := by
    refine ⟨fun e => hw.1 ?_, trans g W hw.2.1, ?_⟩
    · rw [← undo g W, e, Submodule.map_bot]
    intro D hd sd
    have hle : D.map (ρ g⁻¹) ≤ W := by
      exact (Submodule.map_mono hd).trans_eq (undo g W)
    have back : (D.map (ρ g⁻¹)).map (ρ g) = D := by
      simpa only [inv_inv] using undo g⁻¹ D
    rcases hw.2.2 _ hle (trans _ _ sd) with e | e
    · left
      rw [← back, e, Submodule.map_bot]
    · right
      rw [← back, e]
  let S := ⨆ W : {W : Submodule k V // atom W}, W.val
  have inv (g : G) : S.map (ρ g) ≤ S := by
    unfold S
    rw [Submodule.map_iSup]
    exact iSup_le fun W => le_iSup (fun D : {D : Submodule k V // atom D} => D.val)
      ⟨_, move g W.val W.property⟩
  refine (hirr S (fun g x hx => inv g ⟨x, hx, rfl⟩)).resolve_left ?_
  intro e
  have hle : U ≤ S := le_iSup (fun D : {D : Submodule k V // atom D} => D.val) ⟨U, ha⟩
  exact hu (bot_unique (hle.trans_eq e))
