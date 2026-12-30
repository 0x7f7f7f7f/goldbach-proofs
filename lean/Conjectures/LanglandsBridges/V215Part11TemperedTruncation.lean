import Mathlib

open CategoryTheory CategoryTheory.Limits

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V215Part11TemperedTruncation : (by
  classical
  exact
    ∀ (C : Type 1) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
      [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.HasShift C ℤ]
      [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C]
      (t : CategoryTheory.Triangulated.TStructure C)
      (d : CategoryTheory.NatTrans (CategoryTheory.Functor.id C) (CategoryTheory.Functor.id C))
      (H : CategoryTheory.Functor C C) (T : CategoryTheory.ObjectProperty C) (X : C),
      let anti := fun Y : C => ∀ Z, T Z → ∀ f : Quiver.Hom Z Y, f = 0
      let piece := fun i : ℤ => (t.truncGE i).obj ((t.truncLE i).obj (H.obj X))
      t.heart X → ¬ CategoryTheory.Limits.IsZero X → CategoryTheory.IsIso (d.app X) →
      H.map (d.app X) = d.app (H.obj X) →
      (∀ (Y : C) (i : ℤ), t.IsLE Y i → t.IsGE Y i → CategoryTheory.IsIso (d.app Y) → T Y) →
      t.minus (H.obj X) → t.plus (H.obj X) →
      (∀ i, i ≠ 0 → anti (piece i)) →
      ¬ anti X ∧ (∀ i, i ≠ 0 → CategoryTheory.Limits.IsZero (piece i)) ∧
        t.heart (H.obj X) ∧ CategoryTheory.IsIso (d.app (H.obj X)) ∧ T (H.obj X)) := by
  intro C _ _ _ _ _ _ t d H T X anti piece hx hn hd hm hT hmns hpls ha
  obtain ⟨hx₁, hx₂⟩ := (t.mem_heart_iff X).mp hx
  have hX : T X := hT X 0 hx₁ hx₂ hd
  have hi : IsIso (d.app (H.obj X)) := by
    rw [← hm]
    infer_instance
  have el (Y : C) (i : ℤ) :
      d.app ((t.truncLE i).obj Y) = (t.truncLE i).map (d.app Y) := by
    apply t.to_truncLE_obj_ext (Y := (t.truncLE i).obj Y)
    exact (d.naturality ((t.truncLEι i).app Y)).symm.trans
      ((t.truncLEι i).naturality (d.app Y)).symm
  have eg (Y : C) (i : ℤ) :
      d.app ((t.truncGE i).obj Y) = (t.truncGE i).map (d.app Y) := by
    apply t.from_truncGE_obj_ext (Y := (t.truncGE i).obj Y)
    exact (d.naturality ((t.truncGEπ i).app Y)).trans
      ((t.truncGEπ i).naturality (d.app Y))
  have hz : ∀ i, i ≠ 0 → IsZero (piece i) := by
    intro i hne
    have hle : t.IsLE (piece i) i := by
      apply (t.isLE_iff_orthogonal i (i + 1) rfl _).mpr
      intro Y f hY
      have hy : t.IsGE Y i := t.isGE_of_ge Y i (i + 1) (by omega)
      apply t.from_truncGE_obj_ext (n := i) (X := (t.truncLE i).obj (H.obj X))
      rw [comp_zero]
      exact t.zero_of_isLE_of_isGE _ i (i + 1) (by omega)
        (t.isLE_truncLE_obj (H.obj X) i i le_rfl) hY
    have hge : t.IsGE (piece i) i := by unfold piece; infer_instance
    have hdi : IsIso (d.app (piece i)) := by
      unfold piece
      rw [eg, el]
      infer_instance
    exact (IsZero.iff_id_eq_zero _).mpr (ha i hne _ (hT _ i hle hge hdi) (𝟙 _))
  have upper (n : ℕ) : t.IsLE (H.obj X) n → t.IsLE (H.obj X) 0 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      intro h
      apply ih
      apply (t.isLE_iff_isZero_truncGE_obj (n : ℤ) (↑(n + 1 : ℕ)) (by omega) _).mpr
      exact (hz (↑(n + 1 : ℕ)) (by omega)).of_iso
        ((t.truncGE (↑(n + 1 : ℕ))).mapIso (asIso ((t.truncLEι (↑(n + 1 : ℕ))).app (H.obj X)))).symm
  have lower (n : ℕ) : t.IsGE (H.obj X) (-(n : ℤ)) → t.IsGE (H.obj X) 0 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      intro h
      let i : ℤ := -(↑(n + 1 : ℕ))
      have hg : t.IsGE ((t.truncLE i).obj (H.obj X)) i := by
        apply (t.isGE_iff_orthogonal (i - 1) i (by omega) _).mpr
        intro Y f hY
        have hy : t.IsLE Y i := t.isLE_of_le Y (i - 1) i (by omega)
        apply t.to_truncLE_obj_ext
        rw [zero_comp]
        exact t.zero_of_isLE_of_isGE _ (i - 1) i (by omega) hY h
      apply ih
      apply (t.isGE_iff_isZero_truncLE_obj i (-(n : ℤ)) (by unfold i; omega) _).mpr
      exact (hz i (by unfold i; omega)).of_iso
        (asIso ((t.truncGEπ i).app ((t.truncLE i).obj (H.obj X))))
  obtain ⟨a, ha'⟩ := hmns
  obtain ⟨b, hb'⟩ := hpls
  have hu := upper a.toNat (t.isLE_of_le _ a _ (by omega))
  have hl := lower (-b).toNat (t.isGE_of_ge _ _ b (by omega))
  exact ⟨fun h => hn ((IsZero.iff_id_eq_zero X).mpr (h X hX (𝟙 X))), hz,
    (t.mem_heart_iff _).mpr ⟨hu, hl⟩, hi, hT _ 0 hu hl hi⟩
