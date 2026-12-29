import Mathlib
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness

theorem Conjectures.GeneralizedRamanujan.SimultaneousFlagBasis : (by
  classical
  exact ∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
      (b a : Module.Basis (Fin m) ℂ V) (w v : Fin m → ℤ),
    let fits := fun (s : Module.Basis (Fin m) ℂ V) (u : Fin m → ℤ)
        (c : Module.Basis (Fin m) ℂ V) (p : Equiv.Perm (Fin m)) =>
      (∀ i j, c.coord i (s j) ≠ 0 → u j ≤ u (p i)) ∧
      (∀ i j, s.coord i (c j) ≠ 0 → u (p j) ≤ u i)
    ∃ (c : Module.Basis (Fin m) ℂ V) (p q : Equiv.Perm (Fin m)),
      fits b w c p ∧ fits a v c q) := by
  classical
  intro m V _ _ b a w v fits
  let e := a.equivFun
  obtain ⟨C, q, hb, ha⟩ := RayJFlag.split_bases (b.map e) w
    (fun _ => v) (fun _ _ _ => Iff.rfl)
  have hi : LinearIndependent ℂ C.val.col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr C.isUnit
  let d := Module.Basis.mk hi
    (hi.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let c := d.map e.symm
  have hc : (fun i => e (c i)) = (fun i j => C.val j i) := by
    funext i
    change e (d.map e.symm i) = _
    rw [Module.Basis.map_apply, e.apply_symm_apply]
    exact congrFun (Module.Basis.coe_mk hi
      (hi.span_eq_top_of_card_eq_finrank' (by simp)).ge) i
  have hb' : (fun i => e (b i)) = ⇑(b.map e) := by
    funext i
    rw [Module.Basis.map_apply]
  have ha' : (fun i => e (a i)) = ⇑(Pi.basisFun ℂ (Fin m)) := by
    funext i j
    change a.equivFun (a i) j = _
    rw [a.equivFun_self, Pi.basisFun_apply, Pi.single_apply]
    simp only [eq_comm]
  have aux (s t : Module.Basis (Fin m) ℂ V) (u z : Fin m → ℤ)
      (hf : ∀ k, RayJFlag.flagSpan (fun i => e (s i)) u k =
        RayJFlag.flagSpan (fun i => e (t i)) z k) :
      ∀ i j, t.coord i (s j) ≠ 0 → u j ≤ z i := by
    intro i j hij
    by_contra hbad
    have mem : e (s j) ∈ RayJFlag.flagSpan (fun i => e (s i)) u (u j) :=
      Submodule.subset_span ⟨j, le_rfl, rfl⟩
    rw [hf] at mem
    have bound : RayJFlag.flagSpan (fun i => e (t i)) z (u j) ≤
        LinearMap.ker ((t.coord i).comp e.symm.toLinearMap) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, hl, rfl⟩
      have hli : l ≠ i := by
        intro h
        subst l
        exact hbad hl
      change t.coord i (e.symm (e (t l))) = 0
      rw [e.symm_apply_apply, Module.Basis.coord_apply, t.repr_self_apply, if_neg hli]
    have h0 : t.coord i (e.symm (e (s j))) = 0 := bound mem
    exact hij (by simpa only [e.symm_apply_apply] using h0)
  have H (k : ℤ) : RayJFlag.flagSpan (fun i => e (b i)) w k =
      RayJFlag.flagSpan (fun i => e (c i)) w k := by
    rw [hb', hc]
    exact hb k
  have G (k : ℤ) : RayJFlag.flagSpan (fun i => e (a i)) v k =
      RayJFlag.flagSpan (fun i => e (c i)) (fun i => v (q i)) k := by
    rw [ha', hc]
    exact ha 0 k
  exact ⟨c, Equiv.refl _, q, ⟨aux b c w w H, aux c b w w (fun k => (H k).symm)⟩,
    aux a c v (fun i => v (q i)) G, aux c a (fun i => v (q i)) v (fun k => (G k).symm)⟩
