import Mathlib.RingTheory.MvPowerSeries.Substitution

theorem Conjectures.LanglandsBridges.DanusPartialDiagonalSeriesRetraction : (by
  classical
  exact
    ∀ (k I B : Type) [Field k] [Finite I] [Finite B] (p : I → B),
      let a := fun i => (MvPowerSeries.X (Sum.inl (p i)) + MvPowerSeries.X (Sum.inr i)
        : MvPowerSeries (B ⊕ I) k)
      let b := Sum.elim (fun _ : B => (0 : MvPowerSeries I k)) (fun i => MvPowerSeries.X i)
      Function.LeftInverse (MvPowerSeries.subst b) (MvPowerSeries.subst a (R := k)) ∧
        Function.Injective (MvPowerSeries.subst a (R := k))) := by
  classical
  intro k I B _ _ _ p
  let a : I → MvPowerSeries (B ⊕ I) k := fun i =>
    MvPowerSeries.X (Sum.inl (p i)) + MvPowerSeries.X (Sum.inr i)
  let b : B ⊕ I → MvPowerSeries I k :=
    Sum.elim (fun _ : B => 0) (fun i => MvPowerSeries.X i)
  change Function.LeftInverse (MvPowerSeries.subst (R := k) b)
      (MvPowerSeries.subst (R := k) a) ∧
    Function.Injective (MvPowerSeries.subst (R := k) a)
  have ha : MvPowerSeries.HasSubst a :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun i => by simp [a])
  have hb : MvPowerSeries.HasSubst b :=
    MvPowerSeries.HasSubst.sumElim MvPowerSeries.HasSubst.zero MvPowerSeries.HasSubst.X
  have hba : (fun i => MvPowerSeries.subst (R := k) b (a i)) =
      (MvPowerSeries.X : I → MvPowerSeries I k) := by
    funext i
    dsimp [a]
    rw [MvPowerSeries.subst_add hb, MvPowerSeries.subst_X hb, MvPowerSeries.subst_X hb]
    simp [b]
  have hl : Function.LeftInverse (MvPowerSeries.subst (R := k) b)
      (MvPowerSeries.subst (R := k) a) := by
    intro f
    rw [MvPowerSeries.subst_comp_subst_apply ha hb, hba, MvPowerSeries.subst_self]
    rfl
  exact ⟨hl,hl.injective⟩
