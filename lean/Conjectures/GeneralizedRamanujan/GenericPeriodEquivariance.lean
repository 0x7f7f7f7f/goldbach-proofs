import Mathlib
import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity.StandardLevi

set_option maxHeartbeats 900000 in
theorem Conjectures.GeneralizedRamanujan.GenericPeriodEquivariance : (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V) (e : V →ₗ[ℂ] ℂ) (U : ResearchSupport.Defs.Ramanujan.C3.GroupModel F n) (h : U.geom ≤ G.group.geom) (ψ : U.adelic →* ℂˣ) (L : V → ℂ), ResearchSupport.Defs.Ramanujan.C3.GroupModel.RationalEval k π e → ResearchSupport.Defs.Ramanujan.C3.GroupModel.HasPeriod k π e h ψ L → ∃ l : V →ₗ[ℂ] ℂ, (∀ x, l x = L x) ∧ ∀ u x, l (π (ResearchSupport.Defs.Ramanujan.C3.GroupModel.adelicMap h u) x) = (ψ u : ℂ) * l x) := by
  -- Equivariance of the generic period used for the manuscript's local claim.
  -- https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L325
  classical
  open MeasureTheory ResearchSupport.Defs.Ramanujan.C3.GroupModel in
    intro k F _ _ _ _ _ n G V _ _ π e U h ψ L he hp
    let _ : MeasurableSpace (U.cosets k) := borel _
    let _ : BorelSpace (U.cosets k) := ⟨rfl⟩
    obtain ⟨hψ,μ,hμ,hl⟩ := hp
    let _ : SMulInvariantMeasure U.adelic (U.cosets k) μ := hμ.2
    let f (x : V) := fun q : U.cosets k => periodValue π e h ψ x q.out
    have int (x : V) : (∫ q, f x q ∂μ) = L x := (hl x).2
    have add (x y : V) : L (x+y) = L x + L y := by
      rw [← int, ← int, ← int, ← integral_add (hl x).1 (hl y).1]
      simp only [f,periodValue,map_add,mul_add]
    have smul (c : ℂ) (x : V) : L (c • x) = c • L x := by
      rw [← int, ← int, ← integral_smul]
      apply integral_congr_ae
      filter_upwards with q
      unfold f periodValue
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact mul_left_comm _ _ _
    refine ⟨{toFun := L, map_add' := add, map_smul' := smul}, fun x => rfl, ?_⟩
    intro u x
    change L (π (adelicMap h u) x) = (ψ u : ℂ) * L x
    let y := π (adelicMap h u) x
    have point (q : U.cosets k) : f y (u • q) = (ψ u : ℂ) * f x q := by
      have eq : u • q = (↑(u * q.out) : U.cosets k) :=
        congrArg (fun w : U.cosets k => u • w) (Quotient.out_eq q).symm
      have cancel : π (adelicMap h (u * q.out))⁻¹ y = π (adelicMap h q.out)⁻¹ x := by
        have c : (adelicMap h (u * q.out))⁻¹ * adelicMap h u = (adelicMap h q.out)⁻¹ := by
          rw [map_mul (adelicMap h) u q.out,mul_inv_rev,inv_mul_cancel_right]
        exact congrArg (fun a : Module.End ℂ V => a x) ((map_mul π _ _).symm.trans (congrArg π c))
      unfold f
      rw [eq,period_lift k π e he h ψ hψ]
      unfold periodValue
      rw [cancel,map_mul ψ u q.out,Units.val_mul,mul_assoc]
    have h1 : AEMeasurable (f y) μ := (hl y).1.aemeasurable
    have h2 : AEMeasurable (fun q => (ψ u : ℂ) * f x q) μ :=
      (hl x).1.aemeasurable.const_mul _
    have same : ProbabilityTheory.IdentDistrib (fun q => (ψ u : ℂ) * f x q) (f y) μ μ := by
      refine ⟨h2,h1,?_⟩
      ext s hs
      rw [Measure.map_apply_of_aemeasurable h2 hs,Measure.map_apply_of_aemeasurable h1 hs,
        ← funext point]
      exact measure_preimage_smul μ u (f y ⁻¹' s)
    change L y = _
    rw [← int,← int,← same.integral_eq,integral_const_mul]
