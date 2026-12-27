import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.ChartDecay
namespace ResearchSupport.Defs.Ramanujan.Integration
open Filter
open scoped Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
variable {W : Type} [Group W] {J G : Subgroup (Module.End ℂ V)ˣ}
  {r : W →* G} {z : W →* ℂˣ} {e : Module.End ℂ V} {ψ : W × SL →* G}

omit [Module.Finite ℂ V] in
theorem lowerContinuous (p : TripleRealization J G r z e ψ)
    (x : Module.End ℂ V) (l : Module.End ℂ V →ₗ[ℂ] ℂ) :
    ContinuousAt (fun t : ℂ => l (conjMap (slUnits ψ (lower t * reflectRoot)) x)) 0 := by
  let y := conjMap (slUnits ψ reflectRoot) x
  have eq (t : ℂ) : conjMap (slUnits ψ (lower t * reflectRoot)) x =
      truncated p.n p.f t * y * truncated p.n p.f (-t) := by
    have hi : (lower t)⁻¹ = lower (-t) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← lowerSum,add_neg_cancel,lowerZero]
    rw [map_mul,← conj_mul,conj_apply,← map_inv,hi]
    change wdValue ψ (1,lower t) * y * wdValue ψ (1,lower (-t)) = _
    rw [p.low,p.low]
  simp_rw [eq]
  unfold truncated
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,smul_mul_assoc,mul_smul_comm,map_smul]
  fun_prop

omit [Module.Finite ℂ V] in
theorem primitiveTest (T : Module.End ℂ (Module.End ℂ V)) (hn : IsNilpotent T)
    (x : Module.End ℂ V)
    (h : ∀ k : ℕ, T ((T^k) x) = 0 → (T^k) x = 0) : x = 0 := by
  obtain ⟨k,hk⟩ := hn
  have aux (n : ℕ) (hz : (T^n) x = 0) : x = 0 := by
    induction n with
    | zero => simpa using hz
    | succ m ih => exact ih (h m (by rw [pow_succ',mul_apply_eq_comp] at hz; exact hz))
  exact aux k (by rw [hk]; rfl)

omit [Module.Finite ℂ V] in
theorem adjointRelations (p : TripleRealization J G r z e ψ) :
    (∀ x, weightOp e (weightOp p.f x) = weightOp p.f (weightOp e x) + weightOp p.h x) ∧
    (∀ x, weightOp e (weightOp p.h x) = weightOp p.h (weightOp e x) - (2 : ℂ) • weightOp e x) ∧
    (∀ x, weightOp p.h (weightOp p.f x) = weightOp p.f (weightOp p.h x) - (2 : ℂ) • weightOp p.f x) := by
  have br (a b x : Module.End ℂ V) :
      weightOp a (weightOp b x) - weightOp b (weightOp a x) = weightOp (a*b-b*a) x := by
    change a*(b*x-x*b)-(b*x-x*b)*a-(b*(a*x-x*a)-(a*x-x*a)*b) =
      (a*b-b*a)*x-x*(a*b-b*a)
    noncomm_ring
  have sc (c : ℂ) (a x : Module.End ℂ V) : weightOp (c • a) x = c • weightOp a x := by
    change (c • a)*x-x*(c • a) = c • (a*x-x*a)
    rw [smul_mul_assoc,mul_smul_comm,smul_sub]
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [add_comm,← sub_eq_iff_eq_add,br,p.ef]
  · rw [← sc,← p.he,← br]; abel
  · have hh := br p.h p.f x
    rw [p.hf,sc,neg_smul] at hh
    rw [sub_eq_iff_eq_add.mp hh]; abel

theorem noLowest (p : TripleRealization J G r z e ψ)
    (hb : BoundedAdjoint (weilUnits ψ)) (w : W) (hw : ‖(z w : ℂ)‖ < 1)
    (x : Module.End ℂ V) (hx : ∀ a, conjMap (r a).val x = (z a : ℂ)^2 • x)
    (hf : weightOp p.f x = 0) : x = 0 := by
  let E := weightOp e
  have nil : IsNilpotent E := rootNilpotent E (weightOp p.h) (adjointRelations p).2.1
  apply primitiveTest E nil x
  intro k hk
  let y := (E^k) x
  have eq (a : W) : y = (E^k) ((z a : ℂ)^2 • conjMap (weilUnits ψ a⁻¹)
      (conjMap (slUnits ψ (lower (z a) * reflectRoot)) x)) := by
    let t := (↑(z a)⁻¹ : ℂ)
    let u := slUnits ψ (upper t)
    have fix (b : Module.End ℂ V) (h : E b = 0) : conjMap u b = b := by
      apply conjFixed
      change Commute (wdValue ψ (1,upper t)) b
      rw [p.up]
      exact commTruncated _ _ _ _ h
    rw [← chartIdentity p a x (hx a) hf,conjIter u e x (fix e (sub_eq_zero.mpr rfl)) k,fix y hk]
  let b := Module.finBasis ℂ (Module.End ℂ V)
  change y = 0
  apply b.repr.injective
  ext i
  have hs : Tendsto (fun n : ℕ => (z (w^n) : ℂ)) atTop (𝓝 0) := by
    simpa only [map_pow,Units.val_pow_eq_pow_val] using
      (show Tendsto (fun n : ℕ => (z w : ℂ)^n) atTop (𝓝 0) from
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw)
  have lim := chartDecay _ hb (fun n : ℕ => (w^n)⁻¹) _ hs _
    (lowerContinuous p x) ((b.coord i).comp (E^k))
  have hy : Tendsto (fun _ : ℕ => b.coord i y) atTop (𝓝 0) :=
    lim.congr (fun n : ℕ => congrArg (b.coord i) (eq (w^n)).symm)
  rw [map_zero]
  exact tendsto_nhds_unique tendsto_const_nhds hy

end
end ResearchSupport.Defs.Ramanujan.Integration
