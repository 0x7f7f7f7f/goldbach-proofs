import Mathlib

theorem Conjectures.LanglandsBridges.WeilUniformCoefficientDescent : (by
  classical
  exact
    ∀ (W K L : Type) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
      (n : ℕ) (d : W →* Multiplicative ℤ) (a : W →* Matrix (Fin n) (Fin n) L),
      Function.Surjective d → IsOpen (a.ker : Set W) →
      Set.Finite (a '' (d.ker : Set W)) →
      ∃ E : IntermediateField K L, FiniteDimensional K E ∧
        ∃ b : W →* Matrix (Fin n) (Fin n) E,
          (∀ w i j, (b w i j).val = a w i j) ∧
          IsLocallyConstant b ∧ b.ker = a.ker) := by
  classical
  intro W K L _ _ _ _ _ _ _ n d a hd hop hf
  obtain ⟨g,hg⟩ := hd (Multiplicative.ofAdd 1)
  let T := insert (a g) (insert (a g⁻¹) (a '' (d.ker : Set W)))
  letI : Finite T := (show T.Finite from (hf.insert _).insert _).to_subtype
  let F := fun p : T × Fin n × Fin n => p.1.val p.2.1 p.2.2
  let E := IntermediateField.adjoin K (Set.range F)
  haveI : Finite (Set.range F) := (Set.finite_range F).to_subtype
  have fd : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let good := fun w : W => ∀ i j, a w i j ∈ E
  have init (w : W) (hw : a w ∈ T) : good w := fun i j =>
    IntermediateField.subset_adjoin K _ ⟨(⟨a w,hw⟩,i,j),rfl⟩
  have mul (x y : W) (hx : good x) (hy : good y) : good (x*y) := by
    intro i j
    rw [map_mul,Matrix.mul_apply]
    exact E.sum_mem (fun k _ => E.mul_mem (hx i k) (hy k j))
  have pow (x : W) (h : good x) (m : ℕ) : good (x ^ m) := by
    induction m with
    | zero =>
      rw [pow_zero]
      exact init _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨1,d.ker.one_mem,rfl⟩))
    | succ m ih => rw [pow_succ]; exact mul _ _ ih h
  have zpow (z : ℤ) : good (g ^ z) := by
    cases z with
    | ofNat m =>
      rw [Int.ofNat_eq_coe,zpow_natCast]
      exact pow _ (init _ (Set.mem_insert _ _)) _
    | negSucc m =>
      rw [show Int.negSucc m = -((m+1:ℕ):ℤ) from rfl,zpow_neg,zpow_natCast,← inv_pow]
      exact pow _ (init _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) _
  have all (w : W) : good w := by
    let z := (d w).toAdd
    have ge : d (g ^ z) = d w := by
      rw [map_zpow,hg]
      apply Multiplicative.toAdd.injective
      simp [z]
    have hk : w * (g^z)⁻¹ ∈ d.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,ge,mul_inv_cancel]
    have t := mul _ _ (init _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨_,hk,rfl⟩))) (zpow z)
    rwa [inv_mul_cancel_right] at t
  let b : W →* Matrix (Fin n) (Fin n) E :=
    { toFun := fun w => Matrix.of fun i j => (⟨a w i j,all w i j⟩ : E)
      map_one' := by
        ext i j
        simp [Matrix.one_apply,apply_ite Subtype.val]
      map_mul' := by
        intro x y
        ext i j
        simp [Matrix.mul_apply] }
  have eq (x y : W) : b x = b y ↔ a x = a y := by
    constructor
    · intro e
      ext i j
      exact congrArg (fun m : Matrix (Fin n) (Fin n) E => (m i j).val) e
    · intro e
      ext i j
      exact congrArg (fun m : Matrix (Fin n) (Fin n) L => m i j) e
  refine ⟨E,fd,b,fun _ _ _ => rfl,?_,?_⟩
  · apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro y
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have ht : ∀ᶠ z in nhds x, z * x⁻¹ ∈ a.ker :=
      (hop.preimage (continuous_id.mul (continuous_const (y:=x⁻¹)))).mem_nhds
        (show x * x⁻¹ ∈ a.ker by simp)
    filter_upwards [ht] with z hz
    have h : a z = a x := by
      calc
        _ = a (z * x⁻¹ * x) := by rw [inv_mul_cancel_right]
        _ = _ := by rw [map_mul,show a (z*x⁻¹) = 1 from hz,one_mul]
    exact ((eq z x).mpr h).trans hx
  · ext w
    simpa only [MonoidHom.mem_ker,map_one] using eq w 1
