import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWGrade

noncomputable section
namespace PW
open Module Module.End
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [IsAlgClosed k] [FiniteDimensional k V]


/-- Pick an opposite grade and normalize the trace pairing to one. -/
theorem opposite {L : Submodule k (End k V)} (hl : LieClosed L) (hnd : orth L L ≤ ⊥)
    {X x : End k V} (hX : X ∈ L) (hs : (adOp X).IsSemisimple) (hx : x ∈ L)
    (hx0 : x ≠ 0) {a : k} (ha : X*x-x*X = a • x) :
    ∃ y ∈ L, X*y-y*X = (-a) • y ∧ LinearMap.trace k V (x*y) = 1 := by
  have he : ∃ y ∈ L, X*y-y*X=(-a) • y ∧ LinearMap.trace k V (x*y) ≠ 0 := by
    by_contra h
    apply hx0
    apply (Submodule.mem_bot k).mp
    apply hnd
    refine mem_orth.mpr ⟨hx, eigen_induction hs L (fun _ hy => hl hX hy)
      (fun y => LinearMap.trace k V (x*y)=0) ?_ (by simp) ?_⟩
    · intro b y hy hb
      by_cases hab : a+b=0
      · have hv : b = -a := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
        subst b
        exact by_contradiction fun he => h ⟨y, hy, hb, he⟩
      exact trace_weight ha hb hab
    · intro y z hy hz
      rw [mul_add, map_add, hy, hz, add_zero]
  obtain ⟨y,hy,hb,ht⟩ := he
  refine ⟨(LinearMap.trace k V (x*y))⁻¹ • y, L.smul_mem _ hy, ?_, ?_⟩
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hb, smul_comm]
  · rw [mul_smul_comm, map_smul, smul_eq_mul, inv_mul_cancel₀ ht]

omit [IsAlgClosed k] [FiniteDimensional k V] in
theorem opposite_grade {X x y : End k V} {a : k} (ha : X*x-x*X=a • x)
    (hb : X*y-y*X=(-a) • y) (ht : LinearMap.trace k V (x*y)=1) :
    Commute X (x*y-y*x) ∧ LinearMap.trace k V ((x*y-y*x)*X) = a := by
  constructor
  · have h := weight_bracket ha hb
    rw [add_neg_cancel, zero_smul, sub_eq_zero] at h
    exact h
  · rw [LinearMap.trace_mul_comm, ← trace_bracket, ha, smul_mul_assoc, map_smul,
      ht, smul_eq_mul, mul_one]

theorem normalized_form (k : Type) [Field k] [CharZero k] :
    ∃ f : k →ₗ[ℚ] ℚ, f 1 = 1 := by
  have he : ¬∀ f : k →ₗ[ℚ] ℚ, f 1 = 0 :=
    fun h => one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℚ (1:k)).mp h)
  obtain ⟨f,hf⟩ := not_forall.mp he
  exact ⟨(f 1)⁻¹ • f, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf]⟩

end PW
