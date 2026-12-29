import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormJoint

noncomputable section
namespace PW
open Module Module.End Joint

variable {k V H : Type} [Field k] [AddCommGroup V] [Module k V] [Group H]

private theorem ad_add_scale (X Y : End k V) (c : k) :
    adOp (X + c • Y) = adOp X + c • adOp Y := by
  apply LinearMap.ext
  intro z
  simp only [adOp_apply, LinearMap.add_apply, LinearMap.smul_apply, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

variable [FiniteDimensional k V]

private theorem maximal_weights (S : Set (End k V)) (hs : (0 : End k V) ∈ S) :
    ∃ X ∈ S, ∀ Y ∈ S, (weights (adOp Y)).ncard ≤ (weights (adOp X)).ncard := by
  classical
  let s := (Finset.range (Module.finrank k (End k V) + 1)).filter
    fun n => ∃ X ∈ S, (weights (adOp X)).ncard = n
  have hm (X : End k V) (hx : X ∈ S) : (weights (adOp X)).ncard ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (count_le _)), X, hx, rfl⟩
  obtain ⟨m, h, hmax⟩ := s.exists_max_image id ⟨_, hm 0 hs⟩
  obtain ⟨X, hx, rfl⟩ := (Finset.mem_filter.mp h).2
  exact ⟨X, hx, fun Y hy => hmax _ (hm Y hy)⟩

variable [CharZero k] [IsAlgClosed k]

-- Choose an element with as many distinct adjoint eigenvalues as possible.
-- A commuting replica cannot split any of its adjoint weight spaces further.
theorem exists_regular (π : Representation k H V) (U : Submodule k (End k V)) :
    ∃ X ∈ nrm (UPEC.tangSpace π) U,
      (⨆ a : ℚ, X.eigenspace (a:k)) = ⊤ ∧ (adOp X).IsSemisimple ∧
      ∀ Z : UPEC.Tangent k H, Z.act π ∈ nrm (UPEC.tangSpace π) U → Commute X (Z.act π) →
        ∀ (f : k →ₗ[ℚ] ℚ) (a : k), ∃ b : k, ∀ y : End k V, X*y-y*X = a • y →
          (Z.replica f).act π * y - y * (Z.replica f).act π = b • y := by
  let P := nrm (UPEC.tangSpace π) U
  let S := {X : End k V | X ∈ P ∧ RationalSplit X ∧ RationalSplit (adOp X)}
  have hzero : adOp (0 : End k V) = 0 := by ext; simp [adOp_apply]
  have hs : (0 : End k V) ∈ S :=
    ⟨P.zero_mem, split_zero, by rw [hzero]; exact split_zero⟩
  obtain ⟨X, ⟨hp, hx, ha⟩, hmax⟩ := maximal_weights S hs
  refine ⟨X, hp, hx, semisimple ha, ?_⟩
  intro Z hz hc f a
  let Y := (Z.replica f).act π
  have hy : Y ∈ P := replica_nrm Z π hz f
  have hv : Refines X Y := replica_refines X π Z hc f
  have had : Refines (adOp X) (adOp Y) := by
    rw [show adOp Y = (Z.replica f).act (π.linHom π) from tang_ad _ _]
    apply replica_refines _ _ Z _ f
    rw [← tang_ad]
    exact adOp_comm hc
  apply scalar_of_max had _ a
  intro n
  rw [← ad_add_scale]
  exact hmax _ ⟨P.add_mem hp (P.smul_mem _ hy), split_add hx hv n,
    by rw [ad_add_scale]; exact split_add ha had n⟩

end PW
