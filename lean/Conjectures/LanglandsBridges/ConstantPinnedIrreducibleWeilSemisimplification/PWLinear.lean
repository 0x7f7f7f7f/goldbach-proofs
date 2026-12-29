import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormDefs

/-! Grading by a matrix. We work with linear endomorphisms on the coordinate space. -/
noncomputable section
namespace PW

open Module Module.End

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

def adOp (x : End k V) : End k (End k V) :=
  { toFun := fun y => x * y - y * x
    map_add' := by intros; simp only [mul_add, add_mul]; abel
    map_smul' := by intros; simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub] }

theorem adOp_apply (x y : End k V) : adOp x y = x*y-y*x := rfl

theorem eig_adOp {x y : End k V} {a : k} :
    y ∈ (adOp x).eigenspace a ↔ x*y-y*x = a • y :=
  mem_eigenspace_iff

theorem adOp_zero {x y : End k V} :
    y ∈ (adOp x).eigenspace 0 ↔ Commute x y := by
  rw [eig_adOp, zero_smul, sub_eq_zero]
  rfl

theorem adOp_comm {x y : End k V} (hc : Commute x y) : Commute (adOp x) (adOp y) := by
  apply LinearMap.ext
  intro z
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [adOp_apply]
  rw [show x * (y*z-z*y) - (y*z-z*y)*x = (x*y-y*x)*z - z*(x*y-y*x) + (y*(x*z-z*x) - (x*z-z*x)*y) by noncomm_ring, sub_eq_zero.mpr hc.eq, zero_mul, mul_zero, sub_zero, zero_add]

theorem tang_ad {H : Type} [Group H] [FiniteDimensional k V]
    (X : UPEC.Tangent k H) (π : Representation k H V) :
    adOp (X.act π) = X.act (π.linHom π) :=
  LinearMap.ext fun z => (tangent_ad π X z).symm

variable [FiniteDimensional k V] [CharZero k]

theorem semisimple_of_eigen (A : End k V) (h : (⨆ a : k, A.eigenspace a) = ⊤) :
    A.IsSemisimple := by
  obtain ⟨N, -, S, hS, hn, hs, he⟩ := A.exists_isNilpotent_isSemisimple
  have hc : Commute A S := Algebra.commute_of_mem_adjoin_self hS
  rw [eq_sub_of_add_eq he.symm] at hn
  have eq : S = A := by
    apply LinearMap.ext
    intro v
    refine Submodule.iSup_induction A.eigenspace (motive := fun v => S v = A v) (x := v)
      (by rw [h]; exact Submodule.mem_top) ?_ (by simp) ?_
    · intro a v hv
      have hv' : v ∈ A.genEigenspace a ⊤ := eigenspace_le_maxGenEigenspace hv
      rw [apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hv' hc
        hs.isFinitelySemisimple hn, mem_eigenspace_iff.mp hv]
    · intro v w hv hw
      rw [map_add, map_add, hv, hw]
  exact eq ▸ hs

variable [IsAlgClosed k]

omit [CharZero k] in
theorem eigen_induction {A : End k V} (hs : A.IsSemisimple)
    (B : Submodule k V) (hb : ∀ v ∈ B, A v ∈ B)
    (p : V → Prop) (mem : ∀ a : k, ∀ v ∈ B, A v = a • v → p v)
    (zero : p 0) (add : ∀ v w, p v → p w → p (v+w)) : ∀ v ∈ B, p v := by
  let T : End k B := A.restrict hb
  have ht : T.IsSemisimple := hs.restrict (p := B) hb
  intro v hv
  refine Submodule.iSup_induction T.eigenspace (motive := fun v => p v.val) (x := ⟨v,hv⟩)
    (by rw [ht.iSup_eigenspace_eq_top]; exact Submodule.mem_top) ?_ zero ?_
  · intro a v he
    exact mem a v.val v.property (congrArg Subtype.val (mem_eigenspace_iff.mp he))
  · exact fun v w => add v.val w.val

end PW
