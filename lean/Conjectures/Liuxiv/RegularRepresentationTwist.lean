import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

open scoped BigOperators

namespace Liuxiv.RegularRepresentationTwist

universe u v w

variable {k : Type u} [Field k] {Z : Type v} [Group Z]

/-- Left regular action on functions `Z → k`: `(z • f)(x) = f (z⁻¹ * x)`. (liuxiv:2612.0205v1, §14 Theorem 14.10, pp. 517–519.) -/
noncomputable def regularEnd (z : Z) : Module.End k (Z → k) where
  toFun f x := f (z⁻¹ * x)
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

@[simp] theorem regularEnd_apply (z : Z) (f : Z → k) (x : Z) :
    regularEnd (k := k) z f x = f (z⁻¹ * x) := rfl

noncomputable def regularRep : Z →* Module.End k (Z → k) where
  toFun := regularEnd (k := k)
  map_one' := by
    ext f x
    simp [regularEnd]
  map_mul' z w := by
    ext f x
    simp [regularEnd, mul_inv_rev, mul_assoc]

section Representation
variable {V : Type w} [AddCommGroup V] [Module k V]

private theorem rep_apply_mul (r : Z →* Module.End k V) (z w : Z) (v : V) :
    r z (r w v) = r (z * w) v := by
  simp [mul_apply_eq_comp]

private theorem rep_apply_inv (r : Z →* Module.End k V) (z : Z) (v : V) :
    r z (r z⁻¹ v) = v := by
  rw [rep_apply_mul]
  simp

noncomputable def diagEnd (r : Z →* Module.End k V) (z : Z) : Module.End k (Z → V) where
  toFun f x := r z (f (z⁻¹ * x))
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

@[simp] theorem diagEnd_apply (r : Z →* Module.End k V) (z : Z) (f : Z → V) (x : Z) :
    diagEnd r z f x = r z (f (z⁻¹ * x)) := rfl

noncomputable def diagRep (r : Z →* Module.End k V) : Z →* Module.End k (Z → V) where
  toFun := diagEnd r
  map_one' := by
    ext f x
    simp [diagEnd]
  map_mul' z w := by
    ext f x
    simp [diagEnd, mul_inv_rev, mul_assoc]

noncomputable def trivEnd (z : Z) : Module.End k (Z → V) where
  toFun f x := f (z⁻¹ * x)
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

@[simp] theorem trivEnd_apply (z : Z) (f : Z → V) (x : Z) :
    trivEnd (k := k) (Z := Z) (V := V) z f x = f (z⁻¹ * x) := rfl

noncomputable def trivRep : Z →* Module.End k (Z → V) where
  toFun := trivEnd (k := k) (Z := Z) (V := V)
  map_one' := by
    ext f x
    simp [trivEnd]
  map_mul' z w := by
    ext f x
    simp [trivEnd, mul_inv_rev, mul_assoc]

noncomputable def diagToTriv (r : Z →* Module.End k V) :
    (Z → V) ≃ₗ[k] (Z → V) where
  toFun f h := r (h⁻¹) (f h)
  map_add' f g := by ext h; simp
  map_smul' c f := by ext h; simp
  invFun g h := r h (g h)
  left_inv f := by
    ext h
    simpa using rep_apply_inv r h (f h)
  right_inv g := by
    ext h
    simpa using rep_apply_inv r h⁻¹ (g h)

theorem diagToTriv_equivariant (r : Z →* Module.End k V) (z : Z) (f : Z → V) :
    diagToTriv r (diagRep r z f) = trivRep (k := k) (Z := Z) (V := V) z (diagToTriv r f) := by
  ext h
  change r (h⁻¹) (r z (f (z⁻¹ * h))) = r (z⁻¹ * h)⁻¹ (f (z⁻¹ * h))
  rw [rep_apply_mul]
  congr 1
  group

theorem diagToTriv_symm_equivariant (r : Z →* Module.End k V) (z : Z) (g : Z → V) :
    (diagToTriv r).symm (trivRep (k := k) (Z := Z) (V := V) z g) = diagRep r z ((diagToTriv r).symm g) := by
  ext h
  change r h (g (z⁻¹ * h)) = r z (r (z⁻¹ * h) (g (z⁻¹ * h)))
  rw [rep_apply_mul]
  congr 1
  group

def fixedSubspace (r : Z →* Module.End k V) : Submodule k V :=
  { carrier := {v | ∀ z : Z, r z v = v},
    zero_mem' := (by intro z; simp), add_mem' := (by intro a b ha hb z; simp [map_add, ha z, hb z]),
    smul_mem' := by intro c a ha z; simp [ha z] }

@[simp] theorem mem_fixedSubspace (r : Z →* Module.End k V) (v : V) :
    v ∈ fixedSubspace r ↔ ∀ z : Z, r z v = v := Iff.rfl

noncomputable def diagInvariantsEquiv (r : Z →* Module.End k V) :
    fixedSubspace (diagRep r) ≃ₗ[k] V where
  toFun f := f.1 1
  map_add' f g := rfl
  map_smul' c f := rfl
  invFun v := ⟨fun h => r h v, by
    intro z
    ext h
    change r z (r (z⁻¹ * h) v) = r h v
    rw [rep_apply_mul]
    congr 1
    group⟩
  left_inv f := by
    ext h
    have hz := congrFun (f.2 h⁻¹) 1
    have hz' : r (h⁻¹) (f.1 h) = f.1 1 := by
      simpa [diagRep, diagEnd] using hz
    have hh := congrArg (r h) hz'
    have hleft : r h (r (h⁻¹) (f.1 h)) = f.1 h := by
      simpa using rep_apply_inv r h (f.1 h)
    rw [hleft] at hh
    exact hh.symm
  right_inv v := by
    simp

noncomputable def trivInvariantsEquiv :
    fixedSubspace (trivRep (k := k) (Z := Z) (V := V)) ≃ₗ[k] V where
  toFun f := f.1 1
  map_add' f g := rfl
  map_smul' c f := rfl
  invFun v := ⟨fun _ => v, by
    intro z
    ext h
    simp [trivRep, trivEnd]⟩
  left_inv f := by
    ext h
    have hz := congrFun (f.2 h) h
    have hz' : f.1 1 = f.1 h := by
      simpa [trivRep, trivEnd] using hz
    exact hz'
  right_inv v := by
    simp

section Averaging
variable [Fintype Z]

noncomputable def avgEnd (r : Z →* Module.End k V) : Module.End k V :=
  ((Fintype.card Z : k)⁻¹) • ∑ z : Z, r z

@[simp] theorem avgEnd_apply (r : Z →* Module.End k V) (v : V) :
    avgEnd r v = (Fintype.card Z : k)⁻¹ • ∑ z : Z, r z v := by
  simp [avgEnd]

theorem avgEnd_mem_fixed (r : Z →* Module.End k V) (v : V) :
    avgEnd r v ∈ fixedSubspace r := by
  intro z
  rw [avgEnd_apply, map_smul, map_sum]
  simp only [rep_apply_mul]
  have hsum : (∑ w : Z, r (z * w) v) = ∑ w : Z, r w v := by
    simpa using (Equiv.sum_comp (Equiv.mulLeft z) (fun w => r w v))
  rw [hsum]

section CharZero
variable [CharZero k]

theorem avgEnd_eq_self_of_mem_fixed (r : Z →* Module.End k V) {v : V}
    (hv : v ∈ fixedSubspace r) : avgEnd r v = v := by
  rw [avgEnd_apply]
  have hpos : 0 < Fintype.card Z := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard : (Fintype.card Z : k) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hsum : (∑ z : Z, r z v) = (Fintype.card Z : k) • v := by
    calc
      (∑ z : Z, r z v) = ∑ _z : Z, v := Finset.sum_congr rfl (fun z _ => hv z)
      _ = (Fintype.card Z : k) • v := by
        rw [Finset.sum_const, Finset.card_univ]
        exact (Nat.cast_smul_eq_nsmul k (Fintype.card Z) v).symm
  rw [hsum, smul_smul, inv_mul_cancel₀ hcard, one_smul]

theorem avgEnd_idem (r : Z →* Module.End k V) (v : V) :
    avgEnd r (avgEnd r v) = avgEnd r v :=
  avgEnd_eq_self_of_mem_fixed r (avgEnd_mem_fixed r v)

theorem avgEnd_isProj (r : Z →* Module.End k V) :
    LinearMap.IsProj (fixedSubspace r) (avgEnd r) := by
  exact ⟨fun v => avgEnd_mem_fixed r v, fun _v hv => avgEnd_eq_self_of_mem_fixed r hv⟩

theorem trace_avgEnd_eq_finrank [FiniteDimensional k V] (r : Z →* Module.End k V) :
    LinearMap.trace k V (avgEnd r) = (Module.finrank k (fixedSubspace r) : k) := by
  exact (avgEnd_isProj r).trace

theorem finrank_fixedSubspace_eq_avg_trace [FiniteDimensional k V]
    (r : Z →* Module.End k V) :
    (Module.finrank k (fixedSubspace r) : k) =
      (Fintype.card Z : k)⁻¹ * ∑ z : Z, LinearMap.trace k V (r z) := by
  rw [← trace_avgEnd_eq_finrank]
  simp [avgEnd, map_sum, map_smul]

end CharZero

end Averaging

end Representation

namespace Example

noncomputable def realScalarRep : ℝˣ →* Module.End ℝ ℝ where
  toFun u := (u : ℝ) • LinearMap.id
  map_one' := by
    simp
    exact Module.End.one_eq_id.symm
  map_mul' u v := by
    apply LinearMap.ext
    intro x
    simp [smul_smul, mul_comm]

theorem realScalarRep_diagToTriv_ne :
    diagToTriv realScalarRep (fun _ : ℝˣ => (1 : ℝ)) ≠ (fun _ : ℝˣ => (1 : ℝ)) := by
  intro h
  have hg := congrFun h (-1 : ℝˣ)
  norm_num [diagToTriv, realScalarRep] at hg

end Example

end Liuxiv.RegularRepresentationTwist
