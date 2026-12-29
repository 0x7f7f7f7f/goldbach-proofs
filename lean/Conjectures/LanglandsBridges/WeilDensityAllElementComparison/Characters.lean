import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Group.Conj
import Mathlib.LinearAlgebra.Matrix.Trace

/- 共轭不变量与核。完全可约表示的迹确定其核，用零迹矩阵代数的幂零性证明。 -/

section
noncomputable section
open Polynomial

namespace WeilDensityComparison.Trace

variable {k : Type} [Field k] {n : ℕ}

theorem idem_zero [CharZero k] {D : Matrix (Fin n) (Fin n) k} (hd : IsIdempotentElem D)
    (ht : D.trace = 0) : D = 0 := by
  have he := hd.map Matrix.toLinAlgEquiv'
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_zero]
  apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero he
  change LinearMap.trace k (Fin n → k) (Matrix.toLin' D) = 0
  rw [Matrix.trace_toLin'_eq, ht]

set_option maxHeartbeats 650000 in
theorem nil_of_trace [CharZero k] (S : Submodule k (Matrix (Fin n) (Fin n) k))
    (hm : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (ht : ∀ x ∈ S, Matrix.trace x = 0)
    (x : Matrix (Fin n) (Fin n) k) (hx : x ∈ S) : IsNilpotent x := by
  have memX (w : k[X]) : aeval x (w * X) ∈ S := by
    rw [map_mul, aeval_X, aeval_eq_sum_range, Matrix.sum_mul]
    refine S.sum_mem fun i hi => ?_
    clear hi
    rw [Matrix.smul_mul]
    apply S.smul_mem
    induction i with
    | zero => simpa only [pow_zero, one_mul] using hx
    | succ i ih => rw [pow_succ]; exact hm _ ih _ hx
  obtain ⟨q,hq,hnq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    x.charpoly x.charpoly_monic.ne_zero 0
  rw [map_zero, sub_zero] at hq hnq
  let m := x.charpoly.rootMultiplicity 0 + 1
  let P : k[X] := X ^ m
  have hpq : P * q = X * x.charpoly := by
    change X ^ (x.charpoly.rootMultiplicity 0 + 1) * q = _
    rw [pow_succ', mul_assoc, ← hq]
  have hz : aeval x (P * q) = 0 := by
    rw [hpq, map_mul, Matrix.aeval_self_charpoly, mul_zero]
  have hcop : IsCoprime P q := (irreducible_X.coprime_iff_not_dvd.mpr hnq).pow_left
  obtain ⟨a,b,hab⟩ := hcop
  let D := aeval x (a * P)
  have hmem : D ∈ S := by
    change aeval x (a * X ^ (x.charpoly.rootMultiplicity 0 + 1)) ∈ S
    rw [pow_succ, ← mul_assoc]
    exact memX _
  have hid : IsIdempotentElem D := by
    rw [isIdempotentElem_iff_mul_one_sub_self]
    have haux : 1 - D = aeval x (b * q) := by
      have h := congrArg (aeval x) hab
      rw [map_add, map_one] at h
      unfold D
      rw [← h, add_sub_cancel_left]
    rw [haux]
    unfold D
    rw [← map_mul, show a * P * (b * q) = a * b * (P * q) by ring, map_mul, hz, mul_zero]
  have hd : aeval x (a * P) = 0 := idem_zero hid (ht _ hmem)
  have heq : aeval x (b * q) = 1 := by
    have h := congrArg (aeval x) hab
    rw [map_add, map_one, hd, zero_add] at h
    exact h
  refine ⟨m, ?_⟩
  calc
    x ^ m = aeval x P := by rw [show P = X ^ m from rfl, map_pow, aeval_X]
    _ = aeval x (P * (b * q)) := by rw [map_mul, heq, mul_one]
    _ = 0 := by rw [show P * (b * q) = b * (P * q) by ring, map_mul, hz, mul_zero]

end WeilDensityComparison.Trace
end
end

section
noncomputable section
namespace WeilDensityComparison

variable {k W : Type} [Field k] [Group W] {n : ℕ}

def stable (r : W →* (Matrix (Fin n) (Fin n) k)ˣ) (T : Submodule k (Fin n → k)) : Prop :=
  ∀ w v, (v ∈ T → (r w).val.mulVec v ∈ T)

namespace Trace

abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
variable (b : W →* (Mat k n)ˣ) (g : W)

def diff (w : W) : Mat k n := (b (w*g)).val - (b w).val
def space : Submodule k (Mat k n) := Submodule.span k (Set.range (diff b g))

theorem left (w : W) {x : Mat k n} (hx : x ∈ space b g) : (b w).val * x ∈ space b g := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,rfl⟩ := hz
    refine Submodule.subset_span ⟨w*u,?_⟩
    simp only [diff, mul_sub, mul_assoc, map_mul, Units.val_mul]
  | zero => rw [mul_zero]; exact (space b g).zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact (space b g).add_mem hx hy
  | smul c x _ hx => rw [Matrix.mul_smul]; exact (space b g).smul_mem c hx

theorem mul {x y : Mat k n} (hx : x ∈ space b g) (hy : y ∈ space b g) :
    x*y ∈ space b g := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,rfl⟩ := hz
    rw [diff, sub_mul]
    exact (space b g).sub_mem (left b g _ hy) (left b g _ hy)
  | zero => rw [zero_mul]; exact (space b g).zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact (space b g).add_mem hx hy
  | smul c x _ hx => rw [Matrix.smul_mul]; exact (space b g).smul_mem c hx

theorem preserves {T : Submodule k (Fin n → k)} (hT : stable b T) {v : Fin n → k} (hv : v ∈ T)
    {x : Mat k n} (hx : x ∈ space b g) : x.mulVec v ∈ T := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,rfl⟩ := hz
    rw [diff, Matrix.sub_mulVec]
    exact T.sub_mem (hT _ _ hv) (hT _ _ hv)
  | zero => rw [Matrix.zero_mulVec]; exact T.zero_mem
  | add x y _ _ hx hy => rw [Matrix.add_mulVec]; exact T.add_mem hx hy
  | smul c x _ hx => rw [Matrix.smul_mulVec]; exact T.smul_mem c hx

theorem vanishes (h : ∀ w, (b (w*g)).val.trace = (b w).val.trace)
    (x : Mat k n) (hx : x ∈ space b g) : x.trace = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,rfl⟩ := hz
    rw [diff, Matrix.trace_sub, h, sub_self]
  | zero => exact Matrix.trace_zero _ _
  | add x y _ _ hx hy => rw [Matrix.trace_add, hx, hy, zero_add]
  | smul c x _ hx => rw [Matrix.trace_smul, hx, smul_zero]

def orbit (v : Fin n → k) : Submodule k (Fin n → k) := by
  refine {
    carrier := {w | ∃ x ∈ space b g, Matrix.mulVec x v = w},
    zero_mem' := ⟨0, (space b g).zero_mem, Matrix.zero_mulVec v⟩, add_mem' := ?_, smul_mem' := ?_ }
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,(space b g).add_mem hx hy,Matrix.add_mulVec x y v⟩
  · rintro c _ ⟨x,hx,rfl⟩
    exact ⟨c • x,(space b g).smul_mem c hx,Matrix.smul_mulVec c x v⟩

theorem orbit_stable (v : Fin n → k) : stable b (orbit b g v) := by
  rintro w _ ⟨x,hx,rfl⟩
  exact ⟨(b w).val * x,left b g _ hx,(Matrix.mulVec_mulVec _ _ _).symm⟩

theorem fixed_zero {x : Mat k n} (hx : IsNilpotent x) {v : Fin n → k}
    (he : x.mulVec v = v) : v = 0 := by
  have hp (m : ℕ) : (x ^ m).mulVec v = v := by
    induction m with
    | zero => rw [pow_zero, Matrix.one_mulVec]
    | succ m ih => rw [pow_succ, ← Matrix.mulVec_mulVec, he, ih]
  obtain ⟨m,hm⟩ := hx
  exact (hp m).symm.trans (by rw [hm, Matrix.zero_mulVec])

theorem trivial [CharZero k] (hb : ∀ T, stable b T → ∃ P, stable b P ∧ IsCompl T P)
    (h : ∀ w, (b (w*g)).val.trace = (b w).val.trace) : b g = 1 := by
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  let T := orbit b g v
  have hT := orbit_stable b g v
  obtain ⟨P,hP,hc⟩ := hb T hT
  obtain ⟨u,z,hv,_⟩ := Submodule.existsUnique_add_of_isCompl hc v
  have hzero (x : Mat k n) (hx : x ∈ space b g) : x.mulVec z = 0 := by
    have ht : x.mulVec v ∈ T := ⟨x,hx,rfl⟩
    rw [← hv, Matrix.mulVec_add] at ht
    have hu := preserves b g hT u.property hx
    exact Submodule.disjoint_def.mp hc.disjoint _
      ((T.add_mem_iff_right hu).mp ht) (preserves b g hP z.property hx)
  obtain ⟨x,hx,hxu⟩ : ∃ x ∈ space b g, Matrix.mulVec x v = (u : Fin n → k) := u.property
  rw [← hv, Matrix.mulVec_add, hzero x hx, add_zero] at hxu
  have hn := nil_of_trace (space b g) (fun _ h₁ _ h₂ => mul b g h₁ h₂)
    (vanishes b g h) x hx
  have hvz : v = (z : Fin n → k) := by rw [← hv, fixed_zero hn hxu, zero_add]
  have hd := hzero (diff b g 1) (Submodule.subset_span ⟨1,rfl⟩)
  rw [diff, one_mul, map_one, Matrix.sub_mulVec, sub_eq_zero] at hd
  rw [hvz]
  exact hd

end Trace

theorem kernel_eq [CharZero k] (a b : W →* (Matrix (Fin n) (Fin n) k)ˣ)
    (ha : ∀ T, stable a T → ∃ P, stable a P ∧ IsCompl T P)
    (hb : ∀ T, stable b T → ∃ P, stable b P ∧ IsCompl T P)
    (he : ∀ w, (a w).val.trace = (b w).val.trace) : a.ker = b.ker := by
  apply le_antisymm
  · intro g hg
    apply MonoidHom.mem_ker.mpr
    refine Trace.trivial b g hb fun w => ?_
    rw [← he, ← he w, map_mul, MonoidHom.mem_ker.mp hg, mul_one]
  · intro g hg
    apply MonoidHom.mem_ker.mpr
    refine Trace.trivial a g ha fun w => ?_
    rw [he, he w, map_mul, MonoidHom.mem_ker.mp hg, mul_one]

end WeilDensityComparison
end
end

section
noncomputable section
namespace WeilDensityComparison

variable {k W : Type} [Field k] [Group W] {n : ℕ}

def reg (f : MvPolynomial (Fin n × Fin n) k) (x : (Matrix (Fin n) (Fin n) k)ˣ) : k :=
  MvPolynomial.eval (fun j => x.val j.1 j.2) f

def agree (H : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (a b : W →* (Matrix (Fin n) (Fin n) k)ˣ) (w : W) : Prop :=
  ∀ f : MvPolynomial (Fin n × Fin n) k,
    (∀ (h : ↥H) (x : (Matrix (Fin n) (Fin n) k)ˣ),
      reg f (h.val * x * h.val⁻¹) = reg f x) → reg f (a w) = reg f (b w)

def conjEntries (g : (Matrix (Fin n) (Fin n) k)ˣ) (j : Fin n × Fin n) :
    MvPolynomial (Fin n × Fin n) k :=
  ∑ t, (∑ s, MvPolynomial.C (g.val j.1 s) * MvPolynomial.X (s, t)) *
    MvPolynomial.C ((g⁻¹).val t j.2)

theorem reg_conjEntries (g x : (Matrix (Fin n) (Fin n) k)ˣ) (j : Fin n × Fin n) :
    reg (conjEntries g j) x = (g * x * g⁻¹).val j.1 j.2 := by
  simp only [reg, conjEntries, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Units.val_mul, Matrix.mul_apply]

theorem reg_conj (g x : (Matrix (Fin n) (Fin n) k)ˣ)
    (f : MvPolynomial (Fin n × Fin n) k) :
    reg (MvPolynomial.bind₁ (conjEntries g) f) x = reg f (g * x * g⁻¹) := by
  unfold reg MvPolynomial.eval
  rw [MvPolynomial.eval₂Hom_bind₁]
  exact congrArg (fun p => MvPolynomial.eval p f) (funext (reg_conjEntries g x))

theorem agree_conj (H : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (a b : W →* (Matrix (Fin n) (Fin n) k)ˣ)
    (hn : ∀ x g, x ∈ H ↔ a g * x * (a g)⁻¹ ∈ H)
    (hab : ∀ g, a g * (b g)⁻¹ ∈ H) (v w : W) (hw : agree H a b w) :
    agree H a b (v * w * v⁻¹) := by
  intro f hf
  have h := hw (MvPolynomial.bind₁ (conjEntries (a v)) f) (by
    intro y x
    rw [reg_conj, reg_conj]
    have hy := hf ⟨a v * y.val * (a v)⁻¹, (hn _ v).mp y.2⟩ (a v * x * (a v)⁻¹)
    simpa only [conj_inv, conj_mul] using hy)
  rw [reg_conj, reg_conj] at h
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  refine h.trans ?_
  have hh := hf ⟨a v * (b v)⁻¹, hab v⟩ (b v * b w * (b v)⁻¹)
  simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using hh

theorem reg_trace (x : (Matrix (Fin n) (Fin n) k)ˣ) :
    reg (∑ j : Fin n, MvPolynomial.X (j, j)) x = x.val.trace := by
  simp only [reg, map_sum, MvPolynomial.eval_X, Matrix.trace, Matrix.diag_apply]

theorem agree_trace (H : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (a b : W →* (Matrix (Fin n) (Fin n) k)ˣ)
    (w : W) (hw : agree H a b w) : (a w).val.trace = (b w).val.trace := by
  rw [← reg_trace, ← reg_trace]
  apply hw
  intro h x
  rw [reg_trace, reg_trace]
  exact Matrix.trace_units_conj h.val x.val

end WeilDensityComparison
end
end
