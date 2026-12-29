import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common

noncomputable section
open scoped Classical
namespace UPEC

namespace SSRed

variable {k : Type} [Field k] {n : ℕ}

private def cut (D : Submodule k (Mat k n)) (A : Mat k n) : Submodule k (Mat k n) :=
  D.map ((LinearMap.mulRight k A).comp (LinearMap.mulLeft k A))

private theorem mem_cut {A X : Mat k n} {D : Submodule k (Mat k n)} :
    X ∈ cut D A ↔ ∃ B ∈ D, A * B * A = X :=
  Iff.rfl

private theorem idem_zero [CharZero k] {A : Mat k n} (hi : IsIdempotentElem A)
    (ht : A.trace = 0) : A = 0 := by
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_zero]
  apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (hi.map Matrix.toLinAlgEquiv')
  exact (Matrix.trace_toLin'_eq A).trans ht

-- For a minimal space B D B with B not nilpotent, the cube C satisfies C D C = B D B.
-- Writing C = C Y C gives a nonzero idempotent C Y, contradicting vanishing trace.
private theorem nil_of_trace [CharZero k] (D : Submodule k (Mat k n))
    (hm : ∀ A ∈ D, ∀ B ∈ D, A * B ∈ D)
    (ht : ∀ A ∈ D, Matrix.trace A = 0) (A : Mat k n) (hA : A ∈ D) :
    IsNilpotent A := by
  by_contra hn
  let S := {U : Submodule k (Mat k n) | ∃ B ∈ D, ¬ IsNilpotent B ∧ U = cut D B}
  have hS : S.Nonempty := ⟨cut D A, A, hA, hn, rfl⟩
  obtain ⟨_, ⟨B, hB, hb, rfl⟩, hmin⟩ := wellFounded_lt.has_min S hS
  let C := B * B * B
  have hBB := hm B hB B hB
  have hC : C ∈ D := hm _ hBB B hB
  have hc : ¬ IsNilpotent C := by
    intro h
    apply hb
    apply IsNilpotent.of_pow (m := 3)
    simpa only [pow_succ, pow_zero, one_mul] using h
  have hle : cut D C ≤ cut D B := by
    intro X hX
    obtain ⟨Y, hY, rfl⟩ := mem_cut.mp hX
    apply mem_cut.mpr
    exact ⟨B * B * Y * (B * B), hm _ (hm _ hBB Y hY) _ hBB,
      by simp only [C, Matrix.mul_assoc]⟩
  have heq := eq_of_le_of_not_lt hle (hmin _ ⟨C, hC, hc, rfl⟩)
  have hmC : C ∈ cut D C := heq.symm ▸ mem_cut.mpr ⟨B, hB, rfl⟩
  obtain ⟨Y, hY, he⟩ := mem_cut.mp hmC
  have hi : IsIdempotentElem (C * Y) := by
    change C * Y * (C * Y) = C * Y
    rw [← Matrix.mul_assoc, he]
  have hz := idem_zero hi (ht _ (hm _ hC _ hY))
  rw [hz, Matrix.zero_mul] at he
  exact hc (he ▸ IsNilpotent.zero)

variable (N : Submonoid (Mat k n))

private def differences : Submodule k (Mat k n) :=
  Submodule.span k {A | ∃ x ∈ N, A = x - 1}

private theorem diff_mem {x : Mat k n} (hx : x ∈ N) :
    x - 1 ∈ differences N :=
  Submodule.subset_span ⟨x, hx, rfl⟩

private theorem mul_diff_mem {x A : Mat k n} (hx : x ∈ N) (hA : A ∈ differences N) :
    x * A ∈ differences N := by
  induction hA using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨y, hy, rfl⟩ := hB
    rw [Matrix.mul_sub, Matrix.mul_one, ← sub_sub_sub_cancel_right (x * y) x 1]
    exact (differences N).sub_mem (diff_mem N (N.mul_mem hx hy)) (diff_mem N hx)
  | zero => rw [Matrix.mul_zero]; exact (differences N).zero_mem
  | add B C _ _ hb hc =>
    rw [Matrix.mul_add]
    exact (differences N).add_mem hb hc
  | smul c B _ hb =>
    rw [Matrix.mul_smul]
    exact (differences N).smul_mem c hb

private theorem mul_closed (A : Mat k n) (hA : A ∈ differences N)
    (B : Mat k n) (hB : B ∈ differences N) : A * B ∈ differences N := by
  induction hA using Submodule.span_induction with
  | mem C hC =>
    obtain ⟨x, hx, rfl⟩ := hC
    rw [Matrix.sub_mul, Matrix.one_mul]
    exact (differences N).sub_mem (mul_diff_mem N hx hB) hB
  | zero => rw [Matrix.zero_mul]; exact (differences N).zero_mem
  | add C E _ _ hc he =>
    rw [Matrix.add_mul]
    exact (differences N).add_mem hc he
  | smul c C _ hc =>
    rw [Matrix.smul_mul]
    exact (differences N).smul_mem c hc

private theorem diff_trace (hu : ∀ x ∈ N, IsNilpotent (x - 1))
    (A : Mat k n) (hA : A ∈ differences N) : A.trace = 0 := by
  induction hA using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨x, hx, rfl⟩ := hB
    exact (Matrix.isNilpotent_trace_of_isNilpotent (hu x hx)).eq_zero
  | zero => exact Matrix.trace_zero _ _
  | add B C _ _ hb hc => rw [Matrix.trace_add, hb, hc, add_zero]
  | smul c B _ hb => rw [Matrix.trace_smul, hb, smul_zero]

private def fixed : Submodule k (Vec k n) := by
  refine closedSubspace k {v | ∀ x ∈ N, Matrix.mulVec x v = v} ?_ ?_ ?_
  · intro x _; exact Matrix.mulVec_zero x
  · intro v w hv hw x hx
    rw [Matrix.mulVec_add, hv x hx, hw x hx]
  · intro c v hv x hx
    rw [Matrix.mulVec_smul, hv x hx]

private def preserves (U : Submodule k (Vec k n)) : Prop :=
  ∀ x ∈ N, ∀ v ∈ U, Matrix.mulVec x v ∈ U

private theorem fixed_by_nil {A : Mat k n} {v : Vec k n}
    (hn : IsNilpotent A) (hv : A.mulVec v = v) : v = 0 := by
  have hp : ∀ j : ℕ, (A ^ j).mulVec v = v := by
    intro j
    induction j with
    | zero => rw [pow_zero, Matrix.one_mulVec]
    | succ j hj => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, hj]
  obtain ⟨j, hj⟩ := hn
  exact ((hp j).symm.trans (by rw [hj, Matrix.zero_mulVec]))

private theorem diff_apply_mem {U : Submodule k (Vec k n)} (hU : preserves N U)
    {v : Vec k n} (hv : v ∈ U) {A : Mat k n} (hA : A ∈ differences N) :
    A.mulVec v ∈ U := by
  induction hA using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨x, hx, rfl⟩ := hB
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact U.sub_mem (hU x hx v hv) hv
  | zero => rw [Matrix.zero_mulVec]; exact U.zero_mem
  | add B C _ _ hb hc => rw [Matrix.add_mulVec]; exact U.add_mem hb hc
  | smul c B _ hb => rw [Matrix.smul_mulVec]; exact U.smul_mem c hb

-- On a minimal nonzero invariant space the differences annihilate every vector.
private theorem fixed_exists [CharZero k] (hu : ∀ x ∈ N, IsNilpotent (x - 1))
    {W : Submodule k (Vec k n)} (hW : preserves N W) (hw : W ≠ ⊥) :
    ∃ v ∈ W, v ≠ 0 ∧ v ∈ fixed N := by
  let S := {U : Submodule k (Vec k n) | U ≤ W ∧ U ≠ ⊥ ∧ preserves N U}
  have hS : S.Nonempty := ⟨W, le_rfl, hw, hW⟩
  obtain ⟨U, ⟨hUW, hu0, hU⟩, hmin⟩ := wellFounded_lt.has_min S hS
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu0
  let L : Mat k n →ₗ[k] Vec k n := (Matrix.mulVecBilin k k).flip v
  let V := (differences N).map L
  have hVU : V ≤ U := by
    rintro _ ⟨A, hA, rfl⟩
    exact diff_apply_mem N hU hv hA
  have hV : preserves N V := by
    rintro x hx _ ⟨A, hA, rfl⟩
    exact ⟨x * A, mul_diff_mem N hx hA, (Matrix.mulVec_mulVec v x A).symm⟩
  have hlt : V < U := by
    apply lt_of_le_not_ge hVU
    intro hle
    obtain ⟨A, hA, hAv⟩ := hle hv
    have hn := nil_of_trace _ (mul_closed N) (diff_trace N hu) A hA
    exact hv0 (fixed_by_nil hn hAv)
  have hz : V = ⊥ := by
    by_contra hn
    exact hmin V ⟨hVU.trans hUW, hn, hV⟩ hlt
  refine ⟨v, hUW hv, hv0, ?_⟩
  intro x hx
  have hxd : (x - 1).mulVec v ∈ V := ⟨x - 1, diff_mem N hx, rfl⟩
  rwa [hz, Submodule.mem_bot, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hxd

variable {H : Type} [Group H] (r : H →* Mat k n)

private theorem fixed_stable
    (hN : ∀ x ∈ N, ∀ h : H, r h * x * r (h⁻¹) ∈ N) : Stable r (fixed N) := by
  intro h v hv x hx
  have hconj := hN x hx h⁻¹
  rw [inv_inv] at hconj
  calc
    x.mulVec ((r h).mulVec v) =
        (r h).mulVec ((r (h⁻¹) * x * r h).mulVec v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul]
    _ = (r h).mulVec v := by rw [hv _ hconj]

open MvPolynomial in
private theorem preserves_of_poly
    (hc : ∀ x ∈ N, ∀ p : MvPolynomial (Fin n × Fin n) k,
      (∀ h : H, eval (fun i => r h i.1 i.2) p = 0) →
        eval (fun i => x i.1 i.2) p = 0)
    {U W : Submodule k (Vec k n)} (hcmp : IsCompl U W) (hW : Stable r W) :
    preserves N W := by
  intro x hx v hv
  apply (Submodule.projection_apply_eq_zero_iff hcmp).mp
  funext j
  let f := U.projection W hcmp
  let P := LinearMap.toMatrix' f
  let p : MvPolynomial (Fin n × Fin n) k :=
    ∑ i, C (P j i) * ∑ l, X (i, l) * C (v l)
  have heval (A : Mat k n) :
      eval (fun i => A i.1 i.2) p = f (A.mulVec v) j := by
    rw [← LinearMap.toMatrix'_mulVec]
    simp only [p, P, eval_sum, map_mul, eval_C, eval_X, Matrix.mulVec, dotProduct]
  change f (x.mulVec v) j = 0
  rw [← heval]
  apply hc x hx p
  intro g
  rw [heval]
  exact congrFun ((Submodule.projection_apply_eq_zero_iff hcmp).mpr (hW g v hv)) j

end SSRed

open SSRed in
theorem red_of_ss {k H : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group H] {n : ℕ}
    (r : H →* Mat k n) (hs : SS r) : Red r := by
  intro N hN hn x hx
  obtain ⟨W, hW, hcmp⟩ := hs _ (fixed_stable N r hn)
  have hw : W = ⊥ := by
    by_contra hw
    have hp := preserves_of_poly N r (fun y hy => (hN y hy).2.2) hcmp hW
    have hu : ∀ y ∈ N, IsNilpotent (y - 1) :=
      fun y hy => ⟨n, (hN y hy).2.1⟩
    obtain ⟨v, hv, hv0, hvf⟩ := fixed_exists N hu hp hw
    exact hv0 (Submodule.disjoint_def.mp hcmp.disjoint v hvf hv)
  have hf : fixed N = ⊤ := by simpa only [hw, sup_bot_eq] using hcmp.sup_eq_top
  apply Matrix.mulVec_injective
  funext v
  have hv : v ∈ fixed N := by rw [hf]; exact Submodule.mem_top
  rw [Matrix.one_mulVec]
  exact hv x hx

end UPEC
