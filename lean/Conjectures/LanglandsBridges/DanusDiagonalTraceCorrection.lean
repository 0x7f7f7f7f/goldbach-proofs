import Mathlib

set_option maxHeartbeats 950000 in
theorem Conjectures.LanglandsBridges.DanusDiagonalTraceCorrection : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (A : Module.End k V) (c : k),
      c ≠ 0 →
      (∀ j : ℕ, LinearMap.trace k V ((A - c • 1)^(j+1)) = 0) →
      IsNilpotent (A - c • 1) ∧ IsUnit A) := by
  classical
  intro k V _ _ _ _ _ _ A c hc ht
  let T := A - c • 1
  let C (n : ℕ) := Submodule.span k (Set.range (fun j : ℕ => T^(n+j)))
  have hex : ∃ d : ℕ, ∃ n : ℕ, 0 < n ∧ Module.finrank k (C n) = d :=
    ⟨_,1,by decide,rfl⟩
  obtain ⟨n,hn,he⟩ := Nat.find_spec hex
  have le : C (n+n) ≤ C n := by
    unfold C
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨n+j,by simp only [Nat.add_assoc]⟩
  have eq : C (n+n) = C n := by
    by_contra h
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le h)
    rw [he] at lt
    exact Nat.find_min hex lt ⟨n+n,by omega,rfl⟩
  have factor (x : Module.End k V) (hx : x ∈ C (n+n)) :
      ∃ P ∈ C n, P * T^n = x := by
    unfold C at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      refine ⟨T^(n+j),Submodule.subset_span ⟨j,rfl⟩,?_⟩
      rw [← pow_add,show n+j+n = n+n+j by omega]
    | zero => exact ⟨0,(C n).zero_mem,zero_mul _⟩
    | add x y _ _ hx hy =>
      obtain ⟨p,hp,rfl⟩ := hx
      obtain ⟨q,hq,rfl⟩ := hy
      exact ⟨p+q,(C n).add_mem hp hq,add_mul _ _ _⟩
    | smul a x _ hx =>
      obtain ⟨p,hp,rfl⟩ := hx
      exact ⟨a • p,(C n).smul_mem a hp,smul_mul_assoc _ _ _⟩
  have hTn : T^n ∈ C (n+n) := by
    rw [eq]
    exact Submodule.subset_span ⟨0,rfl⟩
  obtain ⟨P,hP,hPT⟩ := factor _ hTn
  have proj (x : Module.End k V) (hx : x ∈ C n) : P * x = x := by
    unfold C at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      dsimp only
      rw [pow_add,← mul_assoc,hPT]
    | zero => exact mul_zero _
    | add x y _ _ hx hy => rw [mul_add,hx,hy]
    | smul a x _ hx => rw [mul_smul_comm,hx]
  have hk : C n ≤ LinearMap.ker (LinearMap.trace k V) := by
    unfold C
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    dsimp only
    rw [show n+j = n+j-1+1 by omega]
    exact ht _
  have hid : IsIdempotentElem P := proj P hP
  have hz : P = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid (hk hP)
  rw [hz,zero_mul] at hPT
  have nil : IsNilpotent T := ⟨n,hPT.symm⟩
  have hu : IsUnit (c • (1 : Module.End k V)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr hc).map _
  have com : Commute T (c • 1) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (Algebra.commutes c T).symm
  exact ⟨nil, by simpa [T] using nil.isUnit_add_right_of_commute hu com⟩
