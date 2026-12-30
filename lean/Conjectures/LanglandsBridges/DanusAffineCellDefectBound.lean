import Mathlib

set_option maxHeartbeats 1800000 in
theorem Conjectures.LanglandsBridges.DanusAffineCellDefectBound : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] (m b : ℕ)
      (H : ℕ → Type) [∀ j, AddCommGroup (H j)] [∀ j, Module k (H j)]
      [∀ j, FiniteDimensional k (H j)]
      (A : Fin m → Type) [∀ j, AddCommGroup (A j)] [∀ j, Module k (A j)]
      [∀ j, FiniteDimensional k (A j)]
      (f : ∀ j : Fin m, A j →ₗ[k] H (j.val+1))
      (g : ∀ j : Fin m, H (j.val+1) →ₗ[k] H j.val) (w r : I → ℕ),
      Subsingleton (H 0) →
      (∀ j, Function.Exact (f j) (g j)) →
      (∀ j, Module.finrank k (A j) ≤ b) →
      m*b + ∑ i, w i * r i = Module.finrank k (H m) →
      (∀ i, 0 < r i) →
      (∀ i, w i = 0) ∧ (∀ j ≤ m, Module.finrank k (H j) = j*b) ∧
      (∀ j, Function.Injective (f j) ∧ Function.Surjective (g j))) := by
  classical
  intro k I _ _ m b H _ _ _ A _ _ _ f g w r h0 he hb total hr
  have rank (j : Fin m) : Module.finrank k (H (j.val+1)) =
      Module.finrank k (g j).range + Module.finrank k (f j).range := by
    rw [← (he j).linearMap_ker_eq]
    exact (g j).finrank_range_add_finrank_ker.symm
  have step (i : ℕ) (hi : i < m) : Module.finrank k (H (i+1)) ≤ Module.finrank k (H i) + b :=
    (rank ⟨i,hi⟩).trans_le (Nat.add_le_add (g ⟨i,hi⟩).range.finrank_le
      ((f ⟨i,hi⟩).finrank_range_le.trans (hb _)))
  have up (j : ℕ) (hj : j ≤ m) : Module.finrank k (H j) ≤ j*b := by
    induction j with
    | zero => rw [Module.finrank_zero_iff.mpr h0]; omega
    | succ j ih =>
      rw [Nat.succ_mul]
      exact (step j hj).trans (Nat.add_le_add_right (ih (by omega)) _)
  have last := up m le_rfl
  have allj (j : ℕ) (hj : j ≤ m) : Module.finrank k (H j) = j*b := by
    refine Nat.decreasingInduction (motive := fun i _ => Module.finrank k (H i) = i*b)
      ?_ (by omega) hj
    intro i hi ih
    have := step i hi
    rw [Nat.add_mul,Nat.one_mul] at ih
    have := up i hi.le
    omega
  refine ⟨?_,allj,?_⟩
  · intro i
    have zero : (∑ i, w i * r i) = 0 := by omega
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero i (Finset.mem_univ i)
    exact (Nat.mul_eq_zero.mp h).resolve_right (hr i).ne'
  intro j
  have h := rank j
  rw [allj _ j.isLt, Nat.succ_mul] at h
  have lower := (g j).range.finrank_le
  rw [allj _ j.isLt.le] at lower
  have hf := (f j).finrank_range_le
  have hh := hb j
  have hk := (f j).finrank_range_add_finrank_ker
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    omega
  · apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [allj _ j.isLt.le]
    omega
