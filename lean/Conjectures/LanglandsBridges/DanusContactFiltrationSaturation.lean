import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option maxHeartbeats 1400000 in

theorem Conjectures.LanglandsBridges.DanusContactFiltrationSaturation : (by
  classical
  exact
    ∀ (k : Type) [Field k] (n : ℕ)
      (V W : ℕ → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
      [∀ i, FiniteDimensional k (V i)] [∀ i, AddCommGroup (W i)]
      [∀ i, Module k (W i)] [∀ i, FiniteDimensional k (W i)]
      (a : ∀ i, V i →ₗ[k] V (i+1)) (b : ∀ i, V (i+1) →ₗ[k] W i)
      (δ : ∀ i, W i →ₗ[k] V i),
      (∀ i < n, Function.Exact (a i) (b i) ∧ Function.Exact (b i) (δ i)) →
      Module.finrank k (V n) = Module.finrank k (V 0) +
        ∑ i ∈ Finset.range n, Module.finrank k (W i) →
      ∀ i < n, δ i = 0 ∧ Function.Injective (a i) ∧
        ∃ s : W i →ₗ[k] V (i+1), (b i).comp s = LinearMap.id) := by
  classical
  intro k _ n V W _ _ _ _ _ _ a b δ h hdim
  let d := fun i => Module.finrank k (LinearMap.ker (a i)) +
    Module.finrank k (LinearMap.range (δ i))
  have ht (j : ℕ) (hj : j ≤ n) :
      Module.finrank k (V j) + ∑ i ∈ Finset.range j, d i =
      Module.finrank k (V 0) + ∑ i ∈ Finset.range j, Module.finrank k (W i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < n := hj
      specialize ih (Nat.le_of_lt hj')
      have h₁ := (a j).finrank_range_add_finrank_ker
      have h₂ := (b j).finrank_range_add_finrank_ker
      have h₃ := (δ j).finrank_range_add_finrank_ker
      rw [(h j hj').1.linearMap_ker_eq] at h₂
      rw [(h j hj').2.linearMap_ker_eq] at h₃
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      dsimp only [d] at ih ⊢
      omega
  have hzero : ∑ i ∈ Finset.range n, d i = 0 := by
    have hm := ht n le_rfl
    omega
  intro i hi
  have hz : d i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (d j))).mp hzero i
      (Finset.mem_range.mpr hi)
  dsimp only [d] at hz
  have hδ : δ i = 0 := by
    apply LinearMap.range_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    omega
  have ha : Function.Injective (a i) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    omega
  refine ⟨hδ, ha, (b i).exists_rightInverse_of_surjective ?_⟩
  rw [← (h i hi).2.linearMap_ker_eq]
  exact LinearMap.ker_eq_top.mpr hδ
