import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

open TensorProduct Finset

private theorem descendSpan {K E V : Type} [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V]
    (hf : ∀ x : E, (∀ σ : E ≃ₐ[K] E, σ x = x) → ∃ a : K, algebraMap K E a = x)
    (W : Submodule E (E ⊗[K] V))
    (hw : ∀ (σ : E ≃ₐ[K] E) (w : E ⊗[K] V), w ∈ W →
      TensorProduct.map σ.toLinearMap (LinearMap.id : V →ₗ[K] V) w ∈ W)
    (ι : Type) (v : ι → V) (s : Finset ι) (a : ι → E)
    (h : ∑ i ∈ s, a i ⊗ₜ[K] v i ∈ W) :
    ∑ i ∈ s, a i ⊗ₜ[K] v i ∈
      ((W.restrictScalars K).comap (TensorProduct.mk K E V 1)).baseChange E := by
  classical
  let U := (W.restrictScalars K).comap (TensorProduct.mk K E V 1)
  have le : U.baseChange E ≤ W := Submodule.baseChange_le_iff_le_comap.mpr le_rfl
  change _ ∈ U.baseChange E
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    let F := fun b : ι → E => ∑ i ∈ s, b i ⊗ₜ[K] v i
    have drop (b : ι → E) (j : ι) (hj : j ∈ s) (hz : b j = 0) (hb : F b ∈ W) :
        F b ∈ U.baseChange E := by
      have eq : F b = ∑ i ∈ s.erase j, b i ⊗ₜ[K] v i := by
        unfold F
        rw [← add_sum_erase _ _ hj, hz, zero_tmul, zero_add]
      rw [eq] at hb ⊢
      exact ih _ (erase_ssubset hj) b hb
    rcases s.eq_empty_or_nonempty with es|⟨j,hj⟩
    · simp [es]
    by_cases hj0 : a j = 0
    · exact drop a j hj hj0 h
    let b := fun i => (a j)⁻¹ * a i
    have hb : F b ∈ W := by
      simpa only [F, b, Finset.smul_sum, smul_tmul', smul_eq_mul] using W.smul_mem (a j)⁻¹ h
    have bj : b j = 1 := inv_mul_cancel₀ hj0
    suffices hp : F b ∈ U.baseChange E by
      simpa only [F, b, Finset.smul_sum, smul_tmul', smul_eq_mul, mul_inv_cancel_left₀ hj0]
        using (U.baseChange E).smul_mem (a j) hp
    by_cases fix : ∀ i ∈ s, ∀ σ : E ≃ₐ[K] E, σ (b i) = b i
    · have lift : ∀ i ∈ s, ∃ k : K, algebraMap K E k = b i := fun i hi => hf _ (fix i hi)
      choose! k hk using lift
      have eq : F b = (1 : E) ⊗ₜ[K] (∑ i ∈ s, k i • v i) := by
        rw [tmul_sum]
        exact sum_congr rfl fun i hi => by
          rw [← smul_tmul, Algebra.smul_def, mul_one, hk i hi]
      rw [eq] at hb ⊢
      exact Submodule.tmul_mem_baseChange_of_mem 1 (show (∑ i ∈ s, k i • v i) ∈ U from hb)
    push Not at fix
    obtain ⟨i,hi,σ,hs⟩ := fix
    let c := fun k => σ (b k) - b k
    have hc : F c ∈ W := by
      simpa only [F, c, sub_tmul, sum_sub_distrib, map_sum, TensorProduct.map_tmul,
        AlgEquiv.toLinearMap_apply, LinearMap.id_apply] using W.sub_mem (hw σ _ hb) hb
    have hc' := drop c j hj (by simp [c,bj]) hc
    have ci : c i ≠ 0 := sub_ne_zero.mpr hs
    let r := b i / c i
    let d := fun k => b k - r * c k
    have eq : F d = F b - r • F c := by
      simp only [F,d,sub_tmul,sum_sub_distrib,Finset.smul_sum,smul_tmul',smul_eq_mul]
    have hd := drop d i hi (sub_eq_zero.mpr (div_mul_cancel₀ _ ci).symm)
      (eq.symm ▸ W.sub_mem hb (W.smul_mem r (le hc')))
    rw [eq] at hd
    simpa only [sub_add_cancel] using
      (U.baseChange E).add_mem hd ((U.baseChange E).smul_mem r hc')

theorem Conjectures.Liuxiv.Oai159InvariantSubspaceDescent : (∀ (K E V : Type) [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V],
  (∀ x : E, (∀ σ : E ≃ₐ[K] E, σ x = x) → ∃ a : K, algebraMap K E a = x) →
  ∀ W : Submodule E (TensorProduct K E V),
    (∀ (σ : E ≃ₐ[K] E) (w : TensorProduct K E V), w ∈ W →
      TensorProduct.map σ.toLinearMap (LinearMap.id : V →ₗ[K] V) w ∈ W) →
    let U := (W.restrictScalars K).comap (TensorProduct.mk K E V 1)
    ∃ e : TensorProduct K E U ≃ₗ[E] W, ∀ (a : E) (v : U),
      (e (TensorProduct.tmul K a v) : TensorProduct K E V) =
        TensorProduct.tmul K a (v : V)) := by
  intro K E V _ _ _ _ _ hf W hw U
  have eq : U.baseChange E = W := by
    refine le_antisymm (Submodule.baseChange_le_iff_le_comap.mpr le_rfl) ?_
    intro x hx
    obtain ⟨s,rfl⟩ := TensorProduct.exists_finset x
    exact descendSpan hf W hw (E × V) Prod.snd s Prod.fst hx
  exact ⟨(Submodule.toBaseChange.toLinearEquiv E U).trans (LinearEquiv.ofEq _ _ eq),
    fun _ _ => rfl⟩
