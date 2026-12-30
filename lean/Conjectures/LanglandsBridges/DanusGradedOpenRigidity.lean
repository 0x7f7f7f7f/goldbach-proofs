import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusGradedOpenRigidity : (by
  classical
  exact
    ∀ (R V W : Type) [CommRing R] [AddCommGroup V] [Module R V]
      [AddCommGroup W] [Module R W] (n : ℕ)
      (D : Fin n → V →ₗ[R] W) (A : Fin n → Fin n → V →ₗ[R] W)
      (b : V →ₗ[R] W),
      (∃ q : W →ₗ[R] V, q.comp b = LinearMap.id) →
      (∀ i, ∃ p : W →ₗ[R] V, p.comp (D i) = LinearMap.id) →
      ∃ s : ((Fin n → W) × W) →ₗ[R] ((Fin n → V) × V),
        ∀ (x : Fin n → V) (z : V),
          s ((fun i => D i (x i) + ∑ j ∈ Finset.univ.filter (fun j => j < i), A i j (x j)), b z)
             = (x,z)) := by
  classical
  intro R V W _ _ _ _ _ n D A b hq hp
  obtain ⟨q,hq⟩ := hq
  choose p hp using hp
  let T := fun (x : Fin n → V) (i : Fin n) => D i (x i) +
    ∑ j ∈ univ.filter (fun j => j < i), A i j (x j)
  have aux (i : Fin n) : ∃ f : (Fin n → W) →ₗ[R] V, ∀ x, f (T x) = x i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have all (j : Fin n) : ∃ f : (Fin n → W) →ₗ[R] V, j < i → ∀ x, f (T x) = x j := by
        by_cases h : j < i
        · obtain ⟨f,hf⟩ := ih j h
          exact ⟨f,fun _ => hf⟩
        · exact ⟨0,fun z => (h z).elim⟩
      choose f hf using all
      refine ⟨(p i).comp (LinearMap.proj i -
        ∑ j ∈ univ.filter (fun j => j < i), (A i j).comp (f j)),?_⟩
      intro x
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.proj_apply,LinearMap.sum_apply]
      have z : (∑ j ∈ univ.filter (fun j => j < i), ((A i j).comp (f j)) (T x)) =
          ∑ j ∈ univ.filter (fun j => j < i), A i j (x j) := by
        apply sum_congr rfl
        intro j hj
        rw [LinearMap.comp_apply,hf j (mem_filter.mp hj).2]
      rw [z]
      dsimp [T]
      rw [add_sub_cancel_right]
      exact DFunLike.congr_fun (hp i) (x i)
  choose f hf using aux
  refine ⟨(LinearMap.pi f).prodMap q,fun x z => Prod.ext ?_ ?_⟩
  · exact funext (fun i => hf i x)
  · exact DFunLike.congr_fun hq z
