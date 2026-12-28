import Mathlib

noncomputable section
open Finset MeasureTheory Set Filter Topology
open scoped Classical
namespace SplitLat

private theorem adapted {O M : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [AddCommGroup M] [Module O M] [Module.Finite O M] [Module.Free O M]
    {d : ℕ} (Q : Fin d → M →ₗ[O] M) (hs : ∀ x, ∑ i, Q i x = x)
    (hp : ∀ x i j, Q i (Q j x) = if i = j then Q i x else 0) :
    ∃ n : ℕ, ∃ e : Module.Basis (Fin n) O M, ∀ i, ∃ k, Q k (e i) = e i := by
  let S := fun k => (Q k).range
  let F : (∀ i, S i) →ₗ[O] M :=
    { toFun := fun x => ∑ i, (x i).val
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum] }
  have hf (x : ∀ i, S i) (k) : Q k (F x) = (x k).val := by
    change Q k (∑ i, (x i).val) = _
    rw [map_sum, sum_eq_single k]
    · obtain ⟨t, ht⟩ := (x k).property
      rw [← ht, hp, ite_eq_left rfl]
    · intro j _ hj
      obtain ⟨t, ht⟩ := (x j).property
      rw [← ht, hp, ite_eq_right (Ne.symm hj)]
    · simp
  have bij : Function.Bijective F := by
    constructor
    · intro x y e
      funext i
      exact Subtype.ext (by rw [← hf x, ← hf y, e])
    · exact fun m => ⟨fun i => ⟨Q i m,m,rfl⟩, hs m⟩
  let e := LinearEquiv.ofBijective F bij
  let B := fun i => Submodule.basisOfPid (Module.finBasis O M) (S i)
  let u := fun i => (B i).2
  let E := (Pi.basis u).map e
  have he (z : Σ i, Fin (B i).1) : Q z.1 (E z) = E z := by
    unfold E
    rw [Module.Basis.map_apply, Pi.basis_apply]
    change Q z.1 (F _) = F _
    rw [hf,Pi.single_eq_same]
    change _ = ∑ i, ((Pi.single z.1 (u z.1 z.2) : ∀ i, S i) i).val
    rw [sum_eq_single z.1]
    · rw [Pi.single_eq_same]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi]
      rfl
    · simp
  refine ⟨_, E.reindex (Fintype.equivFin _), fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact ⟨_, he _⟩

theorem adapted_sub {O A : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [AddCommGroup A] [Module O A] {d : ℕ}
    (Λ : Submodule O A) [Module.Finite O Λ] [Module.Free O Λ]
    (P : Fin d → A →ₗ[O] A) (hp : ∀ k, ∀ x ∈ Λ, P k x ∈ Λ)
    (hs : ∀ x ∈ Λ, ∑ k, P k x = x)
    (hd : ∀ x ∈ Λ, ∀ i j, P i (P j x) = if i=j then P i x else 0) :
    ∃ n : ℕ, ∃ e : Module.Basis (Fin n) O Λ, ∀ i, ∃ k, P k (e i).val = (e i).val := by
  let Q := fun i => (P i).restrict (p := Λ) (q := Λ) (hp i · ·)
  have a (x : Λ) : ∑ i, Q i x = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hs _ x.property
  have b (x : Λ) (i j) : Q i (Q j x) = if i=j then Q i x else 0 := by
    apply Subtype.ext
    rw [apply_ite Subtype.val]
    exact hd _ x.property i j
  obtain ⟨n,e,h⟩ := adapted Q a b
  refine ⟨n,e, fun i => ?_⟩
  obtain ⟨k,hk⟩ := h i
  exact ⟨k, congrArg Subtype.val hk⟩

end SplitLat
