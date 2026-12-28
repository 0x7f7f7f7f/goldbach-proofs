import Mathlib

theorem Conjectures.Liuxiv.Oai159LocallyFiniteContraction : (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (d H S : Module.End K V),
  d * d = 0 → d * H + H * d = 1 - S →
  (∀ x : V, S x = x → x = 0) →
  (∀ x : V, ∃ W : Submodule K V, FiniteDimensional K W ∧ x ∈ W ∧
    ∀ y ∈ W, S y ∈ W) →
  ∃ h : Module.End K V, d * h + h * d = 1 ∧
    ∀ s : Finset V, ∃ p : Polynomial K,
      ∀ x ∈ s, h x = (Polynomial.aeval S p) (H x)) := by
  classical
  intro K V _ _ _ d H S hdd hd hf hloc
  let T : Module.End K V := 1 - S
  have hi : Function.Injective T := by
    intro x y h
    apply sub_eq_zero.mp
    apply hf
    have ht : T (x-y) = 0 := by rw [map_sub, h, sub_self]
    exact (sub_eq_zero.mp (show x - y - S (x-y) = 0 from ht)).symm
  let ev := Polynomial.aeval (R := K) S
  have hx : ∀ x : V, ∃ p : Polynomial K, T (ev p x) = x := by
    intro x
    obtain ⟨W, hW, hw, hs⟩ := hloc x
    let L : Polynomial K →ₗ[K] V :=
      { toFun := fun p => ev p x
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    let P := LinearMap.range L
    have hp : P ≤ W := by
      rintro _ ⟨p, rfl⟩
      exact Polynomial.aeval_apply_smul_mem_of_le_comap hw p S (fun {y} hy => hs y hy)
    letI : FiniteDimensional K P := Submodule.finiteDimensional_of_le hp
    have hmem : x ∈ P := ⟨1, by change ev 1 x = x; simp⟩
    have hst : ∀ y ∈ P, T y ∈ P := by
      rintro _ ⟨p, rfl⟩
      refine ⟨(1 - Polynomial.X) * p, ?_⟩
      change ev ((1 - Polynomial.X) * p) x = T (ev p x)
      rw [map_mul, map_sub, map_one, Polynomial.aeval_X]
      rfl
    have hj : Function.Injective (T.restrict hst) := by
      intro a b he
      exact Subtype.ext (hi (congrArg Subtype.val he))
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hj ⟨x,hmem⟩
    obtain ⟨p, hp⟩ := y.property
    refine ⟨p, ?_⟩
    change T (L p) = x
    rw [hp]
    exact congrArg Subtype.val hy
  have ht : Function.Surjective T := fun x => by
    obtain ⟨p,hp⟩ := hx x
    exact ⟨ev p x,hp⟩
  let e := LinearEquiv.ofBijective T ⟨hi,ht⟩
  have he (x : V) : T (e.symm x) = x := e.apply_symm_apply x
  have hdt : T * d = d * T := by
    change (1 - S) * d = d * (1 - S)
    rw [← hd, add_mul, mul_add, mul_assoc H d d, ← mul_assoc d d H, hdd,
      mul_zero, zero_mul, add_zero, zero_add, mul_assoc]
  refine ⟨e.symm.toLinearMap * H, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    apply hi
    change T (d (e.symm (H x)) + e.symm (H (d x))) = T x
    have hcomm (y : V) : T (d y) = d (T y) := DFunLike.congr_fun hdt y
    rw [map_add, hcomm, he, he]
    exact DFunLike.congr_fun hd x
  · intro s
    suffices ∃ p : Polynomial K, ∀ x ∈ s, T (ev p (H x)) = H x by
      obtain ⟨p,hp⟩ := this
      exact ⟨p,fun x h => hi ((he (H x)).trans (hp x h).symm)⟩
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert x s _ ih =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨q,hq⟩ := hx (H x)
      let t : Polynomial K := 1 - Polynomial.X
      have het : ev t = T := by simp [t, ev, T]
      refine ⟨p + q - p * (t * q), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [map_sub, map_add, map_mul, map_mul, het]
        change T (ev p (H y) + ev q (H y) - ev p (T (ev q (H y)))) = H y
        rw [hq, add_sub_cancel_left, hq]
      · rw [show p + q - p * (t * q) = q + p - q * (t * p) by ring,
          map_sub, map_add, map_mul, map_mul, het]
        change T (ev q (H y) + ev p (H y) - ev q (T (ev p (H y)))) = H y
        rw [hp y hy, add_sub_cancel_left, hp y hy]
