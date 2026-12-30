import Mathlib

theorem Conjectures.LanglandsBridges.DanusNestedWordLieClosure : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [LieRing V] [LieAlgebra k V] (v : I → V),
      let W := Submodule.span k (Set.range
        (fun w : I × List I => w.2.foldl (fun x i => ⁅x,v i⁆) (v w.1)))
      (∀ x ∈ W, ∀ y ∈ W, ⁅x,y⁆ ∈ W) ∧
        (∀ L : LieSubalgebra k V, (∀ i, v i ∈ L) → W ≤ L.toSubmodule)) := by
  intro k V I _ _ _ v W
  let word := fun (i : I) (l : List I) => l.foldl (fun x j => ⁅x,v j⁆) (v i)
  have snoc (i : I) (l : List I) (j : I) :
      word i (l ++ [j]) = ⁅word i l, v j⁆ := by
    unfold word
    rw [List.foldl_append]
    rfl
  have one (j : I) (x : V) (hx : x ∈ W) : ⁅v j, x⁆ ∈ W := by
    rw [← lie_skew]
    apply W.neg_mem
    unfold W at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨i,l⟩, rfl⟩ := hy
      apply Submodule.subset_span
      exact ⟨(i,l ++ [j]), snoc i l j⟩
    | zero => rw [zero_lie]; exact W.zero_mem
    | add x y _ _ hx hy => rw [add_lie]; exact W.add_mem hx hy
    | smul a x _ hx => rw [smul_lie]; exact W.smul_mem a hx
  have all (i : I) (l : List I) (x : V) (hx : x ∈ W) : ⁅word i l, x⁆ ∈ W := by
    induction l using List.reverseRecOn generalizing x with
    | nil => exact one i x hx
    | append_singleton _ _ ih =>
      rw [snoc, lie_lie]
      exact W.sub_mem (ih _ (one _ x hx)) (one _ _ (ih x hx))
  constructor
  · intro x hx y hy
    unfold W at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨i,l⟩, rfl⟩ := hz
      exact all i l y hy
    | zero => rw [zero_lie]; exact W.zero_mem
    | add x z _ _ hx hz => rw [add_lie]; exact W.add_mem hx hz
    | smul a x _ hx => rw [smul_lie]; exact W.smul_mem a hx
  · intro L hL
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,l⟩, rfl⟩
    change word i l ∈ L
    induction l using List.reverseRecOn with
    | nil => exact hL i
    | append_singleton _ _ ih =>
      rw [snoc]
      exact L.lie_mem ih (hL _)
