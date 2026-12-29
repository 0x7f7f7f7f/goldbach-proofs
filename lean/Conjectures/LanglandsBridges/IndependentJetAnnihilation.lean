import Mathlib

theorem Conjectures.LanglandsBridges.IndependentJetAnnihilation : (by
  classical
  exact
    ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (A : Type*)
      (N : Submodule K V) (D : A → ℕ → Module.End K V) (f : ℕ → V),
      (∀ a i v, v ∈ N → D a i v ∈ N) →
      (∀ a b i, Commute (D a 0) (D b i)) →
      (∀ a n, (∑ i ∈ Finset.range (n + 1), D a i (f (n - i))) ∈ N) →
      ∀ (n : ℕ) (w : List A), n < w.length →
        let P := (w.map (fun a => D a 0)).prod
        P (f n) ∈ N ∧
        ∀ c : ℕ → K, P (∑ i ∈ Finset.range (n + 1), c i • f (n - i)) ∈ N) := by
  classical
  intro K V _ _ _ A N D f hd hc hs
  let P (w : List A) := (w.map (fun a => D a 0)).prod
  have hstable (w : List A) (x : V) (hx : x ∈ N) : P w x ∈ N := by
    induction w with
    | nil => exact hx
    | cons a w ih =>
      simp only [P, List.map_cons, List.prod_cons, Module.End.mul_apply]
      exact hd a 0 _ ih
  have hcomm (w : List A) (a : A) (i : ℕ) : Commute (P w) (D a i) := by
    induction w with
    | nil => exact Commute.one_left _
    | cons b w ih =>
      simp only [P, List.map_cons, List.prod_cons]
      exact (hc b a i).mul_left ih
  have hmain (w : List A) (n : ℕ) (hn : n < w.length) : P w (f n) ∈ N := by
    induction w generalizing n with
    | nil => simp at hn
    | cons a w ih =>
      simp only [List.length_cons] at hn
      simp only [P, List.map_cons, List.prod_cons]
      rw [show D a 0 * P w = P w * D a 0 from (hcomm w a 0).eq.symm, Module.End.mul_apply]
      have hm := hstable w _ (hs a n)
      rw [Finset.sum_range_succ', Nat.sub_zero, map_add, map_sum] at hm
      have hu : (∑ i ∈ Finset.range n, P w (D a (i+1) (f (n-(i+1))))) ∈ N := by
        apply N.sum_mem
        intro i hi
        rw [← Module.End.mul_apply, (hcomm w a (i+1)).eq, Module.End.mul_apply]
        exact hd _ _ _ (ih _ (by have := Finset.mem_range.mp hi; omega))
      simpa using N.sub_mem hm hu
  intro n w hn
  refine ⟨hmain w n hn, fun c => ?_⟩
  change P w _ ∈ N
  rw [map_sum]
  apply N.sum_mem
  intro i hi
  rw [map_smul]
  exact N.smul_mem _ (hmain w _ (by omega))
