import Mathlib

theorem Conjectures.LanglandsBridges.AdelicIwasawaCuspidalSlice : (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)]
      (K N M : ∀ i, Subgroup (G i)) (U : Set I),
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      let level := fun a : A => (∀ i ∈ U, a i ∈ K i) ∧ ∀ i ∉ U, a i = 1
      let pure := fun (P : ∀ i, Subgroup (G i)) (a : A) => ∀ i, a i ∈ P i
      (∀ i ∈ U, ∀ g : G i, ∃ n ∈ N i, ∃ m ∈ M i, ∃ k ∈ K i, g = n*m*k) →
      ∀ f : A → ℂ, f ≠ 0 →
        (∀ n, pure N n → ∀ x, f (n*x) = f x) →
        (∀ k, level k → ∀ x, f (x*k) = f x) →
        ∃ b m : A, (∀ i ∈ U, b i = 1) ∧ pure M m ∧
          (∀ i ∉ U, m i = 1) ∧ {i | m i ≠ 1}.Finite ∧ f (m*b) ≠ 0 ∧
          ∀ a k : A, pure M a → pure M k → level k → f (a*k*b) = f (a*b)) := by
  classical
  intro I G _ K N M U A level pure h f hf hn hk
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  have hx' : f x ≠ 0 := hx
  have split (i : I) : ∃ n m b k : G i, x i = n * (m*b) * k ∧
      n ∈ N i ∧ m ∈ M i ∧ k ∈ K i ∧ (i ∈ U → b = 1) ∧
      (i ∉ U → m = 1 ∧ k = 1) ∧ (x i ∈ K i → n = 1 ∧ m = 1 ∧ b ∈ K i) := by
    by_cases hi : i ∈ U
    · by_cases hi' : x i ∈ K i
      · exact ⟨1,1,1,x i, by simp [hi,hi']⟩
      obtain ⟨n,hn',m,hm',k,hk',he⟩ := h i hi (x i)
      exact ⟨n,m,1,k,by simp [hn', hm', hk', hi, hi', ← he]⟩
    exact ⟨1,1,x i,1, by simp [hi]⟩
  choose n m b k hs using split
  have hv : ∀ᶠ i in Filter.cofinite, x i ∈ K i := x.2
  have hv' : ∀ᶠ i in Filter.cofinite, n i = 1 ∧ m i = 1 ∧ b i ∈ K i :=
    hv.mono fun i hi => (hs i).2.2.2.2.2.2 hi
  let n' : A := ⟨n, hv'.mono fun i hi => hi.1.symm ▸ (K i).one_mem⟩
  let m' : A := ⟨m, hv'.mono fun i hi => hi.2.1.symm ▸ (K i).one_mem⟩
  let b' : A := ⟨b, hv'.mono fun i hi => hi.2.2⟩
  let k' : A := ⟨k, Filter.Eventually.of_forall fun i => (hs i).2.2.2.1⟩
  have he : x = n' * (m' * b') * k' := by
    ext i
    exact (hs i).1
  have hlev : level k' := ⟨fun i _ => (hs i).2.2.2.1, fun i hi => ((hs i).2.2.2.2.2.1 hi).2⟩
  have hbu : ∀ i ∈ U, b' i = 1 := fun i hi => (hs i).2.2.2.2.1 hi
  refine ⟨b',m',hbu,fun i => (hs i).2.2.1,fun i hi => ((hs i).2.2.2.2.2.1 hi).1,?_,?_,?_⟩
  · exact (Filter.eventually_cofinite.mp (hv'.mono fun i hi => hi.2.1))
  · rw [he, hk k' hlev, hn n' (fun i => (hs i).2.1)] at hx'
    exact hx'
  · intro a c _ _ hc
    have he' : c * b' = b' * c := by
      ext i
      change c i * b' i = b' i * c i
      by_cases hi : i ∈ U
      · rw [hbu i hi, one_mul, mul_one]
      rw [hc.2 i hi, one_mul, mul_one]
    rw [mul_assoc, he', ← mul_assoc, hk c hc]


