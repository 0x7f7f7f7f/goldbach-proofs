import Mathlib

set_option maxHeartbeats 900000 in
theorem Conjectures.LanglandsBridges.FixedLevelArithmeticProjectorTrace : (by
  classical
  exact
    ∀ (k R Ω Γ Y I U Rep : Type*) [Field k] [CharZero k] [CommRing R] [Algebra k R]
      (e : R) (cut : Ω → Ideal R) (s : Γ → R)
      (J : ℕ → Finset Γ) (c : ℕ → Γ → k),
      let M := Y →₀ k
      let p := fun d : ℕ => ∑ j ∈ J d, c d j • s j
      ∀ (A : R →ₐ[k] Module.End k M) (S : Γ → Module.End k M)
        (C : Submodule k M) [FiniteDimensional k ↥C]
        (T : I → Module.End k M) (val : I → k)
        (H : U → Module.End k M) (target : U → k)
        (proj : Rep → Module.End k M) (sat : Rep → U → k),
        let pt := fun y : Y => (Finsupp.single y (1 : k) : M)
        let P := fun d : ℕ => ∑ j ∈ J d, c d j • S j
        let tr := fun (F : Finset Y) (d : ℕ) =>
          ∑ j ∈ J d, c d j * ∑ y ∈ F, S j (pt y) y
        e * e = e →
        (∀ F : Finset Ω, ∃ N : ℕ, ∀ d, (N ≤ d → Nat.Prime d →
          ∀ i, (i ∈ F → p d - e ∈ cut i))) →
        (∃ F : Finset Ω, ∀ a : R, ((∀ i, (i ∈ F → a ∈ cut i)) → A a = 0)) →
        (∀ j, S j = A (s j)) → LinearMap.range (A e) = C →
        (∀ x, (x ∈ C → (∀ i, T i x = val i • x) ∧ ∀ u, H u x = target u • x)) →
        (∀ x, (x ∈ C → ((∀ r, proj r x = 0) → x = 0))) →
        (∀ r x, (x ∈ C → ∀ u, proj r (H u x) = sat r u • proj r x)) →
        (∃ (N : ℕ) (F : Finset Y), ∀ d, (N ≤ d → Nat.Prime d →
          P d = A e ∧ LinearMap.range (P d) = C ∧
          (∀ x i, T i (P d x) = val i • P d x) ∧
          (∀ G : Finset Y, (F ⊆ G → tr G d = (Module.finrank k ↥C : k))))) ∧
        let pos := ∃ y, Set.Infinite {d : ℕ | Nat.Prime d ∧ P d (pt y) y ≠ 0}
        (pos ↔ 0 < Module.finrank k ↥C) ∧
        (pos → ∃ (r : Rep) (x : M), x ∈ C ∧ proj r x ≠ 0 ∧ sat r = target ∧
          ∀ i, T i x = val i • x)) := by
  classical
  intro k R Ω Γ Y I U Rep _ _ _ _ e cut s J c M p A S C _ T val H target proj sat
    pt P tr idem approx finite act rng eig sep compat
  obtain ⟨blocks, factor⟩ := finite
  obtain ⟨N, hN⟩ := approx blocks
  have stable (d : ℕ) (hd : N ≤ d) (hp : Nat.Prime d) : P d = A e := by
    have hz := factor (p d - e) (hN d hd hp)
    rw [map_sub, sub_eq_zero] at hz
    rw [← hz]
    unfold p P
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [act, map_smul]
  have mem (x : M) : A e x ∈ C := by
    rw [← rng]
    exact ⟨x, rfl⟩
  let f : M →ₗ[k] ↥C := (A e).codRestrict C mem
  have fixes (x : ↥C) : f (x : M) = x := by
    apply Subtype.ext
    change A e (x : M) = x
    have hx : (x : M) ∈ LinearMap.range (A e) := rng.ge x.property
    obtain ⟨a, ha⟩ := hx
    rw [← ha]
    have hmul : A e * A e = A e := by rw [← map_mul, idem]
    exact congrArg (fun L : Module.End k M => L a) hmul
  let _ : Module.Free k ↥C := Module.Free.of_divisionRing k ↥C
  let b := Module.finBasis k ↥C
  let F : Finset Y := Finset.univ.biUnion fun i => (b i : M).support
  have traceP (G : Finset Y) (hG : F ⊆ G) :
      ∑ y ∈ G, A e (pt y) y = (Module.finrank k ↥C : k) := by
    have expansion (i : Fin (Module.finrank k ↥C)) :
        ∑ y ∈ G, (b i : M) y • pt y = (b i : M) := by
      have sub : (b i : M).support ⊆ G := fun y hy =>
        hG (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩)
      rw [← Finset.sum_subset sub (fun y _ hy => by
        rw [Finsupp.notMem_support_iff.mp hy, zero_smul])]
      simpa only [pt, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using
        (b i : M).sum_single
    have diag (y : Y) : A e (pt y) y =
        ∑ i, (b.repr (f (pt y))) i * (b i : M) y := by
      let ev : ↥C →ₗ[k] k := (Finsupp.lapply y).comp C.subtype
      have h := congrArg ev (b.sum_repr (f (pt y)))
      rw [map_sum] at h
      simp only [map_smul, smul_eq_mul] at h
      exact h.symm
    have coord (i : Fin (Module.finrank k ↥C)) :
        ∑ y ∈ G, (b.repr (f (pt y))) i * (b i : M) y = 1 := by
      let l : M →ₗ[k] k := (Finsupp.lapply i).comp (b.repr.toLinearMap.comp f)
      calc
        _ = l (∑ y ∈ G, (b i : M) y • pt y) := by
          rw [map_sum]
          refine Finset.sum_congr rfl ?_
          intro y _
          rw [map_smul, smul_eq_mul, mul_comm]
          rfl
        _ = 1 := by
          rw [expansion]
          change (b.repr (f (b i : M))) i = 1
          rw [fixes, b.repr_self, Finsupp.single_eq_same]
    simp_rw [diag]
    rw [Finset.sum_comm]
    simp [coord]
  have traceSum (G : Finset Y) (d : ℕ) : tr G d = ∑ y ∈ G, P d (pt y) y := by
    unfold tr P
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [LinearMap.sum_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [LinearMap.smul_apply]
    rfl
  constructor
  · refine ⟨N, F, ?_⟩
    intro d hd hp
    have eq := stable d hd hp
    refine ⟨eq, eq ▸ rng, ?_, ?_⟩
    · intro x i
      rw [eq]
      exact (eig _ (mem x)).1 i
    · intro G hG
      rw [traceSum, eq, traceP G hG]
  · intro pos
    have witness (h : pos) : ∃ x : M, x ∈ C ∧ x ≠ 0 := by
      obtain ⟨y, hy⟩ := h
      obtain ⟨d, ⟨hp, hne⟩, hd⟩ := hy.exists_gt N
      refine ⟨A e (pt y), mem _, ?_⟩
      intro hz
      apply hne
      rw [stable d hd.le hp, hz]
      rfl
    constructor
    · constructor
      · intro h
        obtain ⟨x, hx, hn⟩ := witness h
        apply Nat.pos_of_ne_zero
        intro hz
        have bot : C = ⊥ := Submodule.finrank_eq_zero.mp hz
        rw [bot] at hx
        exact hn ((Submodule.mem_bot k).mp hx)
      · intro h
        have hn : ∑ y ∈ F, A e (pt y) y ≠ 0 := by
          rw [traceP F (Finset.Subset.refl _)]
          exact Nat.cast_ne_zero.mpr h.ne'
        obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
        refine ⟨y, Set.infinite_iff_exists_gt.mpr ?_⟩
        intro m
        obtain ⟨d, hd, hp⟩ := Nat.exists_infinite_primes (max N (m + 1))
        refine ⟨d, ⟨hp, ?_⟩, by omega⟩
        rw [stable d (le_trans (le_max_left _ _) hd) hp]
        exact hy
    · intro h
      obtain ⟨x, hx, hn⟩ := witness h
      have ex : ∃ r : Rep, proj r x ≠ 0 := by
        by_contra! hall
        exact hn (sep x hx hall)
      obtain ⟨r, hr⟩ := ex
      refine ⟨r, x, hx, hr, ?_, (eig x hx).1⟩
      funext u
      have hu := compat r x hx u
      rw [(eig x hx).2 u, map_smul] at hu
      exact smul_left_injective k hr hu.symm
