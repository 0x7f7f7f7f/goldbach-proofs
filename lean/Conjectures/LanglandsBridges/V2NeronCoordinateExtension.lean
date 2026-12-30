import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.V2NeronCoordinateExtension : (by
  classical
  exact
    ∀ (R K S I : Type) [CommRing R] [Field K] [CommRing S] [Algebra R K]
      [Algebra R S] [Finite I] (A : Subalgebra R K) (J : Ideal A)
      (p : K) (g : I → S) (φ : S →ₐ[R] K),
      p ∈ A → p ≠ 0 → Algebra.adjoin R (Set.range g) = ⊤ →
      (∀ i, ∃ n : ℕ, ∃ a : A, a ∈ J ∧ p^n * φ (g i) = a.val) →
      let U := fun m : ℕ => Algebra.adjoin R ((A : Set K) ∪
        {x : K | ∃ a : A, a ∈ J ∧ x = a.val / p^m})
      ∃ e : ℕ, ∀ m ≥ e, ∃! ψ : S →ₐ[R] U m, (U m).val.comp ψ = φ) := by
  classical
  intro R K S I _ _ _ _ _ _ A J p g φ hp hn hg h U
  choose n a ha he using h
  letI := Fintype.ofFinite I
  refine ⟨univ.sup n,?_⟩
  intro m hm
  have hh (i : I) : φ (g i) ∈ U m := by
    apply Algebra.subset_adjoin
    right
    let b : A := ⟨p,hp⟩
    refine ⟨b ^ (m-n i) * a i,J.mul_mem_left _ (ha i),?_⟩
    rw [eq_div_iff (pow_ne_zero _ hn)]
    change _ = p ^ (m-n i) * (a i).val
    rw [← he,← mul_assoc,← pow_add,Nat.sub_add_cancel ((le_sup (f := n) (mem_univ i)).trans hm),mul_comm]
  have all (x : S) : φ x ∈ U m := by
    have le : (⊤ : Subalgebra R S) ≤ (U m).comap φ := by
      rw [← hg]
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact hh i
    exact le (show x ∈ (⊤ : Subalgebra R S) from trivial)
  refine ⟨φ.codRestrict (U m) all,rfl,?_⟩
  intro ψ hψ
  exact AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun hψ x)
