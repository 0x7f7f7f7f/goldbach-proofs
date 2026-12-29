import Mathlib

theorem Conjectures.LanglandsBridges.LocalApparentRestrictionSurjection : (by
  classical
  exact
    ∀ (k F V I P L A : Type*) [Field k] [Field F] [Algebra k F]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Fintype I]
      [CommRing L] [CommRing A] [Algebra k L] [Algebra k A]
      (p : P) (frame : I → P →₀ ℤ) (div : F → P →₀ ℤ)
      (sect : I → V →ₗ[k] F) (coeff : I → ℕ → V →ₗ[k] k)
      (coord : (V →ₗ[k] k) →ₗ[k] A)
      (res : L →ₐ[k] A) (jet : I → ℕ → L) (origin : I → ℕ → k)
      (N : ℕ),
      let deg := fun z : P →₀ ℤ => z.sum fun _ e => e
      let ord := fun i v => div (sect i v) + frame i
      let measured := fun v : V => fun u : I × Fin N => coeff u.1 u.2.val v
      let loc := fun u : I × Fin N => jet u.1 u.2.val
      (∀ f, (f ≠ 0 → deg (div f) = 0)) →
      (∀ i, deg (frame i) < (N : ℤ)) →
      (∀ v, ((∀ i, sect i v = 0) → v = 0)) →
      (∀ i v, (sect i v ≠ 0 →
        (∀ x, 0 ≤ ord i v x) ∧
        ∃ m : ℕ, ord i v p = m ∧ coeff i m v ≠ 0 ∧
          ∀ j, (j < m → coeff i j v = 0))) →
      Algebra.adjoin k (Set.range coord) = ⊤ →
      (∀ i j, res (jet i j) =
        algebraMap k A (origin i j) + coord (coeff i j)) →
      Function.Injective measured ∧
      (∀ l : V →ₗ[k] k, ∃ c : I × Fin N → k,
        coord l = ∑ u, c u •
          (res (loc u) - algebraMap k A (origin u.1 u.2.val))) ∧
      Algebra.adjoin k (Set.range fun u => res (loc u)) = ⊤ ∧
      Function.Surjective res ∧
      (∀ (B : Type*) [CommRing B] [Algebra k B] (f g : A →ₐ[k] B),
        ((∀ u, f (res (loc u)) = g (res (loc u))) → f = g))) := by
  classical
  intro k F V I P L A _ _ _ _ _ _ _ _ _ _ _ p frame div sect coeff coord res jet origin N deg ord measured loc hdiv hdeg hsep hval hgen hj
  let M : V →ₗ[k] (I × Fin N → k) := LinearMap.pi (fun u => coeff u.1 u.2.val)
  have hm : Function.Injective M := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro v hv
    change M v = 0 at hv
    change v = 0
    apply hsep
    intro i
    by_contra hn
    obtain ⟨hpos,m,he,hne,_⟩ := hval i v hn
    have hb : deg (ord i v) = deg (frame i) := by
      dsimp only [deg,ord]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      exact (congrArg (· + deg (frame i)) (hdiv _ hn)).trans (zero_add _)
    have hm : (m : ℤ) ≤ deg (ord i v) := by
      rw [← he]
      by_cases hp : p ∈ (ord i v).support
      · exact Finset.single_le_sum (f := fun q => ord i v q) (fun q _ => hpos q) hp
      · rw [Finsupp.notMem_support_iff.mp hp]
        exact Finset.sum_nonneg (fun q _ => hpos q)
    have hi := hdeg i
    have ht : m < N := by omega
    exact hne (congrFun hv (i,⟨m,ht⟩))
  have hr (l : V →ₗ[k] k) : ∃ c : I × Fin N → k,
      coord l = ∑ u, c u • (res (loc u) - algebraMap k A (origin u.1 u.2.val)) := by
    obtain ⟨f, hf⟩ := LinearMap.dualMap_surjective_of_injective hm l
    let base := Pi.basisFun k (I × Fin N)
    let c := fun u => f (base u)
    have hh : l = ∑ u : I × Fin N, c u • coeff u.1 u.2.val := by
      ext v
      have he := congrArg f (base.sum_repr (M v))
      rw [map_sum] at he
      rw [← hf]
      change f (M v) = _
      rw [← he]
      simp only [map_smul, base, Pi.basisFun_repr, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, c, M, LinearMap.pi_apply]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    refine ⟨c, ?_⟩
    rw [hh, map_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [map_smul, show loc u = jet u.1 u.2.val from rfl, hj, add_sub_cancel_left]
  let T := Algebra.adjoin k (Set.range fun u => res (loc u))
  have ht : T = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_le
    rintro _ ⟨l,rfl⟩
    obtain ⟨c,hc⟩ := hr l
    rw [hc]
    apply T.sum_mem
    intro u _
    exact T.smul_mem (T.sub_mem (Algebra.subset_adjoin (Set.mem_range_self u))
      (T.algebraMap_mem _)) _
  refine ⟨hm,hr,ht,(res.range_eq_top).mp ?_,?_⟩
  · apply top_unique
    rw [← ht]
    exact Algebra.adjoin_le (by rintro _ ⟨u,rfl⟩; exact ⟨loc u,rfl⟩)
  intro B _ _ f g h
  apply AlgHom.ext_of_adjoin_eq_top ht
  rintro _ ⟨u,rfl⟩
  exact h u
