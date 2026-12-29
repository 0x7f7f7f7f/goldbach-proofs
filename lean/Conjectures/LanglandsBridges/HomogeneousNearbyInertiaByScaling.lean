import Mathlib

section
namespace ScaleAction

theorem roots {R F Ω L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] [Field L] (red : R →+* L) (P : Polynomial R) (hm : P.Monic)
    (hir : Irreducible (P.map red)) (x y : Ω)
    (hx : P.eval₂ ((algebraMap F Ω).comp (algebraMap R F)) x = 0)
    (hy : P.eval₂ ((algebraMap F Ω).comp (algebraMap R F)) y = 0) :
    ∃ σ : Ω ≃ₐ[F] Ω, σ x = y := by
  have hR : Irreducible P := hm.irreducible_of_irreducible_map red P hir
  have hF : Irreducible (P.map (algebraMap R F)) :=
    hm.irreducible_iff_irreducible_map_fraction_map.mp hR
  have hmin (z : Ω) (hz : P.eval₂ ((algebraMap F Ω).comp (algebraMap R F)) z = 0) :
      P.map (algebraMap R F) = minpoly F z := by
    refine minpoly.eq_of_irreducible_of_monic hF ?_ (hm.map _)
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hz
  have hconj : IsConjRoot F y x := (hmin y hy).symm.trans (hmin x hx)
  exact hconj.exists_algEquiv

end ScaleAction
end

section
namespace ScaleAction
open Polynomial AdjoinRoot

theorem binom {L : Type} [Field L] (a : Lˣ) (v : Lˣ →* Multiplicative ℤ)
    (e : ℕ) (he : 0 < e) (hv : Multiplicative.toAdd (v a) = 1) :
    Irreducible ((Polynomial.X : Polynomial L)^e - Polynomial.C (a : L)) := by
  have hne := X_pow_sub_C_ne_zero he (a : L)
  have hnu : ¬ IsUnit (X^e - C (a : L)) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C he, Nat.cast_eq_zero]
    exact he.ne'
  obtain ⟨g, hg, hd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
  -- The norm argument of mathlib's irreducible_X_pow_sub_C_of_prime works
  -- for arbitrary e here, since v(a) = 1 detects the degree of any factor.
  let b := Algebra.norm L (AdjoinRoot.root g)
  have hb : b ^ e = (a : L) ^ g.natDegree := by
    have hx := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hd (AdjoinRoot.eval₂_root g)
    rw [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, sub_eq_zero] at hx
    unfold b
    rw [← map_pow, hx, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (powerBasis hg.ne_zero).finrank, powerBasis_dim hg.ne_zero]
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_pow he.ne'] at hb
    exact (pow_ne_zero g.natDegree a.ne_zero) hb.symm
  let u := Units.mk0 b hb0
  have hu : u ^ e = a ^ g.natDegree := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact hb
  have hdvd : e ∣ g.natDegree := by
    have h := congrArg v hu
    rw [map_pow, map_pow] at h
    have ht := congrArg Multiplicative.toAdd h
    change e • (v u).toAdd = g.natDegree • (v a).toAdd at ht
    rw [hv, nsmul_eq_mul, nsmul_eq_mul, mul_one] at ht
    exact Int.natCast_dvd_natCast.mp ⟨_, ht.symm⟩
  have hpos := natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hg)
  have hge : (X ^ e - C (a : L)).natDegree ≤ g.natDegree := by
    rw [natDegree_X_pow_sub_C]
    exact Nat.le_of_dvd hpos hdvd
  exact (associated_of_dvd_of_natDegree_le hd hne hge).irreducible hg

end ScaleAction
end

section
namespace ScaleAction

theorem norm_fixed {p : ℕ} {I : Type} [Group I] [TopologicalSpace I] {E V : Type}
    [NontriviallyNormedField E] [CharZero E] [NormedAddCommGroup V] [NormedSpace E V]
    (τ : I →* Module.End E V) (g : I) (hp : ‖(p : E)‖ = 1)
    (hc : ∀ y : V, Continuous (fun h : I => τ h y))
    (ht : Filter.Tendsto (fun n : ℕ => g ^ (p^n)) Filter.atTop (nhds 1))
    (h : ∀ y, τ g (τ g y - y) = τ g y - y) : ∀ y, τ g y = y := by
  intro y
  have hpow (m : ℕ) : τ (g ^ m) y = y + (m : E) • (τ g y - y) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_add, map_smul, h,
        Nat.cast_succ, add_smul, one_smul]
      abel
  have hnorm (n : ℕ) : ‖τ (g ^ (p^n)) y - y‖ = ‖τ g y - y‖ := by
    rw [hpow, add_sub_cancel_left, norm_smul, Nat.cast_pow, norm_pow, hp, one_pow, one_mul]
  have hlim : Filter.Tendsto (fun n : ℕ => τ (g ^ (p^n)) y) Filter.atTop (nhds y) := by
    simpa only [Function.comp_def, map_one, one_apply_eq_self] using
      ((hc y).tendsto 1).comp ht
  have hzero : Filter.Tendsto (fun _ : ℕ => ‖τ g y - y‖) Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [hnorm, sub_self, norm_zero] using (hlim.sub_const y).norm
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hzero))

end ScaleAction
end

theorem Conjectures.LanglandsBridges.HomogeneousNearbyInertiaByScaling : (by
  classical
  exact
    ∀ (p d : ℕ) (I : Type) [Group I] [TopologicalSpace I] [IsTopologicalGroup I]
      (k : Type) [Field k] [CharP k p] (χ : I →* kˣ)
      (W : Subgroup I), 0 < d →
      (∀ g, χ g ^ d = 1) →
      (∀ g ∈ W, (g = 1 ∨ (0 < p ∧ (∃ j : ℕ, χ g ^ (p^j) = 1) ∧
        Filter.Tendsto (fun n : ℕ => g ^ (p^n)) Filter.atTop (nhds 1)))) →
      let H := χ.ker
      ∀ (R F Ω L : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
        [Field F] [Algebra R F] [IsFractionRing R F]
        [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
        [Field L] (red : R →+* L) (a : Lˣ) (v : Lˣ →* Multiplicative ℤ)
        (lift : (Ω ≃ₐ[F] Ω) → ↥H),
        Multiplicative.toAdd (v a) = 1 →
        (∀ (x : ↥H) (U : Set ↥H), (IsOpen U → x ∈ U →
          ∃ (e : ℕ) (P : Polynomial R) (r : ↥H → Ω),
            0 < e ∧ P.Monic ∧ P.natDegree = e ∧
            P.map red = (Polynomial.X : Polynomial L) ^ e - (Polynomial.C (a : L) : Polynomial L) ∧
            (∀ y, P.eval₂ ((algebraMap F Ω).comp (algebraMap R F)) (r y) = 0) ∧
            (∀ σ : Ω ≃ₐ[F] Ω, r (lift σ) = σ (r 1)) ∧
            (∀ y, (r y = r x → y ∈ U)))) →
        ∀ (E N V A : Type) [NontriviallyNormedField E] [CharZero E]
          [NormedAddCommGroup N] [NormedSpace E N]
          [NormedAddCommGroup V] [NormedSpace E V]
          [AddCommGroup A] [Module E A]
          (ρ : I →* Module.End E N) (τ : I →* Module.End E V)
          (C : N ≃ₗ[E] N) (b : N →ₗ[E] V) (s : V →ₗ[E] A),
          (0 < p → ‖(p : E)‖ = 1) →
          (∀ y : N, Continuous (fun g : I => ρ g y)) →
          (∀ y : V, Continuous (fun g : I => τ g y)) →
          (∀ σ x, C (ρ (lift σ).val x) = ρ 1 (C x)) →
          LinearMap.range b = LinearMap.ker s →
          (∀ g x, τ g (b x) = b (ρ g x)) →
          (∀ g y, s (τ g y) = s y) →
          DenseRange lift ∧
          (∀ g ∈ H, ∀ x, ρ g x = x) ∧
          (∀ g ∈ H, (∀ y ∈ LinearMap.range b, τ g y = y) ∧
            (∀ y, τ g y - y ∈ LinearMap.range b)) ∧
          (∀ g ∈ W, (∀ x, ρ g x = x) ∧ (∀ y, τ g y = y)) ∧
          (0 < p → (∃ m : ℕ, d = p ^ m) → H = ⊤)) := by
  classical
  intro p d I _ _ _ k _ _ χ W _hd hd hw H R F Ω L _ _ _ _ _ _ _ _ _ _ red a v lift hv hneigh
    E N V A _ _ _ _ _ _ _ _ ρ τ C b s hn hρ hτ hfix hr hb hs
  have dense : DenseRange lift := by
    intro x
    apply mem_closure_iff.mpr
    intro U hU hx
    obtain ⟨e,P,r,he,hm,_,hred,hroot,hlift,hu⟩ := hneigh x U hU hx
    have hir : Irreducible (P.map red) := by
      rw [hred]
      exact ScaleAction.binom a v e he hv
    obtain ⟨σ,hσ⟩ := ScaleAction.roots red P hm hir (r 1) (r x) (hroot 1) (hroot x)
    exact ⟨lift σ,hu _ ((hlift σ).trans hσ),σ,rfl⟩
  have trivialH (g : I) (hg : g ∈ H) (x : N) : ρ g x = x := by
    have e : (fun h : H => ρ h.val x) = (fun _ : H => x) := by
      apply dense.equalizer ((hρ x).comp continuous_subtype_val) continuous_const
      funext σ
      apply C.injective
      simpa only [Function.comp_apply, map_one, Module.End.one_apply] using hfix σ x
    exact congrFun e ⟨g,hg⟩
  have trivialB (g : I) (hg : g ∈ H) :
      (∀ y ∈ LinearMap.range b, τ g y = y) ∧
        (∀ y, τ g y - y ∈ LinearMap.range b) := by
    constructor
    · rintro _ ⟨x,rfl⟩
      rw [hb, trivialH g hg]
    · intro y
      rw [hr,LinearMap.mem_ker,map_sub,hs,sub_self]
  have memH (hp : 0 < p) (g : I) (j : ℕ) (hg : χ g ^ (p ^ j) = 1) : g ∈ H := by
    have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right hp.ne'⟩
    change χ g = 1
    apply Units.ext
    apply iterateFrobenius_inj k p j
    simpa only [iterateFrobenius_def,Units.val_pow_eq_pow_val,Units.val_one,one_pow]
      using congrArg (fun u : kˣ => (u : k)) hg
  refine ⟨dense,trivialH,trivialB,?_,?_⟩
  · intro g hg
    rcases hw g hg with rfl | ⟨hp,⟨j,hj⟩,ht⟩
    · simp
    have gm := memH hp g j hj
    obtain ⟨h₁,h₂⟩ := trivialB g gm
    exact ⟨trivialH g gm,ScaleAction.norm_fixed τ g (hn hp) hτ ht (fun y => h₁ _ (h₂ y))⟩
  · rintro hp ⟨m,hm⟩
    apply top_unique
    intro g _
    exact memH hp g m (hm ▸ hd g)
