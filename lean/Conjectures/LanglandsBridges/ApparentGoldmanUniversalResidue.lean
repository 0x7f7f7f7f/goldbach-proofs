import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.ApparentGoldmanUniversalResidue : (by
  classical
  exact
    ∀ (R M N U W I J : Type*) [CommRing R] [Algebra ℂ R]
      [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      [AddCommGroup U] [Module R U] [AddCommGroup W] [Module R W]
      [Fintype I] [Fintype J]
      (f et : M) (A : I → M) (pos bor : Submodule R U)
      (tensor : M →ₗ[R] N →ₗ[R] U) (der : U →ₗ[R] U)
      (br : M →ₗ[R] U →ₗ[R] U) (res : M →ₗ[R] U →ₗ[R] N)
      (mul : N →ₗ[R] N →ₗ[R] W) (pair : U →ₗ[R] U →ₗ[R] W)
      (dx da : I → N) (a b u : I → U)
      (ht : J → ℤ) (c : ℂ),
      let k := algebraMap ℂ R c
      let h := fun i => u i + tensor (A i) (dx i)
      let cup := ∑ i, (pair (a i) (h i) - pair (h i) (b i))
      (∃ j, ht j ≠ 0) → 2*c = ∑ j, (2*(ht j : ℂ))^2 →
      (∀ x y, (x ∈ pos → y ∈ bor → pair x y = 0 ∧ pair y x = 0)) →
      pos ≤ bor → (∀ i, a i ∈ pos ∧ b i ∈ bor ∧ u i ∈ pos) →
      (∀ m x v, pair (tensor m x) v = mul x (res m v) ∧
        pair v (tensor m x) = mul (res m v) x) →
      (∀ m v, res m (br m v) = 0) →
      (∀ m x, res m (der (tensor m x)) = 0) →
      (∀ v, (v ∈ pos → der v ∈ pos)) →
      (∀ v, res f (der v) = 0) →
      (∀ i v, (v ∈ pos → res (A i) v = res f v)) →
      (∀ x, res f (tensor et x) = k • x) →
      (∀ i, res f (a i - tensor et (da i)) = 0) →
      (∀ i, b i = a i + der (h i) + br (A i) (h i)) →
      (∀ (d m : ℕ) (B C : ℕ → Matrix (Fin d) (Fin d) R)
        (g : ℤ → Matrix (Fin d) (Fin d) R),
        ((∀ j, (j < -(m : ℤ) → g j = 0)) →
          (∀ j : ℤ, (j < 0 →
            j • g j = ∑ l ∈ Finset.range (m+1),
              (g (j-1-l) * B l - C l * g (j-1-l)))) →
          ∀ j, (j < 0 → g j = 0))) ∧
      c ≠ 0 ∧ IsUnit k ∧
      (∀ i, res (A i) (a i) = k • da i ∧ res (A i) (b i) = k • da i) ∧
      cup = k • ∑ i, (mul (da i) (dx i) - mul (dx i) (da i)) ∧
      ((∀ i, dx i = 0) → cup = 0)) := by
  classical
  intro R M N U W I J _ _ _ _ _ _ _ _ _ _ _ _ f et A pos bor tensor der br res mul pair dx da a b u ht c k h cup hj hc hor hpb hmem hp hbr hder hpres hzero heq het ha hb
  have hn : c ≠ 0 := by
    intro hz
    obtain ⟨j,hj⟩ := hj
    have hs : 0 < ∑ i, (2*(ht i:ℝ))^2 := by
      apply Finset.sum_pos' (fun i _ => sq_nonneg _)
      exact ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hj))⟩
    have ht' : (∑ i, (2*(ht i:ℝ))^2) = 0 := by
      apply Complex.ofReal_injective
      simpa [hz] using hc.symm
    exact hs.ne' ht'
  have hr (i : I) : res (A i) (a i) = k • da i ∧ res (A i) (b i) = k • da i := by
    have h₁ : res (A i) (a i) = k • da i := by
      rw [heq _ _ (hmem i).1,←het]
      exact sub_eq_zero.mp (by rw [←map_sub];exact ha i)
    refine ⟨h₁,?_⟩
    rw [hb i,map_add,map_add,h₁,hbr,add_zero]
    have h₂ : res (A i) (der (h i)) = 0 := by
      dsimp only [h]
      rw [map_add,map_add,hder,heq _ _ (hpres _ (hmem i).2.2),hzero,zero_add]
    rw [h₂,add_zero]
  have hc' : cup = k • ∑ i, (mul (da i) (dx i) - mul (dx i) (da i)) := by
    unfold cup
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hi,hj,hl⟩ := hmem i
    dsimp only [h]
    rw [map_add,map_add,LinearMap.add_apply,(hor _ _ hi (hpb hl)).1,(hor _ _ hl hj).1,
        zero_add,zero_add,(hp _ _ _).1,(hp _ _ _).2,(hr i).1,(hr i).2,
        map_smul,LinearMap.smul_apply,map_smul,smul_sub]
  refine ⟨?_,hn,(isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ R),hr,hc',?_⟩
  · intro d m B C g past recu
    have aux (n : ℕ) : ∀ j : ℤ, j < n - (m:ℤ) → j < 0 → g j = 0 := by
      induction n with
      | zero =>
        intro j hj _
        exact past j (by omega)
      | succ n ih =>
        intro j hj h0
        have hu : IsUnit (j:R) := by
          have hjc : (j:ℂ) ≠ 0 := by exact_mod_cast h0.ne
          simpa using (isUnit_iff_ne_zero.mpr hjc).map (algebraMap ℂ R)
        apply hu.smul_eq_zero.mp
        rw [Int.cast_smul_eq_zsmul,recu j h0]
        apply Finset.sum_eq_zero
        intro l _
        rw [ih (j-1-l) (by omega) (by omega),zero_mul,mul_zero,sub_zero]
    exact fun j hj => aux m j (by omega) hj
  · intro hz
    simp [hc',hz]
