import Mathlib

namespace CuspidalSubquotientJetsAux

/-- Factor a linear map through another one whose kernel is smaller (vector spaces over ℂ). -/
theorem factor_lin {M N P : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup P] [Module ℂ P] (J : M →ₗ[ℂ] N) (K : M →ₗ[ℂ] P)
    (h : LinearMap.ker J ≤ LinearMap.ker K) : ∃ g : N →ₗ[ℂ] P, ∀ m, g (J m) = K m := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    (((LinearMap.ker J).liftQ K h).comp
      (J.quotKerEquivRange.symm : LinearMap.range J →ₗ[ℂ] M ⧸ LinearMap.ker J))
  refine ⟨g, fun m => ?_⟩
  have h1 : g (J m) = ((LinearMap.ker J).liftQ K h)
      (J.quotKerEquivRange.symm ⟨J m, LinearMap.mem_range_self J m⟩) :=
    LinearMap.congr_fun hg ⟨J m, LinearMap.mem_range_self J m⟩
  have h2 : J.quotKerEquivRange.symm ⟨J m, LinearMap.mem_range_self J m⟩ =
      Submodule.Quotient.mk m := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk J m).symm
  rw [h1, h2, Submodule.liftQ_apply]

/-- Finite differences: from all power sums, isolate one exponent. -/
theorem vandermonde_dvd {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : A) (α g : ι → A) (i : ι) (h : ∀ n : ℕ, t ∣ ∑ u, α u ^ n * g u) :
    t ∣ (∏ w ∈ Finset.univ.erase i, (α i - α w)) * g i := by
  have key : ∀ S : Finset ι, ∀ n : ℕ,
      t ∣ ∑ u, (∏ w ∈ S, (α u - α w)) * (α u ^ n * g u) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro n; simpa using h n
    | @insert w S hw ih =>
      intro n
      have e1 : ∑ u, (∏ w' ∈ insert w S, (α u - α w')) * (α u ^ n * g u)
          = ∑ u, (∏ w' ∈ S, (α u - α w')) * (α u ^ (n + 1) * g u)
            - α w * ∑ u, (∏ w' ∈ S, (α u - α w')) * (α u ^ n * g u) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.prod_insert hw]
        ring
      rw [e1]
      exact dvd_sub (ih (n + 1)) (dvd_mul_of_dvd_right (ih n) _)
  have h0 := key (Finset.univ.erase i) 0
  rw [Finset.sum_eq_single i] at h0
  · rwa [pow_zero, one_mul] at h0
  · intro u _ hu
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩) (sub_self _),
      zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Coefficients of a truncated jet sum. -/
theorem coeff_trunc_sum (Φ : ℕ → PowerSeries ℂ) (b j : ℕ) (hj : j < b) :
    PowerSeries.coeff j (∑ a ∈ Finset.range b, PowerSeries.X ^ a * Φ a) =
      ∑ a ∈ Finset.range (j + 1), PowerSeries.coeff (j - a) (Φ a) := by
  rw [map_sum, ← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ b by omega)]
  have h1 : ∑ a ∈ Finset.Ico (j + 1) b,
      PowerSeries.coeff j (PowerSeries.X ^ a * Φ a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.mem_Ico] at ha
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [h1, add_zero]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega)]

/-- Triangular reindexing of a double Cauchy sum. -/
theorem tri_reindex {M : Type} [AddCommMonoid M] (g : ℕ → ℕ → ℕ → M) (j : ℕ) :
    ∑ a ∈ Finset.range (j + 1), ∑ c ∈ Finset.range (j - a + 1), g a c (j - a - c) =
    ∑ k ∈ Finset.range (j + 1), ∑ a ∈ Finset.range (k + 1), g a (k - a) (j - k) := by
  have step1 : ∀ a ∈ Finset.range (j + 1),
      ∑ c ∈ Finset.range (j - a + 1), g a c (j - a - c) =
      ∑ k ∈ Finset.Ico a (j + 1), g a (k - a) (j - k) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.sum_Ico_eq_sum_range, show j + 1 - a = j - a + 1 by omega]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Nat.add_sub_cancel_left, Nat.sub_sub]
  rw [Finset.sum_congr rfl step1]
  exact Finset.sum_comm' (fun a k => by
    simp only [Finset.mem_range, Finset.mem_Ico]
    constructor <;> intro hh <;> omega)

end CuspidalSubquotientJetsAux

open CuspidalSubquotientJetsAux in
theorem Conjectures.LanglandsBridges.CuspidalInductionSpecialFibreSubquotient : (by
  classical
  exact
    ∀ (R I X Y L Q Z : Type) [Ring R] [Algebra ℂ R]
      [AddCommGroup I] [Module ℂ I] [AddCommGroup X] [Module ℂ X]
      [AddCommGroup Y] [Module ℂ Y]
      (ρ : R →ₐ[ℂ] Module.End ℂ I) (σ : R →ₐ[ℂ] Module.End ℂ X)
      (e : L → R) (B : Submodule ℂ X)
      (ct : Q → X →ₗ[ℂ] Y) (shift : Q → Z → Module.End ℂ Y)
      (P : Q) (m : L → Q → ℕ)
      (F : L → ℕ → I →ₗ[ℂ] X)
      (H : L → R → ℕ → Module.End ℂ I)
      (C : ∀ l q, Fin (m l q) → ℕ → I →ₗ[ℂ] Y)
      (T : ∀ l q, Fin (m l q) → Z → PowerSeries ℂ),
      let corner := fun l r => e l * r * e l
      let fixedI := fun l (x : I) => ρ (e l) x = x
      let fixedX := fun l (x : X) => σ (e l) x = x
      (∀ l, e l * e l = e l) →
      (∀ x, ∃ l, fixedI l x) →
      (∀ r x, x ∈ B → σ r x ∈ B) →
      (∀ x, (∀ q, FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun z => shift q z (ct q x)))) → x ∈ B) →
      (∀ l n x, fixedI l x → fixedX l (F l n x)) →
      (∀ l r x, fixedI l x → H l r 0 x = ρ (corner l r) x ∧
        ∀ n, fixedI l (H l r n x) ∧
          σ (corner l r) (F l n x) =
            ∑ a ∈ Finset.range (n + 1), F l (n - a) (H l r a x)) →
      (∀ l q z n x, fixedI l x →
        shift q z (ct q (F l n x)) =
          ∑ u : Fin (m l q), ∑ a ∈ Finset.range (n + 1),
            PowerSeries.coeff a (T l q u z) • C l q u (n - a) x) →
      (∀ l, ∃ (i : Fin (m l P)) (d : ℕ)
          (z : ℕ → Z) (α : Fin (m l P) → PowerSeries ℂ),
        α i ≠ 0 ∧
        (∀ u, u ≠ i → α u ≠ α i) ∧
        (∀ u n, T l P u (z n) = α u ^ n) ∧
        (∀ n, n < d → ∀ x, fixedI l x → C l P i n x = 0) ∧
        (∀ x, fixedI l x → C l P i d x = 0 → x = 0)) →
      ((∀ l n x, fixedI l x → F l n x ∈ B) ∧
       (∀ l, ∃ b : ℕ, 1 ≤ b ∧
        ∃ (D : Submodule ℂ (Fin b → X)) (f : (Fin b → X) →ₗ[ℂ] I),
          (∀ y ∈ D, (∀ j, y j ∈ B ∧ fixedX l (y j)) ∧ fixedI l (f y)) ∧
          (∀ x, fixedI l x → ∃ y ∈ D, f y = x) ∧
          ∀ r y, y ∈ D →
            (fun j => σ (corner l r) (y j)) ∈ D ∧
            f (fun j => σ (corner l r) (y j)) = ρ (corner l r) (f y)) ∧
       ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Nontrivial V]
         (π : R →ₐ[ℂ] Module.End ℂ V),
         (∀ u v : V, u ≠ 0 → ∃ r, π r u = v) →
         (∃ (U : Submodule ℂ I) (f : I →ₗ[ℂ] V),
           (∀ v, ∃ x ∈ U, f x = v) ∧
           ∀ r x, x ∈ U → ρ r x ∈ U ∧ f (ρ r x) = π r (f x)) →
         ∃ (W : Submodule ℂ X) (g : X →ₗ[ℂ] V),
           W ≤ B ∧ (∀ v, ∃ x ∈ W, g x = v) ∧
           ∀ r x, x ∈ W → σ r x ∈ W ∧ g (σ r x) = π r (g x))) := by
  intro R I X Y L Q Z _ _ _ _ _ _ _ _ ρ σ e B ct shift P m F H C T
  dsimp only
  intro he hfix hB hBcrit hF hH hct hjet
  classical
  have idemI : ∀ l (v : I), ρ (e l) (ρ (e l) v) = ρ (e l) v := by
    intro l v
    rw [← Module.End.mul_apply, ← map_mul, he l]
  -- part 1: regularized coefficients are automorphic
  have part1 : ∀ l n x, ρ (e l) x = x → F l n x ∈ B := by
    intro l n x hx
    apply hBcrit
    intro q
    obtain ⟨S, hS⟩ : ∃ S : Finset Y, S = (Finset.univ ×ˢ Finset.range (n + 1)).image
        (fun p : Fin (m l q) × ℕ => C l q p.1 p.2 x) := ⟨_, rfl⟩
    haveI := FiniteDimensional.span_finset ℂ S
    have hle : Submodule.span ℂ (Set.range fun z => shift q z (ct q (F l n x))) ≤
        Submodule.span ℂ (S : Set Y) := by
      rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      show shift q z (ct q (F l n x)) ∈ (Submodule.span ℂ (S : Set Y) : Set Y)
      rw [hct l q z n x hx]
      refine Submodule.sum_mem _ (fun u _ => Submodule.sum_mem _ (fun a ha =>
        Submodule.smul_mem _ _ (Submodule.subset_span ?_)))
      rw [Finset.mem_range] at ha
      rw [hS]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, n - a),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩, rfl⟩)
    exact Submodule.finiteDimensional_of_le hle
  -- part 2: the jet construction
  have part2 : ∀ l, ∃ b : ℕ, 1 ≤ b ∧
      ∃ (D : Submodule ℂ (Fin b → X)) (f : (Fin b → X) →ₗ[ℂ] I),
        (∀ y ∈ D, (∀ j, y j ∈ B ∧ σ (e l) (y j) = y j) ∧ ρ (e l) (f y) = f y) ∧
        (∀ x, ρ (e l) x = x → ∃ y ∈ D, f y = x) ∧
        ∀ r y, y ∈ D →
          (fun j => σ (e l * r * e l) (y j)) ∈ D ∧
          f (fun j => σ (e l * r * e l) (y j)) = ρ (e l * r * e l) (f y) := by
    intro l
    obtain ⟨i, d, z, α, _hαi, hαne, hTα, hCvan, hCinj⟩ := hjet l
    have hP0 : (∏ w ∈ Finset.univ.erase i, (α i - α w)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro w hw
      exact sub_ne_zero.mpr (Ne.symm (hαne w (Finset.ne_of_mem_erase hw)))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℕ∞) = (∏ w ∈ Finset.univ.erase i, (α i - α w)).order :=
      ENat.ne_top_iff_exists.mp (by rw [ne_eq, PowerSeries.order_eq_top]; exact hP0)
    obtain ⟨b, hb⟩ : ∃ b : ℕ, b = N + d + 1 := ⟨_, rfl⟩
    refine ⟨b, by omega, ?_⟩
    obtain ⟨J, hJ⟩ : ∃ J : (ℕ → I) →ₗ[ℂ] (Fin b → X), ∀ x j,
        J x j = ∑ a ∈ Finset.range (j.val + 1), F l (j.val - a) (ρ (e l) (x a)) :=
      ⟨{ toFun := fun x j => ∑ a ∈ Finset.range (j.val + 1), F l (j.val - a) (ρ (e l) (x a))
         map_add' := fun x y => by
           funext j
           simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
         map_smul' := fun c x => by
           funext j
           simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] },
        fun x j => rfl⟩
    obtain ⟨K, hK⟩ : ∃ K : (ℕ → I) →ₗ[ℂ] I, ∀ x, K x = ρ (e l) (x 0) :=
      ⟨{ toFun := fun x => ρ (e l) (x 0)
         map_add' := fun x y => by simp only [Pi.add_apply, map_add]
         map_smul' := fun c x => by simp only [Pi.smul_apply, map_smul, RingHom.id_apply] },
        fun x => rfl⟩
    -- kernel of jet evaluation
    have hker : LinearMap.ker J ≤ LinearMap.ker K := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [hK]
      obtain ⟨x', hx'⟩ : ∃ x' : ℕ → I, ∀ a, x' a = ρ (e l) (x a) := ⟨_, fun a => rfl⟩
      have hx'fix : ∀ a, ρ (e l) (x' a) = x' a := fun a => by rw [hx']; exact idemI l (x a)
      have hJ0 : ∀ j, j < b → ∑ a ∈ Finset.range (j + 1), F l (j - a) (x' a) = 0 := by
        intro j hj
        have h1 := congrFun hx ⟨j, hj⟩
        rw [hJ] at h1
        simpa only [← hx', Pi.zero_apply] using h1
      rw [← hx' 0]
      apply hCinj (x' 0) (hx'fix 0)
      refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (fun φ => ?_)
      obtain ⟨G, hG⟩ : ∃ G : Fin (m l P) → ℕ → PowerSeries ℂ, ∀ u a k,
          PowerSeries.coeff k (G u a) = φ (C l P u k (x' a)) :=
        ⟨fun u a => PowerSeries.mk (fun k => φ (C l P u k (x' a))),
          fun u a k => PowerSeries.coeff_mk _ _⟩
      obtain ⟨Γ, hΓ⟩ : ∃ Γ : Fin (m l P) → PowerSeries ℂ, ∀ u,
          Γ u = ∑ a ∈ Finset.range b, PowerSeries.X ^ a * G u a := ⟨_, fun u => rfl⟩
      have hΦ : ∀ n' a k, PowerSeries.coeff k (∑ u, α u ^ n' * G u a) =
          φ (shift P (z n') (ct P (F l k (x' a)))) := by
        intro n' a k
        rw [hct l P (z n') k (x' a) (hx'fix a)]
        simp only [map_sum, map_smul, smul_eq_mul, hTα, PowerSeries.coeff_mul, hG]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun p q => PowerSeries.coeff p (α u ^ n') * φ (C l P u q (x' a))) k
      have hvan : ∀ n', PowerSeries.X ^ b ∣ ∑ u, α u ^ n' * Γ u := by
        intro n'
        rw [PowerSeries.X_pow_dvd_iff]
        intro j hj
        have e1 : ∑ u, α u ^ n' * Γ u =
            ∑ a ∈ Finset.range b, PowerSeries.X ^ a * ∑ u, α u ^ n' * G u a := by
          simp only [hΓ, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun u _ => by ring))
        rw [e1, coeff_trunc_sum _ b j hj]
        simp only [hΦ]
        have h2 := congrArg (fun y => φ (shift P (z n') (ct P y))) (hJ0 j hj)
        simp only [map_sum, map_zero] at h2
        exact h2
      have hdvd := vandermonde_dvd (PowerSeries.X ^ b) α Γ i hvan
      have hcoeff : PowerSeries.coeff d (Γ i) = φ (C l P i d (x' 0)) := by
        rw [hΓ, coeff_trunc_sum (G i) b d (by omega), Finset.sum_range_succ']
        have h0 : ∑ a ∈ Finset.range d, PowerSeries.coeff (d - (a + 1)) (G i (a + 1)) = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          rw [Finset.mem_range] at ha
          rw [hG, hCvan (d - (a + 1)) (by omega) (x' (a + 1)) (hx'fix (a + 1)), map_zero]
        rw [h0, zero_add, hG, Nat.sub_zero]
      rw [← hcoeff]
      by_contra hne
      have h1 : ((b : ℕ) : ℕ∞) ≤ ((∏ w ∈ Finset.univ.erase i, (α i - α w)) * Γ i).order :=
        PowerSeries.nat_le_order _ _ (PowerSeries.X_pow_dvd_iff.mp hdvd)
      rw [PowerSeries.order_mul, ← hN] at h1
      have h2 : (Γ i).order ≤ (d : ℕ∞) := PowerSeries.order_le d hne
      have h3 : ((b : ℕ) : ℕ∞) ≤ (N : ℕ∞) + (d : ℕ∞) := h1.trans (add_le_add le_rfl h2)
      have h4 : b ≤ N + d := by exact_mod_cast h3
      omega
    obtain ⟨f₂, hf₂⟩ := factor_lin J K hker
    -- jet intertwining identity
    have hjetσ : ∀ (r : R) (x' : ℕ → I), (∀ a, ρ (e l) (x' a) = x' a) → ∀ j : ℕ,
        σ (e l * r * e l) (∑ a ∈ Finset.range (j + 1), F l (j - a) (x' a)) =
        ∑ k ∈ Finset.range (j + 1),
          F l (j - k) (∑ a ∈ Finset.range (k + 1), H l r (k - a) (x' a)) := by
      intro r x' hx' j
      rw [map_sum, Finset.sum_congr rfl (fun a _ => ((hH l r (x' a) (hx' a)).2 (j - a)).2)]
      simp only [map_sum]
      exact tri_reindex (fun a c n => F l n (H l r c (x' a))) j
    refine ⟨LinearMap.range J, f₂, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
      refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
      · rw [hJ]
        exact Submodule.sum_mem _ (fun a _ => part1 l _ _ (idemI l (x a)))
      · rw [hJ, map_sum]
        exact Finset.sum_congr rfl (fun a _ => hF l _ _ (idemI l (x a)))
      · rw [hf₂, hK, idemI]
    · intro x hx
      refine ⟨J (fun _ => x), LinearMap.mem_range_self J _, ?_⟩
      rw [hf₂, hK]
      exact hx
    · intro r y hy
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
      obtain ⟨x', hx'⟩ : ∃ x' : ℕ → I, ∀ a, x' a = ρ (e l) (x a) := ⟨_, fun a => rfl⟩
      have hx'fix : ∀ a, ρ (e l) (x' a) = x' a := fun a => by rw [hx']; exact idemI l (x a)
      obtain ⟨x'', hx''⟩ : ∃ x'' : ℕ → I, ∀ k,
          x'' k = ∑ a ∈ Finset.range (k + 1), H l r (k - a) (x' a) := ⟨_, fun k => rfl⟩
      have hx''fix : ∀ k, ρ (e l) (x'' k) = x'' k := by
        intro k
        rw [hx'', map_sum]
        exact Finset.sum_congr rfl (fun a _ => ((hH l r (x' a) (hx'fix a)).2 (k - a)).1)
      have heq : (fun j => σ (e l * r * e l) (J x j)) = J x'' := by
        funext j
        rw [hJ, hJ]
        simp only [hx''fix, ← hx']
        rw [hjetσ r x' hx'fix j.val]
        simp only [hx'']
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact LinearMap.mem_range_self J x''
      · rw [heq, hf₂, hf₂, hK, hK, hx''fix, hx'']
        simp only [zero_add, Finset.sum_range_one, Nat.sub_zero]
        rw [(hH l r (x' 0) (hx'fix 0)).1, hx']
  refine ⟨part1, part2, ?_⟩
  -- part 3: irreducible subquotients
  rintro V _ _ _ π hirr ⟨U, f, hfsurj, hU⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨x₀, hx₀U, hx₀⟩ := hfsurj v₀
  obtain ⟨l, hl⟩ := hfix x₀
  obtain ⟨b, _hb1, D, f₂, hD1, hD2, hD3⟩ := part2 l
  have hPb : ∃ k : ℕ, ∃ y ∈ D, f₂ y ∈ U ∧ (∀ j : Fin b, k ≤ j.val → y j = 0) ∧
      f (f₂ y) ≠ 0 := by
    obtain ⟨y, hyD, hy⟩ := hD2 x₀ hl
    refine ⟨b, y, hyD, by rw [hy]; exact hx₀U, fun j hj => absurd j.isLt (Nat.not_lt.mpr hj), ?_⟩
    rw [hy, hx₀]
    exact hv₀
  have hk := Nat.find_spec hPb
  have hkmin : ∀ k' < Nat.find hPb, ¬ ∃ y ∈ D, f₂ y ∈ U ∧
      (∀ j : Fin b, k' ≤ j.val → y j = 0) ∧ f (f₂ y) ≠ 0 :=
    fun k' hk' => Nat.find_min hPb hk'
  obtain ⟨y, hyD, hyU, hy0, hyne⟩ := hk
  have hk0 : Nat.find hPb ≠ 0 := by
    intro h0
    apply hyne
    have hy00 : y = 0 := funext (fun j => hy0 j (by omega))
    rw [hy00, map_zero, map_zero]
  obtain ⟨k', hk'⟩ : ∃ k', Nat.find hPb = k' + 1 := Nat.exists_eq_succ_of_ne_zero hk0
  have hk'b : k' < b := by
    by_contra hcon
    apply hkmin k' (by omega)
    exact ⟨y, hyD, hyU, fun j hj => absurd j.isLt (by omega), hyne⟩
  have hw₀B : y ⟨k', hk'b⟩ ∈ B := ((hD1 y hyD).1 ⟨k', hk'b⟩).1
  have hw₀fix : σ (e l) (y ⟨k', hk'b⟩) = y ⟨k', hk'b⟩ := ((hD1 y hyD).1 ⟨k', hk'b⟩).2
  have hf₂fix : ρ (e l) (f₂ y) = f₂ y := (hD1 y hyD).2
  have hv₁fix : π (e l) (f (f₂ y)) = f (f₂ y) := by
    rw [← (hU (e l) (f₂ y) hyU).2, hf₂fix]
  -- annihilator inclusion
  have hann : ∀ r, σ r (y ⟨k', hk'b⟩) = 0 → π r (f (f₂ y)) = 0 := by
    intro r hr
    by_contra hne
    obtain ⟨s, hs⟩ := hirr (π r (f (f₂ y))) (f (f₂ y)) hne
    obtain ⟨hmem, hint⟩ := hD3 (s * r) y hyD
    apply hkmin k' (by omega)
    refine ⟨_, hmem, ?_, ?_, ?_⟩
    · rw [hint]
      exact (hU _ _ hyU).1
    · intro j hj
      show σ (e l * (s * r) * e l) (y j) = 0
      rcases Nat.lt_or_ge k' j.val with hlt | hge
      · rw [hy0 j (by omega), map_zero]
      · have hjeq : j = ⟨k', hk'b⟩ := Fin.ext (by show j.val = k'; omega)
        rw [hjeq]
        simp only [map_mul, Module.End.mul_apply, hw₀fix, hr, map_zero]
    · rw [hint, (hU _ _ hyU).2]
      simp only [map_mul, Module.End.mul_apply, hv₁fix, hs]
      exact hyne
  obtain ⟨φw, hφw⟩ : ∃ φw : R →ₗ[ℂ] X, ∀ r, φw r = σ r (y ⟨k', hk'b⟩) :=
    ⟨{ toFun := fun r => σ r (y ⟨k', hk'b⟩)
       map_add' := fun r s => by simp only [map_add, LinearMap.add_apply]
       map_smul' := fun c r => by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] },
      fun r => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R →ₗ[ℂ] V, ∀ r, ψ r = π r (f (f₂ y)) :=
    ⟨{ toFun := fun r => π r (f (f₂ y))
       map_add' := fun r s => by simp only [map_add, LinearMap.add_apply]
       map_smul' := fun c r => by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] },
      fun r => rfl⟩
  obtain ⟨g, hg⟩ := factor_lin φw ψ (by
    intro r hr
    rw [LinearMap.mem_ker] at hr ⊢
    rw [hφw] at hr
    rw [hψ]
    exact hann r hr)
  refine ⟨LinearMap.range φw, g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, rfl⟩ := LinearMap.mem_range.mp hx
    rw [hφw]
    exact hB r _ hw₀B
  · intro v
    obtain ⟨r, hr⟩ := hirr (f (f₂ y)) v hyne
    exact ⟨φw r, LinearMap.mem_range_self φw r, by rw [hg, hψ, hr]⟩
  · intro r x hx
    obtain ⟨s, rfl⟩ := LinearMap.mem_range.mp hx
    have h1 : σ r (φw s) = φw (r * s) := by
      rw [hφw, hφw, map_mul, Module.End.mul_apply]
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact LinearMap.mem_range_self φw _
    · rw [h1, hg, hg, hψ, hψ, map_mul, Module.End.mul_apply]
