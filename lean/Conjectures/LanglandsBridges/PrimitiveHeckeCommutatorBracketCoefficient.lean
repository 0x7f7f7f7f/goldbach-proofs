import Mathlib

theorem Conjectures.LanglandsBridges.PrimitiveHeckeCommutatorBracketCoefficient : (by
  classical
  exact
    ∀ (k K O D V U G L B P A X : Type) [Field k] [CharZero k]
      [AddCommGroup K] [Module k K] [AddCommGroup O] [Module k O]
      [AddCommGroup D] [Module k D] [AddCommGroup V] [Module k V]
      [AddCommGroup U] [Module k U] [AddCommGroup G] [Module k G]
      [AddCommGroup L] [Module k L] [AddCommGroup B] [Module k B]
      [AddCommGroup P] [Module k P] [AddCommGroup A] [Module k A]
      [AddCommGroup X] [Module k X]
      (g r t : ℕ), 1 < g →
      ∀ (loc : K →ₗ[k] O) (gysin : D →ₗ[k] K)
        (lead : D →ₗ[k] (Fin 7 → k))
        (J : D) (c c' : K)
        (br : V →ₗ[k] Module.End k V) (form : V →ₗ[k] Module.Dual k V)
        (fiber : U →ₗ[k] V →ₗ[k] Module.End k V)
        (adj : U) (second : D →ₗ[k] U)
        (uncut : K →ₗ[k] G) (generic : L →ₗ[k] G) (a a' : L)
        (mixed : L →ₗ[k] Matrix (Fin r) (Fin t) k)
        (ord : B →ₗ[k] P) (alpha : B →ₗ[k] A)
        (hecke base : A →ₗ[k] X)
        (cup : U →ₗ[k] P →ₗ[k] X) (integrate : B →ₗ[k] K →ₗ[k] X),
        LinearMap.range gysin = LinearMap.ker loc → loc c = loc c' →
        Function.Injective lead →
        (∀ d i, (i ≠ 3 → lead d i = 0)) →
        J ≠ 0 → Function.Injective form → Function.Injective fiber →
        fiber adj = br →
        (∀ x y z, form x (br y z) = form (br z x) y) →
        (∀ x y z, form (fiber (second J) z x) y = form x (br y z)) →
        Function.Injective generic →
        generic a = uncut c → generic a' = uncut c' →
        mixed a' = 0 →
        (∀ (n : ℕ) (u : Fin n → Fin r → k) (v : Fin n → Fin t → k),
          ((∀ i j, mixed a i j = ∑ q, u q i * v q j) → 266 * (g-1) ≤ n)) →
        (∀ b, integrate b c = hecke (alpha b)) →
        (∀ b, integrate b c' = base (alpha b)) →
        (∀ b d, integrate b (gysin d) = cup (second d) (ord b)) →
        second J = adj ∧
        ∃ s : k, s ≠ 0 ∧ c - c' = s • gysin J ∧
          ∀ b, hecke (alpha b) = base (alpha b) + s • cup adj (ord b)) := by
  intro k K O D V U G L B P A X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    g r t hg loc gysin lead J c c' br form fiber adj second uncut generic a a' mixed ord alpha
    hecke base cup integrate hrange hloc hlead hlead3 hJ hform hfiber hadj hbr hsec hgen hga
    hga' hmix hrank hint hint' hgys
  -- the fibre class of the Gysin generator is the adjoint class
  have hsecJ : second J = adj := by
    apply hfiber
    rw [hadj]
    refine LinearMap.ext fun z => LinearMap.ext fun x => ?_
    apply hform
    refine LinearMap.ext fun y => ?_
    rw [hsec x y z]
    exact hbr x y z
  -- the difference of the two orders lies in the Gysin image
  obtain ⟨d, hd⟩ : ∃ d, gysin d = c - c' := by
    have hmem : c - c' ∈ LinearMap.ker loc := by
      rw [LinearMap.mem_ker, map_sub, hloc, sub_self]
    rw [← hrange] at hmem
    exact LinearMap.mem_range.mp hmem
  -- the leading coordinate of the generator is nonzero
  have hJ3 : lead J 3 ≠ 0 := by
    intro h0
    apply hJ
    apply hlead
    rw [map_zero]
    funext i
    by_cases hi : i = 3
    · subst hi
      simpa using h0
    · simpa using hlead3 J i hi
  obtain ⟨s, hsd⟩ : ∃ s : k, s * lead J 3 = lead d 3 :=
    ⟨lead d 3 / lead J 3, by field_simp⟩
  have hdJ : d = s • J := by
    apply hlead
    rw [map_smul]
    funext i
    by_cases hi : i = 3
    · subst hi
      rw [Pi.smul_apply, smul_eq_mul, hsd]
    · rw [Pi.smul_apply, hlead3 d i hi, hlead3 J i hi, smul_zero]
  refine ⟨hsecJ, s, ?_, ?_, ?_⟩
  · intro hs0
    have hcc : c = c' := by
      rw [← sub_eq_zero, ← hd, hdJ, hs0, zero_smul, map_zero]
    have haa : a = a' := hgen (by rw [hga, hga', hcc])
    have h0 := hrank 0 (fun _ _ => 0) (fun _ _ => 0) (by
      intro i j
      rw [haa, hmix]
      simp)
    omega
  · rw [← hd, hdJ, map_smul]
  · intro b
    have hcc' : c = c' + s • gysin J := by
      rw [← map_smul, ← hdJ, hd]
      abel
    rw [← hint b, ← hint' b, hcc', map_add, map_smul, hgys b J, hsecJ]
