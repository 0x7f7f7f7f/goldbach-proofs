import Mathlib

namespace CameralGenus

open KaehlerDifferential

/-- Extend a derivation along a formally étale algebra by base change of differentials. -/
theorem extend {R P A : Type*} [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
    [Algebra.FormallyEtale P A] (d : Derivation R P A) :
    ∃ δ : Derivation R A A, ∀ p : P, δ (algebraMap P A p) = d p := by
  let u := (d.liftKaehlerDifferential.liftBaseChange A).comp
    (tensorKaehlerEquivOfFormallyEtale R P A).symm.toLinearMap
  refine ⟨u.compDer (D R A), ?_⟩
  intro p
  change d.liftKaehlerDifferential.liftBaseChange A
      ((tensorKaehlerEquivOfFormallyEtale R P A).symm (D R A (algebraMap P A p))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul, Derivation.liftKaehlerDifferential_comp_D]

/-- In characteristic zero the coordinate differentials remain independent
in an algebraic closure of the rational function field. -/
theorem generic_directions (k I : Type) [Field k] [CharZero k] :
    let P := MvPolynomial I k
    let K := AlgebraicClosure (FractionRing P)
    ∀ v : I → K, ∃ δ : Derivation k K K, ∀ i,
      δ (algebraMap P K (MvPolynomial.X i)) = v i := by
  intro P K v
  have : Algebra.FormallyEtale P (FractionRing P) := .of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale (FractionRing P) K := .of_isSeparable _ _
  have : Algebra.FormallyEtale P K := .comp P (FractionRing P) K
  obtain ⟨δ, he⟩ := extend (MvPolynomial.mkDerivation k v)
  exact ⟨δ, fun i => (he (MvPolynomial.X i)).trans (MvPolynomial.mkDerivation_X k v i)⟩

/-- Two independent constraints cannot be met in all directions
by changing one scalar parameter. -/
theorem incompatible {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {u v : V →ₗ[k] k} {a b : k}
    (hu : u ≠ 0) (hind : a = 0 ∨ ∀ c : k, v ≠ c • u)
    (hall : ∀ y, ∃ t, u y + a*t = 0 ∧ v y + b*t = 0) : False := by
  by_cases ha : a = 0
  · apply hu
    apply LinearMap.ext
    intro y
    obtain ⟨t, ht, _⟩ := hall y
    simpa [ha] using ht
  · apply (hind.resolve_left ha) (b/a)
    apply LinearMap.ext
    intro y
    obtain ⟨t, ht, ht'⟩ := hall y
    change v y = (b/a) * u y
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    linear_combination a * ht' - b * ht

theorem closure_involution {W : Type*} [Group W] {s : W} (hs : s * s = 1) :
    (Subgroup.closure {s} : Set W) = {1, s} := by
  ext w
  simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hw
    refine Subgroup.closure_induction (p := fun x _ => x = 1 ∨ x = s)
      (fun _ h => Or.inr h) (Or.inl rfl) ?_ ?_ hw
    · rintro _ _ _ _ (rfl | rfl) (rfl | rfl) <;> simp [hs]
    · rintro _ _ (rfl | rfl)
      · exact Or.inl inv_one
      · exact Or.inr (inv_eq_of_mul_eq_one_right hs)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_closure_singleton_self _

end CameralGenus

theorem Conjectures.LanglandsBridges.V219Part4CameralCoverAndMinusculeGenus : (by
  classical
  exact
    ∀ (d l : ℕ) (P : Set (MvPolynomial (Fin d) ℂ)),
      let good := fun h : Fin d → ℂ => ∃ p ∈ P, MvPolynomial.eval h p ≠ 0
      (∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
        (h : Fin d → K), (∀ p ∈ P, MvPolynomial.aeval h p = 0) →
        ∃ (E : (Fin d → K) →ₗ[K] (Fin l → K))
          (u v : (Fin l → K) →ₗ[K] K) (a b : K),
          Function.Surjective E ∧ u ≠ 0 ∧ (a = 0 ∨ ∀ c : K, v ≠ c • u) ∧
          ∀ D : Derivation ℂ K K, ∃ t : K,
            u (E (fun i => D (h i))) + a*t = 0 ∧
            v (E (fun i => D (h i))) + b*t = 0) →
      (∃ p ∈ P, p ≠ 0) ∧
      (∀ q : MvPolynomial (Fin d) ℂ,
        (∀ h, good h → MvPolynomial.eval h q = 0) → q = 0) ∧
      ∀ (big : Bool) (g genus : ℕ)
        (Y Ω W R X : Type) [Group W] [MulAction W Ω] [Nonempty Ω]
        [Fintype R] [Fintype X] [MulAction W X]
        (s : R → W) (Z : R → Finset Y) (branch : Set Y)
        (component : Y → Ω) (deg : Ω → ℕ) (stab : Y → Subgroup W)
        (moved : ℕ),
        2 ≤ g →
        (∀ a b : Ω, ∃ w : W, w • a = b) →
        Subgroup.closure (Set.range s) = ⊤ →
        (∀ i, s i ≠ 1 ∧ s i * s i = 1) →
        (∀ y, (y ∈ branch ↔ ∃ i, y ∈ Z i) ∧
          (∀ i j, y ∈ Z i → y ∈ Z j → i = j)) →
        (∀ y, stab y = Subgroup.closure {w | ∃ i, y ∈ Z i ∧ w = s i}) →
        (∀ y, ∀ w ∈ stab y, w • component y = component y) →
        (∀ a, 0 < deg a) →
        (∀ i a, ((Z i).filter (fun y => component y = a)).card =
          deg a * (2*g-2)) →
        Fintype.card R = (if big = true then 36 else 12) →
        Fintype.card X = (if big = true then 54 else 24) →
        (∀ x : X, (Finset.univ.filter (fun i : R => s i • x ≠ x)).card =
          (if big = true then 16 else 6)) →
        (∀ i, (Finset.univ.filter (fun x : X => s i • x ≠ x)).card = moved) →
        2*genus + 2*Fintype.card X = 2 + 2*g*Fintype.card X +
          (2*g-2)*Fintype.card R*moved →
        Subsingleton Ω ∧
        (∀ y, y ∈ branch →
          ∃ i, (stab y : Set W) = {1, s i}) ∧
        (∀ i, ∃ y ∈ branch, (stab y : Set W) = {1, s i}) ∧
        (∀ y, y ∉ branch → (stab y : Set W) = {1}) ∧
        moved = (if big = true then 24 else 12) ∧
        genus = (if big = true then 918 else 168)*(g-1)+1) := by
  classical
  intro d l P good bad
  have nonzero : ∃ p ∈ P, p ≠ 0 := by
    by_contra! hall
    let A := MvPolynomial (Fin d) ℂ
    let K := AlgebraicClosure (FractionRing A)
    let h : Fin d → K := fun i => algebraMap A K (MvPolynomial.X i)
    obtain ⟨E, u, v, a, b, hE, hu, hind, hder⟩ :=
      bad K h (fun p hp => by rw [hall p hp, map_zero])
    apply CameralGenus.incompatible (b := b) hu hind
    intro y
    obtain ⟨w, rfl⟩ := hE y
    obtain ⟨δ, hδ⟩ := CameralGenus.generic_directions ℂ (Fin d) w
    have he : (fun i => δ (h i)) = w := funext hδ
    simpa only [he] using hder δ
  refine ⟨nonzero, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, hp0⟩ := nonzero
    have hprod : p * q = 0 := by
      apply MvPolynomial.funext
      intro h
      rw [map_mul, map_zero]
      by_cases he : MvPolynomial.eval h p = 0
      · exact mul_eq_zero_of_left he _
      · exact mul_eq_zero_of_right _ (hq h ⟨p, hp, he⟩)
    exact (mul_eq_zero.mp hprod).resolve_left hp0
  · intro big g genus Y Ω W R X _ _ hΩ _ _ _ s Z branch component deg stab moved
      hg transitive generates involution branch_iff local_group fixes positive counts
      hR hX by_point by_generator hurwitz
    -- Each generator occurs above every component, so it fixes every component.
    have meets (i : R) (a : Ω) : ∃ y ∈ Z i, component y = a := by
      have hpos : 0 < ((Z i).filter (fun y => component y = a)).card := by
        rw [counts]
        exact Nat.mul_pos (positive a) (by omega)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      exact ⟨y, Finset.mem_filter.mp hy⟩
    have single : Subsingleton Ω := by
      constructor
      intro a b
      have all : Subgroup.closure (Set.range s) ≤ MulAction.stabilizer W a := by
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨i, rfl⟩
        obtain ⟨y, hy, rfl⟩ := meets i a
        apply MulAction.mem_stabilizer_iff.mpr
        apply fixes y
        rw [local_group]
        exact Subgroup.subset_closure ⟨i, hy, rfl⟩
      obtain ⟨w, hw⟩ := transitive a b
      have hwa := MulAction.mem_stabilizer_iff.mp (all (show w ∈ Subgroup.closure
          (Set.range s) by rw [generates]; exact Subgroup.mem_top w))
      exact hwa.symm.trans hw
    have on_branch (i : R) (y : Y) (hy : y ∈ Z i) :
        (stab y : Set W) = {1, s i} := by
      have he : {w | ∃ j, y ∈ Z j ∧ w = s j} = ({s i} : Set W) := by
        ext w
        constructor
        · rintro ⟨j, hj, rfl⟩
          rw [(branch_iff y).2 j i hj hy]
          exact Set.mem_singleton _
        · intro hw
          exact ⟨i, hy, hw⟩
      rw [local_group, he]
      exact CameralGenus.closure_involution (involution i).2
    refine ⟨single, ?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨i, hi⟩ := (branch_iff y).1.mp hy
      exact ⟨i, on_branch i y hi⟩
    · intro i
      obtain ⟨a⟩ := hΩ
      obtain ⟨y, hy, _⟩ := meets i a
      exact ⟨y, (branch_iff y).1.mpr ⟨i, hy⟩, on_branch i y hy⟩
    · intro y hy
      have he : {w | ∃ j, y ∈ Z j ∧ w = s j} = (∅ : Set W) := by
        apply Set.eq_empty_of_forall_notMem
        rintro w ⟨j, hj, _⟩
        exact hy ((branch_iff y).1.mpr ⟨j, hj⟩)
      rw [local_group, he, Subgroup.closure_empty]
      rfl
    · -- Count pairs consisting of a generator and a point it moves.
      have hcount := Finset.card_mul_eq_card_mul (fun (i : R) (x : X) => s i • x ≠ x)
        (s := Finset.univ) (t := Finset.univ)
        (fun i _ => by_generator i) (fun x _ => by_point x)
      rw [Finset.card_univ, Finset.card_univ, hR, hX] at hcount
      have hm : moved = (if big = true then 24 else 12) := by
        cases big <;> norm_num at hcount ⊢ <;> omega
      refine ⟨hm, ?_⟩
      rw [hR, hX, hm] at hurwitz
      cases big <;> norm_num at hurwitz ⊢ <;> omega
