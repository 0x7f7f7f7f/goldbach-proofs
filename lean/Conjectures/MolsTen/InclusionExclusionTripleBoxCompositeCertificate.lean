import Mathlib

theorem Conjectures.MolsTen.InclusionExclusionTripleBoxCompositeCertificate : ∀ (A B C : Fin 10 → Fin 10 → Fin 10), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → (∀ i, Function.Bijective (C i)) → (∀ j, Function.Bijective fun i => C i j) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → (∀ S T : Finset (Fin 10), (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∨ B p.1 p.2 ∈ T).card + S.card * T.card = 10 * S.card + 10 * T.card) ∧ (∀ S T : Finset (Fin 10), (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∨ C p.1 p.2 ∈ T).card + S.card * T.card = 10 * S.card + 10 * T.card) ∧ (∀ S T : Finset (Fin 10), (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 ∈ S ∨ C p.1 p.2 ∈ T).card + S.card * T.card = 10 * S.card + 10 * T.card) ∧ (∀ S T : Finset (Fin 10), (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∉ S ∧ B p.1 p.2 ∈ T).card = (10 - S.card) * T.card ∧ (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∉ T).card = S.card * (10 - T.card)) ∧ (∀ S T U : Finset (Fin 10), (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∨ B p.1 p.2 ∈ T ∨ C p.1 p.2 ∈ U).card + (S.card * T.card + S.card * U.card + T.card * U.card) = 10 * (S.card + T.card + U.card) + (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U).card) := by
  intro A B C _ _ _ _ _ _ hAB hAC hBC
  have hrect : ∀ X Y : Fin 10 → Fin 10 → Fin 10,
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      ∀ S T : Finset (Fin 10),
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T).card =
        S.card * T.card := by
    intro X Y h S T
    have hbij : Function.Bijective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨h, by simp⟩
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (X p.1 p.2, Y p.1 p.2))
    · intro p hp
      obtain ⟨-, hpS, hpT⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨hpS, hpT⟩
    · intro p _ q _ hpq
      exact h hpq
    · intro t ht
      obtain ⟨htS, htT⟩ := Finset.mem_product.mp ht
      obtain ⟨p, hp⟩ := hbij.surjective t
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, ?_⟩, hp⟩
      · have h1 : X p.1 p.2 = t.1 := congrArg Prod.fst hp
        rw [h1]; exact htS
      · have h2 : Y p.1 p.2 = t.2 := congrArg Prod.snd hp
        rw [h2]; exact htT
  have hfiber : ∀ X Y : Fin 10 → Fin 10 → Fin 10,
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      ∀ S : Finset (Fin 10),
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 ∈ S).card = 10 * S.card := by
    intro X Y h S
    have h1 := hrect X Y h S Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, and_true] at h1
    rw [h1, mul_comm]
  have hswap : ∀ X Y : Fin 10 → Fin 10 → Fin 10,
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      Function.Injective (fun p : Fin 10 × Fin 10 => (Y p.1 p.2, X p.1 p.2)) :=
    fun X Y h p q hpq => h (Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))
  have hcardZ : ∀ (P : Fin 10 × Fin 10 → Prop) [DecidablePred P],
      ((Finset.univ.filter P).card : ℤ) =
        ∑ p : Fin 10 × Fin 10, (if P p then (1 : ℤ) else 0) := by
    intro P _
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : P p <;> simp [hp]
  have hunion2 : ∀ X Y : Fin 10 → Fin 10 → Fin 10,
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      ∀ S T : Finset (Fin 10),
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 ∈ S ∨ Y p.1 p.2 ∈ T).card +
        S.card * T.card = 10 * S.card + 10 * T.card := by
    intro X Y h S T
    have hpt : (∑ p : Fin 10 × Fin 10,
          (if X p.1 p.2 ∈ S ∨ Y p.1 p.2 ∈ T then (1 : ℤ) else 0)) +
        (∑ p : Fin 10 × Fin 10,
          (if X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T then (1 : ℤ) else 0)) =
        (∑ p : Fin 10 × Fin 10, (if X p.1 p.2 ∈ S then (1 : ℤ) else 0)) +
        (∑ p : Fin 10 × Fin 10, (if Y p.1 p.2 ∈ T then (1 : ℤ) else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h1 : X p.1 p.2 ∈ S <;> by_cases h2 : Y p.1 p.2 ∈ T <;> simp [h1, h2]
    rw [← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, hrect X Y h S T, hfiber X Y h S,
      hfiber Y X (hswap X Y h) T] at hpt
    exact_mod_cast hpt
  refine ⟨hunion2 A B hAB, hunion2 A C hAC, hunion2 B C hBC, ?_, ?_⟩
  · intro S T
    constructor
    · have hset : (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            A p.1 p.2 ∉ S ∧ B p.1 p.2 ∈ T) =
          (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            A p.1 p.2 ∈ Sᶜ ∧ B p.1 p.2 ∈ T) := by
        ext p
        simp [Finset.mem_compl]
      rw [hset, hrect A B hAB Sᶜ T, Finset.card_compl, Fintype.card_fin]
    · have hset : (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            A p.1 p.2 ∈ S ∧ B p.1 p.2 ∉ T) =
          (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ Tᶜ) := by
        ext p
        simp [Finset.mem_compl]
      rw [hset, hrect A B hAB S Tᶜ, Finset.card_compl, Fintype.card_fin]
  · intro S T U
    have hpt : (∑ p : Fin 10 × Fin 10,
          (if A p.1 p.2 ∈ S ∨ B p.1 p.2 ∈ T ∨ C p.1 p.2 ∈ U then (1 : ℤ) else 0)) +
        ((∑ p : Fin 10 × Fin 10,
            (if A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T then (1 : ℤ) else 0)) +
          (∑ p : Fin 10 × Fin 10,
            (if A p.1 p.2 ∈ S ∧ C p.1 p.2 ∈ U then (1 : ℤ) else 0)) +
          (∑ p : Fin 10 × Fin 10,
            (if B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U then (1 : ℤ) else 0))) =
        ((∑ p : Fin 10 × Fin 10, (if A p.1 p.2 ∈ S then (1 : ℤ) else 0)) +
          (∑ p : Fin 10 × Fin 10, (if B p.1 p.2 ∈ T then (1 : ℤ) else 0)) +
          (∑ p : Fin 10 × Fin 10, (if C p.1 p.2 ∈ U then (1 : ℤ) else 0))) +
        (∑ p : Fin 10 × Fin 10,
          (if A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U then (1 : ℤ) else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h1 : A p.1 p.2 ∈ S <;> by_cases h2 : B p.1 p.2 ∈ T <;>
        by_cases h3 : C p.1 p.2 ∈ U <;> simp [h1, h2, h3]
    rw [← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ,
      hrect A B hAB S T, hrect A C hAC S U, hrect B C hBC T U, hfiber A B hAB S,
      hfiber B A (hswap A B hAB) T, hfiber C A (hswap A C hAC) U] at hpt
    have hgoal : (((Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            A p.1 p.2 ∈ S ∨ B p.1 p.2 ∈ T ∨ C p.1 p.2 ∈ U).card +
          (S.card * T.card + S.card * U.card + T.card * U.card) : ℕ) : ℤ) =
        ((10 * (S.card + T.card + U.card) +
          (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U).card : ℕ) : ℤ) := by
      push_cast
      push_cast at hpt
      linarith [hpt]
    exact_mod_cast hgoal
