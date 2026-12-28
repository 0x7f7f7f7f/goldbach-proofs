import Mathlib

theorem Conjectures.MolsTen.OctMomentCrossPairRigidityCertificate : ∀ (A B C D : Fin 10 → Fin 10 → Fin 10), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → (∀ i, Function.Bijective (C i)) → (∀ j, Function.Bijective fun i => C i j) → (∀ i, Function.Bijective (D i)) → (∀ j, Function.Bijective fun i => D i j) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → (∀ S T U : Finset _, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∨ B p.1 p.2 ∈ T ∨ C p.1 p.2 ∈ U).card + (S.card * T.card + S.card * U.card + T.card * U.card) = 10 * (S.card + T.card + U.card) + (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U).card) ∧ (∀ S T U : Finset _, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 ∉ S ∧ C p.1 p.2 ∉ T ∧ D p.1 p.2 ∉ U).card + (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 ∈ S ∧ C p.1 p.2 ∈ T ∧ D p.1 p.2 ∈ U).card + 10 * (S.card + T.card + U.card) = 100 + (S.card * T.card + S.card * U.card + T.card * U.card)) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 19) = 10 * T.card ^ 19 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 53) = 10 * T.card ^ 53 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 103) = 10 * T.card ^ 103 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 167) = 10 * T.card ^ 167 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 233) = 10 * T.card ^ 233 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 307) = 10 * T.card ^ 307 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 379) = 10 * T.card ^ 379 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 449) = 10 * T.card ^ 449 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 19) = 10 * S.card ^ 19 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 53) = 10 * S.card ^ 53 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 103) = 10 * S.card ^ 103 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 167) = 10 * S.card ^ 167 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 233) = 10 * S.card ^ 233 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 307) = 10 * S.card ^ 307 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 379) = 10 * S.card ^ 379 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 449) = 10 * S.card ^ 449) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 19) = 10 * T.card ^ 19 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 53) = 10 * T.card ^ 53 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 103) = 10 * T.card ^ 103 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 167) = 10 * T.card ^ 167 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 233) = 10 * T.card ^ 233 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 307) = 10 * T.card ^ 307 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 379) = 10 * T.card ^ 379 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 449) = 10 * T.card ^ 449 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 19) = 10 * S.card ^ 19 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 53) = 10 * S.card ^ 53 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 103) = 10 * S.card ^ 103 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 167) = 10 * S.card ^ 167 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 233) = 10 * S.card ^ 233 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 307) = 10 * S.card ^ 307 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 379) = 10 * S.card ^ 379 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 449) = 10 * S.card ^ 449) := by
  intro A B C D _ _ _ _ _ _ _ _ hAB hAC hAD hBC hBD hCD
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
  have hunion3 : ∀ X Y Z : Fin 10 → Fin 10 → Fin 10,
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Z p.1 p.2)) →
      Function.Injective (fun p : Fin 10 × Fin 10 => (Y p.1 p.2, Z p.1 p.2)) →
      ∀ S T U : Finset (Fin 10),
      (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          X p.1 p.2 ∈ S ∨ Y p.1 p.2 ∈ T ∨ Z p.1 p.2 ∈ U).card +
        (S.card * T.card + S.card * U.card + T.card * U.card) =
        10 * (S.card + T.card + U.card) +
        (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T ∧ Z p.1 p.2 ∈ U).card := by
    intro X Y Z hXY hXZ hYZ S T U
    have hpt : (∑ p : Fin 10 × Fin 10,
          (if X p.1 p.2 ∈ S ∨ Y p.1 p.2 ∈ T ∨ Z p.1 p.2 ∈ U then (1 : ℤ) else 0)) +
        ((∑ p : Fin 10 × Fin 10,
            (if X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T then (1 : ℤ) else 0)) +
          (∑ p : Fin 10 × Fin 10,
            (if X p.1 p.2 ∈ S ∧ Z p.1 p.2 ∈ U then (1 : ℤ) else 0)) +
          (∑ p : Fin 10 × Fin 10,
            (if Y p.1 p.2 ∈ T ∧ Z p.1 p.2 ∈ U then (1 : ℤ) else 0))) =
        ((∑ p : Fin 10 × Fin 10, (if X p.1 p.2 ∈ S then (1 : ℤ) else 0)) +
          (∑ p : Fin 10 × Fin 10, (if Y p.1 p.2 ∈ T then (1 : ℤ) else 0)) +
          (∑ p : Fin 10 × Fin 10, (if Z p.1 p.2 ∈ U then (1 : ℤ) else 0))) +
        (∑ p : Fin 10 × Fin 10,
          (if X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T ∧ Z p.1 p.2 ∈ U then (1 : ℤ) else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h1 : X p.1 p.2 ∈ S <;> by_cases h2 : Y p.1 p.2 ∈ T <;>
        by_cases h3 : Z p.1 p.2 ∈ U <;> simp [h1, h2, h3]
    rw [← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ,
      hrect X Y hXY S T, hrect X Z hXZ S U, hrect Y Z hYZ T U, hfiber X Y hXY S,
      hfiber Y X (hswap X Y hXY) T, hfiber Z X (hswap X Z hXZ) U] at hpt
    have hgoal : (((Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            X p.1 p.2 ∈ S ∨ Y p.1 p.2 ∈ T ∨ Z p.1 p.2 ∈ U).card +
          (S.card * T.card + S.card * U.card + T.card * U.card) : ℕ) : ℤ) =
        ((10 * (S.card + T.card + U.card) +
          (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T ∧ Z p.1 p.2 ∈ U).card : ℕ) : ℤ) := by
      push_cast
      push_cast at hpt
      linarith [hpt]
    exact_mod_cast hgoal
  have hcomp2 : ∀ X Y : Fin 10 → Fin 10 → Fin 10,
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      ∀ S T : Finset (Fin 10),
      (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          X p.1 p.2 ∉ S ∧ Y p.1 p.2 ∉ T).card = (10 - S.card) * (10 - T.card) := by
    intro X Y h S T
    have hset : (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            X p.1 p.2 ∉ S ∧ Y p.1 p.2 ∉ T) =
          (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            X p.1 p.2 ∈ Sᶜ ∧ Y p.1 p.2 ∈ Tᶜ) := by
      ext p
      simp [Finset.mem_compl]
    rw [hset, hrect X Y h Sᶜ Tᶜ, Finset.card_compl, Finset.card_compl, Fintype.card_fin]
  have hcomp3 : ∀ X Y Z : Fin 10 → Fin 10 → Fin 10,
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Z p.1 p.2)) →
      Function.Injective (fun p : Fin 10 × Fin 10 => (Y p.1 p.2, Z p.1 p.2)) →
      ∀ S T U : Finset (Fin 10),
      (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          X p.1 p.2 ∉ S ∧ Y p.1 p.2 ∉ T ∧ Z p.1 p.2 ∉ U).card +
        (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T ∧ Z p.1 p.2 ∈ U).card +
        10 * (S.card + T.card + U.card) =
        100 + (S.card * T.card + S.card * U.card + T.card * U.card) := by
    intro X Y Z hXY hXZ hYZ S T U
    have hpt : ((∑ p : Fin 10 × Fin 10,
          (if X p.1 p.2 ∉ S ∧ Y p.1 p.2 ∉ T ∧ Z p.1 p.2 ∉ U then (1 : ℤ) else 0)) +
        (∑ p : Fin 10 × Fin 10,
          (if X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T ∧ Z p.1 p.2 ∈ U then (1 : ℤ) else 0))) +
        ((∑ p : Fin 10 × Fin 10, (if X p.1 p.2 ∈ S then (1 : ℤ) else 0)) +
          (∑ p : Fin 10 × Fin 10, (if Y p.1 p.2 ∈ T then (1 : ℤ) else 0)) +
          (∑ p : Fin 10 × Fin 10, (if Z p.1 p.2 ∈ U then (1 : ℤ) else 0))) =
        (∑ _p : Fin 10 × Fin 10, (1 : ℤ)) +
        ((∑ p : Fin 10 × Fin 10,
            (if X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T then (1 : ℤ) else 0)) +
          (∑ p : Fin 10 × Fin 10,
            (if X p.1 p.2 ∈ S ∧ Z p.1 p.2 ∈ U then (1 : ℤ) else 0)) +
          (∑ p : Fin 10 × Fin 10,
            (if Y p.1 p.2 ∈ T ∧ Z p.1 p.2 ∈ U then (1 : ℤ) else 0))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h1 : X p.1 p.2 ∈ S <;> by_cases h2 : Y p.1 p.2 ∈ T <;>
        by_cases h3 : Z p.1 p.2 ∈ U <;> simp [h1, h2, h3]
    rw [← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ, ← hcardZ,
      hrect X Y hXY S T, hrect X Z hXZ S U, hrect Y Z hYZ T U, hfiber X Y hXY S,
      hfiber Y X (hswap X Y hXY) T, hfiber Z X (hswap X Z hXZ) U] at hpt
    have htotal : (∑ _p : Fin 10 × Fin 10, (1 : ℤ)) = 100 := by simp
    rw [htotal] at hpt
    have hgoal : (((Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            X p.1 p.2 ∉ S ∧ Y p.1 p.2 ∉ T ∧ Z p.1 p.2 ∉ U).card +
          (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T ∧ Z p.1 p.2 ∈ U).card +
          10 * (S.card + T.card + U.card) : ℕ) : ℤ) =
        ((100 + (S.card * T.card + S.card * U.card + T.card * U.card) : ℕ) : ℤ) := by
      push_cast
      push_cast at hpt
      linarith [hpt]
    exact_mod_cast hgoal
  have hmoment : ∀ (k : ℕ) (X Y : Fin 10 → Fin 10 → Fin 10),
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      ∀ T : Finset (Fin 10),
      (∑ a : Fin 10, ((Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T).card) ^ k) = 10 * T.card ^ k := by
    intro k X Y h T
    have hfiber : ∀ a : Fin 10,
        (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T).card = T.card := by
      intro a
      have hset : (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T) =
          (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            X p.1 p.2 ∈ ({a} : Finset (Fin 10)) ∧ Y p.1 p.2 ∈ T) := by
        ext p
        simp
      rw [hset, hrect X Y h {a} T, Finset.card_singleton, one_mul]
    calc (∑ a : Fin 10, ((Finset.univ.filter fun p : Fin 10 × Fin 10 =>
            X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T).card) ^ k)
        = ∑ _a : Fin 10, T.card ^ k :=
          Finset.sum_congr rfl fun a _ => by rw [hfiber a]
      _ = 10 * T.card ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨hunion3 A B C hAB hAC hBC, hcomp3 B C D hBC hBD hCD,
    (fun S T => ⟨hmoment 19 A C hAC T, hmoment 53 A C hAC T, hmoment 103 A C hAC T, hmoment 167 A C hAC T, hmoment 233 A C hAC T, hmoment 307 A C hAC T, hmoment 379 A C hAC T, hmoment 449 A C hAC T, hmoment 19 C A (hswap A C hAC) S, hmoment 53 C A (hswap A C hAC) S, hmoment 103 C A (hswap A C hAC) S, hmoment 167 C A (hswap A C hAC) S, hmoment 233 C A (hswap A C hAC) S, hmoment 307 C A (hswap A C hAC) S, hmoment 379 C A (hswap A C hAC) S, hmoment 449 C A (hswap A C hAC) S⟩), (fun S T => ⟨hmoment 19 B D hBD T, hmoment 53 B D hBD T, hmoment 103 B D hBD T, hmoment 167 B D hBD T, hmoment 233 B D hBD T, hmoment 307 B D hBD T, hmoment 379 B D hBD T, hmoment 449 B D hBD T, hmoment 19 D B (hswap B D hBD) S, hmoment 53 D B (hswap B D hBD) S, hmoment 103 D B (hswap B D hBD) S, hmoment 167 D B (hswap B D hBD) S, hmoment 233 D B (hswap B D hBD) S, hmoment 307 D B (hswap B D hBD) S, hmoment 379 D B (hswap B D hBD) S, hmoment 449 D B (hswap B D hBD) S⟩)⟩

