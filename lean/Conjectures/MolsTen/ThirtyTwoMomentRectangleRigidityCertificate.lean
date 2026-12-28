import Mathlib

theorem Conjectures.MolsTen.ThirtyTwoMomentRectangleRigidityCertificate : ∀ A B : Fin 10 → Fin 10 → Fin 10, Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → ∀ S T : Finset _, ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 2 = 10 * S.card ^ 2 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 3 = 10 * S.card ^ 3 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 5 = 10 * S.card ^ 5 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 7 = 10 * S.card ^ 7 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 11 = 10 * S.card ^ 11 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 13 = 10 * S.card ^ 13 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 17 = 10 * S.card ^ 17 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 19 = 10 * S.card ^ 19 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 23 = 10 * S.card ^ 23 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 29 = 10 * S.card ^ 29 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 31 = 10 * S.card ^ 31 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 37 = 10 * S.card ^ 37 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 41 = 10 * S.card ^ 41 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 43 = 10 * S.card ^ 43 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 47 = 10 * S.card ^ 47 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 53 = 10 * S.card ^ 53 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 59 = 10 * S.card ^ 59 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 61 = 10 * S.card ^ 61 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 67 = 10 * S.card ^ 67 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 71 = 10 * S.card ^ 71 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 73 = 10 * S.card ^ 73 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 79 = 10 * S.card ^ 79 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 83 = 10 * S.card ^ 83 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 89 = 10 * S.card ^ 89 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 97 = 10 * S.card ^ 97 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 101 = 10 * S.card ^ 101 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 103 = 10 * S.card ^ 103 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 107 = 10 * S.card ^ 107 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 109 = 10 * S.card ^ 109 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 113 = 10 * S.card ^ 113 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 127 = 10 * S.card ^ 127 ∧ ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 131 = 10 * S.card ^ 131 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 2 = 10 * T.card ^ 2 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 3 = 10 * T.card ^ 3 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 5 = 10 * T.card ^ 5 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 7 = 10 * T.card ^ 7 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 11 = 10 * T.card ^ 11 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 13 = 10 * T.card ^ 13 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 17 = 10 * T.card ^ 17 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 19 = 10 * T.card ^ 19 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 23 = 10 * T.card ^ 23 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 29 = 10 * T.card ^ 29 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 31 = 10 * T.card ^ 31 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 37 = 10 * T.card ^ 37 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 41 = 10 * T.card ^ 41 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 43 = 10 * T.card ^ 43 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 47 = 10 * T.card ^ 47 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 53 = 10 * T.card ^ 53 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 59 = 10 * T.card ^ 59 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 61 = 10 * T.card ^ 61 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 67 = 10 * T.card ^ 67 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 71 = 10 * T.card ^ 71 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 73 = 10 * T.card ^ 73 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 79 = 10 * T.card ^ 79 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 83 = 10 * T.card ^ 83 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 89 = 10 * T.card ^ 89 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 97 = 10 * T.card ^ 97 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 101 = 10 * T.card ^ 101 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 103 = 10 * T.card ^ 103 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 107 = 10 * T.card ^ 107 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 109 = 10 * T.card ^ 109 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 113 = 10 * T.card ^ 113 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 127 = 10 * T.card ^ 127 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 131 = 10 * T.card ^ 131 ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card := by
  intro A B hAB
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
  exact fun S T => ⟨hmoment 2 B A (hswap A B hAB) S, hmoment 3 B A (hswap A B hAB) S, hmoment 5 B A (hswap A B hAB) S, hmoment 7 B A (hswap A B hAB) S, hmoment 11 B A (hswap A B hAB) S, hmoment 13 B A (hswap A B hAB) S, hmoment 17 B A (hswap A B hAB) S, hmoment 19 B A (hswap A B hAB) S, hmoment 23 B A (hswap A B hAB) S, hmoment 29 B A (hswap A B hAB) S, hmoment 31 B A (hswap A B hAB) S, hmoment 37 B A (hswap A B hAB) S, hmoment 41 B A (hswap A B hAB) S, hmoment 43 B A (hswap A B hAB) S, hmoment 47 B A (hswap A B hAB) S, hmoment 53 B A (hswap A B hAB) S, hmoment 59 B A (hswap A B hAB) S, hmoment 61 B A (hswap A B hAB) S, hmoment 67 B A (hswap A B hAB) S, hmoment 71 B A (hswap A B hAB) S, hmoment 73 B A (hswap A B hAB) S, hmoment 79 B A (hswap A B hAB) S, hmoment 83 B A (hswap A B hAB) S, hmoment 89 B A (hswap A B hAB) S, hmoment 97 B A (hswap A B hAB) S, hmoment 101 B A (hswap A B hAB) S, hmoment 103 B A (hswap A B hAB) S, hmoment 107 B A (hswap A B hAB) S, hmoment 109 B A (hswap A B hAB) S, hmoment 113 B A (hswap A B hAB) S, hmoment 127 B A (hswap A B hAB) S, hmoment 131 B A (hswap A B hAB) S, hmoment 2 A B hAB T, hmoment 3 A B hAB T, hmoment 5 A B hAB T, hmoment 7 A B hAB T, hmoment 11 A B hAB T, hmoment 13 A B hAB T, hmoment 17 A B hAB T, hmoment 19 A B hAB T, hmoment 23 A B hAB T, hmoment 29 A B hAB T, hmoment 31 A B hAB T, hmoment 37 A B hAB T, hmoment 41 A B hAB T, hmoment 43 A B hAB T, hmoment 47 A B hAB T, hmoment 53 A B hAB T, hmoment 59 A B hAB T, hmoment 61 A B hAB T, hmoment 67 A B hAB T, hmoment 71 A B hAB T, hmoment 73 A B hAB T, hmoment 79 A B hAB T, hmoment 83 A B hAB T, hmoment 89 A B hAB T, hmoment 97 A B hAB T, hmoment 101 A B hAB T, hmoment 103 A B hAB T, hmoment 107 A B hAB T, hmoment 109 A B hAB T, hmoment 113 A B hAB T, hmoment 127 A B hAB T, hmoment 131 A B hAB T, hrect A B hAB S T, hrect B A (hswap A B hAB) T S⟩

