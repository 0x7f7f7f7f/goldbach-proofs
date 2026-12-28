import Mathlib

theorem Conjectures.MolsTen.ThirtyThreeMomentQuantifiedRectangleCertificate : ∀ A B : Fin 10 → Fin 10 → Fin 10, Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → ∀ S T : Finset _, (∀ k ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137} : Finset ℕ), ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ k = 10 * S.card ^ k ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ k = 10 * T.card ^ k) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card := by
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
  intro S T
  refine ⟨fun k hk => ?_, hrect A B hAB S T, hrect B A (hswap A B hAB) T S⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hmoment 2 B A (hswap A B hAB) S, hmoment 2 A B hAB T⟩
  · exact ⟨hmoment 3 B A (hswap A B hAB) S, hmoment 3 A B hAB T⟩
  · exact ⟨hmoment 5 B A (hswap A B hAB) S, hmoment 5 A B hAB T⟩
  · exact ⟨hmoment 7 B A (hswap A B hAB) S, hmoment 7 A B hAB T⟩
  · exact ⟨hmoment 11 B A (hswap A B hAB) S, hmoment 11 A B hAB T⟩
  · exact ⟨hmoment 13 B A (hswap A B hAB) S, hmoment 13 A B hAB T⟩
  · exact ⟨hmoment 17 B A (hswap A B hAB) S, hmoment 17 A B hAB T⟩
  · exact ⟨hmoment 19 B A (hswap A B hAB) S, hmoment 19 A B hAB T⟩
  · exact ⟨hmoment 23 B A (hswap A B hAB) S, hmoment 23 A B hAB T⟩
  · exact ⟨hmoment 29 B A (hswap A B hAB) S, hmoment 29 A B hAB T⟩
  · exact ⟨hmoment 31 B A (hswap A B hAB) S, hmoment 31 A B hAB T⟩
  · exact ⟨hmoment 37 B A (hswap A B hAB) S, hmoment 37 A B hAB T⟩
  · exact ⟨hmoment 41 B A (hswap A B hAB) S, hmoment 41 A B hAB T⟩
  · exact ⟨hmoment 43 B A (hswap A B hAB) S, hmoment 43 A B hAB T⟩
  · exact ⟨hmoment 47 B A (hswap A B hAB) S, hmoment 47 A B hAB T⟩
  · exact ⟨hmoment 53 B A (hswap A B hAB) S, hmoment 53 A B hAB T⟩
  · exact ⟨hmoment 59 B A (hswap A B hAB) S, hmoment 59 A B hAB T⟩
  · exact ⟨hmoment 61 B A (hswap A B hAB) S, hmoment 61 A B hAB T⟩
  · exact ⟨hmoment 67 B A (hswap A B hAB) S, hmoment 67 A B hAB T⟩
  · exact ⟨hmoment 71 B A (hswap A B hAB) S, hmoment 71 A B hAB T⟩
  · exact ⟨hmoment 73 B A (hswap A B hAB) S, hmoment 73 A B hAB T⟩
  · exact ⟨hmoment 79 B A (hswap A B hAB) S, hmoment 79 A B hAB T⟩
  · exact ⟨hmoment 83 B A (hswap A B hAB) S, hmoment 83 A B hAB T⟩
  · exact ⟨hmoment 89 B A (hswap A B hAB) S, hmoment 89 A B hAB T⟩
  · exact ⟨hmoment 97 B A (hswap A B hAB) S, hmoment 97 A B hAB T⟩
  · exact ⟨hmoment 101 B A (hswap A B hAB) S, hmoment 101 A B hAB T⟩
  · exact ⟨hmoment 103 B A (hswap A B hAB) S, hmoment 103 A B hAB T⟩
  · exact ⟨hmoment 107 B A (hswap A B hAB) S, hmoment 107 A B hAB T⟩
  · exact ⟨hmoment 109 B A (hswap A B hAB) S, hmoment 109 A B hAB T⟩
  · exact ⟨hmoment 113 B A (hswap A B hAB) S, hmoment 113 A B hAB T⟩
  · exact ⟨hmoment 127 B A (hswap A B hAB) S, hmoment 127 A B hAB T⟩
  · exact ⟨hmoment 131 B A (hswap A B hAB) S, hmoment 131 A B hAB T⟩
  · exact ⟨hmoment 137 B A (hswap A B hAB) S, hmoment 137 A B hAB T⟩

