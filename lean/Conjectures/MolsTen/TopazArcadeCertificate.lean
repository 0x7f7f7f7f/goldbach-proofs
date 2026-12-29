import Mathlib

theorem Conjectures.MolsTen.TopazArcadeCertificate : ∀ A B C D E : Fin 10 → Fin 10 → Fin 10, (((((∀ i, Function.Injective (A i)) ∧ (∀ j, Function.Bijective fun i => A i j)) ∧ ((∀ i, Function.Injective (B i)) ∧ (∀ j, Function.Injective fun i => B i j))) ∧ ((∀ i, Function.Injective (C i)) ∧ (∀ j, Function.Surjective fun i => C i j))) ∧ (((∀ i, Function.Bijective (D i)) ∧ (∀ j, Function.Injective fun i => D i j)) ∧ ((∀ i, Function.Injective (E i)) ∧ (∀ j, Function.Injective fun i => E i j)))) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (D p.1 p.2, E p.1 p.2)) → ∀ S T U V W X Y Z : Finset _, ((((((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 34 = 10 * S.card ^ 34 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 34 = 10 * T.card ^ 34) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 38 = 10 * S.card ^ 38 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 38 = 10 * T.card ^ 38)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 42 = 10 * S.card ^ 42 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 42 = 10 * T.card ^ 42)) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 46 = 10 * S.card ^ 46 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 46 = 10 * T.card ^ 46) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 52 = 10 * S.card ^ 52 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 52 = 10 * T.card ^ 52))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∉ S ∧ B i j ∉ T).card = (10 - S.card) * (10 - T.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ T ∧ A i j ∉ S).card = (10 - T.card) * (10 - S.card)))) ∧ (((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 34 = 10 * U.card ^ 34 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 34 = 10 * V.card ^ 34) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 38 = 10 * U.card ^ 38 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 38 = 10 * V.card ^ 38)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 42 = 10 * U.card ^ 42 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 42 = 10 * V.card ^ 42)) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 46 = 10 * U.card ^ 46 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 46 = 10 * V.card ^ 46) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 52 = 10 * U.card ^ 52 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 52 = 10 * V.card ^ 52))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ U ∧ C i j ∈ V).card = U.card * V.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ V ∧ B i j ∈ U).card = V.card * U.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ U ∧ C i j ∉ V).card = (10 - U.card) * (10 - V.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ V ∧ B i j ∉ U).card = (10 - V.card) * (10 - U.card))))) ∧ (((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 34 = 10 * W.card ^ 34 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 34 = 10 * X.card ^ 34) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 38 = 10 * W.card ^ 38 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 38 = 10 * X.card ^ 38)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 42 = 10 * W.card ^ 42 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 42 = 10 * X.card ^ 42)) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 46 = 10 * W.card ^ 46 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 46 = 10 * X.card ^ 46) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 52 = 10 * W.card ^ 52 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 52 = 10 * X.card ^ 52))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ W ∧ D i j ∈ X).card = W.card * X.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ X ∧ C i j ∈ W).card = X.card * W.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ W ∧ D i j ∉ X).card = (10 - W.card) * (10 - X.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ X ∧ C i j ∉ W).card = (10 - X.card) * (10 - W.card))))) ∧ (((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 34 = 10 * Y.card ^ 34 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 34 = 10 * Z.card ^ 34) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 38 = 10 * Y.card ^ 38 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 38 = 10 * Z.card ^ 38)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 42 = 10 * Y.card ^ 42 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 42 = 10 * Z.card ^ 42)) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 46 = 10 * Y.card ^ 46 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 46 = 10 * Z.card ^ 46) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 52 = 10 * Y.card ^ 52 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 52 = 10 * Z.card ^ 52))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ Y ∧ E i j ∈ Z).card = Y.card * Z.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∈ Z ∧ D i j ∈ Y).card = Z.card * Y.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ Y ∧ E i j ∉ Z).card = (10 - Y.card) * (10 - Z.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∉ Z ∧ D i j ∉ Y).card = (10 - Z.card) * (10 - Y.card))))) := by
  intro A B C D E _hmix hAB hBC hCD hDE
  have hABi := hAB
  have hBCi := hBC
  have hCDi := hCD
  have hDEi := hDE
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
  have hswap : ∀ X Y : Fin 10 → Fin 10 → Fin 10,
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      Function.Injective (fun p : Fin 10 × Fin 10 => (Y p.1 p.2, X p.1 p.2)) :=
    fun X Y h p q hpq => h (Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))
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
  intro S T U V W X Y Z
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hmoment 34 B A (hswap A B hABi) S, hmoment 34 A B hABi T⟩, ⟨hmoment 38 B A (hswap A B hABi) S, hmoment 38 A B hABi T⟩⟩, ⟨hmoment 42 B A (hswap A B hABi) S, hmoment 42 A B hABi T⟩⟩, ⟨⟨hmoment 46 B A (hswap A B hABi) S, hmoment 46 A B hABi T⟩, ⟨hmoment 52 B A (hswap A B hABi) S, hmoment 52 A B hABi T⟩⟩⟩, ⟨⟨hrect A B hABi S T, hrect B A (hswap A B hABi) T S⟩, ⟨hcomp2 A B hABi S T, hcomp2 B A (hswap A B hABi) T S⟩⟩⟩, ⟨⟨⟨⟨⟨hmoment 34 C B (hswap B C hBCi) U, hmoment 34 B C hBCi V⟩, ⟨hmoment 38 C B (hswap B C hBCi) U, hmoment 38 B C hBCi V⟩⟩, ⟨hmoment 42 C B (hswap B C hBCi) U, hmoment 42 B C hBCi V⟩⟩, ⟨⟨hmoment 46 C B (hswap B C hBCi) U, hmoment 46 B C hBCi V⟩, ⟨hmoment 52 C B (hswap B C hBCi) U, hmoment 52 B C hBCi V⟩⟩⟩, ⟨⟨hrect B C hBCi U V, hrect C B (hswap B C hBCi) V U⟩, ⟨hcomp2 B C hBCi U V, hcomp2 C B (hswap B C hBCi) V U⟩⟩⟩⟩, ⟨⟨⟨⟨⟨hmoment 34 D C (hswap C D hCDi) W, hmoment 34 C D hCDi X⟩, ⟨hmoment 38 D C (hswap C D hCDi) W, hmoment 38 C D hCDi X⟩⟩, ⟨hmoment 42 D C (hswap C D hCDi) W, hmoment 42 C D hCDi X⟩⟩, ⟨⟨hmoment 46 D C (hswap C D hCDi) W, hmoment 46 C D hCDi X⟩, ⟨hmoment 52 D C (hswap C D hCDi) W, hmoment 52 C D hCDi X⟩⟩⟩, ⟨⟨hrect C D hCDi W X, hrect D C (hswap C D hCDi) X W⟩, ⟨hcomp2 C D hCDi W X, hcomp2 D C (hswap C D hCDi) X W⟩⟩⟩⟩, ⟨⟨⟨⟨⟨hmoment 34 E D (hswap D E hDEi) Y, hmoment 34 D E hDEi Z⟩, ⟨hmoment 38 E D (hswap D E hDEi) Y, hmoment 38 D E hDEi Z⟩⟩, ⟨hmoment 42 E D (hswap D E hDEi) Y, hmoment 42 D E hDEi Z⟩⟩, ⟨⟨hmoment 46 E D (hswap D E hDEi) Y, hmoment 46 D E hDEi Z⟩, ⟨hmoment 52 E D (hswap D E hDEi) Y, hmoment 52 D E hDEi Z⟩⟩⟩, ⟨⟨hrect D E hDEi Y Z, hrect E D (hswap D E hDEi) Z Y⟩, ⟨hcomp2 D E hDEi Y Z, hcomp2 E D (hswap D E hDEi) Z Y⟩⟩⟩⟩
