import Mathlib

theorem Conjectures.MolsTen.KittiwakeObsidianCertificate : ∀ A B C D E : Fin 10 → Fin 10 → Fin 10, ((((∀ i, Function.Bijective (A i)) ∧ (∀ j, Function.Bijective fun i => A i j)) ∧ ((∀ i, Function.Bijective (B i)) ∧ (∀ j, Function.Bijective fun i => B i j))) ∧ (((∀ i, Function.Injective (C i)) ∧ (∀ j, Function.Injective fun i => C i j)) ∧ (((∀ i, Function.Injective (D i)) ∧ (∀ j, Function.Injective fun i => D i j)) ∧ ((∀ i, Function.Injective (E i)) ∧ (∀ j, Function.Injective fun i => E i j))))) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (D p.1 p.2, E p.1 p.2)) → ∀ S T U V W X Y Z : Finset _, ((((((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 40 = 10 * S.card ^ 40 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 40 = 10 * T.card ^ 40) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 48 = 10 * S.card ^ 48 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 48 = 10 * T.card ^ 48)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 54 = 10 * S.card ^ 54 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 54 = 10 * T.card ^ 54)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 63 = 10 * S.card ^ 63 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 63 = 10 * T.card ^ 63)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 75 = 10 * S.card ^ 75 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 75 = 10 * T.card ^ 75)) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∉ S ∧ B i j ∉ T).card = (10 - S.card) * (10 - T.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ T ∧ A i j ∉ S).card = (10 - T.card) * (10 - S.card))))) ∧ (((((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 40 = 10 * U.card ^ 40 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 40 = 10 * V.card ^ 40) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 48 = 10 * U.card ^ 48 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 48 = 10 * V.card ^ 48)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 54 = 10 * U.card ^ 54 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 54 = 10 * V.card ^ 54)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 63 = 10 * U.card ^ 63 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 63 = 10 * V.card ^ 63)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 75 = 10 * U.card ^ 75 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 75 = 10 * V.card ^ 75)) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ U ∧ C i j ∈ V).card = U.card * V.card ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ V ∧ B i j ∈ U).card = V.card * U.card ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ U ∧ C i j ∉ V).card = (10 - U.card) * (10 - V.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ V ∧ B i j ∉ U).card = (10 - V.card) * (10 - U.card))))) ∧ ((((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 40 = 10 * W.card ^ 40 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 40 = 10 * X.card ^ 40) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 48 = 10 * W.card ^ 48 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 48 = 10 * X.card ^ 48)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 54 = 10 * W.card ^ 54 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 54 = 10 * X.card ^ 54)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 63 = 10 * W.card ^ 63 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 63 = 10 * X.card ^ 63)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 75 = 10 * W.card ^ 75 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 75 = 10 * X.card ^ 75)) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ W ∧ D i j ∈ X).card = W.card * X.card ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ X ∧ C i j ∈ W).card = X.card * W.card ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ W ∧ D i j ∉ X).card = (10 - W.card) * (10 - X.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ X ∧ C i j ∉ W).card = (10 - X.card) * (10 - W.card))))))) ∧ ((((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 40 = 10 * Y.card ^ 40 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 40 = 10 * Z.card ^ 40) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 48 = 10 * Y.card ^ 48 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 48 = 10 * Z.card ^ 48)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 54 = 10 * Y.card ^ 54 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 54 = 10 * Z.card ^ 54)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 63 = 10 * Y.card ^ 63 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 63 = 10 * Z.card ^ 63)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 75 = 10 * Y.card ^ 75 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 75 = 10 * Z.card ^ 75)) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ Y ∧ E i j ∈ Z).card = Y.card * Z.card ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∈ Z ∧ D i j ∈ Y).card = Z.card * Y.card ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ Y ∧ E i j ∉ Z).card = (10 - Y.card) * (10 - Z.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∉ Z ∧ D i j ∉ Y).card = (10 - Z.card) * (10 - Y.card)))))) := by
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
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hmoment 40 B A (hswap A B hABi) S, hmoment 40 A B hABi T⟩, ⟨hmoment 48 B A (hswap A B hABi) S, hmoment 48 A B hABi T⟩⟩, ⟨hmoment 54 B A (hswap A B hABi) S, hmoment 54 A B hABi T⟩⟩, ⟨hmoment 63 B A (hswap A B hABi) S, hmoment 63 A B hABi T⟩⟩, ⟨hmoment 75 B A (hswap A B hABi) S, hmoment 75 A B hABi T⟩⟩, ⟨hrect A B hABi S T, ⟨hrect B A (hswap A B hABi) T S, ⟨hcomp2 A B hABi S T, hcomp2 B A (hswap A B hABi) T S⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨hmoment 40 C B (hswap B C hBCi) U, hmoment 40 B C hBCi V⟩, ⟨hmoment 48 C B (hswap B C hBCi) U, hmoment 48 B C hBCi V⟩⟩, ⟨hmoment 54 C B (hswap B C hBCi) U, hmoment 54 B C hBCi V⟩⟩, ⟨hmoment 63 C B (hswap B C hBCi) U, hmoment 63 B C hBCi V⟩⟩, ⟨hmoment 75 C B (hswap B C hBCi) U, hmoment 75 B C hBCi V⟩⟩, ⟨hrect B C hBCi U V, ⟨hrect C B (hswap B C hBCi) V U, ⟨hcomp2 B C hBCi U V, hcomp2 C B (hswap B C hBCi) V U⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨hmoment 40 D C (hswap C D hCDi) W, hmoment 40 C D hCDi X⟩, ⟨hmoment 48 D C (hswap C D hCDi) W, hmoment 48 C D hCDi X⟩⟩, ⟨hmoment 54 D C (hswap C D hCDi) W, hmoment 54 C D hCDi X⟩⟩, ⟨hmoment 63 D C (hswap C D hCDi) W, hmoment 63 C D hCDi X⟩⟩, ⟨hmoment 75 D C (hswap C D hCDi) W, hmoment 75 C D hCDi X⟩⟩, ⟨hrect C D hCDi W X, ⟨hrect D C (hswap C D hCDi) X W, ⟨hcomp2 C D hCDi W X, hcomp2 D C (hswap C D hCDi) X W⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨hmoment 40 E D (hswap D E hDEi) Y, hmoment 40 D E hDEi Z⟩, ⟨hmoment 48 E D (hswap D E hDEi) Y, hmoment 48 D E hDEi Z⟩⟩, ⟨hmoment 54 E D (hswap D E hDEi) Y, hmoment 54 D E hDEi Z⟩⟩, ⟨hmoment 63 E D (hswap D E hDEi) Y, hmoment 63 D E hDEi Z⟩⟩, ⟨hmoment 75 E D (hswap D E hDEi) Y, hmoment 75 D E hDEi Z⟩⟩, ⟨hrect D E hDEi Y Z, ⟨hrect E D (hswap D E hDEi) Z Y, ⟨hcomp2 D E hDEi Y Z, hcomp2 E D (hswap D E hDEi) Z Y⟩⟩⟩⟩⟩
