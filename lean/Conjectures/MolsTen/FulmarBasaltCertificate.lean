import Mathlib

namespace LatinRectangles

open Finset

variable {n : ℕ} {A B : Fin n → Fin n → Fin n}

def Orthogonal (A B : Fin n → Fin n → Fin n) : Prop :=
  Function.Injective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2))

theorem Orthogonal.swap (h : Orthogonal A B) : Orthogonal B A :=
  fun _ _ e => h (congrArg Prod.swap e)

/-- A pair of orthogonal arrays takes each pair of values exactly once. -/
theorem rectangle (h : Orthogonal A B) (S T : Finset (Fin n)) :
    (univ.filter fun ((i, j) : Fin n × Fin n) => A i j ∈ S ∧ B i j ∈ T).card =
      S.card * T.card := by
  rw [← card_product]
  refine card_bij (fun p _ => (A p.1 p.2, B p.1 p.2)) ?_ (fun _ _ _ _ he => h he) ?_
  · rintro ⟨i, j⟩ hp
    exact mem_product.mpr (mem_filter.mp hp).2
  · intro p hp
    obtain ⟨⟨i, j⟩, rfl⟩ := Finite.surjective_of_injective h p
    exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, mem_product.mp hp⟩, rfl⟩

theorem both_rectangles (h : Orthogonal A B) (S T : Finset (Fin n)) :
    (univ.filter fun ((i, j) : Fin n × Fin n) => A i j ∈ S ∧ B i j ∈ T).card =
      S.card * T.card ∧
    (univ.filter fun ((i, j) : Fin n × Fin n) => A i j ∉ S ∧ B i j ∉ T).card =
      (n - S.card) * (n - T.card) := by
  refine ⟨rectangle h S T, ?_⟩
  simpa only [card_compl, Fintype.card_fin, mem_compl] using rectangle h Sᶜ Tᶜ

def Moment (A B : Fin n → Fin n → Fin n) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∑ a, (univ.filter fun ((i, j) : Fin n × Fin n) => B i j = a ∧ A i j ∈ S).card ^ k =
    n * S.card ^ k

theorem moment (h : Orthogonal A B) (S : Finset (Fin n)) (k : ℕ) : Moment A B S k := by
  have fiber (a : Fin n) :
      (univ.filter fun ((i, j) : Fin n × Fin n) => B i j = a ∧ A i j ∈ S).card = S.card := by
    simpa only [mem_singleton, card_singleton, one_mul] using rectangle h.swap {a} S
  simp only [Moment, fiber, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

def Test (A B : Fin n → Fin n → Fin n) (S T : Finset (Fin n)) (k : ℕ) : Prop :=
  Moment A B S k ∧ Moment B A T k

theorem tests (h : Orthogonal A B) (S T : Finset (Fin n)) :
    Test A B S T 42 ∧ Test A B S T 52 ∧ Test A B S T 57 ∧
    Test A B S T 65 ∧ Test A B S T 80 := by
  have all (k) : Test A B S T k := ⟨moment h S k, moment h.swap T k⟩
  exact ⟨all _, all _, all _, all _, all _⟩

end LatinRectangles

open LatinRectangles

theorem Conjectures.MolsTen.FulmarBasaltCertificate : (∀ A B C D E : Fin 10 → Fin 10 → Fin 10, ((((∀ i, Function.Bijective (A i)) ∧ (∀ j, Function.Bijective fun i => A i j)) ∧ (((∀ i, Function.Injective (B i)) ∧ (∀ j, Function.Injective fun i => B i j)) ∧ ((∀ i, Function.Bijective (C i)) ∧ (∀ j, Function.Bijective fun i => C i j)))) ∧ (((∀ i, Function.Injective (D i)) ∧ (∀ j, Function.Injective fun i => D i j)) ∧ ((∀ i, Function.Injective (E i)) ∧ (∀ j, Function.Injective fun i => E i j)))) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (D p.1 p.2, E p.1 p.2)) → ∀ S T U V W X Y Z : Finset _, ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 42 = 10 * S.card ^ 42 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 42 = 10 * T.card ^ 42) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 52 = 10 * S.card ^ 52 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 52 = 10 * T.card ^ 52) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 57 = 10 * S.card ^ 57 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 57 = 10 * T.card ^ 57) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 65 = 10 * S.card ^ 65 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 65 = 10 * T.card ^ 65) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 80 = 10 * S.card ^ 80 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 80 = 10 * T.card ^ 80))))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∉ S ∧ B i j ∉ T).card = (10 - S.card) * (10 - T.card)) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ T ∧ A i j ∉ S).card = (10 - T.card) * (10 - S.card)))) ∧ (((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 42 = 10 * U.card ^ 42 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 42 = 10 * V.card ^ 42) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 52 = 10 * U.card ^ 52 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 52 = 10 * V.card ^ 52) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 57 = 10 * U.card ^ 57 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 57 = 10 * V.card ^ 57) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 65 = 10 * U.card ^ 65 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 65 = 10 * V.card ^ 65) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 80 = 10 * U.card ^ 80 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 80 = 10 * V.card ^ 80))))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ U ∧ C i j ∈ V).card = U.card * V.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ U ∧ C i j ∉ V).card = (10 - U.card) * (10 - V.card)) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ V ∧ B i j ∈ U).card = V.card * U.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ V ∧ B i j ∉ U).card = (10 - V.card) * (10 - U.card)))) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 42 = 10 * W.card ^ 42 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 42 = 10 * X.card ^ 42) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 52 = 10 * W.card ^ 52 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 52 = 10 * X.card ^ 52) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 57 = 10 * W.card ^ 57 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 57 = 10 * X.card ^ 57) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 65 = 10 * W.card ^ 65 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 65 = 10 * X.card ^ 65) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 80 = 10 * W.card ^ 80 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 80 = 10 * X.card ^ 80))))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ W ∧ D i j ∈ X).card = W.card * X.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ W ∧ D i j ∉ X).card = (10 - W.card) * (10 - X.card)) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ X ∧ C i j ∈ W).card = X.card * W.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ X ∧ C i j ∉ W).card = (10 - X.card) * (10 - W.card))))) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 42 = 10 * Y.card ^ 42 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 42 = 10 * Z.card ^ 42) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 52 = 10 * Y.card ^ 52 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 52 = 10 * Z.card ^ 52) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 57 = 10 * Y.card ^ 57 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 57 = 10 * Z.card ^ 57) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 65 = 10 * Y.card ^ 65 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 65 = 10 * Z.card ^ 65) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 80 = 10 * Y.card ^ 80 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 80 = 10 * Z.card ^ 80))))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ Y ∧ E i j ∈ Z).card = Y.card * Z.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ Y ∧ E i j ∉ Z).card = (10 - Y.card) * (10 - Z.card)) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∈ Z ∧ D i j ∈ Y).card = Z.card * Y.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∉ Z ∧ D i j ∉ Y).card = (10 - Z.card) * (10 - Y.card))))))) := by
  intro A B C D E _ ab bc cd de S T U V W X Y Z
  change Orthogonal A B at ab
  change Orthogonal B C at bc
  change Orthogonal C D at cd
  change Orthogonal D E at de
  exact ⟨⟨tests ab S T, both_rectangles ab S T, both_rectangles ab.swap T S⟩,
    ⟨⟨tests bc U V, both_rectangles bc U V, both_rectangles bc.swap V U⟩,
     ⟨tests cd W X, both_rectangles cd W X, both_rectangles cd.swap X W⟩⟩,
    ⟨tests de Y Z, both_rectangles de Y Z, both_rectangles de.swap Z Y⟩⟩
