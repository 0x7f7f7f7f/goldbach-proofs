import Mathlib

set_option maxHeartbeats 1000000 in
theorem Conjectures.LanglandsBridges.AllTypesPinnedFlagHyperplaneSupportedPurity : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [CharZero E]
      (R : Type) [AddCommGroup R] [DecidableEq R] (L P S : Finset R) (θ : R)
      (ht : R →+ ℤ) (N : R → R → k)
      (X : Type) (o : X) (β : X → R) (neg : X → Bool) (v : X → R → k),
      θ ∈ L → L ⊆ P → S ⊆ P → (∀ i ∈ S, ht i = 1) →
      (∀ b ∈ L, (b ≠ θ → ∃ i ∈ S, b+i ∈ P ∧ N (b+i) b ≠ 0)) →
      (∀ x, (neg x = true →
        β x ∈ L ∧ (β x = θ → x = o) ∧ v x (β x) ≠ 0 ∧
          ∀ a ∈ P, (v x a ≠ 0 → a = β x ∨ ht (β x) < ht a))) →
      let der := fun x γ =>
        ∑ a ∈ P, if γ-a ∈ S then N γ a * v x a else 0
      let smooth := fun x => neg x = false ∨ ∃ γ ∈ P, der x γ ≠ 0
      (∀ x, (x ≠ o → smooth x)) ∧
      ∀ (B : Type) [Fintype B] (a : B → ℕ) (n m : ℤ → ℕ),
        (∀ j, n j = Fintype.card {b : B // j = -2*(a b : ℤ)} +
          Fintype.card {b : B // j = 2+2*(a b : ℤ)}) →
        (∀ j, m j = Fintype.card {b : B // j = -2*(a b : ℤ)} +
          Fintype.card {b : B // 0 < a b ∧ j = 2*(a b : ℤ)}) →
        let V := fun j => Fin (n j) → E
        let Y := fun j => Fin (m j) → E
        ∀ (r : ∀ j, V j →ₗ[E] Y j) (p : ∀ j, Y j →ₗ[E] Y (-j))
          (z : ∀ j, Y (-j) →ₗ[E] V (j+2)),
          let h := fun j => (z j).comp ((p j).comp (r j))
          (∀ j, (j ≤ 0 → Function.Injective (h j)) ∧
            (0 ≤ j → Function.Surjective (h j))) →
          ∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Limits.HasZeroObject C]
            [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C]
            [∀ i : ℤ, CategoryTheory.Functor.Additive (CategoryTheory.shiftFunctor C i)]
            [CategoryTheory.Pretriangulated C] (U W Z : C)
            (g : Quiver.Hom W Z) (δ : Quiver.Hom Z ((CategoryTheory.shiftFunctor C (1 : ℤ)).obj U))
            (f : Quiver.Hom U W) (st : C → X → ℤ → ℕ) (glob : C → ℤ → ℕ),
            let rk := fun j => Module.finrank E ↥(LinearMap.range (p j))
            CategoryTheory.Pretriangulated.Triangle.mk f g δ ∈
              CategoryTheory.Pretriangulated.distinguishedTriangles (C := C) →
            (∀ x, (smooth x → ∀ j, st Z x j = 0)) →
            (∀ T, ((∀ x, (x ≠ o → ∀ j, st T x j = 0)) →
              ∀ j, glob T j = st T o j)) →
            (∀ j, glob Z j + rk j + rk (j+1) = m (-j) + m (j+1)) →
            (∀ T, ((∀ x j, st T x j = 0) → CategoryTheory.Limits.IsZero T)) →
            (∀ j, Function.Bijective (p j)) ∧
            (∀ x j, st Z x j = 0) ∧ CategoryTheory.IsIso f) := by
  classical
  intro k E _ _ _ _ R _ _ L P S θ ht N X o β neg v
  intro _ hLP _ hS step lead der smooth
  have off : ∀ x, x ≠ o → smooth x := by
    intro x hx
    cases hn : neg x with
    | false => exact Or.inl hn
    | true =>
      obtain ⟨hb, ho, hv, hmin⟩ := lead x hn
      obtain ⟨i, hi, hp, hN⟩ := step _ hb (fun e => hx (ho e))
      refine Or.inr ⟨β x + i, hp, ?_⟩
      unfold der
      rw [Finset.sum_eq_single (β x)]
      · rw [if_pos (by simpa using hi)]
        exact mul_ne_zero hN hv
      · intro a ha hne
        split
        next hs =>
          by_cases hz : v x a = 0
          · exact mul_eq_zero_of_right _ hz
          have lt := (hmin a ha hz).resolve_left hne
          have eq := hS _ hs
          rw [map_sub, map_add, hS i hi] at eq
          omega
        next => rfl
      · exact fun hn => (hn (hLP hb)).elim
  refine ⟨off, ?_⟩
  intro B _ a n m hn hm V Y r p z h hh
  intro C _ _ _ _ _ _ U W Z g δ f st glob rk tri vanish detect balance zero
  have cards (q s : B → Prop) [DecidablePred q] [DecidablePred s]
      (e : ∀ b, q b ↔ s b) :
      Fintype.card {b // q b} = Fintype.card {b // s b} :=
    Fintype.card_congr (Equiv.subtypeEquivRight e)
  have symmM (j : ℤ) : m j = m (-j) := by
    by_cases hj : j = 0
    · simp [hj]
    rw [hm, hm (-j), add_comm]
    apply congrArg₂ Nat.add
    · apply cards
      intro b
      omega
    · apply cards
      intro b
      omega
  have dimV (j : ℤ) : Module.finrank E (V j) = n j := by simp [V]
  have dimY (j : ℤ) : Module.finrank E (Y j) = m j := by simp [Y]
  have bij (j : ℤ) : Function.Bijective (p j) := by
    have iffP := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := p j) (by rw [dimY, dimY, symmM j])
    rcases le_total j 0 with hj | hj
    · have eq : n j = m j := by
        rw [hn, hm]
        apply congrArg (fun t => Fintype.card {b : B // j = -2*(a b : ℤ)} + t)
        apply cards
        intro b
        omega
      have injR : Function.Injective (r j) := by
        intro x y e
        exact (hh j).1 hj (congrArg (fun u => z j (p j u)) e)
      have surR := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := r j) (by rw [dimV, dimY, eq])).mp injR
      have injP : Function.Injective (p j) := by
        intro x y e
        obtain ⟨u, rfl⟩ := surR x
        obtain ⟨w, rfl⟩ := surR y
        exact congrArg (r j) ((hh j).1 hj (congrArg (z j) e))
      exact ⟨injP, iffP.mp injP⟩
    · have eq : n (j+2) = m (-j) := by
        rw [hn, hm, add_comm]
        apply congrArg₂ Nat.add
        · apply cards
          intro b
          omega
        · apply cards
          intro b
          omega
      have surZ : Function.Surjective (z j) := by
        intro y
        obtain ⟨u, hu⟩ := (hh j).2 hj y
        exact ⟨p j (r j u), hu⟩
      have injZ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := z j) (by rw [dimY, dimV, eq])).mpr surZ
      have surP : Function.Surjective (p j) := by
        intro y
        obtain ⟨u, hu⟩ := (hh j).2 hj (z j y)
        exact ⟨r j u, injZ hu⟩
      exact ⟨iffP.mpr surP, surP⟩
  have rank (j : ℤ) : rk j = m j :=
    (LinearMap.finrank_range_of_inj (bij j).1).trans (dimY j)
  have away := fun x hx => vanish x (off x hx)
  have allzero : ∀ x j, st Z x j = 0 := by
    intro x j
    by_cases e : x = o
    · subst x
      rw [← detect Z away j]
      have eq := balance j
      rw [rank, rank, ← symmM j] at eq
      omega
    exact away x e j
  exact ⟨bij, allzero, (CategoryTheory.Pretriangulated.Triangle.isZero₃_iff_isIso₁
    (CategoryTheory.Pretriangulated.Triangle.mk f g δ) tri).mp (zero Z allzero)⟩
