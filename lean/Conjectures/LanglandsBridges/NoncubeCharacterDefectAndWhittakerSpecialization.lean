import Mathlib

theorem Conjectures.LanglandsBridges.NoncubeCharacterDefectAndWhittakerSpecialization : (by
  classical
  exact
    ∀ (F E D X : Type) [Field F] [CharP F 3] [Field E] [CharZero E]
      (ord : D → F → ℤ) (can : D → ℤ) (R : Set F),
      let V := fun n : ℕ => Fin n → E
      let reg := fun (m : ℤ) (c : F) => ∀ p, 0 ≤ ord p c + m * can p
      let tower := fun (n : ℕ) (L : ℕ → ℕ) (M : ℕ → ℤ → ℕ) =>
        (∀ j, M 0 j = 0) ∧
        ∀ (i : ℕ) (j : ℤ), (i < n →
          ∃ a b c d : ℕ,
            a ≤ (if j-1 = (i : ℤ) then L i else 0) ∧
            M i j = a+b ∧ M (i+1) j = b+c ∧
            (if j = (i : ℤ) then L i else 0) = c+d ∧ d ≤ M i (j+1))
      (∀ p c, (c ≠ 0 → ord p (c^3) = 3 * ord p c)) →
      (∀ c ∈ R, (c ≠ 0 → reg 12 c)) →
      (∀ y, (y ≠ 0 → reg 4 y → y^3 ∉ R)) →
      ∀ (n : Bool → ℕ) (l u a b : Bool → ℕ → ℕ)
        (total punct : Bool → ℕ → ℤ → ℕ)
        (full axis : Bool → F → ℤ → ℕ)
        (defect : Bool → X → ℤ → ℕ)
        (gamma : ∀ e i, V (a e i) →ₗ[E] V (b e i))
        (A B compact : Bool → ℤ → ℕ) (shift : Bool → ℤ)
        (cmp : ∀ e j, V (A e j) →ₗ[E] V (B e j)),
        (∀ e c j, ((¬ ∃ y, y^3 = c) → full e c j = 0)) →
        (∀ e c j, axis e c j ≤ full e c j) →
        (∀ e, tower (n e) (l e) (total e) ∧ tower (n e) (u e) (punct e)) →
        (∀ e j, (0 < punct e (n e) j →
          ∃ c ∈ R, c ≠ 0 ∧ ∃ k, 0 < axis e c k)) →
        (∀ e i, (i < n e → u e i = 0 →
          Function.Surjective (gamma e i) ∧ l e i = b e i)) →
        (∀ e i, (i < n e → ∀ x (f : Module.Dual E (V (b e i))), f (gamma e i x) = 0)) →
        let cone := fun e j =>
          Module.finrank E ↥(LinearMap.ker (cmp e (j+1))) +
          Module.finrank E (V (B e j) ⧸ LinearMap.range (cmp e j))
        (∀ e x k, (0 < defect e x k → ∃ c ∈ R, defect e x k = axis e c k)) →
        (∀ e c k, (c ∈ R → 0 < axis e c k → ∃ j, 0 < total e (n e) j)) →
        (∀ e j, (0 < compact e j → ∃ k, 0 < total e (n e) k)) →
        (∀ e j, compact e (j + shift e) = cone e j + cone e (j-1)) →
        (∀ c ∈ R, (c ≠ 0 → ¬ ∃ y, y^3 = c)) ∧
        (∀ e i, (i < n e → u e i = 0 ∧ l e i = 0)) ∧
        (∀ e j, total e (n e) j = 0) ∧
        (∀ e x k, defect e x k = 0) ∧
        (∀ e j, Function.Bijective (cmp e j))) := by
  classical
  intro F E D X _ _ _ _ ord can R V reg tower hord hr hex
  intro n l u a b total punct full axis defect gamma A B compact shift cmp
  intro hf ha ht hp hg hz cone hd hs hc he
  have noncube : ∀ c ∈ R, c ≠ 0 → ¬ ∃ y, y^3 = c := by
    rintro _ hR hn ⟨y, rfl⟩
    have hy : y ≠ 0 := by
      intro h
      simp [h] at hn
    apply hex y hy _ hR
    intro p
    have h := hr _ hR hn p
    rw [hord p y hy] at h
    omega
  have formula : ∀ (N : ℕ) (L : ℕ → ℕ) (M : ℕ → ℤ → ℕ), tower N L M →
      ∀ i ≤ N, ∀ j : ℤ, M i j = if 0 ≤ j ∧ j < (i : ℤ) then L j.toNat else 0 := by
    intro N L M h i
    induction i with
    | zero =>
      intro _ j
      rw [h.1, if_neg (by omega)]
    | succ i ih =>
      intro hi j
      obtain ⟨v,w,x,z,hv,hw,hx,hy,hz'⟩ := h.2 i j hi
      have old := ih (by omega) j
      have next := ih (by omega) (j+1)
      by_cases eq : j = (i : ℤ)
      · subst j
        rw [if_pos rfl] at hy
        rw [if_neg (by omega)] at old next
        rw [if_pos (by omega), Int.toNat_natCast]
        omega
      · rw [if_neg eq] at hy
        by_cases lo : 0 ≤ j ∧ j < (i : ℤ)
        · rw [if_pos lo] at old
          rw [if_neg (by omega)] at hv
          rw [if_pos (by omega)]
          omega
        · rw [if_neg lo] at old
          rw [if_neg (by omega)]
          omega
  have layers : ∀ e i, i < n e → u e i = 0 ∧ l e i = 0 := by
    intro e i hi
    have hu : u e i = 0 := by
      have h := formula _ _ _ (ht e).2 (n e) le_rfl i
      rw [if_pos (by omega), Int.toNat_natCast] at h
      by_contra hne
      obtain ⟨c,hR,hn,k,hk⟩ := hp e i (by omega)
      exact (not_lt_of_ge ((ha e c k).trans_eq (hf e c k (noncube c hR hn)))) hk
    obtain ⟨sur,hl⟩ := hg e i hi hu
    refine ⟨hu, hl.trans ?_⟩
    by_contra hne
    let t : Fin (b e i) := ⟨0, Nat.pos_of_ne_zero hne⟩
    obtain ⟨x,hx⟩ := sur (fun _ => 1)
    have h := hz e i hi x (LinearMap.proj t)
    rw [hx] at h
    exact one_ne_zero (α := E) h
  have vanish : ∀ e j, total e (n e) j = 0 := by
    intro e j
    rw [formula _ _ _ (ht e).1 _ le_rfl]
    split
    · exact (layers e _ (by omega)).2
    · rfl
  refine ⟨noncube, layers, vanish, ?_, ?_⟩
  · intro e x k
    by_contra hn
    have pos := Nat.pos_of_ne_zero hn
    obtain ⟨c,hR,h⟩ := hd e x k pos
    obtain ⟨j,hj⟩ := hs e c k hR (h ▸ pos)
    exact (vanish e j).not_gt hj
  · intro e j
    have zero : ∀ k, cone e k = 0 := by
      intro k
      by_contra hn
      obtain ⟨t,ht'⟩ := hc e (k + shift e) (by rw [he]; omega)
      exact (vanish e t).not_gt ht'
    have hk := (Nat.add_eq_zero_iff.mp (zero (j-1))).1
    have hq := (Nat.add_eq_zero_iff.mp (zero j)).2
    rw [sub_add_cancel] at hk
    constructor
    · apply LinearMap.ker_eq_bot.mp
      exact Submodule.finrank_eq_zero.mp hk
    · apply LinearMap.range_eq_top.mp
      haveI := Module.finrank_zero_iff.mp hq
      exact Submodule.Quotient.subsingleton_iff.mp this
