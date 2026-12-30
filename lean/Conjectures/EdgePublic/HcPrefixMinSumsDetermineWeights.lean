import Mathlib

theorem hc412b_list_eq_of_prefix_sums :
    ∀ (l₁ l₂ : List ℝ), l₁.length = l₂.length →
      (∀ m : ℕ, m ≤ l₁.length → (l₁.take m).sum = (l₂.take m).sum) →
      l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hlen _
    cases l₂ with
    | nil => rfl
    | cons y ys => simp at hlen
  | cons x xs ih =>
    intro l₂ hlen hsum
    cases l₂ with
    | nil => simp at hlen
    | cons y ys =>
      have hxy : x = y := by
        have h1 := hsum 1 (by simp)
        simp at h1
        exact h1
      have hlen' : xs.length = ys.length := by
        simpa using hlen
      have hsum' : ∀ m : ℕ, m ≤ xs.length →
          (xs.take m).sum = (ys.take m).sum := by
        intro m hm
        have h2 := hsum (m + 1) (by simp; omega)
        simp [List.take_succ_cons] at h2
        rw [hxy] at h2
        linarith [h2]
      rw [hxy, ih ys hlen' hsum']

theorem hc412b_fiber_card (n : ℕ) (a b : Fin n → ℝ)
    (h : Finset.univ.val.map a = Finset.univ.val.map b) (y : ℝ) :
    Fintype.card {u : Fin n // y = a u} =
      Fintype.card {u : Fin n // y = b u} := by
  have key : ∀ f : Fin n → ℝ,
      Fintype.card {u : Fin n // y = f u} =
        Multiset.count y (Finset.univ.val.map f) := by
    intro f
    calc Fintype.card {u : Fin n // y = f u}
        = (Finset.univ.filter (fun u => y = f u)).card :=
          Fintype.card_subtype _
      _ = Multiset.card (Finset.univ.val.filter (fun u => y = f u)) := by
          rw [Finset.card_def, Finset.filter_val]
      _ = Multiset.card
            ((Finset.univ.val.map f).filter (fun x => y = x)) := by
          rw [Multiset.filter_map]
          simp [Function.comp_def, Multiset.card_map]
      _ = Multiset.count y (Finset.univ.val.map f) := by
          rw [Multiset.count_eq_card_filter_eq]
  rw [key a, key b, h]

theorem hc412b_perm_of_map_eq (n : ℕ) (a b : Fin n → ℝ)
    (h : Finset.univ.val.map a = Finset.univ.val.map b) :
    ∃ e : Equiv.Perm (Fin n), ∀ u, a u = b (e u) := by
  classical
  have hfib : ∀ y : ℝ, {u : Fin n // y = a u} ≃ {u : Fin n // y = b u} :=
    fun y => Fintype.equivOfCardEq (hc412b_fiber_card n a b h y)
  let ea : (Σ y : ℝ, {u : Fin n // y = a u}) ≃ Fin n :=
    { toFun := fun p => p.2.1
      invFun := fun u => ⟨a u, u, rfl⟩
      left_inv := fun p => by
        obtain ⟨y, u, hu⟩ := p
        subst hu
        rfl
      right_inv := fun u => rfl }
  let eb : (Σ y : ℝ, {u : Fin n // y = b u}) ≃ Fin n :=
    { toFun := fun p => p.2.1
      invFun := fun u => ⟨b u, u, rfl⟩
      left_inv := fun p => by
        obtain ⟨y, u, hu⟩ := p
        subst hu
        rfl
      right_inv := fun u => rfl }
  refine ⟨ea.symm.trans ((Equiv.sigmaCongrRight hfib).trans eb), fun u => ?_⟩
  have hprop := (hfib (a u) ⟨u, rfl⟩).2
  exact hprop

theorem Conjectures.EdgePublic.HcPrefixMinSumsDetermineWeights :
(∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ m : ℕ, m ≤ n →
      ((Multiset.sort (· ≤ ·)
          (s := Finset.univ.val.map a)).take m).sum =
      ((Multiset.sort (· ≤ ·)
          (s := Finset.univ.val.map b)).take m).sum) →
    ∃ e : Equiv.Perm (Fin n), ∀ u, a u = b (e u)) := by
  intro n a b h
  have hlena : (Multiset.sort (· ≤ ·) (s := Finset.univ.val.map a)).length = n := by
    rw [Multiset.length_sort]
    simp
  have hlenb : (Multiset.sort (· ≤ ·) (s := Finset.univ.val.map b)).length = n := by
    rw [Multiset.length_sort]
    simp
  have hlist := hc412b_list_eq_of_prefix_sums _ _
    (by rw [hlena, hlenb]) (fun m hm => h m (by rw [← hlena]; exact hm))
  have hmap : Finset.univ.val.map a = Finset.univ.val.map b := by
    have ha : ((Multiset.sort (· ≤ ·) (s := Finset.univ.val.map a) :
        List ℝ) : Multiset ℝ) = Finset.univ.val.map a :=
      Multiset.sort_eq (Finset.univ.val.map a) (· ≤ ·)
    have hb : ((Multiset.sort (· ≤ ·) (s := Finset.univ.val.map b) :
        List ℝ) : Multiset ℝ) = Finset.univ.val.map b :=
      Multiset.sort_eq (Finset.univ.val.map b) (· ≤ ·)
    rw [← ha, ← hb, hlist]
  exact hc412b_perm_of_map_eq n a b hmap
