import Mathlib

theorem hc510b_list_eq_of_prefix_sums :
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

theorem hc510b_fiber_card (n : ℕ) (a b : Fin n → ℝ)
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

theorem hc510b_perm_of_map_eq (n : ℕ) (a b : Fin n → ℝ)
    (h : Finset.univ.val.map a = Finset.univ.val.map b) :
    ∃ e : Equiv.Perm (Fin n), ∀ u, a u = b (e u) := by
  classical
  have hfib : ∀ y : ℝ, {u : Fin n // y = a u} ≃ {u : Fin n // y = b u} :=
    fun y => Fintype.equivOfCardEq (hc510b_fiber_card n a b h y)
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

theorem hc510b_prefix_perm :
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
  have hlist := hc510b_list_eq_of_prefix_sums _ _
    (by rw [hlena, hlenb]) (fun m hm => h m (by rw [← hlena]; exact hm))
  have hmap : Finset.univ.val.map a = Finset.univ.val.map b := by
    have ha : ((Multiset.sort (· ≤ ·) (s := Finset.univ.val.map a) :
        List ℝ) : Multiset ℝ) = Finset.univ.val.map a :=
      Multiset.sort_eq (Finset.univ.val.map a) (· ≤ ·)
    have hb : ((Multiset.sort (· ≤ ·) (s := Finset.univ.val.map b) :
        List ℝ) : Multiset ℝ) = Finset.univ.val.map b :=
      Multiset.sort_eq (Finset.univ.val.map b) (· ≤ ·)
    rw [← ha, ← hb, hlist]
  exact hc510b_perm_of_map_eq n a b hmap

theorem hc510b_left_inverse :
(∀ (r n : ℕ) (χ : Fin n → Fin r → ℤ),
    Submodule.span ℤ (Set.range χ) = ⊤ →
    ∃ c : Fin r → Fin n → ℤ, ∀ j u,
      (if u = j then (1 : ℤ) else 0) = ∑ i, c j i * χ i u) := by
  intro r n χ hspan
  have hex : ∀ j : Fin r, ∃ c : Fin n → ℤ, ∑ i, c i • χ i = Pi.single j 1 := by
    intro j
    have hmem : Pi.single j (1 : ℤ) ∈
        LinearMap.range (Finsupp.linearCombination ℤ χ) := by
      rw [Finsupp.range_linearCombination, hspan]
      exact Submodule.mem_top
    obtain ⟨l, hl⟩ := hmem
    refine ⟨fun i => l i, ?_⟩
    have h1 : (∑ i, l i • χ i) = l.sum (fun i a => a • χ i) := by
      rw [Finsupp.sum_fintype]
      intro i
      simp
    rw [h1, ← Finsupp.linearCombination_apply, hl]
  choose c hc using hex
  refine ⟨c, fun j u => ?_⟩
  have h := congrFun (hc j) u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h
  exact h.symm

theorem Conjectures.EdgePublic.HcPrefixSumsIntegralDirection :
(∀ (r n : ℕ) (χ : Fin n → Fin r → ℤ),
    Submodule.span ℤ (Set.range χ) = ⊤ →
    ∀ (w : Fin n → ℤ) (ν : Fin r → ℝ),
    (∀ m : ℕ, m ≤ n →
      ((Multiset.sort (· ≤ ·)
          (s := Finset.univ.val.map
            (fun i => ∑ j, (χ i j : ℝ) * ν j))).take m).sum =
      ((Multiset.sort (· ≤ ·)
          (s := Finset.univ.val.map
            (fun i => -((w i : ℤ) : ℝ)))).take m).sum) →
    ∃ (d : Fin r → ℤ) (e : Equiv.Perm (Fin n)),
      (∀ j, ν j = -((d j : ℤ) : ℝ)) ∧
      ∀ u, ∑ j, χ u j * d j = w (e u)) := by
  intro r n χ hspan w ν hpre
  obtain ⟨e, he⟩ := hc510b_prefix_perm n
    (fun i => ∑ j, (χ i j : ℝ) * ν j)
    (fun i => -((w i : ℤ) : ℝ)) hpre
  obtain ⟨c, hc⟩ := hc510b_left_inverse r n χ hspan
  set d : Fin r → ℤ := fun j => ∑ i, c j i * w (e i) with hd
  have hdν : ∀ j, ν j = -((d j : ℤ) : ℝ) := by
    intro j
    have hν : ν j =
        ∑ i, (c j i : ℝ) * (∑ u, (χ i u : ℝ) * ν u) := by
      have hswap : (∑ i, (c j i : ℝ) * (∑ u, (χ i u : ℝ) * ν u)) =
          ∑ u, ((∑ i, c j i * χ i u : ℤ) : ℝ) * ν u := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hswap]
      have hterm : ∀ u : Fin r,
          ((∑ i, c j i * χ i u : ℤ) : ℝ) * ν u =
            if u = j then ν u else 0 := by
        intro u
        rw [← hc j u]
        by_cases h : u = j
        · simp [h]
        · simp [h]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ j ν]
      simp
    rw [hν]
    have he' : ∀ i, (∑ u, (χ i u : ℝ) * ν u) =
        -(((w (e i) : ℤ)) : ℝ) := fun i => he i
    simp_rw [he']
    rw [hd]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨d, e, hdν, fun u => ?_⟩
  have hcast : ((∑ j, χ u j * d j : ℤ) : ℝ) =
      ((w (e u) : ℤ) : ℝ) := by
    push_cast
    have h1 : (∑ j, (χ u j : ℝ) * ((d j : ℤ) : ℝ)) =
        -∑ j, (χ u j : ℝ) * ν j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdν j]
      ring
    rw [h1]
    have heu := he u
    rw [heu]
    simp
  exact_mod_cast hcast
