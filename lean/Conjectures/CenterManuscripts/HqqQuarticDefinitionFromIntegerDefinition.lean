import Mathlib

theorem a12_eval_rename {σ : Type} {k k' : ℕ} (e : Fin k → Fin k') (x : σ → ℚ)
    (w : Fin k' → ℚ) (g : MvPolynomial (σ ⊕ Fin k) ℤ) :
    MvPolynomial.aeval (Sum.elim x w) (MvPolynomial.rename (Sum.map id e) g) =
      MvPolynomial.aeval (Sum.elim x (w ∘ e)) g := by
  rw [MvPolynomial.aeval_rename]
  have hcomp : Sum.elim x w ∘ Sum.map id e = Sum.elim x (w ∘ e) := by
    funext s
    cases s <;> rfl
  rw [hcomp]

theorem a12_deg_list_sum {σ : Type} (l : List (MvPolynomial σ ℤ)) (n : ℕ)
    (h : ∀ g ∈ l, g.totalDegree ≤ n) : l.sum.totalDegree ≤ n := by
  induction l with
  | nil => simp
  | cons g l ih =>
      simp only [List.sum_cons]
      have hg := h g List.mem_cons_self
      have hl := ih (fun g' hg' => h g' (List.mem_cons_of_mem g hg'))
      exact le_trans (MvPolynomial.totalDegree_add g l.sum)
        (Nat.max_le.mpr ⟨hg, hl⟩)

theorem a12_sum_eq_zero_of_nonneg (l : List ℚ) (h : ∀ y ∈ l, 0 ≤ y)
    (hz : l.sum = 0) : ∀ y ∈ l, y = 0 := by
  induction l with
  | nil => intro y hy; simp at hy
  | cons a l ih =>
      intro y hy
      simp only [List.sum_cons] at hz
      have ha : 0 ≤ a := h a List.mem_cons_self
      have hl : 0 ≤ l.sum :=
        List.sum_nonneg (fun y hy => h y (List.mem_cons_of_mem a hy))
      have ha0 : a = 0 := by linarith
      have hl0 : l.sum = 0 := by linarith
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ha0
      · exact ih (fun y hy => h y (List.mem_cons_of_mem a hy)) hl0 y hy

theorem a12_circuit {σ : Type} (P : MvPolynomial σ ℤ) :
    ∃ k : ℕ, ∃ gates : List (MvPolynomial (σ ⊕ Fin k) ℤ), ∃ out : Fin k,
      (∀ g ∈ gates, g.totalDegree ≤ 2) ∧
      ∀ x : σ → ℚ, ∃ w : Fin k → ℚ,
        (∀ g ∈ gates, MvPolynomial.aeval (Sum.elim x w) g = 0) ∧
        ∀ w' : Fin k → ℚ, (∀ g ∈ gates, MvPolynomial.aeval (Sum.elim x w') g = 0) →
          w' out = MvPolynomial.aeval x P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      refine ⟨1, [MvPolynomial.X (Sum.inr 0) - MvPolynomial.C a], 0, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_singleton] at hg
        subst hg
        refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
        have h1 := MvPolynomial.totalDegree_X (σ := σ ⊕ Fin 1) (R := ℤ) (Sum.inr 0)
        have h2 : (MvPolynomial.C a : MvPolynomial (σ ⊕ Fin 1) ℤ).totalDegree ≤ 2 := by
          rw [MvPolynomial.totalDegree_C]
          norm_num
        omega
      · intro x
        refine ⟨fun _ => (a : ℚ), ?_, ?_⟩
        · intro g hg
          simp only [List.mem_singleton] at hg
          subst hg
          simp
        · intro w' hw'
          have h := hw' _ (List.mem_singleton_self _)
          simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
            Sum.elim_inr] at h
          simp only [MvPolynomial.aeval_C]
          linarith
  | add p q ihp ihq =>
      obtain ⟨k1, g1, o1, hdeg1, h1⟩ := ihp
      obtain ⟨k2, g2, o2, hdeg2, h2⟩ := ihq
      refine ⟨k1 + k2 + 1,
        (g1.map (MvPolynomial.rename
          (Sum.map id (fun i : Fin k1 => Fin.castSucc (Fin.castAdd k2 i))))) ++
        (g2.map (MvPolynomial.rename
          (Sum.map id (fun j : Fin k2 => Fin.castSucc (Fin.natAdd k1 j))))) ++
        [MvPolynomial.X (Sum.inr (Fin.last (k1 + k2))) -
          MvPolynomial.X (Sum.inr (Fin.castSucc (Fin.castAdd k2 o1))) -
          MvPolynomial.X (Sum.inr (Fin.castSucc (Fin.natAdd k1 o2)))],
        Fin.last (k1 + k2), ?_, ?_⟩
      · intro g hg
        simp only [List.mem_append] at hg
        rcases hg with (hg | hg) | hg
        · obtain ⟨g', hg', hgeq⟩ := List.mem_map.mp hg
          rw [← hgeq]
          exact le_trans (MvPolynomial.totalDegree_rename_le _ _) (hdeg1 g' hg')
        · obtain ⟨g', hg', hgeq⟩ := List.mem_map.mp hg
          rw [← hgeq]
          exact le_trans (MvPolynomial.totalDegree_rename_le _ _) (hdeg2 g' hg')
        · simp only [List.mem_singleton] at hg
          subst hg
          refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
          have h1 := MvPolynomial.totalDegree_sub
            (MvPolynomial.X (Sum.inr (Fin.last (k1 + k2))) :
              MvPolynomial (σ ⊕ Fin (k1 + k2 + 1)) ℤ)
            (MvPolynomial.X (Sum.inr (Fin.castSucc (Fin.castAdd k2 o1))))
          have h2 := MvPolynomial.totalDegree_X (σ := σ ⊕ Fin (k1 + k2 + 1)) (R := ℤ)
            (Sum.inr (Fin.last (k1 + k2)))
          have h3 := MvPolynomial.totalDegree_X (σ := σ ⊕ Fin (k1 + k2 + 1)) (R := ℤ)
            (Sum.inr (Fin.castSucc (Fin.castAdd k2 o1)))
          have h4 := MvPolynomial.totalDegree_X (σ := σ ⊕ Fin (k1 + k2 + 1)) (R := ℤ)
            (Sum.inr (Fin.castSucc (Fin.natAdd k1 o2)))
          omega
      · intro x
        obtain ⟨w1, hg1, hu1⟩ := h1 x
        obtain ⟨w2, hg2, hu2⟩ := h2 x
        have hw1 : Fin.snoc (Fin.append w1 w2)
              (MvPolynomial.aeval x p + MvPolynomial.aeval x q) ∘
            (fun i : Fin k1 => Fin.castSucc (Fin.castAdd k2 i)) = w1 := by
          funext i
          simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.append_left]
        have hw2 : Fin.snoc (Fin.append w1 w2)
              (MvPolynomial.aeval x p + MvPolynomial.aeval x q) ∘
            (fun j : Fin k2 => Fin.castSucc (Fin.natAdd k1 j)) = w2 := by
          funext j
          simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.append_right]
        refine ⟨Fin.snoc (Fin.append w1 w2)
          (MvPolynomial.aeval x p + MvPolynomial.aeval x q), ?_, ?_⟩
        · intro g hg
          simp only [List.mem_append] at hg
          rcases hg with (hg | hg) | hg
          · obtain ⟨g', hg', hgeq⟩ := List.mem_map.mp hg
            rw [← hgeq, a12_eval_rename, hw1]
            exact hg1 g' hg'
          · obtain ⟨g', hg', hgeq⟩ := List.mem_map.mp hg
            rw [← hgeq, a12_eval_rename, hw2]
            exact hg2 g' hg'
          · simp only [List.mem_singleton] at hg
            subst hg
            have e1 : (Fin.snoc (Fin.append w1 w2)
                  (MvPolynomial.aeval x p + MvPolynomial.aeval x q) :
                  Fin (k1 + k2 + 1) → ℚ)
                  (Fin.castSucc (Fin.castAdd k2 o1)) = MvPolynomial.aeval x p := by
              have := congrFun hw1 o1
              simpa [hu1 w1 hg1] using this
            have e2 : (Fin.snoc (Fin.append w1 w2)
                  (MvPolynomial.aeval x p + MvPolynomial.aeval x q) :
                  Fin (k1 + k2 + 1) → ℚ)
                  (Fin.castSucc (Fin.natAdd k1 o2)) = MvPolynomial.aeval x q := by
              have := congrFun hw2 o2
              simpa [hu2 w2 hg2] using this
            simp only [map_sub, MvPolynomial.aeval_X, Sum.elim_inr, Fin.snoc_last, e1, e2]
            ring
        · intro w' hw'
          have hz1 : ∀ g ∈ g1, MvPolynomial.aeval
              (Sum.elim x (w' ∘ (fun i : Fin k1 => Fin.castSucc (Fin.castAdd k2 i)))) g = 0 := by
            intro g hg
            have h := hw' _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_map_of_mem hg)))
            rwa [a12_eval_rename] at h
          have hz2 : ∀ g ∈ g2, MvPolynomial.aeval
              (Sum.elim x (w' ∘ (fun j : Fin k2 => Fin.castSucc (Fin.natAdd k1 j)))) g = 0 := by
            intro g hg
            have h := hw' _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_map_of_mem hg)))
            rwa [a12_eval_rename] at h
          have hv1 : w' (Fin.castSucc (Fin.castAdd k2 o1)) = MvPolynomial.aeval x p :=
            hu1 _ hz1
          have hv2 : w' (Fin.castSucc (Fin.natAdd k1 o2)) = MvPolynomial.aeval x q :=
            hu2 _ hz2
          have hnew := hw' _ (List.mem_append_right _ (List.mem_singleton_self _))
          simp only [map_sub, MvPolynomial.aeval_X, Sum.elim_inr, hv1, hv2] at hnew
          simp only [map_add]
          linarith
  | mul_X p i ih =>
      obtain ⟨k, gates, o, hdeg, h⟩ := ih
      refine ⟨k + 1,
        (gates.map (MvPolynomial.rename (Sum.map id Fin.castSucc))) ++
        [MvPolynomial.X (Sum.inr (Fin.last k)) -
          MvPolynomial.X (Sum.inr (Fin.castSucc o)) * MvPolynomial.X (Sum.inl i)],
        Fin.last k, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
        rcases hg with ⟨g', hg', hgeq⟩ | rfl
        · subst hgeq
          exact le_trans (MvPolynomial.totalDegree_rename_le _ _) (hdeg g' hg')
        · refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
          have h1 := MvPolynomial.totalDegree_mul
            (MvPolynomial.X (Sum.inr (Fin.castSucc o)) :
              MvPolynomial (σ ⊕ Fin (k + 1)) ℤ)
            (MvPolynomial.X (Sum.inl i))
          have h2 := MvPolynomial.totalDegree_X (σ := σ ⊕ Fin (k + 1)) (R := ℤ)
            (Sum.inr (Fin.last k))
          have h3 := MvPolynomial.totalDegree_X (σ := σ ⊕ Fin (k + 1)) (R := ℤ)
            (Sum.inr (Fin.castSucc o))
          have h4 := MvPolynomial.totalDegree_X (σ := σ ⊕ Fin (k + 1)) (R := ℤ)
            (Sum.inl i)
          omega
      · intro x
        obtain ⟨w1, hg1, hu1⟩ := h x
        have hw1 : Fin.snoc w1 (MvPolynomial.aeval x (p * MvPolynomial.X i)) ∘
            Fin.castSucc = w1 := by
          funext j
          simp only [Function.comp_apply, Fin.snoc_castSucc]
        refine ⟨Fin.snoc w1 (MvPolynomial.aeval x (p * MvPolynomial.X i)), ?_, ?_⟩
        · intro g hg
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
          rcases hg with ⟨g', hg', hgeq⟩ | rfl
          · subst hgeq
            rw [a12_eval_rename, hw1]
            exact hg1 g' hg'
          · simp only [map_sub, map_mul, MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl,
              Fin.snoc_last, Fin.snoc_castSucc, hu1 w1 hg1]
            ring
        · intro w' hw'
          have hz : ∀ g ∈ gates, MvPolynomial.aeval
              (Sum.elim x (w' ∘ Fin.castSucc)) g = 0 := by
            intro g hg
            have hh := hw' _ (List.mem_append_left _ (List.mem_map_of_mem hg))
            rwa [a12_eval_rename] at hh
          have hv : w' (Fin.castSucc o) = MvPolynomial.aeval x p := hu1 _ hz
          have hnew := hw' _ (List.mem_append_right _ (List.mem_singleton_self _))
          simp only [map_sub, map_mul, MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl,
            hv] at hnew
          simp only [map_mul, MvPolynomial.aeval_X]
          linarith

theorem Conjectures.CenterManuscripts.HqqQuarticDefinitionFromIntegerDefinition : ((∃ m : ℕ, ∃ P : MvPolynomial (Fin (m + 1)) ℤ, ∀ q : ℚ, ((∃ w : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q w : Fin (m + 1) → ℚ) P = 0) ↔ ∃ z : ℤ, (z : ℚ) = q)) → ∃ m : ℕ, ∃ P : MvPolynomial (Fin (m + 1)) ℤ, P.totalDegree ≤ 4 ∧ ∀ q : ℚ, ((∃ w : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q w : Fin (m + 1) → ℚ) P = 0) ↔ ∃ z : ℤ, (z : ℚ) = q)) := by
  rintro ⟨m, P, hP⟩
  obtain ⟨k, gates, out, hdeg, hcirc⟩ := a12_circuit P
  set Q0 : MvPolynomial (Fin (m + 1) ⊕ Fin k) ℤ :=
    MvPolynomial.X (Sum.inr out) ^ 2 + (gates.map (fun g => g ^ 2)).sum with hQ0
  have hQ0deg : Q0.totalDegree ≤ 4 := by
    rw [hQ0]
    have hlist : (gates.map (fun g => g ^ 2)).sum.totalDegree ≤ 4 :=
      a12_deg_list_sum _ _ (fun g hg => by
        simp only [List.mem_map] at hg
        obtain ⟨g', hg', rfl⟩ := hg
        have hd := hdeg g' hg'
        refine le_trans (MvPolynomial.totalDegree_pow g' 2) ?_
        omega)
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    have h1 := MvPolynomial.totalDegree_pow
      (MvPolynomial.X (Sum.inr out) : MvPolynomial (Fin (m + 1) ⊕ Fin k) ℤ) 2
    have h2 := MvPolynomial.totalDegree_X (σ := Fin (m + 1) ⊕ Fin k) (R := ℤ)
      (Sum.inr out)
    omega
  have hQ0eval : ∀ (x : Fin (m + 1) → ℚ) (w : Fin k → ℚ),
      MvPolynomial.aeval (Sum.elim x w) Q0 = 0 ↔
        w out = 0 ∧ ∀ g ∈ gates, MvPolynomial.aeval (Sum.elim x w) g = 0 := by
    intro x w
    have hsum : MvPolynomial.aeval (Sum.elim x w) (gates.map (fun g => g ^ 2)).sum =
        (gates.map (fun g => (MvPolynomial.aeval (Sum.elim x w) g) ^ 2)).sum := by
      rw [map_list_sum, List.map_map]
      congr 1
      apply List.map_congr_left
      intro g _
      simp [map_pow]
    rw [hQ0]
    simp only [map_add, map_pow, MvPolynomial.aeval_X, Sum.elim_inr, hsum]
    constructor
    · intro hz
      have hnn : 0 ≤ (gates.map (fun g => (MvPolynomial.aeval (Sum.elim x w) g) ^ 2)).sum :=
        List.sum_nonneg (fun y hy => by
          simp only [List.mem_map] at hy
          obtain ⟨g, _, rfl⟩ := hy
          exact sq_nonneg _)
      have h1 : w out ^ 2 = 0 := by linarith [sq_nonneg (w out)]
      have h2 : (gates.map (fun g => (MvPolynomial.aeval (Sum.elim x w) g) ^ 2)).sum = 0 := by
        linarith [sq_nonneg (w out)]
      refine ⟨by
        have h1' : w out * w out = 0 := by rw [← pow_two]; exact h1
        exact (mul_eq_zero.mp h1').elim id id, ?_⟩
      intro g hg
      have hmem : (MvPolynomial.aeval (Sum.elim x w) g) ^ 2 ∈
          gates.map (fun g => (MvPolynomial.aeval (Sum.elim x w) g) ^ 2) :=
        List.mem_map_of_mem hg
      have hzero := a12_sum_eq_zero_of_nonneg _
        (fun y hy => by
          simp only [List.mem_map] at hy
          obtain ⟨g', _, rfl⟩ := hy
          exact sq_nonneg _) h2 _ hmem
      have hzero' : MvPolynomial.aeval (Sum.elim x w) g *
          MvPolynomial.aeval (Sum.elim x w) g = 0 := by
        rw [← pow_two]; exact hzero
      exact (mul_eq_zero.mp hzero').elim id id
    · rintro ⟨h1, h2⟩
      have hsum0 : (gates.map (fun g =>
          (MvPolynomial.aeval (Sum.elim x w) g) ^ 2)).sum = 0 :=
        List.sum_eq_zero (fun y hy => by
          simp only [List.mem_map] at hy
          obtain ⟨g, hg, rfl⟩ := hy
          rw [h2 g hg]
          norm_num)
      rw [h1, hsum0]
      norm_num
  set e : (Fin (m + 1) ⊕ Fin k) ≃ Fin (m + k + 1) :=
    finSumFinEquiv.trans (finCongr (by omega : m + 1 + k = m + k + 1)) with he
  have he0 : e (Sum.inl 0) = 0 := by
    ext
    simp [he, finSumFinEquiv]
  refine ⟨m + k, MvPolynomial.rename e Q0,
    le_trans (MvPolynomial.totalDegree_rename_le _ _) hQ0deg, ?_⟩
  intro q
  constructor
  · rintro ⟨w', hw'⟩
    set A : Fin (m + 1) ⊕ Fin k → ℚ := Fin.cons q w' ∘ e with hA
    set x : Fin (m + 1) → ℚ := fun i => A (Sum.inl i) with hx
    set w : Fin k → ℚ := fun j => A (Sum.inr j) with hw
    have hAxw : A = Sum.elim x w := by
      funext s
      cases s <;> rfl
    have hx0 : x 0 = q := by
      simp [hx, hA, he0]
    have hQ : MvPolynomial.aeval (Sum.elim x w) Q0 = 0 := by
      have h1 : MvPolynomial.aeval A Q0 = 0 := by
        rw [hA, ← MvPolynomial.aeval_rename]
        exact hw'
      rwa [hAxw] at h1
    obtain ⟨hout, hgates⟩ := (hQ0eval x w).mp hQ
    obtain ⟨w1, _, hu⟩ := hcirc x
    have hPx : MvPolynomial.aeval x P = 0 := by
      have := hu w hgates
      rw [hout] at this
      exact this.symm
    have hxcons : x = Fin.cons q (Fin.tail x) := by
      conv_lhs => rw [← Fin.cons_self_tail x, hx0]
    exact (hP q).mp ⟨Fin.tail x, by rw [← hxcons]; exact hPx⟩
  · intro hq
    obtain ⟨x', hx'⟩ := (hP q).mpr hq
    obtain ⟨w, hgates, hu⟩ := hcirc (Fin.cons q x')
    have hout : w out = 0 := by
      rw [hu w hgates, hx']
    have hQ : MvPolynomial.aeval (Sum.elim (Fin.cons q x') w) Q0 = 0 :=
      (hQ0eval _ _).mpr ⟨hout, hgates⟩
    set B : Fin (m + k + 1) → ℚ := Sum.elim (Fin.cons q x') w ∘ e.symm with hB
    have hB0 : B 0 = q := by
      have h1 : e.symm 0 = Sum.inl 0 := by
        rw [← he0]
        exact Equiv.symm_apply_apply e (Sum.inl 0)
      simp [hB, h1]
    refine ⟨Fin.tail B, ?_⟩
    have hcons : Fin.cons q (Fin.tail B) = B := by
      conv_lhs => rw [← hB0]
      exact Fin.cons_self_tail B
    rw [hcons, MvPolynomial.aeval_rename]
    have hcomp : B ∘ e = Sum.elim (Fin.cons q x') w := by
      funext s
      simp [hB]
    rw [hcomp]
    exact hQ
