import Mathlib

theorem Conjectures.AiFoundations.LocalTreeConflictCriterion : (by
  classical
  exact ∀ (V X : Type) [Fintype V] [Preorder X] (o : V) (p : V → V) (d : V → ℕ)
    (R : V → X → (V → X) → Prop), (∀ v, v ≠ o → d v = d (p v) + 1) →
    (∀ v a b y, b ≤ a → R v a y → R v b y) →
    let child := fun v u => u ≠ o ∧ p u = v
    let step := fun (D : V → X → Prop) v a =>
      ∃ y, R v a y ∧ ∀ u, child v u → D u (y u)
    (¬ ∃ (x : V → X) (y : V → V → X),
      (∀ v, R v (x v) (y v)) ∧ ∀ u, u ≠ o → x u = y (p u) u) ↔
    ∃ D : V → X → Prop, (∀ v a b, b ≤ a → D v a → D v b) ∧
      (∀ v a, D v a ↔ step D v a) ∧ ∀ a, ¬ D o a) := by
  intro V X _ _ o p d R hd hmono child step
  classical
  constructor
  · intro hno
    let D := fun v a => ∃ S : V → X → Prop,
      (∀ w z, S w z → step S w z) ∧ S v a
    have unfoldD (v : V) (a : X) (ha : D v a) : step D v a := by
      obtain ⟨S, hs, h⟩ := ha
      obtain ⟨y, hy, hc⟩ := hs v a h
      exact ⟨y, hy, fun u hu => ⟨S, hs, hc u hu⟩⟩
    have foldD (v : V) (a : X) (ha : step D v a) : D v a := by
      refine ⟨step D, ?_, ha⟩
      rintro w z ⟨y, hy, hc⟩
      exact ⟨y, hy, fun u hu => unfoldD _ _ (hc u hu)⟩
    refine ⟨D, ?_, fun v a => ⟨unfoldD v a, foldD v a⟩, ?_⟩
    · intro v a b hba ha
      obtain ⟨y, hy, hc⟩ := unfoldD v a ha
      exact foldD v b ⟨y, hmono v a b y hba hy, hc⟩
    · intro a ha
      apply hno
      have witness (v : V) (b : X) : ∃ y : V → X, D v b →
          R v b y ∧ ∀ u, child v u → D u (y u) := by
        by_cases h : D v b
        · obtain ⟨y, hy⟩ := unfoldD v b h
          exact ⟨y, fun _ => hy⟩
        · exact ⟨fun _ => a, fun hb => (h hb).elim⟩
      choose F hF using witness
      let layer : ℕ → V → X := Nat.rec (motive := fun _ => V → X)
        (fun _ => a) (fun _ prev v => if v = o then a else F (p v) (prev (p v)) v)
      let x := fun v => layer (d v) v
      have root : x o = a := by
        unfold x
        cases d o <;> simp [layer]
      have edge (u : V) (hu : u ≠ o) : x u = F (p u) (x (p u)) u := by
        unfold x
        rw [hd u hu]
        simp [layer, hu]
      have hx (k : ℕ) (v : V) (h : d v = k) : D v (x v) := by
        induction k generalizing v with
        | zero =>
          by_cases hv : v = o
          · subst v
            rwa [root]
          · have := hd v hv
            omega
        | succ k ih =>
          by_cases hv : v = o
          · subst v
            rwa [root]
          · have hp : d (p v) = k := by have := hd v hv; omega
            rw [edge v hv]
            exact (hF _ _ (ih (p v) hp)).2 v ⟨hv, rfl⟩
      exact ⟨x, fun v => F v (x v), fun v => (hF v _ (hx _ v rfl)).1, edge⟩
  · rintro ⟨D, _, hD, ho⟩ ⟨x, y, hy, he⟩
    let bad := Finset.univ.filter fun v => ¬ D v (x v)
    have hob : o ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho _⟩
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image bad d ⟨o, hob⟩
    apply (Finset.mem_filter.mp hv).2
    apply (hD v (x v)).mpr
    refine ⟨y v, hy v, ?_⟩
    rintro u ⟨hu,rfl⟩
    rw [← he u hu]
    by_contra hh
    have hl := hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    have := hd u hu
    omega
