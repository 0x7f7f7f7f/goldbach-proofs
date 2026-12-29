import Mathlib



theorem Conjectures.LanglandsBridges.AffineCutPerverseRestrictionDefect : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (ϖ : R)
      (Z X Y U : Type) (d : Z → ℤ) (dx : X → ℤ) (dy : Y → ℤ)
      (j : U → X) (i : Z → Y)
      (M : Bool → Z → ℤ → Type)
      [∀ b z q, AddCommGroup (M b z q)] [∀ b z q, Module R (M b z q)]
      [∀ b z q, Module.Finite R (M b z q)]
      (T : Bool → Z → ℤ → Type) [∀ b z q, AddCommGroup (T b z q)]
      (red : ∀ b z q, M b z q →+ T b z q),
      ϖ ∈ IsLocalRing.maximalIdeal R →
      (∀ z, dy (i z) = d z) →
      (∀ b z q x, (red b z q x = 0 → ∃ y, x = ϖ • y)) →
      ∀ (K : Bool → X → ℤ → Type) (Dη : Type)
        (O : Dη → X → ℤ → Type) (N : Dη → Y → ℤ → Type)
        (w : Dη) (A B : Z → ℤ → Type)
        [∀ l y q, AddCommGroup (N l y q)]
        [∀ z q, AddCommGroup (A z q)] [∀ z q, AddCommGroup (B z q)]
        (f : ∀ z q, A z q →+ B z q)
        (a : ∀ z q, B z (q-1) →+ T false z q)
        (b : ∀ z q, T false z q →+ A z q)
        (c : ∀ z q, B z (q-1) →+ N w (i z) q)
        (e : ∀ z q, N w (i z) q →+ A z q),
        (∀ x q, (0 < q + dx x → Subsingleton (K false x q))) →
        (∀ x q, (q + dx x < 0 → Subsingleton (K true x q))) →
        (∀ x q, ((∀ u, (j u = x → Subsingleton (K false (j u) q))) →
          Subsingleton (O w x q))) →
        (∀ l, ((∀ x q, (0 < q + dx x → Subsingleton (O l x q))) →
          ∀ y q, (0 < q + dy y → Subsingleton (N l y q)))) →
        (∀ z q,
          (f z (q-1)).range = (a z q).ker ∧
          (a z q).range = (b z q).ker ∧ (b z q).range = (f z q).ker ∧
          (f z (q-1)).range = (c z q).ker ∧
          (c z q).range = (e z q).ker ∧ (e z q).range = (f z q).ker) →
        ∀ (I : Type) (V : I → Type) (δ : ∀ t, V t → ℤ)
          (k : ∀ t, V t → Option U)
          (DU : I → Type) (w₀ : ∀ t, DU t)
          (L : ∀ t, DU t → V t → ℤ → Type)
          (H : ∀ t, DU t → Z → ℤ → Type)
          (D P : I → Z → ℤ → Type)
          [∀ t l z q, AddCommGroup (H t l z q)]
          [∀ t z q, AddCommGroup (D t z q)]
          [∀ t z q, AddCommGroup (P t z q)]
          (l : ∀ t z q, D t z q →+ P t z q)
          (r : ∀ t z q, P t z q →+ H t (w₀ t) z q)
          (sp : ∀ t z q, P t z q →+ T true z q),
          (∀ t x u, (k t x = some u → δ t x = dx (j u) + 1)) →
          (∀ t x q, (k t x = none → Subsingleton (L t (w₀ t) x q))) →
          (∀ t x q u, (k t x = some u →
            Subsingleton (K true (j u) (q+1)) → Subsingleton (L t (w₀ t) x q))) →
          (∀ t l, ((∀ x q, (q + δ t x < 0 → Subsingleton (L t l x q))) →
            ∀ z q, (q + d z < 0 → Subsingleton (H t l z q)))) →
          (∀ t z q, Subsingleton (D t z q) ∧
            (l t z q).range = (r t z q).ker) →
          (∀ z q y, ∃ t x, sp t z q x = y) →
          (∀ z q, (0 < q + d z →
            Subsingleton (T false z q) ∧ Subsingleton (M false z q))) ∧
          (∀ z q, (q + d z < 0 →
            Subsingleton (T true z q) ∧ Subsingleton (M true z q)))) := by
  classical
  intro R _ _ π Z X Y U d dx dy j i M _ _ _ T _ red hπ hi hred
    K Dη O N w A B _ _ _ f a b c e hk₁ hk₂ ho hn hex
    I V δ k DU w₀ L H D P _ _ _ l r sp hδ hnone hsome hh hd hsp
  have lift (β : Bool) (z : Z) (q : ℤ) (ht : Subsingleton (T β z q)) :
      Subsingleton (M β z q) := by
    have ht0 : (⊤ : Submodule R (M β z q)) = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R)
        _ (Module.Finite.fg_top) ?_ (IsLocalRing.maximalIdeal_le_jacobson _)
      intro x _
      obtain ⟨y, hy⟩ := hred β z q x (ht.elim _ _)
      rw [hy]
      exact Submodule.smul_mem_smul hπ (Submodule.mem_top)
    have zero (x : M β z q) : x = 0 :=
      by
        have hx : x ∈ (⊤ : Submodule R (M β z q)) := Submodule.mem_top
        rw [ht0] at hx
        exact hx
    exact ⟨fun x y => (zero x).trans (zero y).symm⟩
  constructor
  · intro z q hq
    have nz := hn w (fun x t ht => ho x t (fun u hu =>
      hk₁ (j u) t (by rw [hu]; exact ht))) (i z) q (by rw [hi]; exact hq)
    obtain ⟨hfa,hab,hbf,hfc,_,hef⟩ := hex z q
    have zero (x : T false z q) : x = 0 := by
      have hbx : b z q x = 0 := by
        have hm : b z q x ∈ (e z q).range := by
          rw [hef,← hbf]
          exact ⟨x,rfl⟩
        obtain ⟨y,hy⟩ := hm
        rw [← hy,nz.elim y 0,map_zero]
      have hm : x ∈ (a z q).range := by
        rw [hab]
        exact hbx
      obtain ⟨y,hy⟩ := hm
      rw [← hy]
      change y ∈ (a z q).ker
      rw [← hfa,hfc]
      exact nz.elim (c z q y) 0
    have ht : Subsingleton (T false z q) := ⟨fun x y => (zero x).trans (zero y).symm⟩
    exact ⟨ht,lift _ _ _ ht⟩
  · intro z q hq
    have hz (t : I) : Subsingleton (H t (w₀ t) z q) := by
      refine hh t (w₀ t) ?_ z q hq
      intro x m hm
      cases hk : k t x with
      | none => exact hnone t x m hk
      | some u =>
        apply hsome t x m u hk
        apply hk₂
        rw [hδ t x u hk] at hm
        omega
    have zero (y : T true z q) : y = 0 := by
      obtain ⟨t,x,hx⟩ := hsp z q y
      obtain ⟨ds,hl⟩ := hd t z q
      have hm : x ∈ (l t z q).range := by
        rw [hl]
        exact (hz t).elim (r t z q x) 0
      obtain ⟨u,hu⟩ := hm
      rw [← hx,← hu,ds.elim u 0,map_zero,map_zero]
    have ht : Subsingleton (T true z q) := ⟨fun x y => (zero x).trans (zero y).symm⟩
    exact ⟨ht,lift _ _ _ ht⟩

