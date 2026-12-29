import Mathlib

theorem Conjectures.SampleCompression.TwoAnchorPairReduction : ((by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  let score {X : Type} (L : Finset (X × Bool) → X → Bool) (K : Finset (X × Bool))
      (w : Finset (X × Bool) → ℝ) (p : X × Bool) : ℝ :=
    ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  let unforced {X : Type} (G : Set (X → Bool)) (K : Finset (X × Bool)) (p : X × Bool) : Prop :=
    ∃ h ∈ G, fits h K ∧ h p.1 ≠ p.2
  let edge {X : Type} (G : Set (X → Bool)) (K : Finset (X × Bool)) (p q : X × Bool) : Prop :=
    unforced G K p ∧ unforced G K q ∧
    (∃ h ∈ G, h p.1 = p.2 ∧ h q.1 = q.2) ∧
    (∃ h ∈ G, h p.1 ≠ p.2 ∧ h q.1 = q.2) ∧
    (∃ h ∈ G, h p.1 = p.2 ∧ h q.1 ≠ q.2) ∧
    (∃ h ∈ G, h p.1 ≠ p.2 ∧ h q.1 ≠ q.2)
  exact ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)), vc X G 2 →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ 2 ∧
        ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ p ∈ S, ∀ q ∈ S, edge G K p q →
            (3:ℝ)/4 ≤ score L K w p ∨ (3:ℝ)/4 ≤ score L K w q) →
  (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  exact ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)), vc X G 2 →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ 2 ∧
        ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ W ⊆ S, star G K W → 2 < W.card →
            ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0)) := by
  classical
  intro h vc real fits star consistent X hX G hv
  obtain ⟨L, hL, hS⟩ := h X hX G hv
  refine ⟨L, hL, ?_⟩
  intro S hs
  obtain ⟨K, hK, hk, w, ⟨hn, ht⟩, he⟩ := hS S hs
  refine ⟨K, hK, hk, ?_⟩
  let B (p : X × Bool) := K.powerset.filter fun U => L U p.1 ≠ p.2
  have hm (p : X × Bool) :
      (∑ U ∈ B p, w U) + (∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0) = 1 := by
    unfold B
    rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← ht]
    apply Finset.sum_congr rfl
    intro U _
    by_cases h0 : L U p.1 = p.2 <;> simp [h0]
  have hd (W : Finset (X × Bool)) (hw : W ⊆ S) (hsw : star G K W)
      (hb : ∀ p ∈ W, 1 / 4 < ∑ U ∈ B p, w U) :
      (W : Set (X × Bool)).PairwiseDisjoint B := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro U hU hV
    obtain ⟨f, hf, hfit⟩ := hs
    obtain ⟨g, hg, hgk, hgw, hgp⟩ := hsw p hp
    obtain ⟨l, hl, hlk, hlw, hlq⟩ := hsw q hq
    obtain ⟨hu, hup⟩ := Finset.mem_filter.mp hU
    have huq := (Finset.mem_filter.mp hV).2
    have hgu := (hL U ⟨f, hf, fun x b hxb => hfit x b (hK (Finset.mem_powerset.mp hu hxb))⟩).1
    have hz := he p (hw hp) q (hw hq)
      ⟨⟨g, hg, hgk, hgp⟩, ⟨l, hl, hlk, hlq⟩,
        ⟨f, hf, hfit _ _ (hw hp), hfit _ _ (hw hq)⟩,
        ⟨g, hg, hgp, hgw q hq hpq.symm⟩, ⟨l, hl, hlw p hp hpq, hlq⟩,
        ⟨L U, hgu, hup, huq⟩⟩
    rcases hz with hz | hz
    · linarith only [hz, hm p, hb p hp]
    · linarith only [hz, hm q, hb q hq]
  by_cases hw : ∃ U ∈ K.powerset, 1 / 4 < w U
  · obtain ⟨U, hu, htU⟩ := hw
    refine ⟨fun V => if U = V then 1 else 0, ⟨?_, ?_⟩, ?_⟩
    · intro V _
      by_cases e : U = V <;> simp [e]
    · simp [hu]
    intro W hw hs' hc
    have hh : ∃ p ∈ W, L U p.1 = p.2 := by
      by_contra! hh
      have hx (p) (hp : p ∈ W) : U ∈ B p := Finset.mem_filter.mpr ⟨hu, hh p hp⟩
      have hy : ∀ p ∈ W, 1 / 4 < ∑ V ∈ B p, w V := by
        intro p hp
        exact htU.trans_le (Finset.single_le_sum
          (f := w) (fun V hV => hn V (Finset.mem_filter.mp hV).1) (hx p hp))
      obtain ⟨p, hp, q, hq, hnq⟩ := Finset.one_lt_card.mp (show 1 < W.card by omega)
      exact Finset.disjoint_left.mp (hd W hw hs' hy hp hq hnq) (hx p hp) (hx q hq)
    obtain ⟨p, hp, hpu⟩ := hh
    refine ⟨p, hp, ?_⟩
    rw [Finset.sum_eq_single_of_mem U hu]
    · norm_num [hpu]
    · intro V _ hV
      simp [Ne.symm hV]
  · push Not at hw
    refine ⟨w, ⟨hn, ht⟩, ?_⟩
    intro W hW hst hc
    by_contra! hbad
    have hb : ∀ p ∈ W, 1 / 4 < ∑ U ∈ B p, w U := by
      intro p hp
      linarith only [hm p, hbad p hp]
    have hcard (p) (hp : p ∈ W) : 2 ≤ (B p).card := by
      have hh : ∑ U ∈ B p, w U ≤ ∑ _U ∈ B p, (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun U hu => hw U (Finset.mem_filter.mp hu).1
      rw [Finset.sum_const, nsmul_eq_mul] at hh
      by_contra! hsmall
      have hz : ((B p).card : ℝ) ≤ 1 := by exact_mod_cast (show (B p).card ≤ 1 by omega)
      linarith only [hz, hh, hb p hp]
    have hsub : W.biUnion B ⊆ K.powerset := by
      intro U hU
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hU
      exact (Finset.mem_filter.mp hp).1
    have ht' := Finset.card_le_card hsub
    rw [Finset.card_biUnion (hd W hW hst hb), Finset.card_powerset] at ht'
    have hh : ∑ _p ∈ W, 2 ≤ ∑ p ∈ W, (B p).card := Finset.sum_le_sum hcard
    rw [Finset.sum_const, smul_eq_mul] at hh
    have hf : 2 ^ K.card ≤ (4 : ℕ) := Nat.pow_le_pow_right (by decide) hk
    omega
