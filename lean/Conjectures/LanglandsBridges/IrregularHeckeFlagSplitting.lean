import Mathlib

theorem Conjectures.LanglandsBridges.IrregularHeckeFlagSplitting : (by
  classical
  exact
    ∀ (L O M N Z : Type*) [Lattice L] [BoundedOrder L]
      [Lattice O] [BoundedOrder O] [Group Z] [Fintype Z]
      (d : L → O) (dm : M → N)
      (Hd : L → M) (Hb : O → N) (sp : M → L) (ev : N → O)
      (ed : L → L) (eb : O → O)
      (s c r : L) (a : Z → L) (T : Set O),
      let K := fun x => ed (sp (Hd x))
      let J := fun u => eb (ev (Hb u))
      (∀ x y z : O, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) →
      Function.Injective d → d ⊥ = ⊥ →
      (∀ x y, d (x ⊔ y) = d x ⊔ d y ∧ d (x ⊓ y) = d x ⊓ d y) →
      (∀ x, x ≤ s → dm (Hd x) = Hb (d x)) →
      (∀ w, d (sp w) = ev (dm w)) →
      (∀ x, d (ed x) = eb (d x)) →
      s ⊓ c = ⊥ → s ⊔ c = r →
      (∀ u ∈ T, u ≤ d r) →
      (∀ u ∈ T, ∀ v ∈ T, u ⊔ v ∈ T ∧ u ⊓ v ∈ T) →
      (∀ z, d (a z) ∈ T ∧ d (a z) ≠ ⊥ ∧
        ∀ u ∈ T, u ≤ d (a z) → u = ⊥ ∨ u = d (a z)) →
      Finset.univ.sup (fun z => d (a z)) = d r →
      (∀ u, u ≤ d s → J u ∈ T ∧ J u ⊓ d s = u ∧ J u = u ⊔ (J u ⊓ d c)) →
      (∀ (n : ℕ) (f : Fin (n + 1) → O),
        StrictMono f → (∀ i, f i ≤ d s) → n ≤ Fintype.card Z) →
      (∀ (n : ℕ) (f : Fin (n + 1) → L),
        StrictMono f → (∀ i, f i ≤ s) → n ≤ Fintype.card Z) ∧
      (∀ x, x ≤ s →
        d (K x) = J (d x) ∧ K x ⊓ s = x ∧
        ∃ F : Finset Z,
          let w := F.sup a
          let y := ((K x ⊓ c) ⊔ w) ⊓ s
          K x ⊓ w = ⊥ ∧ K x ⊔ w = r ∧ x ⊓ y = ⊥ ∧ x ⊔ y = s)) := by
  classical
  intro L O M N Z _ _ _ _ _ _ d dm Hd Hb sp ev ed eb s c r a T K J modO inj db mapD hd hs he sc sr bound close atom full good maxChain
  have ds (x y : L) := (mapD x y).1
  have di (x y : L) := (mapD x y).2
  have le (x y : L) : d x ≤ d y ↔ x ≤ y := by
    rw [← inf_eq_left, ← di, inj.eq_iff, inf_eq_left]
  have mono : Monotone d := fun x y h => (le x y).2 h
  have strict : StrictMono d := fun x y h => (mono h.le).lt_of_ne (inj.ne h.ne)
  have modL (x y z : L) (h : x ≤ z) : x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z := by
    apply inj
    rw [ds,di,di,ds,modO _ _ _ (mono h)]
  constructor
  · intro n f hf hl
    exact maxChain n (d ∘ f) (strict.comp hf) fun i => mono (hl i)
  intro x hx
  have eq : d (K x) = J (d x) := by
    unfold K J
    rw [he, hs, hd x hx]
  obtain ⟨hm,hk,ht⟩ := good (d x) (mono hx)
  rw [←eq] at hm hk ht
  have ks : K x ⊓ s = x := inj ((di _ _).trans hk)
  have ku : K x = x ⊔ (K x ⊓ c) := by
    apply inj
    rw [ds,di]
    exact ht
  refine ⟨eq,ks,?_⟩
  let family := Finset.univ.filter fun F : Finset Z => K x ⊓ F.sup a = ⊥
  have hn : family.Nonempty := ⟨∅,by simp [family]⟩
  obtain ⟨F,hF,hmax⟩ := family.exists_max_image Finset.card hn
  let w := F.sup a
  have kw : K x ⊓ w = ⊥ := (Finset.mem_filter.mp hF).2
  have closedF (G : Finset Z) : d (K x ⊔ G.sup a) ∈ T := by
    induction G using Finset.induction_on with
    | empty => simpa
    | @insert z G h ih =>
      rw [Finset.sup_insert, sup_left_comm,ds]
      exact (close _ (atom z).1 _ ih).1
  have hclosed : d (K x ⊔ w) ∈ T := closedF F
  have sum : K x ⊔ w = r := by
    refine le_antisymm ((le _ _).mp (bound _ hclosed)) ((le _ _).mp ?_)
    rw [←full]
    refine Finset.sup_le fun z _ => ?_
    by_contra bad
    have aux := (close _ (atom z).1 _ hclosed).2
    have bot : a z ⊓ (K x ⊔ w) = ⊥ := by
      rcases (atom z).2.2 _ aux inf_le_left with h|h
      · exact inj ((di _ _).trans (h.trans db.symm))
      · exact (bad (inf_eq_left.mp h)).elim
    have mid : (w ⊔ a z) ⊓ (K x ⊔ w) = w := by
      rw [←modL _ _ _ le_sup_right, bot, sup_bot_eq]
    have fresh : z ∉ F := fun hz => bad (mono ((Finset.le_sup (f:=a) hz).trans le_sup_right))
    have hh : K x ⊓ (insert z F : Finset Z).sup a = ⊥ := by
      rw [Finset.sup_insert,sup_comm (a z)]
      change K x ⊓ (w ⊔ a z) = ⊥
      apply le_bot_iff.mp
      refine le_trans (b:=K x ⊓ w) (le_inf inf_le_left ?_) kw.le
      refine le_trans ?_ mid.le
      exact le_inf inf_le_right (inf_le_left.trans le_sup_left)
    have hg := hmax (insert z F) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    rw [Finset.card_insert_of_notMem fresh] at hg
    omega
  refine ⟨F,kw,sum,?_,?_⟩
  · have mid : ((K x ⊓ c) ⊔ w) ⊓ K x = K x ⊓ c := by
      rw [←modL _ _ _ inf_le_left,inf_comm w,kw,sup_bot_eq]
    change x ⊓ (((K x ⊓ c) ⊔ w) ⊓ s) = ⊥
    apply le_bot_iff.mp
    have xk : x ≤ K x := ks.symm.le.trans inf_le_left
    refine le_trans (b:=s ⊓ c) (le_inf (inf_le_left.trans hx) ?_) sc.le
    refine le_trans (b:=K x ⊓ c) ?_ inf_le_right
    refine le_trans ?_ mid.le
    exact le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans xk)
  · change x ⊔ (((K x ⊓ c) ⊔ w) ⊓ s) = s
    rw [modL _ _ _ hx,←sup_assoc,←ku,sum,←sr,inf_eq_right.mpr le_sup_left]
