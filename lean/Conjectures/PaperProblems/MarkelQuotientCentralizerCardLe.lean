import Mathlib

theorem Conjectures.PaperProblems.MarkelQuotientCentralizerCardLe : (∀ (G : Type) [Group G] [Fintype G] (N : Subgroup G) [N.Normal] (g : G), Nat.card (Subgroup.centralizer ({QuotientGroup.mk' N g} : Set (G ⧸ N))) ≤ Nat.card (Subgroup.centralizer ({g} : Set G))) := by
  classical
  intro G _ _ N _ g
  let f := QuotientGroup.mk' N
  obtain ⟨r,hr⟩ := (QuotientGroup.mk'_surjective N).hasRightInverse
  have h (x : G) : f (r (f x)) = f x := hr _
  let e : (conjugatesOf g) → (conjugatesOf (f g)) × N :=
    fun x => (⟨f x.val, f.map_isConj (show IsConj g x.val from x.property)⟩,
      ⟨x.val / r (f x.val), (QuotientGroup.eq_one_iff _).mp (by
        change f (x.val / r (f x.val)) = 1
        rw [map_div, h, div_self'])⟩)
  have hi : Function.Injective e := by
    intro x y hxy
    have ha : f x.val = f y.val := congrArg (fun z => z.1.val) hxy
    have hb : x.val / r (f x.val) = y.val / r (f y.val) := congrArg (fun z => z.2.val) hxy
    rw [ha] at hb
    exact Subtype.ext (div_left_inj.mp hb)
  have hc := Nat.card_le_card_of_injective e hi
  rw [Nat.card_prod] at hc
  have hx : (Subgroup.centralizer {g}).index ≤ (Subgroup.centralizer {f g}).index * Nat.card N := by
    rw [Subgroup.index_centralizer_eq_ncard, Subgroup.index_centralizer_eq_ncard,
      Set.ncard_def, Set.ncard_def]
    exact hc
  have hp : 0 < (Subgroup.centralizer {g}).index := Subgroup.index_pos
  change Nat.card (Subgroup.centralizer {f g}) ≤ _
  apply Nat.le_of_mul_le_mul_left _ hp
  refine (Nat.mul_le_mul_right _ hx).trans_eq ?_
  rw [mul_right_comm, Subgroup.index_mul_card, Subgroup.index_mul_card,
    ← N.card_eq_card_quotient_mul_card_subgroup]
