import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.CoreSet
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.AlphabetList
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Descend
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Subeigen

noncomputable section
open scoped Classical
open EIC
namespace ACG

theorem core_card : core.card = 236 := by
  rw [core, ← alphabetList_toFinset, List.filter_toFinset,
    List.toFinset_card_of_nodup (alphabetList_nodup.filter _)]
  decide +kernel

theorem core_compl_card : coreᶜ.card = 12 := by
  rw [Finset.card_compl, core_card, card_letter]

private theorem toral_mem (i : I) : Sum.inr i ∈ core :=
  mem_core.mpr (by change (0 : ℤ).natAbs ≤ 23; decide +kernel)

theorem core_nonrefl : ∃ x ∈ core, ¬ Std x x :=
  ⟨Sum.inr 0, toral_mem 0, id⟩

-- Negating roots and fixing toral letters reverses the standard relation.
private def oppLetter : Letter → Letter
  | .inl a => .inl ⟨-a.val, rt_neg a.property⟩
  | .inr i => .inr i

private theorem opp_twice (x : Letter) : oppLetter (oppLetter x) = x := by
  rcases x with a | i
  · exact congrArg Sum.inl (Subtype.ext (neg_neg a.val))
  · rfl

private theorem opp_mem (x : Letter) : oppLetter x ∈ core ↔ x ∈ core := by
  rcases x with a | i
  · rw [mem_core, mem_core]
    change (ht (-a.val)).natAbs ≤ 23 ↔ (ht a.val).natAbs ≤ 23
    rw [ht_neg, Int.natAbs_neg]
  · rfl

private theorem std_opp {x y : Letter} (h : Std x y) : Std (oppLetter y) (oppLetter x) := by
  rcases x with a | i <;> rcases y with b | j
  · change precedes a.val b.val at h
    change precedes (-b.val) (-a.val)
    refine ⟨neg_le_neg h.1, ?_⟩
    rcases h.2 with hb | ha | ⟨t, ha, hb⟩ | hip
    · exact .inr (.inl (by rwa [neg_neg]))
    · exact .inl ha
    · exact .inr (.inr (.inl ⟨t, neg_pos.mpr hb, neg_lt_zero.mpr ha⟩))
    · exact .inr (.inr (.inr (by rwa [ip_neg_left, ip_neg_right, neg_neg, ip_comm])))
  · exact neg_lt_zero.mpr h
  · exact neg_pos.mpr h
  · exact h

private theorem linked_opp {x y : Letter} (h : linked Std core x y) :
    linked Std core (oppLetter x) (oppLetter y) := by
  obtain ⟨hx, hy, hne, hxy, hyx⟩ := h
  refine ⟨(opp_mem x).mpr hx, (opp_mem y).mpr hy, ?_, ?_, ?_⟩
  · intro he
    exact hne (by simpa only [opp_twice] using congrArg oppLetter he)
  · intro hs
    exact hyx (by simpa only [opp_twice] using std_opp hs)
  · intro hs
    exact hxy (by simpa only [opp_twice] using std_opp hs)

-- The six positive roots of height at least 24 have full support and are
-- comparable with every positive root in the coordinatewise order.
private theorem outer_check :
    ∀ a ∈ posList, 23 < (ht a).natAbs →
      (∀ i, 0 < a i) ∧ ∀ b ∈ posList, a ≤ b ∨ b ≤ a := by
  decide +kernel

private theorem outer_pos {a : Root} (ha : Positive a.val) (h : Sum.inl a ∉ core)
    (y : Letter) : Std (.inl a) y ∨ Std y (.inl a) := by
  have hgt : 23 < (ht a.val).natAbs := lt_of_not_ge fun he => h (mem_core.mpr he)
  obtain ⟨hs, hc⟩ := outer_check _ (mem_posList.mpr ⟨a.property,ha⟩) hgt
  rcases y with b | i
  · rcases root_sign b.property with hb | hb
    · rcases hc _ (mem_posList.mpr ⟨b.property, hb⟩) with hab | hba
      · exact .inr ⟨hab, .inl ha.1⟩
      · exact .inl ⟨hba, .inl hb.1⟩
    · obtain ⟨i, hi, _⟩ := positive_ip_coord hb
      refine .inl ⟨?_, .inr (.inr (.inl ⟨i, hs i, neg_pos.mp hi⟩))⟩
      intro j
      exact (neg_nonneg.mp (hb.1 j)).trans (ha.1 j)
  · exact .inl (hs i)

theorem core_universal : universal Std core := by
  intro x hx y
  rcases x with a | i
  · rcases root_sign a.property with ha | ha
    · exact outer_pos ha hx y
    have hn : oppLetter (.inl a) ∉ core := fun hm => hx ((opp_mem _).mp hm)
    rcases outer_pos (a := ⟨-a.val, rt_neg a.property⟩) ha hn (oppLetter y) with h | h
    · right
      change Std (oppLetter (.inl a)) (oppLetter y) at h
      simpa only [opp_twice] using std_opp h
    · left
      change Std (oppLetter y) (oppLetter (.inl a)) at h
      simpa only [opp_twice] using std_opp h
  · exact (hx (toral_mem i)).elim

private def reached (x : Letter) : Prop :=
  x ∈ core ∧ Relation.ReflTransGen (linked Std core) (.inr 0) x

private theorem toral_reached (i : I) : reached (.inr i) := by
  refine ⟨toral_mem i, ?_⟩
  by_cases h : i = 0
  · subst i
    exact .refl
  · exact .single ⟨toral_mem _, toral_mem _, (fun he => h (Sum.inr.inj he).symm), id, id⟩

private theorem zero_reached {a : Root} (ha : Sum.inl a ∈ core)
    (hz : ∃ i : I, a.val i = 0) : reached (.inl a) := by
  obtain ⟨i, hi⟩ := hz
  refine ⟨ha, (toral_reached i).2.tail ⟨toral_mem i, ha, ?_, ?_, ?_⟩⟩
  · simp
  · simp [Std, hi]
  · simp [Std, hi]

private def incomparable (a b : L) : Prop := ¬a ≤ b ∧ ¬b ≤ a

private theorem next_reached {a b : Root} (ha : reached (.inl a)) (hb : Sum.inl b ∈ core)
    (h : incomparable a.val b.val) : reached (.inl b) := by
  refine ⟨hb, ha.2.tail ⟨ha.1, hb, ?_, ?_, ?_⟩⟩
  · intro he
    exact h.1 (le_of_eq (congrArg Subtype.val (Sum.inl.inj he)))
  · exact fun he => h.2 he.1
  · exact fun he => h.1 he.1

-- The first and last roots below miss a coordinate. The middle two form
-- a path with the first, reaching the last branching point at height 23.
private def a0 : Root := ⟨![4,2,3,2,3,2,1,0], by decide +kernel⟩
private def a1 : Root := ⟨![5,3,3,1,4,3,2,1], by decide +kernel⟩
private def a2 : Root := ⟨![5,2,4,2,4,3,2,1], by decide +kernel⟩
private def a3 : Root := ⟨![2,1,1,0,2,2,2,1], by decide +kernel⟩

private theorem route_check :
    ∀ a ∈ posList, (ht a).natAbs ≤ 23 → (∃ i, a i = 0) ∨
      incomparable a0.val a ∨ incomparable a1.val a ∨
      incomparable a2.val a ∨ incomparable a3.val a := by
  unfold incomparable
  decide +kernel

private theorem pos_reached {a : Root} (ha : Positive a.val) (hm : Sum.inl a ∈ core) :
    reached (.inl a) := by
  have h0 : reached (.inl a0) :=
    zero_reached (mem_core.mpr (by decide +kernel)) ⟨7, rfl⟩
  have h1 : reached (.inl a1) :=
    next_reached h0 (mem_core.mpr (by decide +kernel)) (by unfold incomparable; decide +kernel)
  have h2 : reached (.inl a2) :=
    next_reached h1 (mem_core.mpr (by decide +kernel)) (by unfold incomparable; decide +kernel)
  have h3 : reached (.inl a3) :=
    zero_reached (mem_core.mpr (by decide +kernel)) ⟨3, rfl⟩
  rcases route_check _ (mem_posList.mpr ⟨a.property, ha⟩) (mem_core.mp hm) with
    hz | hi | hi | hi | hi
  · exact zero_reached hm hz
  · exact next_reached h0 hm hi
  · exact next_reached h1 hm hi
  · exact next_reached h2 hm hi
  · exact next_reached h3 hm hi

private theorem core_reached (x : Letter) (hx : x ∈ core) : reached x := by
  rcases x with a | i
  · rcases root_sign a.property with ha | ha
    · exact pos_reached ha hx
    have hn := pos_reached (a := ⟨-a.val, rt_neg a.property⟩) ha ((opp_mem _).mpr hx)
    have hp : Relation.ReflTransGen (linked Std core) (oppLetter (.inr 0))
        (oppLetter (oppLetter (.inl a))) :=
      Relation.ReflTransGen.lift oppLetter (fun _ _ h => linked_opp h) _ _ hn.2
    rw [opp_twice] at hp
    exact ⟨hx, hp⟩
  · exact toral_reached i

theorem core_connected : connected Std core := by
  intro x hx y hy
  refine Relation.ReflTransGen.trans ?_ (core_reached y hy).2
  apply Relation.reflTransGen_swap.mp
  refine Relation.ReflTransGen.mono ?_ _ _ (core_reached x hx).2
  rintro a b ⟨ha, hb, hn, h, h'⟩
  exact ⟨hb, ha, Ne.symm hn, h', h⟩

theorem growth_data : GrowthData Std core := by
  refine ⟨std_poset, core_connected, core_universal, ?_, ?_, ?_, core_nonrefl, subeigen40⟩
  · rw [core_card]
    decide +kernel
  · exact core_compl_card.le
  · exact card_letter.le

end ACG
