import Mathlib.Tactic

namespace PartitionCuts

open Finset

variable {V Q I : Type} [LinearOrder V]

def Initial (P S : Finset V) : Prop :=
  P ⊆ S ∧ ∀ u ∈ P, ∀ v ∈ S, v ≤ u → v ∈ P

theorem initial_exists (S : Finset V) (t : ℕ) (ht : t ≤ S.card) :
    ∃ P, Initial P S ∧ P.card = t := by
  induction t generalizing S with
  | zero => exact ⟨∅, ⟨empty_subset _, by simp⟩, card_empty⟩
  | succ t ih =>
    have hs : S.Nonempty := card_pos.mp (by omega)
    let a := S.min' hs
    have ha : a ∈ S := min'_mem S hs
    have hx : (S.erase a).card = S.card - 1 := card_erase_of_mem ha
    obtain ⟨P,⟨sub,low⟩,hc⟩ := ih (S.erase a) (by omega)
    have ha' : a ∉ P := fun h => notMem_erase a S (sub h)
    refine ⟨insert a P,⟨insert_subset ha (sub.trans (erase_subset _ _)),?_⟩,?_⟩
    · intro u hu v hv hle
      by_cases he : v = a
      · exact mem_insert.mpr (.inl he)
      have hlt : a < v := lt_of_le_of_ne (min'_le S v hv) (Ne.symm he)
      have hu' : u ∈ P := (mem_insert.mp hu).resolve_left (ne_of_gt (hlt.trans_le hle))
      exact mem_insert_of_mem (low u hu' v (mem_erase.mpr ⟨he,hv⟩) hle)
    · rw [card_insert_of_notMem ha', hc]

theorem initial_nested {P R S T : Finset V} (hp : Initial P S) (hr : Initial R T) :
    S ∩ R ⊆ P ∨ T ∩ P ⊆ R := by
  by_cases h : S ∩ R ⊆ P
  · exact Or.inl h
  right
  obtain ⟨v,hv,hv'⟩ := not_subset.mp h
  obtain ⟨vs,vr⟩ := mem_inter.mp hv
  intro u hu
  obtain ⟨ut,up⟩ := mem_inter.mp hu
  exact hr.2 v vr u ut (le_of_not_ge fun hle => hv' (hp.2 u up v vs hle))

variable [DecidableEq Q]

def conflicts (S T : Finset V) (a b : V → Q) : Finset V :=
  (S ∩ T).filter fun v => a v ≠ b v

def errors (S : Finset V) (a x : V → Q) : Finset V :=
  S.filter fun v => x v ≠ a v

theorem initial_conflict_bound {P R S T : Finset V} (hp : Initial P S) (hr : Initial R T)
    (a b x : V → Q) :
    (conflicts S T a b).card ≤ max P.card R.card +
      (errors (S \ P) a x).card + (errors (T \ R) b x).card := by
  let D := (S ∩ T) ∩ (P ∪ R)
  have size : D.card ≤ max P.card R.card := by
    rcases initial_nested hp hr with h|h
    · refine (card_le_card (s := D) (t := P) ?_).trans (le_max_left _ _)
      intro u hu
      obtain ⟨hst,hur⟩ := mem_inter.mp hu
      exact (mem_union.mp hur).elim id (fun k => h (mem_inter.mpr ⟨(mem_inter.mp hst).1,k⟩))
    · refine (card_le_card (s := D) (t := R) ?_).trans (le_max_right _ _)
      intro u hu
      obtain ⟨hst,hur⟩ := mem_inter.mp hu
      exact (mem_union.mp hur).elim (fun k => h (mem_inter.mpr ⟨(mem_inter.mp hst).2,k⟩)) id
  have sub : conflicts S T a b ⊆ D ∪ errors (S \ P) a x ∪ errors (T \ R) b x := by
    intro u hu
    obtain ⟨hst,hne⟩ := mem_filter.mp hu
    obtain ⟨hs,ht⟩ := mem_inter.mp hst
    by_cases h : u ∈ P ∪ R
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hst,h⟩))
    have np : u ∉ P := fun he => h (mem_union_left _ he)
    have nr : u ∉ R := fun he => h (mem_union_right _ he)
    by_cases hx : x u = a u
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,nr⟩,fun he => hne (hx.symm.trans he)⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,np⟩,hx⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add size (le_refl _))) (le_refl _)))

variable [Fintype V] [Fintype Q]

def errorBall (S : Finset V) (a : V → Q) (r : ℕ) : Finset (V → Q) :=
  univ.filter fun x => (errors S a x).card ≤ r

theorem error_fiber (S E : Finset V) (a : V → Q) (he : E ⊆ S) :
    #{x | errors S a x = E} =
      (Fintype.card Q - 1) ^ E.card * Fintype.card Q ^ (Fintype.card V - S.card) := by
  classical
  let W := ((v : ↥E) → {z : Q // z ≠ a v.val}) × ({v // v ∉ S} → Q)
  let make (w : W) := fun v => if h : v ∈ S then
    (if k : v ∈ E then (w.1 ⟨v,k⟩).val else a v) else w.2 ⟨v,h⟩
  have ok (w : W) : errors S a (make w) = E := by
    ext v
    by_cases hv : v ∈ E
    · have h := (w.1 ⟨v,hv⟩).property
      simp [errors,make,he hv,hv,h]
    by_cases hs : v ∈ S <;> simp [errors,make,hv,hs]
  have good (x : {x // errors S a x = E}) (v : ↥E) : x.val v.val ≠ a v.val := by
    have h : v.val ∈ errors S a x.val := x.property.symm ▸ v.property
    exact (mem_filter.mp h).2
  let e : {x // errors S a x = E} ≃ W :=
    { toFun := fun x => ⟨fun v => ⟨x.val v.val, good x v⟩, fun v => x.val v.val⟩
      invFun := fun w => ⟨make w,ok w⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext v
        by_cases hs : v ∈ S
        · by_cases hv : v ∈ E
          · simp [make,hs,hv]
          have hx : x.val v = a v := by
            by_contra h
            exact hv (x.property ▸ (show v ∈ errors S a x.val from mem_filter.mpr ⟨hs,h⟩))
          simp [make,hs,hv,hx]
        simp [make,hs]
      right_inv := by
        intro w
        apply Prod.ext
        · funext v
          apply Subtype.ext
          simp [make,v.property,he v.property]
        · funext v
          simp [make,v.property] }
  have count (v : ↥E) : Fintype.card {z : Q // z ≠ a v.val} = Fintype.card Q - 1 := by
    rw [Fintype.card_subtype_compl (· = a v.val)]
    simp
  rw [← Fintype.card_subtype (fun x => errors S a x = E), Fintype.card_congr e]
  dsimp [W]
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun]
  simp only [count,prod_const,card_univ,Fintype.card_coe,Fintype.card_subtype_compl]

def volume (q n r : ℕ) : ℕ :=
  ∑ k ∈ range (r+1), n.choose k * (q-1)^k

theorem errorBall_card (S : Finset V) (a : V → Q) (r : ℕ) :
    (errorBall S a r).card = volume (Fintype.card Q) S.card r *
      Fintype.card Q ^ (Fintype.card V - S.card) := by
  classical
  let Z := S.powerset.filter fun E => E.card ≤ r
  have f (x : V → Q) : errors S a x ∈ Z ↔ (errors S a x).card ≤ r := by
    have sub : errors S a x ⊆ S := filter_subset _ _
    simp [Z,sub]
  have divide : (errorBall S a r).card = ∑ E ∈ Z, #{x | errors S a x = E} := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact congrArg card (filter_congr (fun x _ => (f x).symm))
  rw [divide]
  let q := Fintype.card Q
  calc
    _ = ∑ E ∈ Z, (q-1)^E.card * q^(Fintype.card V - S.card) := by
      exact sum_congr rfl fun E he => error_fiber S E a (mem_powerset.mp (mem_filter.mp he).1)
    _ = (∑ k ∈ range (r+1), S.card.choose k * (q-1)^k) * q^(Fintype.card V - S.card) := by
      rw [← sum_mul]
      congr 1
      dsimp [Z]
      rw [sum_filter, sum_powerset_apply_card (fun n => if n ≤ r then (q-1)^n else 0)]
      let g (k : ℕ) := S.card.choose k * (q-1)^k
      have lhs : ∀ k, S.card.choose k • (if k ≤ r then (q-1)^k else 0) =
          if k ≤ r then g k else 0 := by
        intro k
        by_cases h : k ≤ r <;> simp [g,h]
      simp_rw [lhs]
      rw [← sum_filter]
      refine sum_subset (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2)) ?_
      intro k hk hn
      have hl : S.card < k := by
        by_contra! hh
        exact hn (mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.le_of_lt_succ (mem_range.mp hk)⟩)
      simp [g,Nat.choose_eq_zero_of_lt hl]

theorem flexible_packing (T : Finset I) (S : I → Finset V) (a : I → V → Q)
    (t r : I → ℕ) (ht : ∀ i, t i ≤ (S i).card)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      max (t i) (t j) + r i + r j < (conflicts (S i) (S j) (a i) (a j)).card) :
    ∑ i ∈ T, volume (Fintype.card Q) ((S i).card - t i) (r i) *
        Fintype.card Q ^ (Fintype.card V - ((S i).card - t i)) ≤
      Fintype.card Q ^ Fintype.card V := by
  classical
  choose P low size using fun i => initial_exists (S i) (t i) (ht i)
  let U := fun i => errorBall (S i \ P i) (a i) (r i)
  have dis : (↑T : Set I).PairwiseDisjoint U := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun x hx hy => ?_
    have ha := (mem_filter.mp hx).2
    have hb := (mem_filter.mp hy).2
    have hz := initial_conflict_bound (low i) (low j) (a i) (a j) x
    rw [size, size] at hz
    exact (not_le.mpr (sep i hi j hj hij)) (hz.trans
      (Nat.add_le_add (Nat.add_le_add (le_refl _) ha) hb))
  have sz (i : I) : (U i).card = volume (Fintype.card Q) ((S i).card - t i) (r i) *
        Fintype.card Q ^ (Fintype.card V - ((S i).card - t i)) := by
    dsimp [U]
    rw [errorBall_card, card_sdiff_of_subset (low i).1, size]
  have h := card_le_univ (T.biUnion U)
  rw [card_biUnion dis,Fintype.card_fun] at h
  simpa only [sz] using h

theorem flexible_prefixes (T : Finset I) (S : I → Finset V) (a : I → V → Q)
    (k : ℕ) (ht : ∀ i, k ≤ (S i).card)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      k < (conflicts (S i) (S j) (a i) (a j)).card) :
    ∑ i ∈ T, Fintype.card Q ^ (Fintype.card V - ((S i).card - k)) ≤
      Fintype.card Q ^ Fintype.card V := by
  have h := flexible_packing T S a (fun _ => k) (fun _ => 0) ht
    (fun i hi j hj hij => by simpa using sep i hi j hj hij)
  simpa [volume] using h

end PartitionCuts

theorem Conjectures.ZeroErrorCodes.PuncturedPatternPacking :
  (by
  classical
  exact ∀ (V Q I : Type) [LinearOrder V] [DecidableEq Q] [Fintype V] [Fintype Q]
    (T : Finset I) (S : I → Finset V) (a : I → V → Q) (t r : I → ℕ),
    (∀ i, t i ≤ (S i).card) →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      max (t i) (t j) + r i + r j <
      ((S i ∩ S j).filter fun v => a i v ≠ a j v).card) →
    let q := Fintype.card Q
    let m := fun i => (S i).card - t i
    ∑ i ∈ T, (∑ k ∈ Finset.range (r i+1), (m i).choose k * (q-1)^k) *
      q ^ (Fintype.card V - m i) ≤ q ^ Fintype.card V) := by
  intro V Q I _ _ _ _ T S a t r ht sep
  exact PartitionCuts.flexible_packing T S a t r ht sep
