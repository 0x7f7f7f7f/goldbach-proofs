import Mathlib.Tactic

namespace PartitionCuts.Cover

open Finset

variable {I V : Type} [DecidableEq V]

def Gain (F : I → Finset (Finset V)) (d : ℕ) : Prop :=
  ∃ (L : Finset I) (p : I → Finset V), (∀ i ∈ L, p i ∈ F i) ∧ d + L.card ≤ (L.biUnion p).card

structure Row (T : Finset (Finset V)) (d : ℕ) : Prop where
  apart : (↑T : Set (Finset V)).PairwiseDisjoint id
  sizes : ∀ A ∈ T, 2 ≤ A.card
  total : (T.biUnion id).card = d + T.card

variable {F : I → Finset (Finset V)} {d q : ℕ} {T : Finset (Finset V)}

theorem Row.length (ht : Row T d) : T.card ≤ d := by
  have h := card_nsmul_le_sum T card 2 ht.sizes
  rw [smul_eq_mul] at h
  change T.card * 2 ≤ ∑ B ∈ T, B.card at h
  have t : ∑ B ∈ T, B.card = d + T.card := (card_biUnion ht.apart).symm.trans ht.total
  omega

theorem Row.block (ht : Row T d) {A : Finset V} (ha : A ∈ T) : A.card ≤ d + 1 := by
  have h := card_nsmul_le_sum (T.erase A) card 2
    (fun B hb => ht.sizes B (mem_of_mem_erase hb))
  have t : ∑ B ∈ T, B.card = d + T.card := (card_biUnion ht.apart).symm.trans ht.total
  have hg := add_sum_erase T card ha
  rw [smul_eq_mul] at h
  change (T.erase A).card * 2 ≤ ∑ B ∈ T.erase A, B.card at h
  have he := card_erase_add_one ha
  omega

def Ready (F : I → Finset (Finset V)) (d q : ℕ) (A : Finset V) : Prop :=
  ∀ W : Finset V, Disjoint A W → A.card + W.card ≤ d + q →
    ∃ C : Finset I, q ≤ C.card ∧
      ∀ i ∈ C, ∃ B ∈ F i, A.card ≤ B.card ∧ Disjoint B W

theorem reserve_points (A R : Finset V) (k : ℕ) (ha : A.card ≤ k)
    (hc : k ≤ (R ∪ A).card) :
    ∃ W ⊆ R, Disjoint A W ∧ A.card + W.card = k := by
  have hd : Disjoint A (R \ A) := disjoint_sdiff
  have he := card_union_of_disjoint hd.symm
  rw [sdiff_union_self_eq_union] at he
  have hl : k - A.card ≤ (R \ A).card := by omega
  obtain ⟨W,hw⟩ := card_pos.mp ((card_powersetCard _ _).symm ▸ Nat.choose_pos hl :
    0 < (powersetCard (k - A.card) (R \ A)).card)
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp hw
  exact ⟨W,hs.trans sdiff_subset,hd.mono_right hs,by omega⟩

theorem supply_gain (U : Finset (Finset V)) (L : Finset I) (p : I → Finset V)
    (hp : ∀ i ∈ L, p i ∈ F i)
    (hr : ∀ A ∈ U, A.card ≤ d+1 ∧ ∃ k, L.card + U.card ≤ k ∧ Ready F d k A)
    (hc : d + (L.card + U.card) ≤ (L.biUnion p ∪ U.biUnion id).card) : Gain F d := by
  classical
  induction U using Finset.induction_on generalizing L p with
  | empty =>
    exact ⟨L,p,hp,by simpa using hc⟩
  | @insert A U hn ih =>
    obtain ⟨ha,k,hk,hready⟩ := hr A (mem_insert_self _ _)
    have hn' := card_insert_of_notMem hn
    let R := L.biUnion p ∪ U.biUnion id
    have hc' : d + (L.card + (insert A U).card) ≤ (R ∪ A).card := by
      rw [biUnion_insert, id_eq, union_comm A, ← union_assoc] at hc
      exact hc
    obtain ⟨W,hs,hd,hw⟩ := reserve_points A R _ (by omega) hc'
    obtain ⟨C,hc₀,ho⟩ := hready W hd (by omega)
    obtain ⟨i,hi,hout⟩ := exists_mem_notMem_of_card_lt_card
      (show L.card < C.card by omega)
    obtain ⟨B,hb,hle,hd'⟩ := ho i hi
    let p' := Function.update p i B
    have hp' (j : I) (hj : j ∈ L) : p' j = p j := by
      exact Function.update_of_ne (show j ≠ i from fun e => hout (e ▸ hj)) _ _
    have hl : (insert i L).card = L.card + 1 := card_insert_of_notMem hout
    apply ih (insert i L) p'
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j
        simpa [p'] using hb
      rw [hp' j h]
      exact hp _ h
    · intro D hu
      obtain ⟨hD,q',hq,hq'⟩ := hr D (mem_insert_of_mem hu)
      exact ⟨hD,q',by omega,hq'⟩
    · have hsub : B ∪ W ⊆ (insert i L).biUnion p' ∪ U.biUnion id := by
        rw [biUnion_insert, show p' i = B from Function.update_self _ _ _,
            biUnion_congr rfl hp', union_assoc]
        exact union_subset_union (Subset.refl _) hs
      have hx := card_le_card hsub
      rw [card_union_of_disjoint hd'] at hx
      omega

theorem single_anchor {i : I} (ht : Row (F i) d) {A : Finset V} (ha : A ∈ F i)
    (hq : (F i).card ≤ q) (hr : ∀ B ∈ F i, B ≠ A → Ready F d q B) : Gain F d := by
  classical
  have he := card_erase_add_one ha
  apply supply_gain ((F i).erase A) {i} (fun _ => A)
  · simpa using ha
  · intro B hb
    obtain ⟨hne,hmem⟩ := mem_erase.mp hb
    exact ⟨ht.block hmem,q,by rw [card_singleton]; omega,hr B hmem hne⟩
  · have hx := ht.total
    rw [← insert_erase ha, biUnion_insert, id_eq] at hx
    rw [insert_erase ha] at hx
    simp only [singleton_biUnion,card_singleton,hx]
    omega

structure Side (F : I → Finset (Finset V)) (d q : ℕ) (i : I) where
  main : Finset V
  rest : Finset (Finset V)
  own : main ∈ F i
  short : ∀ A ∈ rest, A.card ≤ d+1
  flex : ∀ A ∈ rest, Ready F d q A

variable {i j : I}

def Side.points (x : Side F d q i) := x.main ∪ x.rest.biUnion id

def Side.cost (x : Side F d q i) := x.rest.card + 1

theorem two_anchors {q' : ℕ} (x : Side F d q i) (y : Side F d q' j) (hne : i ≠ j)
    (hx : x.cost + y.cost ≤ q) (hy : x.cost + y.cost ≤ q')
    (hc : d + (x.cost + y.cost) ≤ (x.points ∪ y.points).card) : Gain F d := by
  classical
  let p := fun k => if k = i then x.main else y.main
  have hu := card_union_le x.rest y.rest
  have hl : ({i,j} : Finset I).card = 2 := by simp [hne]
  have hsize : ({i,j} : Finset I).card + (x.rest ∪ y.rest).card ≤ x.cost + y.cost := by
    unfold Side.cost
    omega
  apply supply_gain (x.rest ∪ y.rest) {i,j} p
  · intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with h|h
    · subst k
      simpa [p] using x.own
    · subst k
      simpa [p,hne.symm] using y.own
  · intro A ha
    rcases mem_union.mp ha with h|h
    · exact ⟨x.short A h,q,hsize.trans hx,x.flex A h⟩
    · exact ⟨y.short A h,q',hsize.trans hy,y.flex A h⟩
  · have hp : ({i,j} : Finset I).biUnion p = x.main ∪ y.main := by
      rw [biUnion_insert,singleton_biUnion]
      simp [p,hne.symm]
    rw [hp,union_biUnion]
    have hs : x.main ∪ y.main ∪ (x.rest.biUnion id ∪ y.rest.biUnion id) = x.points ∪ y.points := by
      unfold Side.points
      ac_rfl
    rw [hs]
    exact (Nat.add_le_add (le_refl _) hsize).trans hc

def quota (F : I → Finset (Finset V)) (d : ℕ) (i : I) : ℕ :=
  (F i).card + d / 12

def Marked (F : I → Finset (Finset V)) (d : ℕ) (i : I) : Prop :=
  ∃ A ∈ F i, 3 * A.card + (F i).card ≤ d + 6 ∧ ¬ Ready F d (quota F d i) A

structure Pair (F : I → Finset (Finset V)) (d : ℕ) (i : I) where
  row : Row (F i) d
  first : Finset V
  second : Finset V
  ne : first ≠ second
  left : first ∈ F i
  right : second ∈ F i
  rich : ∀ A ∈ F i, A ≠ first → A ≠ second → Ready F d (quota F d i) A

theorem three_small (ht : Row T d) (Z : Finset (Finset V)) (hs : Z ⊆ T)
    (hz : 3 ≤ Z.card) : ∃ A ∈ Z, 3 * A.card + T.card ≤ d + 6 := by
  obtain ⟨A,ha,hmin⟩ := exists_min_image Z card (card_pos.mp (by omega))
  refine ⟨A,ha,?_⟩
  have t : ∑ B ∈ T, B.card = d + T.card := (card_biUnion ht.apart).symm.trans ht.total
  have lo := card_nsmul_le_sum Z (fun B => B.card) A.card hmin
  have hi := card_nsmul_le_sum (T \ Z) (fun B => B.card) 2
    (fun B hb => ht.sizes B (mem_sdiff.mp hb).1)
  rw [smul_eq_mul] at lo
  rw [smul_eq_mul,card_sdiff_of_subset hs] at hi
  have hsum := sum_sdiff hs (f := fun B => B.card)
  have ha' := ht.sizes A (hs ha)
  have prod : 3 * A.card + 2 * Z.card ≤ Z.card * A.card + 6 := by nlinarith
  have hle := card_le_card hs
  omega

theorem row_cases (hd : 0 < d) (ht : Row (F i) d) (hn : ¬ Gain F d)
    (hm : ¬ Marked F d i) : Nonempty (Pair F d i) := by
  classical
  let Z := (F i).filter (fun A => ¬ Ready F d (quota F d i) A)
  have hs : Z ⊆ F i := filter_subset _ _
  have hq : (F i).card ≤ quota F d i := Nat.le_add_right _ _
  have ht' : (F i).Nonempty := by
    by_contra he
    have h := ht.total
    rw [not_nonempty_iff_eq_empty.mp he] at h
    simp at h
    omega
  have no (A : Finset V) (ha : A ∈ F i) : ∃ B ∈ Z, B ≠ A := by
    by_contra! bad
    refine hn (single_anchor ht ha hq ?_)
    intro B hb hne
    by_contra hh
    exact hne (bad B (mem_filter.mpr ⟨hb,hh⟩))
  obtain ⟨C,hc⟩ := ht'
  obtain ⟨A,ha,_⟩ := no C hc
  obtain ⟨B,hb,hba⟩ := no A (hs ha)
  refine ⟨⟨ht,A,B,hba.symm,hs ha,hs hb,?_⟩⟩
  intro D hD hda hdb
  by_contra hf
  have hz : 3 ≤ Z.card := by
    have sub : ({D,B,A} : Finset (Finset V)) ⊆ Z := by
      exact insert_subset (mem_filter.mpr ⟨hD,hf⟩) (insert_subset hb (singleton_subset_iff.mpr ha))
    have h := card_le_card sub
    simpa [hda,hdb,hba] using h
  obtain ⟨K,hK,hk⟩ := three_small ht Z hs hz
  exact hm ⟨K, hs hK,hk,(mem_filter.mp hK).2⟩

end PartitionCuts.Cover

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

namespace PartitionCuts.Cover

open Finset

theorem incidence {I X : Type} [Fintype I] [Fintype X] [Nonempty X] [DecidableEq X]
    (E : I → Finset X) (p k : ℕ) (hp : 0 < p)
    (hsize : ∀ i, p * Fintype.card X ≤ (E i).card * k)
    (hover : ∀ x, #{i | x ∈ E i} ≤ p) : Fintype.card I ≤ k := by
  have hk : ∑ i, (E i).card ≤ Fintype.card X * p := by
    have eq : ∑ i, (E i).card = ∑ x, #{i | x ∈ E i} := by
      simp_rw [card_filter]
      rw [sum_comm]
      simp
    rw [eq]
    simpa only [card_univ,smul_eq_mul] using
      sum_le_card_nsmul univ (fun x => #{i | x ∈ E i}) p (fun x _ => hover x)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p * Fintype.card X from
    Nat.mul_pos hp Fintype.card_pos)
  calc
    _ = ∑ _ : I, p * Fintype.card X := by simp
    _ ≤ ∑ i, (E i).card * k := sum_le_sum fun i _ => hsize i
    _ = (∑ i, (E i).card) * k := (sum_mul _ _ _).symm
    _ ≤ (Fintype.card X * p) * k := Nat.mul_le_mul_right _ hk
    _ = _ := by ring

private theorem small_power (h : ℕ) : (h+1)*5^h ≤ 3*6^h := by
  induction h with
  | zero => decide
  | succ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> decide
    rw [pow_succ,pow_succ]
    calc
      _ = ((n+2)*5) * 5^n := by ring
      _ ≤ ((n+1)*6) * 5^n := Nat.mul_le_mul_right _ (by omega)
      _ = ((n+1)*5^n)*6 := by ring
      _ ≤ 3*6^n*6 := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

private theorem twelve_power (d h : ℕ) (hh : 12*h ≤ d) :
    (6^3 * 64)^h * 64^d ≤ (5^3 * 3^3)^h * 72^d := by
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hh
  rw [he,pow_add,pow_add,pow_mul,pow_mul,← mul_assoc,← mul_assoc,← mul_pow,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) h) (Nat.pow_le_pow_left (by decide) e)

theorem color_arithmetic (d b a w : ℕ) (ha : 3*a + b ≤ d+6)
    (hw : a + w ≤ d + (b + d/12)) :
    (d + d/12) * 4^(a+w) ≤ (351 * 2^d) * 3^w := by
  let h := d/12
  have hh : 12*h ≤ d := by unfold h; omega
  have ph : (d+h) * 5^h ≤ 39 * 6^h := by
    calc
      _ ≤ (13*(h+1))*5^h := Nat.mul_le_mul_right _ (by unfold h; omega)
      _ = 13*((h+1)*5^h) := by ring
      _ ≤ 13*(3*6^h) := Nat.mul_le_mul_left _ (small_power h)
      _ = _ := by ring
  let W := d + (b+h) - a
  have wa : a + W = d + (b+h) := by unfold W h; omega
  have wl : w ≤ W := by unfold W h; omega
  have we : 2*d + 4*b + 3*h ≤ 6 + 3*W := by omega
  have key : (6^3 * 64)^h * 64^d * 64^b ≤ (5^3 * 3^3)^h * 72^d * 81^b :=
    Nat.mul_le_mul (twelve_power d h hh) (Nat.pow_le_pow_left (by decide) b)
  have full : (d+h) * 4^(a+W) ≤ (351 * 2^d) * 3^W := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 5^h by positivity)
    apply (Nat.pow_le_pow_iff_left (n := 3) (by decide)).mp
    rw [wa]
    calc
      _ = ((d+h)*5^h)^3 * 64^d * 64^b * 64^h := by
        rw [mul_pow,mul_pow,← pow_mul, Nat.mul_comm (d + (b+h)), pow_mul,pow_add,pow_add]
        norm_num
        ring
      _ ≤ (39 * 6^h)^3 * 64^d * 64^b * 64^h := by gcongr
      _ = 39^3 * ((6^3 * 64)^h * 64^d * 64^b) := by
        simp only [mul_pow,← pow_mul]
        ring
      _ ≤ 39^3 * ((5^3 * 3^3)^h * 72^d * 81^b) := Nat.mul_le_mul_left _ key
      _ = 39^3 * (5^h)^3 * (2^d)^3 * 3^(2*d+4*b+3*h) := by
        rw [show (72 : ℕ) = 2^3*3^2 by decide,show (81 : ℕ) = 3^4 by decide]
        simp only [mul_pow,← pow_mul]
        ring
      _ ≤ 39^3 * (5^h)^3 * (2^d)^3 * 3^(6+3*W) := by gcongr
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^(W-w) by positivity)
  calc
    _ = (d+h)*4^(a+W) := by rw [mul_assoc,← pow_add, show a+w+(W-w) = a+W by omega]
    _ ≤ (351 * 2^d) * 3^W := full
    _ = (351 * 2^d) * 3^w * 3^(W-w) := by rw [mul_assoc (351*2^d) (3^w),← pow_add,Nat.add_sub_of_le wl]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

variable {I V : Type} [LinearOrder V] [Fintype V]

def markEvent (A W : Finset V) : Finset (V → Fin 4) :=
  univ.filter fun x => errors (A ∪ W) (fun _ => 0) x = W

theorem mark_size {A W : Finset V} {d b : ℕ} (hd : Disjoint A W)
    (ha : 3*A.card + b ≤ d+6) (hw : A.card + W.card ≤ d + (b + d/12)) :
    (d+d/12) * Fintype.card (V → Fin 4) ≤ (markEvent A W).card * (351*2^d) := by
  have ht : A.card + W.card ≤ Fintype.card V := by
    rw [← card_union_of_disjoint hd]
    exact card_le_univ _
  have hc : (markEvent A W).card = 3^W.card * 4^(Fintype.card V - (A.card+W.card)) := by
    unfold markEvent
    rw [error_fiber (A ∪ W) W _ subset_union_right,card_union_of_disjoint hd]
    simp
  rw [hc,Fintype.card_fun,Fintype.card_fin]
  let u := Fintype.card V - (A.card+W.card)
  calc
    _ = (d+d/12) * 4^(A.card+W.card) * 4^u := by
      rw [mul_assoc,← pow_add,Nat.add_sub_of_le ht]
    _ ≤ (351*2^d) * 3^W.card * 4^u :=
      Nat.mul_le_mul_right _ (color_arithmetic d b A.card W.card ha hw)
    _ = _ := by unfold u; ring

theorem mark_cross {A W A' W' : Finset V} {x : V → Fin 4}
    (hd : Disjoint A W) (hx : x ∈ markEvent A W) (hy : x ∈ markEvent A' W') :
    Disjoint A W' := by
  apply disjoint_left.mpr
  intro v hv hw
  have he : errors (A ∪ W) (fun _ => 0) x = W := (mem_filter.mp hx).2
  have he' : errors (A' ∪ W') (fun _ => 0) x = W' := (mem_filter.mp hy).2
  rw [← he'] at hw
  have hn : x v ≠ 0 := (mem_filter.mp hw).2
  refine disjoint_left.mp hd hv ?_
  rw [← he]
  exact mem_filter.mpr ⟨mem_union_left _ hv,hn⟩

omit [Fintype V] in
theorem blocker_exists {F : I → Finset (Finset V)} {d : ℕ}
    (ht : ∀ i, Row (F i) d) (J : Finset I) (hm : ∀ i ∈ J, Marked F d i) (i : ↥J) :
    ∃ A W : Finset V, A ∈ F i ∧ Disjoint A W ∧
      3*A.card + (F i).card ≤ d+6 ∧ A.card + W.card ≤ d + quota F d i ∧
      ∀ C : Finset I, (∀ j ∈ C, ∃ B ∈ F j, A.card ≤ B.card ∧ Disjoint B W) →
        C.card < d + d/12 := by
  obtain ⟨A,ha,hs,h⟩ := hm i i.property
  unfold Ready at h
  push Not at h
  obtain ⟨W,hd,hw,hn⟩ := h
  refine ⟨A,W,ha,hd,hs,hw,?_⟩
  intro C hc
  by_contra! hg
  have he : quota F d i ≤ C.card := (Nat.add_le_add (ht i).length (le_refl _)).trans hg
  obtain ⟨j,hj,hbad⟩ := hn C he
  obtain ⟨B,hb,hb',hdb⟩ := hc j hj
  exact hbad B hb hb' hdb

theorem marked_bound {F : I → Finset (Finset V)} {d : ℕ} (hd : 0 < d)
    (ht : ∀ i, Row (F i) d) (J : Finset I) (hm : ∀ i ∈ J, Marked F d i) :
    J.card ≤ 351*2^d := by
  classical
  choose A W hA hD hS hW hN using blocker_exists ht J hm
  let E := fun i => markEvent (A i) (W i)
  rw [← Fintype.card_coe]
  refine incidence E (d+d/12) _ (by omega) (fun i => mark_size (hD i) (hS i) (hW i)) ?_
  intro x
  let Y := univ.filter fun i => x ∈ E i
  change Y.card ≤ _
  by_cases h : Y.Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image Y (fun i => (A i).card) h
    have hsmall : (Y.image Subtype.val).card < d+d/12 := by
      apply hN i
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact ⟨A k,hA k,hmin k hk,
        mark_cross (hD k) (mem_filter.mp hk).2 (mem_filter.mp hi).2⟩
    rw [card_image_of_injective _ Subtype.val_injective] at hsmall
    exact hsmall.le
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

end PartitionCuts.Cover

namespace PartitionCuts

open Finset

variable {V I : Type} [DecidableEq V]

def toggle (v : V) (x : V → Bool) : V → Bool :=
  fun w => if w = v then !x w else x w

@[simp] theorem toggle_twice (v : V) (x : V → Bool) : toggle v (toggle v x) = x := by
  funext w
  by_cases h : w = v <;> simp [toggle, h]

variable [Fintype V]

def crossing (C : Finset (V → Bool)) (x : V → Bool) : Finset V :=
  univ.filter fun v => ¬ (toggle v x ∈ C ↔ x ∈ C)

theorem mem_crossing (C : Finset (V → Bool)) (x : V → Bool) (v : V) :
    v ∈ crossing C x ↔ ¬ (toggle v x ∈ C ↔ x ∈ C) := by
  simp only [crossing, mem_filter, mem_univ, true_and]

theorem boundary_half (C : Finset (V → Bool))
    (positive : ∀ x ∈ C, (crossing C x).Nonempty)
    (small : ∀ x ∈ C, ∀ v ∈ crossing C x, (crossing C (toggle v x)).card ≤ (crossing C x).card) :
    2 * C.card ≤ 2 ^ Fintype.card V := by
  classical
  let fee (x : V → Bool) (v : V) : ℚ :=
    if x ∈ C ∧ v ∈ crossing C x then (↑(crossing C x).card : ℚ)⁻¹ else 0
  have send (x : V → Bool) : ∑ v, fee x v = if x ∈ C then (1 : ℚ) else 0 := by
    by_cases hx : x ∈ C
    · have hne : (↑(crossing C x).card : ℚ) ≠ 0 := by
        exact_mod_cast (card_pos.mpr (positive x hx)).ne'
      simp only [fee, hx, true_and, ite_true]
      rw [← sum_filter]
      simp [mul_inv_cancel₀ hne]
    · simp [fee, hx]
  have recv (y : V → Bool) : ∑ v, fee (toggle v y) v ≤ if y ∈ C then (0 : ℚ) else 1 := by
    by_cases hy : y ∈ C
    · simp [fee, mem_crossing, hy]
    rw [ite_eq_right hy]
    calc
      _ ≤ ∑ v : V, if v ∈ crossing C y then (↑(crossing C y).card : ℚ)⁻¹ else 0 := by
        refine sum_le_sum fun v _ => ?_
        by_cases hv : toggle v y ∈ C
        · have hin : v ∈ crossing C (toggle v y) := by simp [mem_crossing, hv, hy]
          have hout : v ∈ crossing C y := by simp [mem_crossing, hv, hy]
          simp only [fee, hv, hin, hout, ite_true, and_self]
          apply inv_anti₀
          · exact_mod_cast (card_pos.mpr ⟨v,hout⟩)
          · have hh := small _ hv v hin
            rw [toggle_twice] at hh
            exact_mod_cast hh
        · simp [fee, hv, mem_crossing, hy]
      _ ≤ 1 := by
        rw [← sum_filter]
        by_cases h : (crossing C y).card = 0
        · simp [h]
        · have h' : (↑(crossing C y).card : ℚ) ≠ 0 := by exact_mod_cast h
          simp [mul_inv_cancel₀ h']
  have eq : ∑ x, ∑ v, fee x v = ∑ x, ∑ v, fee (toggle v x) v := by
    rw [sum_comm, sum_comm (f := fun x v => fee (toggle v x) v)]
    refine sum_congr rfl fun v _ => ?_
    let e : (V → Bool) ≃ (V → Bool) :=
      ⟨toggle v, toggle v, toggle_twice v, toggle_twice v⟩
    exact (e.sum_comp (fun x => fee x v)).symm
  have h : ∑ x : V → Bool, (if x ∈ C then (1 : ℚ) else 0) ≤
      ∑ x : V → Bool, (if x ∉ C then (1 : ℚ) else 0) := by
    simp_rw [← send]
    rw [eq]
    exact sum_le_sum fun y _ => by simpa only [ite_not] using recv y
  rw [sum_boole, sum_boole] at h
  have hh := (Nat.cast_le (α := ℚ)).mp h
  have tot := card_filter_add_card_filter_not (s := (univ : Finset (V → Bool))) (· ∈ C)
  simp only [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fun,
    Fintype.card_bool] at hh tot
  omega

def face (S : Finset V) (a : V → Bool) : Finset (V → Bool) :=
  univ.filter fun x => ∀ v ∈ S, x v = a v

theorem mem_face (S : Finset V) (a x : V → Bool) :
    x ∈ face S a ↔ ∀ v ∈ S, x v = a v := by
  simp only [face, mem_filter, mem_univ, true_and]

theorem face_card (S : Finset V) (a : V → Bool) :
    (face S a).card = 2 ^ (Fintype.card V - S.card) := by
  classical
  let e : ↥(face S a) ≃ ({v // v ∉ S} → Bool) :=
    { toFun := fun x v => x.val v.val
      invFun := fun y => ⟨fun v => if h : v ∈ S then a v else y ⟨v,h⟩,
        (mem_face _ _ _).mpr fun v hv => by simp [hv]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext v
        by_cases hv : v ∈ S
        · simpa only [dite_eq_left hv] using ((mem_face _ _ _).mp x.property v hv).symm
        · simp [hv]
      right_inv := by
        intro y
        funext v
        simp [v.property] }
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl] using Fintype.card_congr e

def Separated (S : I → Finset V) (a : I → V → Bool) : Prop :=
  ∀ i j, i ≠ j → ∀ v, ∃ w ∈ S i, w ∈ S j ∧ w ≠ v ∧ a i w ≠ a j w

theorem faces_half (T : Finset I) (S : I → Finset V) (a : I → V → Bool)
    (pos : ∀ i ∈ T, (S i).Nonempty) (sep : Separated S a) :
    2 * ∑ i ∈ T, 2 ^ (Fintype.card V - (S i).card) ≤ (2 : ℕ) ^ Fintype.card V := by
  classical
  let C := T.biUnion fun i => face (S i) (a i)
  have unique (i : I) (hi : i ∈ T) (j : I) (hne : i ≠ j) :
      Disjoint (face (S i) (a i)) (face (S j) (a j)) := by
    obtain ⟨v,_⟩ := pos i hi
    obtain ⟨w,hwi,hwj,_,hw⟩ := sep i j hne v
    exact disjoint_left.mpr fun x hx hy =>
      hw (((mem_face _ _ _).mp hx w hwi).symm.trans ((mem_face _ _ _).mp hy w hwj))
  have bad (i : I) (v : V) (hv : v ∈ S i) (y : V → Bool) (hy : y v ≠ a i v)
      (hag : ∀ w ∈ S i, w ≠ v → y w = a i w) : y ∉ C := by
    intro hm
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hm
    by_cases h : i = j
    · subst j
      exact hy ((mem_face _ _ _).mp hj v hv)
    obtain ⟨w,hwi,hwj,hne,hw⟩ := sep i j h v
    exact hw ((hag w hwi hne).symm.trans ((mem_face _ _ _).mp hj w hwj))
  have edge (i : I) (hi : i ∈ T) (x : V → Bool) (hx : x ∈ face (S i) (a i)) :
      crossing C x = S i := by
    have hx' : x ∈ C := mem_biUnion.mpr ⟨_,hi,hx⟩
    have agree := (mem_face _ _ _).mp hx
    ext v
    rw [mem_crossing, iff_true_intro hx', iff_true]
    constructor
    · intro h
      by_contra hv
      refine h (mem_biUnion.mpr ⟨_,hi,(mem_face _ _ _).mpr ?_⟩)
      intro w hw
      have hne : w ≠ v := fun e => hv (e ▸ hw)
      simp [toggle, hne, agree w hw]
    · intro hv
      refine bad i v hv _ ?_ ?_
      · simp [toggle, agree v hv]
      · intro w hw hne
        simp [toggle, hne, agree w hw]
  have hcard : C.card = ∑ i ∈ T, 2 ^ (Fintype.card V - (S i).card) := by
    dsimp [C]
    rw [card_biUnion (fun i hi j _ hne => unique i hi j hne)]
    exact sum_congr rfl fun i _ => face_card _ _
  rw [← hcard]
  apply boundary_half
  · intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    rw [edge i hi x hx']
    exact pos i hi
  intro x hx v hv
  obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
  have agree := (mem_face _ _ _).mp hx'
  have hy : toggle v x ∉ C := fun h => (mem_crossing _ _ _).mp hv (iff_of_true h hx)
  rw [edge i hi x hx'] at hv ⊢
  apply card_le_card
  intro w hw
  have hz : toggle w (toggle v x) ∈ C := by
    by_contra h
    exact (mem_crossing _ _ _).mp hw (iff_of_false h hy)
  by_contra hw'
  refine bad i v hv _ ?_ ?_ hz
  · have hne : v ≠ w := fun e => hw' (e ▸ hv)
    simp [toggle, hne, agree v hv]
  · intro z hz' hne
    have hzw : z ≠ w := fun e => hw' (e ▸ hz')
    simp [toggle, hne, hzw, agree z hz']

theorem gain_distance {d left right costLeft costRight lossAB lossBA : ℕ}
    (ab : d + left + costRight < d + right + costLeft + lossAB)
    (ba : d + right + costLeft < d + left + costRight + lossBA) :
    2 ≤ lossAB + lossBA := by
  omega

omit [Fintype V] in

theorem paid_conflicts (A B A' B' : Finset V) (d l r l' r' : ℕ)
    (hAB : Disjoint A B)
    (first : A.card + B.card = d + l + r)
    (second : A'.card + B'.card = d + l' + r')
    (ab : (A ∪ B').card < d + l + r')
    (ba : (A' ∪ B).card < d + l' + r) :
    ∀ v : V, ∃ w, w ≠ v ∧ (w ∈ A ∧ w ∈ B' ∨ w ∈ A' ∧ w ∈ B) := by
  have hs := card_union_add_card_inter A B'
  have ht := card_union_add_card_inter A' B
  have dis : Disjoint (A ∩ B') (A' ∩ B) := by
    exact hAB.mono inter_subset_left inter_subset_right
  have many : 1 < ((A ∩ B') ∪ (A' ∩ B)).card := by
    rw [card_union_of_disjoint dis]
    omega
  intro v
  obtain ⟨w,hw,hne⟩ := exists_mem_ne many v
  exact ⟨w,hne,by simpa only [mem_union, mem_inter] using hw⟩

theorem paid_cuts [Fintype I] (A B : I → Finset V) (l r : I → ℕ) (d : ℕ)
    (pos : ∀ i, (A i ∪ B i).Nonempty) (dis : ∀ i, Disjoint (A i) (B i))
    (tight : ∀ i, (A i).card + (B i).card = d + l i + r i)
    (blocked : ∀ i j, i ≠ j → (A i ∪ B j).card < d + l i + r j) :
    2 * ∑ i, 2 ^ (Fintype.card V - (d + l i + r i)) ≤ (2 : ℕ) ^ Fintype.card V := by
  classical
  let S := fun i => A i ∪ B i
  let col := fun i v => decide (v ∈ A i)
  have sep : Separated S col := by
    intro i j hij v
    obtain ⟨w,hne,h⟩ := paid_conflicts (A i) (B i) (A j) (B j)
      d (l i) (r i) (l j) (r j) (dis i) (tight i) (tight j)
      (blocked i j hij) (blocked j i hij.symm) v
    rcases h with ⟨hi,hj⟩ | ⟨hj,hi⟩
    · have no : w ∉ A j := fun hw => disjoint_left.mp (dis j) hw hj
      exact ⟨w,mem_union_left _ hi,mem_union_right _ hj,hne,by simp [col,hi,no]⟩
    · have no : w ∉ A i := fun hw => disjoint_left.mp (dis i) hw hi
      exact ⟨w,mem_union_right _ hi,mem_union_left _ hj,hne,by simp [col,hj,no]⟩
  have sizes (i : I) : (S i).card = d + l i + r i := by
    rw [show S i = A i ∪ B i from rfl,card_union_of_disjoint (dis i),tight]
  simpa only [sizes] using faces_half univ S col (fun i _ => pos i) sep

end PartitionCuts

namespace PartitionCuts.Cover

open Finset

section Sides

variable {I V : Type} [DecidableEq V] {F : I → Finset (Finset V)} {d : ℕ} {i j : I}

namespace Pair

def extra (x : Pair F d i) := ((F i).erase x.first).erase x.second

theorem mem_extra (x : Pair F d i) {A : Finset V} :
    A ∈ x.extra ↔ A ≠ x.second ∧ A ≠ x.first ∧ A ∈ F i := by
  simp only [extra,mem_erase]

theorem length (x : Pair F d i) : x.extra.card + 2 = (F i).card := by
  have e := card_erase_add_one x.left
  have f := card_erase_add_one (mem_erase.mpr ⟨x.ne.symm,x.right⟩)
  unfold extra
  omega

abbrev Cut (x : Pair F d i) := ↥(x.extra.powerset)

def leftBlocks (x : Pair F d i) (t : x.Cut) : Finset (Finset V) :=
  insert x.first t.val

def rightBlocks (x : Pair F d i) (t : x.Cut) : Finset (Finset V) :=
  insert x.second (x.extra \ t.val)

theorem split_blocks (x : Pair F d i) (t : x.Cut) :
    x.leftBlocks t ∪ x.rightBlocks t = F i ∧ Disjoint (x.leftBlocks t) (x.rightBlocks t) := by
  have h : t.val ⊆ x.extra := mem_powerset.mp t.property
  constructor
  · ext A
    simp only [leftBlocks,rightBlocks,mem_union,mem_insert,mem_sdiff]
    constructor
    · rintro ((rfl|ha)|(rfl|⟨ha,_⟩))
      · exact x.left
      · exact ((x.mem_extra).mp (h ha)).2.2
      · exact x.right
      · exact (x.mem_extra.mp ha).2.2
    intro ha
    by_cases hh : A = x.first
    · exact .inl (.inl hh)
    by_cases hg : A = x.second
    · exact .inr (.inl hg)
    by_cases he : A ∈ t.val
    · exact .inl (.inr he)
    exact .inr (.inr ⟨x.mem_extra.mpr ⟨hg,hh,ha⟩,he⟩)
  · apply disjoint_left.mpr
    intro A ha hb
    rcases mem_insert.mp ha with eq|he
    · subst A
      rcases mem_insert.mp hb with hh|hg
      · exact x.ne hh
      exact (x.mem_extra.mp (mem_sdiff.mp hg).1).2.1 rfl
    rcases mem_insert.mp hb with hh|hg
    · exact (x.mem_extra.mp (h he)).1 hh
    exact (mem_sdiff.mp hg).2 he

def red (x : Pair F d i) (t : x.Cut) : Side F d (quota F d i) i where
  main := x.first
  own := x.left
  rest := t.val
  short := fun _ ha => x.row.block (x.mem_extra.mp (mem_powerset.mp t.property ha)).2.2
  flex := by
    intro A ha
    obtain ⟨hb,hc,hm⟩ := x.mem_extra.mp (mem_powerset.mp t.property ha)
    exact x.rich A hm hc hb

def blue (x : Pair F d i) (t : x.Cut) : Side F d (quota F d i) i where
  main := x.second
  own := x.right
  rest := x.extra \ t.val
  short := fun _ ha => x.row.block (x.mem_extra.mp (mem_sdiff.mp ha).1).2.2
  flex := by
    intro A ha
    obtain ⟨hb,hc,hm⟩ := x.mem_extra.mp (mem_sdiff.mp ha).1
    exact x.rich A hm hc hb

theorem price (x : Pair F d i) (t : x.Cut) :
    (x.red t).cost + (x.blue t).cost = (F i).card := by
  have h := card_sdiff_of_subset (mem_powerset.mp t.property)
  have hl := card_le_card (mem_powerset.mp t.property)
  have hlen := x.length
  dsimp [Side.cost,red,blue]
  omega

theorem split_points (x : Pair F d i) (t : x.Cut) :
    (x.red t).points ∪ (x.blue t).points = (F i).biUnion id ∧
      Disjoint (x.red t).points (x.blue t).points := by
  obtain ⟨he,hd⟩ := x.split_blocks t
  have l : (x.red t).points = (x.leftBlocks t).biUnion id := by
    simp [Side.points,red,leftBlocks]
  have r : (x.blue t).points = (x.rightBlocks t).biUnion id := by
    simp [Side.points,blue,rightBlocks]
  rw [l,r,← union_biUnion, he]
  refine ⟨rfl,(disjoint_biUnion_left _ _ _).mpr ?_⟩
  intro A ha
  refine (disjoint_biUnion_right _ _ _).mpr ?_
  intro B hb
  have hu : A ∈ F i := he ▸ mem_union_left (x.rightBlocks t) ha
  have hv : B ∈ F i := he ▸ mem_union_right (x.leftBlocks t) hb
  exact x.row.apart hu hv (fun e => disjoint_left.mp hd ha (e.symm ▸ hb))

theorem mass (x : Pair F d i) (t : x.Cut) :
    (x.red t).points.card + (x.blue t).points.card =
      d + ((x.red t).cost + (x.blue t).cost) := by
  obtain ⟨he,hd⟩ := x.split_points t
  rw [← card_union_of_disjoint hd, he,x.price, x.row.total]

def label (x : Pair F d i) (t : x.Cut) : ℕ × ℕ :=
  ((x.red t).cost / (d/12+1), (x.blue t).cost / (d/12+1))

theorem label_range (x : Pair F d i) (t : x.Cut) :
    x.label t ∈ (range 12) ×ˢ (range 12) := by
  have hp := x.price t
  have hl := x.row.length
  simp only [label,mem_product,mem_range,Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
  omega

private theorem close_cost {a b h : ℕ} (he : a/(h+1) = b/(h+1)) : a ≤ b+h := by
  have hx := Nat.mod_add_div a (h+1)
  rw [he] at hx
  have hy := Nat.mod_add_div b (h+1)
  have hz : a % (h+1) < h+1 := Nat.mod_lt _ (by omega)
  omega

theorem collision (x : Pair F d i) (y : Pair F d j) (t : x.Cut) (u : y.Cut)
    (hne : i ≠ j) (eq : x.label t = y.label u)
    (ha : Disjoint (x.red t).points (y.blue u).points)
    (hb : Disjoint (y.red u).points (x.blue t).points) :
    Gain F d := by
  obtain ⟨aa,bb⟩ := Prod.mk.inj eq
  have e₁ := close_cost aa
  have e₂ := close_cost aa.symm
  have e₃ := close_cost bb
  have e₄ := close_cost bb.symm
  have px := x.price t
  have py := y.price u
  have mx := x.mass t
  have my := y.mass u
  have qi : quota F d i = (F i).card + d/12 := rfl
  have qj : quota F d j = (F j).card + d/12 := rfl
  by_cases h : d + ((x.red t).cost + (y.blue u).cost) ≤
      (x.red t).points.card + (y.blue u).points.card
  · refine two_anchors (x.red t) (y.blue u) hne (by omega) (by omega) ?_
    rwa [card_union_of_disjoint ha]
  refine two_anchors (y.red u) (x.blue t) hne.symm (by omega)
    (by omega) ?_
  rw [card_union_of_disjoint hb]
  omega

variable [Fintype V]

def shade (x : Pair F d i) (t : x.Cut) : Finset (V → Bool) :=
  face ((F i).biUnion id) (fun v => decide (v ∈ (x.red t).points))

def event (x : Pair F d i) : Finset (V → Bool) :=
  univ.biUnion x.shade

theorem tint (x : Pair F d i) {t : x.Cut} {w : V → Bool} (hw : w ∈ x.shade t) :
    (∀ v ∈ (x.red t).points, w v = true) ∧ (∀ v ∈ (x.blue t).points, w v = false) := by
  obtain ⟨he,hd⟩ := x.split_points t
  have h := (mem_face _ _ _).mp hw
  constructor
  · intro v hv
    have ht : v ∈ (F i).biUnion id := he ▸ mem_union_left (x.blue t).points hv
    simpa only [decide_eq_true hv] using h v ht
  · intro v hv
    have ht : v ∈ (F i).biUnion id := he ▸ mem_union_right (x.red t).points hv
    simpa only [decide_eq_false (disjoint_right.mp hd hv)] using h v ht

theorem cross {w : V → Bool} {x : Pair F d i} {y : Pair F d j}
    {t : x.Cut} {u : y.Cut} (hx : w ∈ x.shade t) (hy : w ∈ y.shade u) :
    Disjoint (x.red t).points (y.blue u).points := by
  exact disjoint_left.mpr fun v hv h => (show true ≠ false by decide)
    (((x.tint hx).1 v hv).symm.trans ((y.tint hy).2 v h))

theorem order_of_shade (x : Pair F d i) {w : V → Bool} {t u : x.Cut}
    (ht : w ∈ x.shade t) (hu : w ∈ x.shade u) : t.val ⊆ u.val := by
  intro A ha
  by_contra hn
  have he := mem_powerset.mp t.property ha
  have hA := x.row.sizes A (x.mem_extra.mp he).2.2
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by omega)
  have hl : v ∈ (x.red t).points :=
    mem_union_right _ (mem_biUnion.mpr ⟨A,ha,hv⟩)
  have hr : v ∈ (x.blue u).points :=
    mem_union_right _ (mem_biUnion.mpr ⟨A,mem_sdiff.mpr ⟨he,hn⟩,hv⟩)
  exact disjoint_left.mp (cross ht hu) hl hr

theorem event_size (x : Pair F d i) :
    x.event.card * (4*2^d) = Fintype.card (V → Bool) := by
  classical
  have hdis : (↑(univ : Finset x.Cut) : Set x.Cut).PairwiseDisjoint x.shade := by
    intro t _ u _ hne
    refine disjoint_left.mpr fun w ht hu => hne (Subtype.ext ?_)
    exact Subset.antisymm (x.order_of_shade ht hu) (x.order_of_shade hu ht)
  have hlen : Fintype.card x.Cut = 2^x.extra.card := by
    rw [Fintype.card_coe,card_powerset]
  let s := ((F i).biUnion id).card
  have hc (t : x.Cut) : (x.shade t).card = 2^(Fintype.card V - s) := face_card _ _
  have hs : s ≤ Fintype.card V := card_le_univ _
  have hpow : x.extra.card + (Fintype.card V - s) + (2+d) = Fintype.card V := by
    have ht : s = d + (F i).card := x.row.total
    have hl := x.length
    omega
  unfold event
  rw [card_biUnion hdis]
  simp only [hc,sum_const,card_univ,hlen,smul_eq_mul,Fintype.card_fun,Fintype.card_bool]
  rw [show (4 : ℕ) = 2^2 by decide,← pow_add,← pow_add,← pow_add,hpow]

theorem event_bound (J : Finset I) (X : ∀ k : ↥J, Pair F d k.val) (hn : ¬ Gain F d) :
    J.card ≤ 576*2^d := by
  classical
  rw [← Fintype.card_coe]
  apply incidence (fun k => (X k).event) 144 _ (by decide)
  · intro k
    rw [← (X k).event_size]
    exact le_of_eq (by ring)
  intro w
  let H := univ.filter fun k => w ∈ (X k).event
  have got (k : ↥H) : ∃ t : (X k.val).Cut, w ∈ (X k.val).shade t := by
    have hk : w ∈ (X k.val).event := (mem_filter.mp k.property).2
    obtain ⟨t,_,h⟩ := mem_biUnion.mp hk
    exact ⟨t,h⟩
  choose t ht using got
  let f (k : ↥H) : ↥((range 12) ×ˢ (range 12)) :=
    ⟨(X k.val).label (t k), (X k.val).label_range (t k)⟩
  have hin : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    by_contra hne
    exact hn (collision (X a.val) (X b.val) (t a) (t b) hne
      (congrArg Subtype.val he) (cross (ht a) (ht b)) (cross (ht b) (ht a)))
  have h := Fintype.card_le_of_injective _ hin
  simpa only [Fintype.card_coe,card_product,card_range] using h

end Pair

end Sides

theorem uniform_gain {I V : Type} [Fintype I] [Fintype V] [LinearOrder V]
    {F : I → Finset (Finset V)} {d : ℕ}
    (hd : 0 < d) (ht : ∀ i, Row (F i) d)
    (hn : 927 * 2^d < Fintype.card I) : Gain F d := by
  classical
  by_contra bad
  let J := univ.filter (fun i => Marked F d i)
  let K := univ.filter (fun i => ¬ Marked F d i)
  have hJ := marked_bound hd ht J (fun _ hi => (mem_filter.mp hi).2)
  have exists_pair (k : ↥K) : Nonempty (Pair F d k.val) :=
    row_cases hd (ht k.val) bad (mem_filter.mp k.property).2
  have hK := Pair.event_bound K (fun k => Classical.choice (exists_pair k)) bad
  have hw : J.card + K.card = Fintype.card I := by
    simpa only [card_univ] using
      (card_filter_add_card_filter_not (s := (univ : Finset I)) (Marked F d))
  omega

end PartitionCuts.Cover

namespace PartitionCuts.Cover

open Finset

variable {I V : Type} [DecidableEq V] {T U R : Finset (Finset V)} {d : ℕ}

def Refines (T U : Finset (Finset V)) : Prop :=
  ∀ A ∈ T, ∃ B ∈ U, A ⊆ B

omit [DecidableEq V] in
theorem Refines.mono (h : Refines T U) (hs : U ⊆ R) : Refines T R := by
  intro A ha
  obtain ⟨B,hb,h⟩ := h A ha
  exact ⟨B,hs hb,h⟩

theorem Refines.union_subset (h : Refines T U) : T.biUnion id ⊆ U.biUnion id := by
  intro x hx
  obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨B,hb,h⟩ := h A ha
  exact mem_biUnion.mpr ⟨B,hb,h hx⟩

theorem Row.insert_block {A : Finset V} (ht : Row T d) (ha : 2 ≤ A.card)
    (hd : Disjoint A (T.biUnion id)) :
    Row (insert A T) (d+A.card-1) := by
  have each (B : Finset V) (hb : B ∈ T) : Disjoint A B :=
    hd.mono_right (show B ⊆ T.biUnion id from fun x hx => mem_biUnion.mpr ⟨B,hb,hx⟩)
  have hn : A ∉ T := by
    intro h
    have he : A = ∅ := disjoint_self.mp (each A h)
    rw [he,card_empty] at ha
    omega
  constructor
  · intro B hb C hc hne
    rcases mem_insert.mp hb with he|hb'
    · subst B
      rcases mem_insert.mp hc with he|hc'
      · exact (hne he.symm).elim
      exact each _ hc'
    rcases mem_insert.mp hc with he|hc'
    · subst C
      exact (each B hb').symm
    exact ht.apart hb' hc' hne
  · intro B hb
    rcases mem_insert.mp hb with rfl|hb
    · exact ha
    exact ht.sizes B hb
  · rw [biUnion_insert,id_eq,card_union_of_disjoint hd,ht.total,card_insert_of_notMem hn]
    omega

theorem trim_row (T : Finset (Finset V)) (d : ℕ)
    (hc : d + T.card ≤ (T.biUnion id).card) :
    ∃ U, Row U d ∧ Refines U T := by
  classical
  induction T using Finset.induction_on generalizing d with
  | empty =>
    have hz : d = 0 := by simpa using hc
    subst d
    exact ⟨∅,⟨by simp,by simp,by simp⟩,by simp [Refines]⟩
  | @insert A T hn ih =>
    by_cases hz : d = 0
    · subst d
      exact ⟨∅,⟨by simp,by simp,by simp⟩,by simp [Refines]⟩
    by_cases big : d+1 ≤ A.card
    · obtain ⟨B,hB⟩ := card_pos.mp ((card_powersetCard _ _).symm ▸ Nat.choose_pos big :
        0 < (powersetCard (d+1) A).card)
      obtain ⟨hb,he⟩ := mem_powersetCard.mp hB
      refine ⟨{B},⟨by simp,by simp [he]; omega,by simp [he]⟩,?_⟩
      intro C hc
      rw [mem_singleton] at hc
      exact ⟨A,mem_insert_self _ _,hc.symm ▸ hb⟩
    rw [card_insert_of_notMem hn,biUnion_insert,id_eq] at hc
    by_cases enough : d + T.card ≤ (T.biUnion id).card
    · obtain ⟨U,hu,hr⟩ := ih d enough
      exact ⟨U,hu,hr.mono (subset_insert _ _)⟩
    let B := A \ T.biUnion id
    have sub : B ⊆ A := sdiff_subset
    have hd : Disjoint B (T.biUnion id) := Disjoint.symm disjoint_sdiff
    have he : B.card + (T.biUnion id).card = (A ∪ T.biUnion id).card := by
      rw [← card_union_of_disjoint hd,show B = A \ T.biUnion id from rfl,sdiff_union_self_eq_union]
    have small := card_le_card sub
    have two : 2 ≤ B.card := by omega
    obtain ⟨U,hu,hr⟩ := ih (d+1-B.card) (by omega)
    have hv := hu.insert_block two (hd.mono_right hr.union_subset)
    rw [show d+1-B.card+B.card-1 = d by omega] at hv
    refine ⟨insert B U,hv,?_⟩
    intro C hC
    rcases mem_insert.mp hC with rfl|hC
    · exact ⟨A,mem_insert_self _ _,sub⟩
    exact hr.mono (subset_insert _ _) _ hC

theorem Gain.expand {F G : I → Finset (Finset V)} (h : Gain F d)
    (hr : ∀ i, Refines (F i) (G i)) : Gain G d := by
  classical
  obtain ⟨L,p,hp,hc⟩ := h
  have pick (i : I) : ∃ A, i ∈ L → A ∈ G i ∧ p i ⊆ A := by
    by_cases hi : i ∈ L
    · obtain ⟨A,ha,hs⟩ := hr i (p i) (hp i hi)
      exact ⟨A,fun _ => ⟨ha,hs⟩⟩
    exact ⟨∅,fun hl => (hi hl).elim⟩
  choose f hf using pick
  refine ⟨L,f,fun i hi => (hf i hi).1,hc.trans (card_le_card ?_)⟩
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,hi,(hf i hi).2 hx⟩

theorem rainbow_gain {I V : Type} [Fintype I] [Fintype V] [LinearOrder V]
    {F : I → Finset (Finset V)} {d : ℕ}
    (h : ∀ i, ∃ T ⊆ F i, d + T.card ≤ (T.biUnion id).card)
    (hn : 927 * 2^d < Fintype.card I) : Gain F d := by
  classical
  by_cases hz : d = 0
  · exact ⟨∅,fun _ => ∅,by simp,by simp [hz]⟩
  choose T hs hc using h
  choose U hu hr using fun i => trim_row (T i) d (hc i)
  exact (uniform_gain (Nat.pos_of_ne_zero hz) hu hn).expand (fun i => (hr i).mono (hs i))

end PartitionCuts.Cover

namespace PartitionCuts.Cover

open Finset

section Parts

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]

structure Division (P : Finset (Finset V)) (n : ℕ) : Prop where
  apart : (↑P : Set (Finset V)).PairwiseDisjoint id
  pos : ∀ A ∈ P, A.Nonempty
  full : P.biUnion id = univ
  count : P.card = n

def large (P : Finset (Finset V)) := P.filter fun A => 2 ≤ A.card

theorem large_row {P : Finset (Finset V)} {n d : ℕ} (hp : Division P n)
    (hm : Fintype.card V = n+d) : Row (large P) d := by
  have hs : large P ⊆ P := filter_subset _ _
  have hd : (↑(large P) : Set (Finset V)).PairwiseDisjoint id :=
    fun _ ha _ hb hne => hp.apart (hs ha) (hs hb) hne
  refine ⟨hd,fun _ ha => (mem_filter.mp ha).2,?_⟩
  have one (B : Finset V) (hb : B ∈ P \ large P) : B.card = 1 := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hb
    have he := card_pos.mpr (hp.pos B h₁)
    have hl : ¬ 2 ≤ B.card := fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩)
    omega
  have e : ∑ B ∈ P, B.card = n+d := by
    calc
      _ = (P.biUnion id).card := (card_biUnion hp.apart).symm
      _ = _ := by rw [hp.full,card_univ,hm]
  have h := sum_sdiff hs (f := fun B => B.card)
  have h1 : ∑ B ∈ P \ large P, B.card = (P \ large P).card := by
    rw [sum_congr rfl one]
    simp
  rw [h1,e,card_sdiff_of_subset hs,hp.count] at h
  have hc := card_le_card hs
  rw [hp.count] at hc
  rw [card_biUnion hd]
  simp only [id_eq]
  omega

theorem extend_gain {P : I → Finset (Finset V)} {d : ℕ}
    (hp : ∀ i, Division (P i) (Fintype.card I)) (hn : 0 < Fintype.card I)
    (hm : Fintype.card V = Fintype.card I + d)
    (hg : Gain (fun i => large (P i)) d) :
    ∃ p : I → Finset V, (∀ i, p i ∈ P i) ∧ ∀ v, ∃ i, v ∈ p i := by
  classical
  obtain ⟨L,f,hf,hc⟩ := hg
  let R := (L.biUnion f)ᶜ
  have he : Fintype.card ↥R ≤ Fintype.card ↥(Lᶜ) := by
    simp only [R,Fintype.card_coe,card_compl]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  have obtain_one (i : I) : ∃ A ∈ P i, (i ∈ L → A = f i) ∧
      ∀ x : ↥R, (e x).val = i → x.val ∈ A := by
    by_cases hi : i ∈ L
    · refine ⟨f i,(mem_filter.mp (hf i hi)).1,fun _ => rfl,?_⟩
      intro x hx
      exact ((mem_compl.mp (e x).property) (hx.symm ▸ hi)).elim
    by_cases h : ∃ x : ↥R, (e x).val = i
    · obtain ⟨x,hx⟩ := h
      have hh : x.val ∈ (P i).biUnion id := by rw [(hp i).full]; exact mem_univ _
      obtain ⟨A,ha,hA⟩ := mem_biUnion.mp hh
      refine ⟨A,ha,fun z => (hi z).elim,?_⟩
      intro y hy
      have hyx : y = x := e.injective (Subtype.ext (hy.trans hx.symm))
      subst y
      exact hA
    obtain ⟨A,ha⟩ := card_pos.mp (show 0 < (P i).card by rw [(hp i).count]; exact hn)
    exact ⟨A,ha,fun z => (hi z).elim,fun y hy => (h ⟨y,hy⟩).elim⟩
  choose p member fixed fill using obtain_one
  refine ⟨p,member,?_⟩
  intro v
  by_cases hv : v ∈ L.biUnion f
  · obtain ⟨i,hi,h⟩ := mem_biUnion.mp hv
    exact ⟨i,by rw [fixed i hi]; exact h⟩
  let x : ↥R := ⟨v,mem_compl.mpr hv⟩
  exact ⟨(e x).val,fill _ x rfl⟩

end Parts

theorem partitions_cover {V I : Type} [Fintype V] [Fintype I] [LinearOrder V]
    {P : I → Finset (Finset V)} {d : ℕ}
    (hp : ∀ i, Division (P i) (Fintype.card I))
    (hm : Fintype.card V = Fintype.card I + d)
    (hn : 927*2^d < Fintype.card I) :
    ∃ p : I → Finset V, (∀ i, p i ∈ P i) ∧ ∀ v, ∃ i, v ∈ p i := by
  apply extend_gain hp (by omega) hm
  by_cases hd : d = 0
  · exact ⟨∅,fun _ => ∅,by simp,by simp [hd]⟩
  exact uniform_gain (Nat.pos_of_ne_zero hd) (fun i => large_row (hp i) hm) hn

variable {n m : ℕ}

def bundle (p : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  univ.filter fun x => p x = i

theorem mem_bundle (p : Fin m → Fin n) (i : Fin n) (x : Fin m) :
    x ∈ bundle p i ↔ p x = i := by
  simp [bundle]

noncomputable def share (v : Finset (Fin m) → ℝ) (n : ℕ) : ℝ :=
  ⨆ p : Fin m → Fin n, ⨅ i : Fin n, v (bundle p i)

theorem optimal_onto (v : Finset (Fin m) → ℝ) (hv : Antitone v) (hn : 0 < n) (hm : n ≤ m) :
    ∃ p : Fin m → Fin n, Function.Surjective p ∧
      ∀ i, share v n ≤ v (bundle p i) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let worst := fun p : Fin m → Fin n => ⨅ i, v (bundle p i)
  let ok := fun p : Fin m → Fin n => ∀ k, share v n ≤ v (bundle p k)
  let L := univ.filter ok
  have hL : L.Nonempty := by
    obtain ⟨p,_,best⟩ := exists_max_image univ worst univ_nonempty
    have hmax : share v n ≤ worst p := ciSup_le (fun j => best j (mem_univ _))
    refine ⟨p,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro k
    exact hmax.trans (ciInf_le (Set.finite_range (fun i => v (bundle p i))).bddBelow k)
  obtain ⟨p,hp,hmax⟩ := exists_max_image L (fun y => (univ.image y).card) hL
  have hopt := (mem_filter.mp hp).2
  refine ⟨p,?_,hopt⟩
  intro k
  by_contra hk
  have hmiss : k ∉ univ.image p := fun h =>
    hk (by obtain ⟨i,_,hi⟩ := mem_image.mp h; exact ⟨i,hi⟩)
  have hl : (univ.image p).card < (univ : Finset (Fin n)).card := by
    apply card_lt_card
    exact (ssubset_iff_of_subset (subset_univ _)).2 ⟨k,mem_univ _,hmiss⟩
  have loss : (univ.image p).card < (univ : Finset (Fin m)).card := by
    simp only [card_univ,Fintype.card_fin] at hl ⊢
    omega
  obtain ⟨x,_,y,_,hne,heq⟩ := exists_ne_map_eq_of_card_image_lt loss
  let q := Function.update p x k
  have hq : q x = k := Function.update_self _ _ _
  have same (z : Fin m) (h : z ≠ x) : q z = p z := Function.update_of_ne h _ _
  have hqL : q ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i
    by_cases hi : i = k
    · subst i
      refine (hopt (p x)).trans (hv ?_)
      intro z hz
      rw [mem_bundle] at hz ⊢
      by_cases hx : z = x
      · rw [hx]
      exact (hk ⟨z,(same z hx).symm.trans hz⟩).elim
    · refine (hopt i).trans (hv ?_)
      intro z hz
      rw [mem_bundle] at hz ⊢
      have hz' : z ≠ x := fun e => hi (hz.symm.trans ((congrArg q e).trans hq))
      exact (same z hz').symm.trans hz
  have hs : univ.image p ⊆ univ.image q := by
    intro i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    by_cases hz : z = x
    · subst z
      exact mem_image.mpr ⟨y,mem_univ _,(same y hne.symm).trans heq.symm⟩
    exact mem_image.mpr ⟨z,mem_univ _,same z hz⟩
  have more := card_lt_card ((ssubset_iff_of_subset hs).mpr
    ⟨k,mem_image.mpr ⟨x,mem_univ _,hq⟩,hmiss⟩)
  exact (not_lt.mpr (hmax q hqL)) more

theorem division_of_onto (p : Fin m → Fin n) (hp : Function.Surjective p) :
    Division (univ.image (bundle p)) (Fintype.card (Fin n)) := by
  have ne (k : Fin n) : (bundle p k).Nonempty := by
    obtain ⟨v,hv⟩ := hp k
    exact ⟨v,(mem_bundle _ _ _).mpr hv⟩
  constructor
  · intro A ha B hb hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    apply disjoint_left.mpr
    intro x hx hy
    exact hne (congrArg (bundle p) (((mem_bundle _ _ _).mp hx).symm.trans ((mem_bundle _ _ _).mp hy)))
  · intro A ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ne _
  · apply eq_univ_of_forall
    intro x
    exact mem_biUnion.mpr ⟨bundle p (p x),mem_image_of_mem _ (mem_univ _),(mem_bundle _ _ _).mpr rfl⟩
  · have inj : Function.Injective (bundle p) := by
      intro i j he
      obtain ⟨x,hx⟩ := ne i
      have hy : x ∈ bundle p j := he ▸ hx
      exact ((mem_bundle _ _ _).mp hx).symm.trans ((mem_bundle _ _ _).mp hy)
    rw [card_image_of_injective _ inj,card_univ]

theorem monotone_chores {d : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, Antitone (v i)) (hm : m = n+d) (hn : 927*2^d < n) :
    ∃ σ : Fin m → Fin n, ∀ i, share (v i) n ≤ v i (bundle σ i) := by
  classical
  choose p onto opt using fun i => optimal_onto (v i) (hv i)
    (show 0 < n by omega) (show n ≤ m by omega)
  have hp := fun i => division_of_onto (p i) (onto i)
  obtain ⟨f,hf,hfull⟩ := partitions_cover hp
    (show Fintype.card (Fin m) = Fintype.card (Fin n) + d by simpa)
    (by simpa using hn)
  choose σ hσ using hfull
  refine ⟨σ,?_⟩
  intro i
  obtain ⟨j,_,hj⟩ := mem_image.mp (hf i)
  refine (opt i j).trans (hv i ?_)
  rw [hj]
  intro x hx
  have hxi := (mem_bundle _ _ _).mp hx
  exact hxi ▸ hσ x

def MMS (n m : ℕ) : Prop :=
  ∀ v : Fin n → Finset (Fin m) → ℝ, (∀ i, Antitone (v i) ∧ v i ∅ = 0) →
    ∃ σ : Fin m → Fin n, ∀ i, share (v i) n ≤ v i (bundle σ i)

theorem uniform_mms : ∃ C : ℕ, 0 < C ∧ ∀ d n : ℕ, C * 2^d ≤ n → MMS n (n+d) := by
  refine ⟨928,by decide,?_⟩
  intro d n hn v hv
  have hpos : 0 < 2^d := by positivity
  exact monotone_chores v (fun i => (hv i).1) rfl (by omega)

end PartitionCuts.Cover

theorem Conjectures.ArxivProblems.RainbowCoverAndChores :
  (by
  classical
  exact ∀ n d : ℕ, 927 * 2 ^ d < n →
    (∀ (m : ℕ) (F : Fin n → Finset (Finset (Fin m))),
      (∀ i, ∃ T ⊆ F i, d + T.card ≤ (T.biUnion id).card) →
      ∃ (L : Finset (Fin n)) (p : Fin n → Finset (Fin m)),
        (∀ i ∈ L, p i ∈ F i) ∧ d + L.card ≤ (L.biUnion p).card) ∧
    (∀ v : Fin n → Finset (Fin (n+d)) → ℝ, (∀ i, Antitone (v i)) →
      let B := fun (p : Fin (n+d) → Fin n) (i : Fin n) => Finset.univ.filter fun x => p x = i
      ∃ σ : Fin (n+d) → Fin n, ∀ i, (⨆ p : Fin (n+d) → Fin n, ⨅ j : Fin n, v i (B p j)) ≤ v i (B σ i))) := by
  classical
  intro n d hn
  constructor
  · intro m F h
    exact PartitionCuts.Cover.rainbow_gain h (by simpa using hn)
  · intro v hv
    exact PartitionCuts.Cover.monotone_chores v hv rfl hn
