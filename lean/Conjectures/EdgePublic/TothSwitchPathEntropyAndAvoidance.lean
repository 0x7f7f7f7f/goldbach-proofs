import Mathlib

open Finset
noncomputable section
namespace TothNet
variable {n m : ℕ}

def hit (f : Equiv.Perm (Fin n)) (P : Finset (Fin n)) (i : Fin n) :=
  ((List.range (n+1)).filter (fun k => decide
    (0 < k ∧ (f : Fin n → Fin n)^[k] i ∈ P))).headD n

def nxt (f : Equiv.Perm (Fin n)) (P : Finset (Fin n)) (i : Fin n) :=
  (f : Fin n → Fin n)^[hit f P i] i

def part (f : Equiv.Perm (Fin n)) (P : Finset (Fin n)) (i z : Fin n) :=
  ∃ k, k < hit f P i ∧ (f : Fin n → Fin n)^[k] i = z

variable {f g : Equiv.Perm (Fin n)} {P T : Finset (Fin n)} {i i' z : Fin n}

set_option maxHeartbeats 1200000 in
lemma ret (f : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ k, k ≤ n ∧ 0 < k ∧ (f : Fin n → Fin n)^[k] i = i := by
  have h : ∀ a b : ℕ, a < b → b ≤ n →
      (f : Fin n → Fin n)^[a] i = (f : Fin n → Fin n)^[b] i →
      ∃ k, k ≤ n ∧ 0 < k ∧ (f : Fin n → Fin n)^[k] i = i := by
    intro a b hab hb he
    refine ⟨b-a, by omega, by omega, f.injective.iterate a ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab.le, he]
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (n+1) => (f : Fin n → Fin n)^[j.val] i) (by simp)
  rcases lt_or_gt_of_ne hne with hab | hab
  · exact h a b hab (by omega) he
  · exact h b a hab (by omega) he.symm

set_option maxHeartbeats 1200000 in
lemma hs (f : Equiv.Perm (Fin n)) (hi : i ∈ P) :
    0 < hit f P i ∧ hit f P i ≤ n ∧ nxt f P i ∈ P ∧
    ∀ k, 0 < k → (f : Fin n → Fin n)^[k] i ∈ P → hit f P i ≤ k := by
  let p := fun k => decide (0 < k ∧ (f : Fin n → Fin n)^[k] i ∈ P)
  let l := (List.range (n+1)).filter p
  have hm (k) : k ∈ l ↔ k ≤ n ∧ 0 < k ∧ (f : Fin n → Fin n)^[k] i ∈ P := by
    simp [l, p]
  have hh : hit f P i ∈ l ∧ ∀ k ∈ l, hit f P i ≤ k := by
    obtain ⟨k,hk,hk',he⟩ := ret f i
    have hk'' := (hm k).mpr ⟨hk,hk',he.symm ▸ hi⟩
    have hp : l.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    change l.headD n ∈ l ∧ ∀ t ∈ l, l.headD n ≤ t
    generalize l = L at hk'' hp ⊢
    cases L with
    | nil => simp at hk''
    | cons a as =>
      simp only [List.headD_cons, List.mem_cons, true_or, true_and]
      rintro b (rfl|hb)
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hp).1 b hb).le
  obtain ⟨ha,hb,hc⟩ := (hm _).mp hh.1
  refine ⟨hb,ha,hc,fun k hk he => ?_⟩
  by_cases hkn : k ≤ n
  · exact hh.2 k ((hm k).mpr ⟨hkn,hk,he⟩)
  · omega

set_option maxHeartbeats 1200000 in
lemma same (hi : i ∈ P) (hi' : i' ∈ P) {k l : ℕ}
    (hk : k ≤ hit f P i) (hl : l ≤ hit f P i')
    (he : (f : Fin n → Fin n)^[k] i = (f : Fin n → Fin n)^[l] i')
    (h1 : 0 < k ∨ l < hit f P i') (h2 : 0 < l ∨ k < hit f P i) : i = i' := by
  rcases lt_trichotomy k l with h|h|h
  · have he' : i = (f : Fin n → Fin n)^[l-k] i' := by
      apply f.injective.iterate k
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le, he]
    have := (hs f hi').2.2.2 (l-k) (by omega) (he' ▸ hi)
    omega
  · subst l
    exact f.injective.iterate k he
  · have he' : i' = (f : Fin n → Fin n)^[k-l] i := by
      apply f.injective.iterate l
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le, he]
    have := (hs f hi).2.2.2 (k-l) (by omega) (he' ▸ hi')
    omega

set_option maxHeartbeats 1200000 in
lemma pinInj (f : Equiv.Perm (Fin n)) (P : Finset (Fin n)) :
    Set.InjOn (nxt f P) ↑P :=
  fun _ hi _ hi' he => same hi hi' le_rfl le_rfl he (.inl (hs f hi).1) (.inl (hs f hi').1)

set_option maxHeartbeats 1200000 in
lemma partUniq (hi : i ∈ P) (hi' : i' ∈ P) (hx : part f P i z)
    (hy : part f P i' z) : i = i' := by
  obtain ⟨k,hk,rfl⟩ := hx
  obtain ⟨l,hl,he⟩ := hy
  exact same hi hi' hk.le hl.le he.symm (.inr hl) (.inr hk)

def cover (f : Equiv.Perm (Fin n)) (P T : Finset (Fin n)) (z : Fin n) :=
  ∃ i ∈ T, part f P i z

set_option maxHeartbeats 1200000 in
lemma start (f : Equiv.Perm (Fin n)) (h : T ⊆ P) (hi : i ∈ T) :
    cover f P T i := ⟨i,hi,0,(hs f (h hi)).1,rfl⟩

set_option maxHeartbeats 1200000 in
lemma advance (h : T ⊆ P) (hz : cover f P T z) :
    f z ∈ T.image (nxt f P) ∨ (f z ∉ P ∧ cover f P T (f z)) := by
  obtain ⟨x,hx,k,hk,rfl⟩ := hz
  rw [← Function.iterate_succ_apply' (f : Fin n → Fin n) k x]
  rcases Nat.eq_or_lt_of_le hk with he|hl
  · exact .inl (Finset.mem_image.mpr ⟨x,hx,by rw [he]; rfl⟩)
  exact .inr ⟨fun hm => (Nat.not_le.mpr hl) ((hs f (h hx)).2.2.2 _ (by omega) hm),
    x,hx,k+1,hl,rfl⟩

set_option maxHeartbeats 1200000 in
lemma imageEq (h : T ⊆ P) (hf : ∀ z, cover f P T z → ∃ y, cover f P T y ∧ g z = f y) :
    T.image (nxt g P) = T.image (nxt f P) := by
  apply Finset.eq_of_subset_of_card_le
  · apply Finset.image_subset_iff.mpr
    intro x hx
    have hp := hs g (h hx)
    have hu (k : ℕ) (hk : k < hit g P x) :
        cover f P T ((g : Fin n → Fin n)^[k] x) := by
      induction k with
      | zero => exact start f h hx
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨u,hu,he⟩ := hf _ (ih (by omega))
        rw [he]
        rcases advance h hu with hm|hm
        · obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp hm
          have hl := hp.2.2.2 (k+1) (by omega) (by rw [Function.iterate_succ_apply',he,← hi']; exact (hs f (h hi)).2.2.1)
          omega
        · exact hm.2
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.1.ne'
    obtain ⟨u,hu,he⟩ := hf _ (hu k (by omega))
    have hm := hp.2.2.1
    unfold nxt at hm ⊢
    rw [hk,Function.iterate_succ_apply',he] at hm ⊢
    exact (advance h hu).resolve_right (fun ha => ha.1 hm)
  · rw [Finset.card_image_of_injOn ((pinInj f P).mono (show (T : Set (Fin n)) ⊆ P from h)),
        Finset.card_image_of_injOn ((pinInj g P).mono (show (T : Set (Fin n)) ⊆ P from h))]

set_option maxHeartbeats 1200000 in
lemma avoid (f : Equiv.Perm (Fin n)) (h : T ⊆ P) :
    (∀ i ∈ T, ∀ k : ℕ, (f : Fin n → Fin n)^[k] i ∉ P \ T) ↔ T.image (nxt f P) = T := by
  constructor
  · intro hv
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr ?_)
    · rw [Finset.card_image_of_injOn ((pinInj f P).mono (show (T : Set (Fin n)) ⊆ P from h))]
    · intro i hi
      by_contra hn
      exact hv i hi (hit f P i) (Finset.mem_sdiff.mpr ⟨(hs f (h hi)).2.2.1,hn⟩)
  · intro he i hi k
    suffices ∀ t : ℕ, (f : Fin n → Fin n)^[t] i ∉ P \ T ∧
        cover f P T ((f : Fin n → Fin n)^[t] i) from (this k).1
    intro t
    induction t with
    | zero => exact ⟨fun hm => (Finset.mem_sdiff.mp hm).2 hi,start f h hi⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases advance h ih.2 with hm|hm
      · rw [he] at hm
        exact ⟨fun hx => (Finset.mem_sdiff.mp hx).2 hm,start f h hm⟩
      · exact ⟨fun hx => hm.1 (Finset.mem_sdiff.mp hx).1,hm.2⟩

abbrev Bits (m : ℕ) := Fin m → Bool
variable {a b : Fin m → Fin n} {base : Equiv.Perm (Fin n)}
  {ω ω' : Bits m} {j : Fin m}

def sep (a b : Fin m → Fin n) :=
  Function.Injective (fun z : Fin m × Bool => if z.2 then b z.1 else a z.1)

def edge (a b : Fin m → Fin n) (j : Fin m) (z : Fin n) :=
  z = a j ∨ z = b j

set_option maxHeartbeats 1200000 in
lemma key (ab : sep a b) {l : Fin m} (hj : edge a b j z) (hl : edge a b l z) :
    j = l := by
  have aux {r s : Bool} (he : (if r then b j else a j) = if s then b l else a l) :
      j = l := congrArg Prod.fst (ab (a₁ := (j,r)) (a₂ := (l,s)) he)
  rcases hj with hj | hj <;> rcases hl with hl | hl
  · exact aux (r := false) (s := false) (hj.symm.trans hl)
  · exact aux (r := false) (s := true) (hj.symm.trans hl)
  · exact aux (r := true) (s := false) (hj.symm.trans hl)
  · exact aux (r := true) (s := true) (hj.symm.trans hl)

def flipAt (a b : Fin m → Fin n) (ω : Bits m) (j : Fin m) : Equiv.Perm (Fin n) :=
  if ω j then Equiv.swap (a j) (b j) else 1

def net (base : Equiv.Perm (Fin n)) (a b : Fin m → Fin n) (ω : Bits m) :=
  base * ((List.finRange m).map (flipAt a b ω)).prod

set_option maxHeartbeats 1200000 in
lemma trivialAt (a b : Fin m → Fin n) (ω : Bits m) (l : List (Fin m))
    (hn : ∀ j ∈ l, ¬ edge a b j z) :
    (l.map (flipAt a b ω)).prod z = z := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have ha := not_or.mp (hn j (by simp))
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih (fun i hi => hn i (by simp [hi]))]
    unfold flipAt
    split
    · exact Equiv.swap_apply_of_ne_of_ne ha.1 ha.2
    · rfl

set_option maxHeartbeats 1200000 in
lemma preserves (a b : Fin m → Fin n) (ω : Bits m) (h : edge a b j z) :
    edge a b j (flipAt a b ω j z) := by
  rcases h with rfl|rfl <;> simp [edge,flipAt] <;> split <;> simp

set_option maxHeartbeats 1200000 in
lemma acts (ab : sep a b) (ω : Bits m) (h : edge a b j z) :
    net base a b ω z = base (flipAt a b ω j z) := by
  suffices ∀ l : List (Fin m), l.Nodup → j ∈ l →
      (l.map (flipAt a b ω)).prod z = flipAt a b ω j z by
    rw [net, Equiv.Perm.mul_apply, this _ (List.nodup_finRange m) (List.mem_finRange j)]
  intro l
  induction l with
  | nil => simp
  | cons u l ih =>
    intro hn hm
    obtain ⟨hu,hl⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hm with rfl|hm
    · rw [trivialAt a b ω l (fun v hv hh => hu ((key ab hh h) ▸ hv))]
    · rw [ih hl hm]
      have ht := preserves a b ω h
      have hx : ¬ edge a b u (flipAt a b ω j z) := fun hh => hu ((key ab ht hh) ▸ hm)
      have hy := not_or.mp hx
      unfold flipAt at *
      split
      · exact Equiv.swap_apply_of_ne_of_ne hy.1 hy.2
      · rfl

set_option maxHeartbeats 1200000 in
lemma localNet (ab : sep a b) (base : Equiv.Perm (Fin n))
    (h : ∀ j, edge a b j z → ω' j = ω j) :
    net base a b ω' z = net base a b ω z := by
  by_cases he : ∃ j, edge a b j z
  · obtain ⟨j,hj⟩ := he
    rw [acts ab ω' hj, acts ab ω hj,flipAt,h j hj]; rfl
  have ht : ∀ j ∈ List.finRange m, ¬ edge a b j z := fun j _ hj => he ⟨j,hj⟩
  rw [net,net,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,trivialAt a b ω' _ ht,trivialAt a b ω _ ht]

def ask (a b : Fin m → Fin n) (f : Equiv.Perm (Fin n)) (P : Finset (Fin n)) (x : Fin n) :=
  ((List.range (hit f P x)).filterMap (fun k =>
    (List.finRange m).find? (fun j => decide
      ((f : Fin n → Fin n)^[k] x = a j ∨ (f : Fin n → Fin n)^[k] x = b j)))).eraseDups

set_option maxHeartbeats 1200000 in
lemma asked (ab : sep a b) :
    j ∈ ask a b f P i ↔ ∃ z, part f P i z ∧ edge a b j z := by
  rw [ask,List.mem_eraseDups,List.mem_filterMap]
  constructor
  · rintro ⟨k,hk,he⟩
    exact ⟨_, ⟨k,List.mem_range.mp hk,rfl⟩, by simpa [edge] using List.find?_some he⟩
  · rintro ⟨_,⟨k,hk,rfl⟩,hj⟩
    refine ⟨k,List.mem_range.mpr hk,?_⟩
    generalize he : List.find? _ (List.finRange m) = opt
    cases opt with
    | none => exact False.elim ((List.find?_eq_none.mp he) j (List.mem_finRange j)
        (by simpa using (show _ = _ ∨ _ = _ from hj)))
    | some u => exact congrArg some (key ab (z := (f : Fin n → Fin n)^[k] i) (by simpa [edge] using List.find?_some he) hj)

def logbook (base : Equiv.Perm (Fin n)) (a b : Fin m → Fin n) (P : Finset (Fin n))
    (i : Fin n) (ω : Bits m) := (ask a b (net base a b ω) P i).map (fun j => (j,ω j))

set_option maxHeartbeats 1200000 in
lemma walkEq (ab : sep a b) {k : ℕ}
    (h : ∀ t, t < k → ∀ j, edge a b j ((net base a b ω : Fin n → Fin n)^[t] i) → ω' j = ω j) :
    (net base a b ω' : Fin n → Fin n)^[k] i = (net base a b ω : Fin n → Fin n)^[k] i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      ih (fun t ht => h t (by omega))]
    exact localNet ab base (h k (by omega))

set_option maxHeartbeats 1200000 in
lemma traceEq (ab : sep a b) (hi : i ∈ P)
    (h : ∀ j ∈ ask a b (net base a b ω) P i, ω' j = ω j) :
    logbook base a b P i ω' = logbook base a b P i ω ∧
    nxt (net base a b ω') P i = nxt (net base a b ω) P i := by
  have ht (k : ℕ) (hk : k ≤ hit (net base a b ω) P i) :
      (net base a b ω' : Fin n → Fin n)^[k] i = (net base a b ω : Fin n → Fin n)^[k] i :=
    walkEq ab fun t hu j hj => h j ((asked ab).mpr ⟨_, ⟨t,lt_of_lt_of_le hu hk,rfl⟩,hj⟩)
  have ha := hs (net base a b ω) hi
  have hb := hs (net base a b ω') hi
  have hl := hb.2.2.2 _ ha.1 (by rw [ht _ le_rfl]; exact ha.2.2.1)
  have he := le_antisymm hl (ha.2.2.2 _ hb.1 (by rw [← ht _ hl]; exact hb.2.2.1))
  have heq : ask a b (net base a b ω') P i = ask a b (net base a b ω) P i := by
    unfold ask
    rw [he]
    congr 1
    apply List.filterMap_congr
    intro k hk
    rw [ht k (List.mem_range.mp hk).le]
  constructor
  · unfold logbook
    rw [heq]
    exact List.map_congr_left (fun j hj => congrArg (Prod.mk j) (h j hj))
  · unfold nxt
    rw [he,ht _ le_rfl]

set_option maxHeartbeats 1200000 in
lemma agree (he : logbook base a b P i ω' = logbook base a b P i ω) :
    ∀ j ∈ ask a b (net base a b ω) P i, ω' j = ω j := by
  intro j hj
  have hx : (j,ω j) ∈ logbook base a b P i ω' := by
    rw [he]; exact List.mem_map.mpr ⟨j,hj,rfl⟩
  obtain ⟨l,hl,hy⟩ := List.mem_map.mp hx
  obtain ⟨rfl,hy⟩ := Prod.mk.inj hy
  exact hy

set_option maxHeartbeats 1200000 in
lemma askEq (he : logbook base a b P i ω' = logbook base a b P i ω) :
    ask a b (net base a b ω') P i = ask a b (net base a b ω) P i := by
  simpa [logbook,List.map_map,Function.comp_def] using congrArg (List.map Prod.fst) he

def readers (base : Equiv.Perm (Fin n)) (a b : Fin m → Fin n)
    (P T : Finset (Fin n)) (j : Fin m) (ω : Bits m) :=
  T.filter (fun i => j ∈ ask a b (net base a b ω) P i)

set_option maxHeartbeats 1200000 in
lemma readAt (ab : sep a b) :
    i ∈ readers base a b P T j ω ↔ i ∈ T ∧
      (part (net base a b ω) P i (a j) ∨ part (net base a b ω) P i (b j)) := by
  rw [readers,mem_filter,asked ab]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨z,hz,rfl|rfl⟩
    · exact .inl hz
    · exact .inr hz
  · rintro (h|h)
    · exact ⟨a j,h,.inl rfl⟩
    · exact ⟨b j,h,.inr rfl⟩

set_option maxHeartbeats 1200000 in
lemma readLe (ab : sep a b) (h : T ⊆ P) :
    (readers base a b P T j ω).card ≤ 2 := by
  classical
  let u := fun z => T.filter (fun i => part (net base a b ω) P i z)
  have h1 (z : Fin n) : (u z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact partUniq (h hx) (h hy) hx' hy'
  have h2 : readers base a b P T j ω ⊆ u (a j) ∪ u (b j) := by
    intro x hx
    obtain ⟨hx,ha|hb⟩ := (readAt ab).mp hx
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,hb⟩)
  exact le_trans (card_le_card h2) ((card_union_le _ _).trans (Nat.add_le_add (h1 _) (h1 _)))

set_option maxHeartbeats 1200000 in
lemma readEq (ab : sep a b) (h : T ⊆ P) (hd : ∀ l, l ≠ j → ω' l = ω l) :
    readers base a b P T j ω' = readers base a b P T j ω := by
  have aux : ∀ (u v : Bits m), (∀ l, l ≠ j → u l = v l) →
      readers base a b P T j u ⊆ readers base a b P T j v := by
    intro u v hv i hi
    obtain ⟨ht,hm⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨ht,?_⟩
    by_contra hn
    have he := (traceEq ab (base := base) (ω' := u) (ω := v) (h ht)
      (fun l hl => hv l (fun he => hn (he ▸ hl)))).1
    rw [askEq he] at hm
    exact hn hm
  exact Finset.Subset.antisymm (aux ω' ω hd) (aux ω ω' (fun l hl => (hd l hl).symm))

set_option maxHeartbeats 1200000 in
lemma double (ab : sep a b) (h : T ⊆ P) (hd : ∀ l, l ≠ j → ω' l = ω l)
    (hdbl : 1 < (readers base a b P T j ω).card) :
    T.image (nxt (net base a b ω') P) = T.image (nxt (net base a b ω) P) := by
  have both : cover (net base a b ω) P T (a j) ∧ cover (net base a b ω) P T (b j) := by
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hdbl
    obtain ⟨hx,hx'⟩ := (readAt ab).mp hx
    obtain ⟨hy,hy'⟩ := (readAt ab).mp hy
    rcases hx' with hx'|hx' <;> rcases hy' with hy'|hy'
    · exact False.elim (hxy (partUniq (h hx) (h hy) hx' hy'))
    · exact ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩
    · exact ⟨⟨y,hy,hy'⟩,x,hx,hx'⟩
    · exact False.elim (hxy (partUniq (h hx) (h hy) hx' hy'))
  apply imageEq h
  intro z hz
  by_cases he : edge a b j z
  · let y := flipAt a b ω j (flipAt a b ω' j z)
    have hy : edge a b j y := preserves a b ω (preserves a b ω' he)
    refine ⟨y, ?_, ?_⟩
    · rcases hy with hy|hy
      · rw [hy]; exact both.1
      · rw [hy]; exact both.2
    · rw [acts ab ω' he, acts ab ω hy]
      by_cases hw : ω j = true <;> simp [y,flipAt,hw]
  · exact ⟨z,hz,localNet ab base (fun l hl => hd l (fun he' => he (he' ▸ hl)))⟩

set_option maxHeartbeats 1200000 in
lemma chooseBit (ab : sep a b) (h : T ⊆ P) {U : Finset (Fin m)} {C : Finset (Bits m)}
    (hc : ∀ ω ∈ C, ∀ ω' ∈ C, ∀ j ∉ U, ω' j = ω j)
    (ha : ∃ ω ∈ C, ∃ i ∈ T, ∃ j ∈ U, j ∈ ask a b (net base a b ω) P i) :
    ∃ j ∈ U, ∀ ω ∈ C, (readers base a b P T j ω).Nonempty := by
  classical
  obtain ⟨ω,hω,i,hi,j,hj,hj'⟩ := ha
  obtain ⟨_,⟨l,hl,rfl⟩,he⟩ := (asked ab).mp hj'
  let p := fun k => ∃ u ∈ U, edge a b u ((net base a b ω : Fin n → Fin n)^[k] i)
  have hex : ∃ k, p k := ⟨l,j,hj,he⟩
  let k := Nat.find hex
  have hk : k < hit (net base a b ω) P i := lt_of_le_of_lt (Nat.find_min' hex ⟨j,hj,he⟩) hl
  obtain ⟨u,hu,hu'⟩ := Nat.find_spec hex
  refine ⟨u,hu,?_⟩
  intro v hv
  have ht (s : ℕ) (hs : s ≤ k) :
      (net base a b v : Fin n → Fin n)^[s] i = (net base a b ω : Fin n → Fin n)^[s] i := by
    refine walkEq ab (fun t ht r hr => hc ω hω v hv r ?_)
    exact fun hr' => Nat.find_min hex (lt_of_lt_of_le ht hs) ⟨r,hr',hr⟩
  have hl' : k < hit (net base a b v) P i := by
    by_contra! hn
    have hm := hs (net base a b v) (h hi)
    have hm' := (hs (net base a b ω) (h hi)).2.2.2 _ hm.1 (by rw [← ht _ hn]; exact hm.2.2.1)
    omega
  exact ⟨i,mem_filter.mpr ⟨hi,(asked ab).mpr ⟨_,⟨k,hl',ht _ le_rfl⟩,hu'⟩⟩⟩

def gain (T : Finset (Fin n)) (x : ℝ) (F : Fin n → ℝ) : ℝ :=
  (∑ i ∈ T, (x * Real.log (F i) + 1 - F i)) - x * Real.log x

def adj (R : Finset (Fin n)) (y : ℝ) (F : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ R then F i / y else F i

def err (T R : Finset (Fin n)) (x : ℝ) (F : Fin n → ℝ) : ℝ :=
  (∑ i ∈ T, ((if i ∈ R then 0 else F i) - 1)) + x * ((R.card : ℝ) - 1)

set_option maxHeartbeats 1200000 in
lemma charge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < x → 0 < y)
    {F : Fin n → ℝ} (hf : ∀ i ∈ T, 0 ≤ F i ∧ (0 < x → 0 < F i))
    {R : Finset (Fin n)} (hs : R ⊆ T) (hR : R.Nonempty) :
    gain T x F ≤ y * gain T (x/y) (adj R y F) + (y - 1) * err T R x F := by
  have h1 : (∑ i ∈ T, (x * Real.log (F i) + 1 - F i)) ≤
      y * (∑ i ∈ T, (x/y * Real.log (adj R y F i) + 1 - adj R y F i)) +
      (y-1) * (∑ i ∈ T, ((if i ∈ R then 0 else F i) - 1)) +
      (R.card : ℝ) * (x * Real.log y) := by
    have hc : (R.card : ℝ) * (x * Real.log y) =
        ∑ i ∈ T, if i ∈ R then x * Real.log y else 0 := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hs]
      simp
    rw [hc,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨ha,hb⟩ := hf i hi
    rcases hy.eq_or_lt with hy|hy
    · have he : x = 0 := le_antisymm (le_of_not_gt (fun h => (hp h).ne hy)) hx
      by_cases h : i ∈ R <;> simp [adj,h,he,← hy] <;> linarith
    have hm : y * (x/y) = x := mul_div_cancel₀ _ hy.ne'
    by_cases h : i ∈ R
    · have he : x * Real.log (F i/y) = x * (Real.log (F i) - Real.log y) := by
        rcases hx.eq_or_lt with he|he
        · rw [← he]; simp
        · rw [Real.log_div (hb he).ne' hy.ne']
      simp only [adj,if_pos h]
      have hh : y * (F i/y) = F i := mul_div_cancel₀ _ hy.ne'
      rw [mul_sub,mul_add,← mul_assoc,hm,he,hh]
      exact le_of_eq (by ring)
    · simp only [adj,if_neg h]
      rw [mul_sub,mul_add,← mul_assoc,hm]
      exact le_of_eq (by ring)
  have h2 : x * Real.log x = y * (x / y * Real.log (x / y)) + x * Real.log y := by
    rcases hx.eq_or_lt with he|he
    · rw [← he]; simp
    · rw [Real.log_div he.ne' (hp he).ne',← mul_assoc,mul_div_cancel₀ _ (hp he).ne']
      ring
  have h3 : x * ((R.card : ℝ)-1) * Real.log y ≤ x * ((R.card : ℝ)-1) * (y-1) := by
    rcases hx.eq_or_lt with he|he
    · rw [← he]; simp
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hp he))
      (mul_nonneg hx (sub_nonneg.mpr (by exact_mod_cast Finset.card_pos.mpr hR)))
  unfold gain err
  linarith only [h1,h2,h3]

def toggle (j : Fin m) (ω : Bits m) : Bits m := Function.update ω j (!ω j)

set_option maxHeartbeats 1200000 in
lemma bit (ω : Bits m) (j : Fin m) : toggle j ω j = !ω j := by simp [toggle]

set_option maxHeartbeats 1200000 in
lemma other {k : Fin m} (hk : k ≠ j) : toggle j ω k = ω k := by simp [toggle,hk]

set_option maxHeartbeats 1200000 in
lemma twice (j : Fin m) (ω : Bits m) : toggle j (toggle j ω) = ω := by
  funext k
  by_cases hk : k = j
  · subst k
    rw [bit,bit,Bool.not_not]
  · rw [other hk,other hk]

def mass (p : Fin m → ℝ) (ω : Bits m) :=
  ∏ k, if ω k then p k else 1-p k

variable {p : Fin m → ℝ} {C : Finset (Bits m)} {U : Finset (Fin m)}

set_option maxHeartbeats 1200000 in
lemma mass0 (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (ω : Bits m) : 0 ≤ mass p ω := by
  apply prod_nonneg
  intro j _
  split
  · exact (hp j).1
  · exact sub_nonneg.mpr (hp j).2

set_option maxHeartbeats 1200000 in
lemma mass1 (p : Fin m → ℝ) : ∑ ω : Bits m, mass p ω = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : Fin m => Bool)
    (fun j u => if u then p j else 1-p j)
  unfold mass
  rw [← h]
  apply prod_eq_one
  intro j _
  simp

set_option maxHeartbeats 1200000 in
lemma orth (p : Fin m → ℝ) (hf : ∀ ω ∈ C, toggle j ω ∈ C)
    (r : Bool → ℝ) (K : Bits m → ℝ) (hk : ∀ ω ∈ C, K (toggle j ω) = K ω) :
    (∑ ω ∈ C, mass p ω * ((r (ω j) - (p j * r true + (1-p j) * r false)) * K ω)) = 0 := by
  apply Finset.sum_involution (fun ω _ => toggle j ω)
  · intro ω hω
    rw [hk ω hω,bit,mass,mass,
      ← prod_erase_mul _ _ (mem_univ j),← prod_erase_mul univ
        (fun k => if toggle j ω k then p k else 1 - p k) (mem_univ j)]
    have ht : (∏ k ∈ univ.erase j, if toggle j ω k then p k else 1-p k) =
        ∏ k ∈ univ.erase j, if ω k then p k else 1-p k := by
      apply prod_congr rfl
      intro k h
      rw [other (mem_erase.mp h).1]
    rw [ht,bit]
    cases ω j <;> simp <;> ring
  · intro ω _ _ he
    have hh := congrFun he j
    rw [bit] at hh
    cases h : ω j <;> simp [h] at hh
  · exact hf
  · exact fun ω _ => twice j ω

def cell (C : Finset (Bits m)) (j : Fin m) (u : Bool) := C.filter (fun ω => ω j = u)

set_option maxHeartbeats 1200000 in
lemma rows (C : Finset (Bits m)) (j : Fin m) (g : Bits m → ℝ) :
    (∑ u, ∑ ω ∈ cell C j u, g ω) = ∑ ω ∈ C, g ω :=
  Finset.sum_fiberwise C (fun ω => ω j) g

def rate (p : Fin m → ℝ) (C : Finset (Bits m)) (j : Fin m) (H : Bits m → ℝ) (u : Bool) :=
  (∑ ω ∈ cell C j u, mass p ω * H ω) / (∑ ω ∈ cell C j u, mass p ω)

set_option maxHeartbeats 1200000 in
lemma rate0 (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) {H : Bits m → ℝ}
    (hH : ∀ ω ∈ C, 0 ≤ H ω) (u : Bool) : 0 ≤ rate p C j H u :=
  div_nonneg (sum_nonneg fun ω hω => mul_nonneg (mass0 hp ω) (hH ω (mem_filter.mp hω).1))
    (sum_nonneg fun ω _ => mass0 hp ω)

set_option maxHeartbeats 1200000 in
lemma ratio (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) {H : Bits m → ℝ}
    (hH : ∀ ω ∈ C, 0 ≤ H ω) (hω : ω ∈ C) (hm : 0 < mass p ω)
    (hh : 0 < H ω) : 0 < rate p C j H (ω j) := by
  have hw : ω ∈ cell C j (ω j) := mem_filter.mpr ⟨hω,rfl⟩
  apply div_pos
  · exact sum_pos' (fun v hv => mul_nonneg (mass0 hp v) (hH v (mem_filter.mp hv).1))
      ⟨ω,hw,mul_pos hm hh⟩
  · exact sum_pos' (fun v _ => mass0 hp v) ⟨ω,hw,hm⟩

set_option maxHeartbeats 1200000 in
lemma average (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) {H : Bits m → ℝ}
    (ht : (∑ ω ∈ C, mass p ω * H ω) = ∑ ω ∈ C, mass p ω)
    (hc : 0 < ∑ ω ∈ C, mass p ω) (hf : ∀ ω ∈ C, toggle j ω ∈ C) :
    p j * rate p C j H true + (1-p j) * rate p C j H false = 1 := by
  let r := rate p C j H
  have he : (∑ ω ∈ C, mass p ω * r (ω j)) = ∑ ω ∈ C, mass p ω * H ω := by
    rw [← rows C j,← rows C j (fun ω => mass p ω * H ω)]
    apply sum_congr rfl
    intro u _
    calc
      _ = ∑ ω ∈ cell C j u, mass p ω * r u := by
        apply sum_congr rfl
        intro ω hw
        rw [(mem_filter.mp hw).2]
      _ = _ := by
        rw [← sum_mul]
        by_cases hz : ∑ ω ∈ cell C j u, mass p ω = 0
        · rw [hz,zero_mul]
          symm
          exact sum_eq_zero (fun ω hw => by rw [(sum_eq_zero_iff_of_nonneg
            (fun v _ => mass0 hp v)).mp hz ω hw,zero_mul])
        · exact mul_div_cancel₀ _ hz
  have hh := orth p hf r (fun _ => 1) (fun _ _ => rfl)
  let d := p j * r true + (1-p j) * r false
  change (∑ ω ∈ C, mass p ω * ((r (ω j) - d) * 1)) = 0 at hh
  simp only [mul_one,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at hh
  apply mul_left_cancel₀ hc.ne'
  rw [mul_one]
  exact (sub_eq_zero.mp hh).symm.trans (he.trans ht)

def out (base : Equiv.Perm (Fin n)) (a b : Fin m → Fin n) (P T : Finset (Fin n))
    (ω : Bits m) := T.image (nxt (net base a b ω) P)

variable {H : Bits m → ℝ} {F : Bits m → Fin n → ℝ}

set_option maxHeartbeats 1200000 in
lemma invariant (ab : sep a b) (h : T ⊆ P)
    (h1 : (readers base a b P T j ω).Nonempty)
    (ho : out base a b P T (toggle j ω) = out base a b P T ω → H (toggle j ω) = H ω)
    (hf : ∀ i ∈ T, logbook base a b P i (toggle j ω) = logbook base a b P i ω →
      F (toggle j ω) i = F ω i) :
    err T (readers base a b P T j (toggle j ω)) (H (toggle j ω)) (F (toggle j ω)) =
    err T (readers base a b P T j ω) (H ω) (F ω) := by
  have hd : ∀ l, l ≠ j → toggle j ω l = ω l := fun _ hl => other hl
  unfold err
  rw [readEq ab h hd]
  congr 1
  · apply sum_congr rfl
    intro i hi
    by_cases hr : i ∈ readers base a b P T j ω
    · simp [hr]
    · have he := (traceEq ab (base := base) (ω' := toggle j ω) (ω := ω) (h hi)
        (fun l hl => hd l (fun he => hr (mem_filter.mpr ⟨hi,he ▸ hl⟩)))).1
      rw [hf i hi he]
  · rcases (show 1 ≤ (readers base a b P T j ω).card from card_pos.mpr h1).eq_or_lt with e|e
    · simp [← e]
    · rw [ho (double ab h hd e)]

set_option maxHeartbeats 1200000 in
lemma unitBound {F : Fin n → ℝ} (hf : ∀ i ∈ T, 0 < F i) : gain T 1 F ≤ 0 := by
  simp only [gain,Real.log_one,mul_zero,sub_zero,one_mul]
  exact sum_nonpos fun i hi => by linarith [Real.log_le_sub_one_of_pos (hf i hi)]

set_option maxHeartbeats 1200000 in
lemma leaf (ab : sep a b) (h : T ⊆ P) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hc : 0 < ∑ ω ∈ C, mass p ω)
    (ht : (∑ ω ∈ C, mass p ω * H ω) = ∑ ω ∈ C, mass p ω)
    (ho : ∀ ω ∈ C, ∀ v ∈ C, out base a b P T v = out base a b P T ω → H v = H ω)
    (hf : ∀ ω ∈ C, ∀ i ∈ T, 0 ≤ F ω i ∧ (0 < mass p ω → 0 < H ω → 0 < F ω i))
    (he : ∀ ω ∈ C, ∀ v ∈ C, ∀ i ∈ T, logbook base a b P i v = logbook base a b P i ω) :
    ∑ ω ∈ C, mass p ω * gain T (H ω) (F ω) ≤ 0 := by
  apply sum_nonpos
  intro ω hω
  rcases (mass0 hp ω).eq_or_lt with hm|hm
  · rw [← hm,zero_mul]
  have hH : H ω = 1 := by
    apply mul_left_cancel₀ hc.ne'
    rw [mul_one,Finset.sum_mul]
    refine Eq.trans ?_ ht
    apply sum_congr rfl
    intro v hv
    rw [ho ω hω v hv ?_]
    apply Finset.image_congr
    intro i hi
    exact (traceEq ab (h hi) (agree (he ω hω v hv i hi))).2
  rw [hH]
  exact mul_nonpos_of_nonneg_of_nonpos hm.le (unitBound fun i hi => (hf ω hω i hi).2 hm
    (by rw [hH]; exact zero_lt_one))

set_option maxHeartbeats 1200000 in
lemma merge (ab : sep a b) (h : T ⊆ P) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hc : 0 < ∑ ω ∈ C, mass p ω)
    (hH : ∀ ω ∈ C, 0 ≤ H ω)
    (ht : (∑ ω ∈ C, mass p ω * H ω) = ∑ ω ∈ C, mass p ω)
    (ho : ∀ ω ∈ C, ∀ v ∈ C, out base a b P T v = out base a b P T ω → H v = H ω)
    (hf : ∀ ω ∈ C, ∀ i ∈ T, 0 ≤ F ω i ∧ (0 < mass p ω → 0 < H ω → 0 < F ω i))
    (he : ∀ ω ∈ C, ∀ v ∈ C, ∀ i ∈ T, logbook base a b P i v = logbook base a b P i ω →
      F v i = F ω i)
    (hC : ∀ ω ∈ C, toggle j ω ∈ C)
    (hr : ∀ ω ∈ C, (readers base a b P T j ω).Nonempty)
    (ih : ∀ u, 0 < rate p C j H u → ∑ ω ∈ cell C j u, mass p ω *
      gain T (H ω / rate p C j H u) (adj (readers base a b P T j ω) (rate p C j H u) (F ω)) ≤ 0) :
    ∑ ω ∈ C, mass p ω * gain T (H ω) (F ω) ≤ 0 := by
  let r := rate p C j H
  let R := readers base a b P T j
  let K := fun ω => err T (R ω) (H ω) (F ω)
  let G := fun u ω => gain T (H ω / r u) (adj (R ω) (r u) (F ω))
  have hc' := orth p hC (rate p C j H) K (fun ω hw =>
    invariant ab h (hr ω hw) (ho ω hw _ (hC ω hw)) (he ω hw _ (hC ω hw)))
  rw [average hp ht hc hC] at hc'
  have hm : (∑ ω ∈ C, mass p ω * (r (ω j) * G (ω j) ω)) ≤ 0 := by
    rw [← rows C j]
    apply sum_nonpos
    intro u _
    calc
      _ = r u * (∑ ω ∈ cell C j u, mass p ω * G u ω) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro ω hw
        rw [(mem_filter.mp hw).2]
        ring
      _ ≤ 0 := by
        rcases (show 0 ≤ r u from rate0 hp hH _).eq_or_lt with h0|h0
        · rw [← h0,zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos h0.le (ih u h0)
  calc
    _ ≤ ∑ ω ∈ C, (mass p ω * (r (ω j) * G (ω j) ω) + mass p ω * ((r (ω j)-1) * K ω)) := by
      apply sum_le_sum
      intro ω hw
      rw [← mul_add]
      rcases (mass0 hp ω).eq_or_lt with h0|h0
      · simp [← h0]
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      exact charge (hH ω hw) (rate0 hp hH _) (ratio hp hH hw h0)
        (fun i hi => ⟨(hf ω hw i hi).1,(hf ω hw i hi).2 h0⟩)
        (filter_subset _ _) (hr ω hw)
    _ ≤ 0 := by
      rw [sum_add_distrib]
      exact add_nonpos hm hc'.le

set_option maxHeartbeats 1200000 in
lemma childNorm (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hH : ∀ ω ∈ C, 0 ≤ H ω)
    {u : Bool} (hr : 0 < rate p C j H u) :
    (∑ ω ∈ cell C j u, mass p ω * (H ω / rate p C j H u)) = ∑ ω ∈ cell C j u, mass p ω := by
  simp only [← mul_div_assoc,← sum_div]
  set A := ∑ ω ∈ cell C j u, mass p ω * H ω
  set B := ∑ ω ∈ cell C j u, mass p ω
  change 0 < A/B at hr
  change A / (A/B) = B
  have ha : A ≠ 0 := fun he => by simp [he] at hr
  rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ ha]

set_option maxHeartbeats 1200000 in
lemma dual (ab : sep a b) (h : T ⊆ P) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hH : ∀ ω ∈ C, 0 ≤ H ω)
    (ht : (∑ ω ∈ C, mass p ω * H ω) = ∑ ω ∈ C, mass p ω)
    (ho : ∀ ω ∈ C, ∀ v ∈ C, out base a b P T v = out base a b P T ω → H v = H ω)
    (hf : ∀ ω ∈ C, ∀ i ∈ T, 0 ≤ F ω i ∧ (0 < mass p ω → 0 < H ω → 0 < F ω i))
    (he : ∀ ω ∈ C, ∀ v ∈ C, ∀ i ∈ T, logbook base a b P i v = logbook base a b P i ω →
      F v i = F ω i)
    (U : Finset (Fin m))
    (hs : ∀ ω ∈ C, ∀ v ∈ C, ∀ j ∉ U, v j = ω j)
    (hu : ∀ j ∈ U, ∀ ω ∈ C, toggle j ω ∈ C) :
    ∑ ω ∈ C, mass p ω * gain T (H ω) (F ω) ≤ 0 := by
  classical
  induction U using Finset.strongInductionOn generalizing H F C with
  | _ U ih =>
    rcases (show 0 ≤ ∑ ω ∈ C, mass p ω from sum_nonneg fun ω _ => mass0 hp ω).eq_or_lt with hc|hc
    · exact le_of_eq (sum_eq_zero fun ω hw => by
        rw [(sum_eq_zero_iff_of_nonneg (fun v _ => mass0 hp v)).mp hc.symm ω hw,zero_mul])
    by_cases ha : ∃ ω ∈ C, ∃ i ∈ T, ∃ j ∈ U, j ∈ ask a b (net base a b ω) P i
    · obtain ⟨j,hj,hr⟩ := chooseBit ab h hs ha
      apply merge ab h hp hc hH ht ho hf he (hu j hj) hr
      intro u hy
      let y := rate p C j H u
      let R := readers base a b P T j
      have sub : cell C j u ⊆ C := filter_subset _ _
      refine ih (U.erase j) (erase_ssubset hj) (H := fun ω => H ω / y)
        (F := fun ω => adj (R ω) y (F ω)) (C := cell C j u)
        (fun ω hw => div_nonneg (hH ω (sub hw)) hy.le)
        (childNorm hp hH hy) ?_ ?_ ?_ ?_ ?_
      · intro ω hw v hv heq
        rw [ho ω (sub hw) v (sub hv) heq]
      · intro ω hw i hi
        obtain ⟨hn,hp'⟩ := hf ω (sub hw) i hi
        have ha' (h' : 0 < H ω / y) : 0 < H ω :=
          by simpa using (lt_div_iff₀ hy).mp h'
        unfold adj
        split
        · exact ⟨div_nonneg hn hy.le,fun h1 h2 => div_pos (hp' h1 (ha' h2)) hy⟩
        · exact ⟨hn,fun h1 h2 => hp' h1 (ha' h2)⟩
      · intro ω hw v hv i hi heq
        have hm : i ∈ R v ↔ i ∈ R ω := by
          simp only [R,readers,mem_filter,askEq heq]
        unfold adj
        simp only [hm,he ω (sub hw) v (sub hv) i hi heq]
      · intro ω hw v hv k hk
        by_cases hjk : k = j
        · subst k
          exact (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
        · exact hs ω (sub hw) v (sub hv) k (fun h' => hk (mem_erase.mpr ⟨hjk,h'⟩))
      · intro k hk ω hw
        obtain ⟨hne,hk⟩ := mem_erase.mp hk
        exact mem_filter.mpr ⟨hu k hk ω (sub hw),(other hne.symm).trans (mem_filter.mp hw).2⟩
    · apply leaf ab h hp hc ht ho hf
      intro ω hw v hv i hi
      exact (traceEq ab (h hi) (fun j hj => hs ω hw v hv j
        (fun hj' => ha ⟨ω,hw,i,hi,j,hj',hj⟩))).1

set_option maxHeartbeats 1200000 in
lemma logs (ab : sep a b) (h : T ⊆ P) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hH : ∀ ω, 0 ≤ H ω)
    (ht : (∑ ω, mass p ω * H ω) = 1)
    (ho : ∀ ω v, out base a b P T v = out base a b P T ω → H v = H ω)
    (hf : ∀ ω, ∀ i ∈ T, 0 ≤ F ω i ∧ (0 < mass p ω → 0 < H ω → 0 < F ω i))
    (he : ∀ ω v, ∀ i ∈ T, logbook base a b P i v = logbook base a b P i ω → F v i = F ω i)
    (hn : ∀ i ∈ T, (∑ ω, mass p ω * F ω i) = 1) :
    (∑ i ∈ T, ∑ ω, mass p ω * H ω * Real.log (F ω i)) ≤ ∑ ω, mass p ω * H ω * Real.log (H ω) := by
  have hg := dual ab h hp (C := univ) (H := H) (F := F) (fun ω _ => hH ω)
    (ht.trans (mass1 p).symm) (fun ω _ v _ => ho ω v) (fun ω _ => hf ω)
    (fun ω _ v _ => he ω v) univ (by simp) (by simp)
  unfold gain at hg
  simp only [mul_sub,Finset.mul_sum,mul_add,mul_one,← mul_assoc] at hg
  rw [Finset.sum_sub_distrib] at hg
  apply sub_nonpos.mp
  refine le_trans (le_of_eq ?_) hg
  congr 1
  rw [Finset.sum_comm (s := univ) (t := T)]
  apply sum_congr rfl
  intro i hi
  rw [sum_sub_distrib,sum_add_distrib,mass1,hn i hi,add_sub_cancel_right]

def wt {α : Type} [DecidableEq α] (v : Bits m → ℝ) (L : Bits m → α) (l : α) :=
  ∑ ω, if L ω = l then v ω else 0

set_option maxHeartbeats 1200000 in
lemma collect {α : Type} [DecidableEq α] (v : Bits m → ℝ) (L : Bits m → α) (g : α → ℝ) :
    (∑ l ∈ univ.image L, wt v L l * g l) = ∑ ω, v ω * g (L ω) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image L)
    (g := L) (fun ω hw => mem_image_of_mem _ hw) (fun ω => v ω * g (L ω))]
  apply sum_congr rfl
  intro l _
  rw [wt,← sum_filter,sum_mul]
  apply sum_congr rfl
  intro ω hw
  rw [(mem_filter.mp hw).2]

set_option maxHeartbeats 1200000 in
lemma wt0 {α : Type} [DecidableEq α] {v : Bits m → ℝ} (hv : ∀ ω, 0 ≤ v ω)
    (L : Bits m → α) (l : α) : 0 ≤ wt v L l := by
  rw [wt,← sum_filter]
  exact sum_nonneg fun ω _ => hv ω

set_option maxHeartbeats 1200000 in
lemma wtp {α : Type} [DecidableEq α] {v : Bits m → ℝ} (hv : ∀ ω, 0 ≤ v ω)
    (L : Bits m → α) (h : 0 < v ω) : 0 < wt v L (L ω) := by
  rw [wt,← sum_filter]
  exact sum_pos' (fun v _ => hv v) ⟨ω,mem_filter.mpr ⟨mem_univ _,rfl⟩,h⟩

set_option maxHeartbeats 1200000 in
lemma normF {α : Type} [DecidableEq α] (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hn : (∑ ω, mass p ω * H ω) = 1) (L : Bits m → α) :
    (∑ ω, mass p ω * (wt (fun v => mass p v * H v) L (L ω) / wt (mass p) L (L ω))) = 1 := by
  let v := fun ω => mass p ω * H ω
  rw [← collect (mass p) L (fun l => wt v L l / wt (mass p) L l)]
  have ha := collect v L (fun _ => 1)
  simp only [mul_one] at ha
  refine Eq.trans ?_ (ha.trans hn)
  apply sum_congr rfl
  intro l _
  by_cases hz : wt (mass p) L l = 0
  · rw [hz,zero_mul]
    unfold wt at hz ⊢
    rw [← sum_filter] at hz ⊢
    exact (sum_eq_zero (fun ω hw => by
      change mass p ω * H ω = 0
      rw [(sum_eq_zero_iff_of_nonneg (fun x _ => mass0 hp x)).mp hz ω hw,zero_mul])).symm
  · exact mul_div_cancel₀ _ hz

set_option maxHeartbeats 1200000 in
lemma entropy (ab : sep a b) (h : T ⊆ P) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hH : ∀ ω, 0 ≤ H ω)
    (ht : (∑ ω, mass p ω * H ω) = 1)
    (ho : ∀ ω v, out base a b P T v = out base a b P T ω → H v = H ω) :
    let v := fun ω => mass p ω * H ω
    let L := logbook base a b P
    (∑ i ∈ T, ∑ l ∈ univ.image (L i), wt v (L i) l *
      Real.log (wt v (L i) l / wt (mass p) (L i) l)) ≤
      ∑ ω, v ω * Real.log (v ω / mass p ω) := by
  intro v L
  let G := fun i l => wt v (L i) l / wt (mass p) (L i) l
  let F := fun ω i => G i (L i ω)
  have hv (ω) : 0 ≤ v ω := mul_nonneg (mass0 hp ω) (hH ω)
  have hf (ω) (i) (_ : i ∈ T) : 0 ≤ F ω i ∧ (0 < mass p ω → 0 < H ω → 0 < F ω i) := by
    exact ⟨div_nonneg (wt0 hv _ _) (wt0 (mass0 hp) _ _),
      fun h1 h2 => div_pos (wtp hv _ (mul_pos h1 h2)) (wtp (mass0 hp) _ h1)⟩
  have he (ω u) (i) (_ : i ∈ T) (he : L i u = L i ω) : F u i = F ω i := by
    rw [show F u i = G i (L i u) from rfl,he]
  refine le_trans (le_of_eq ?_) ((logs ab h hp hH ht ho hf he
    (fun i _ => normF hp ht (L i))).trans (le_of_eq ?_))
  · apply sum_congr rfl
    intro i _
    exact collect v (L i) (fun l => Real.log (G i l))
  · apply sum_congr rfl
    intro ω _
    dsimp only [v]
    by_cases hm : mass p ω = 0
    · simp [hm]
    rw [mul_div_cancel_left₀ _ hm]

set_option maxHeartbeats 1200000 in
lemma normalized (ab : sep a b) (base : Equiv.Perm (Fin n)) (h : T ⊆ P)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (w : Finset (Fin n) → ℝ) (hw : ∀ S, 0 ≤ w S)
    (Z : ℝ) (hZ : Z = ∑ ω, mass p ω * w (out base a b P T ω)) (hz : 0 < Z) :
    let v := fun ω => mass p ω * w (out base a b P T ω) / Z
    let L := logbook base a b P
    (∑ i ∈ T, ∑ l ∈ univ.image (L i), wt v (L i) l *
      Real.log (wt v (L i) l / wt (mass p) (L i) l)) ≤
      ∑ ω, v ω * Real.log (v ω / mass p ω) := by
  let H := fun ω => w (out base a b P T ω) / Z
  have ht : (∑ ω, mass p ω * H ω) = 1 := by
    simp only [H,← mul_div_assoc,← sum_div,← hZ,div_self hz.ne']
  have he : (fun ω => mass p ω * w (out base a b P T ω) / Z) =
      (fun ω => mass p ω * H ω) := by
    funext ω
    exact mul_div_assoc _ _ _
  intro v L
  change v = (fun ω => mass p ω * H ω) at he
  rw [he]
  exact entropy ab h hp (fun _ => div_nonneg (hw _) hz.le) ht
    (base := base) (fun ω v h' => by simp only [H,h'])

set_option maxHeartbeats 1200000 in
lemma productBound (ab : sep a b) (h : T ⊆ P) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (X : Bits m → Fin n → ℝ) (hx : ∀ ω, ∀ i ∈ T, 0 ≤ X ω i)
    (ho : ∀ ω v, out base a b P T v = out base a b P T ω →
      (∏ i ∈ T, X v i) = ∏ i ∈ T, X ω i)
    (he : ∀ ω v, ∀ i ∈ T, logbook base a b P i v = logbook base a b P i ω → X v i = X ω i) :
    (∑ ω, mass p ω * ∏ i ∈ T, X ω i) ≤ ∏ i ∈ T, ∑ ω, mass p ω * X ω i := by
  let M := mass p
  let Y := fun ω => ∏ i ∈ T, X ω i
  let E := fun i => ∑ ω, M ω * X ω i
  let A := ∑ ω, M ω * Y ω
  let B := ∏ i ∈ T, E i
  change A ≤ B
  have hn ω : 0 ≤ M ω := mass0 hp ω
  have hy ω : 0 ≤ Y ω := prod_nonneg (hx ω)
  have hE i (hi : i ∈ T) : 0 ≤ E i := sum_nonneg fun ω _ => mul_nonneg (hn ω) (hx ω i hi)
  by_cases hA : 0 < A
  · have hY (ω) (hh : 0 < Y ω) (i) (hi : i ∈ T) : 0 < X ω i :=
      lt_of_le_of_ne (hx ω i hi) ((prod_ne_zero_iff.mp hh.ne' i hi).symm)
    have hE' i (hi : i ∈ T) : 0 < E i := by
      have hx' : ∃ ω, 0 < M ω * Y ω := by
        by_contra! h0
        exact (not_le.mpr hA) (Finset.sum_nonpos fun ω _ => h0 ω)
      obtain ⟨ω,hw⟩ := hx'
      have hm : 0 < M ω := lt_of_le_of_ne (hn ω) fun he => by simp [← he] at hw
      have hv : 0 < Y ω := lt_of_le_of_ne (hy ω) fun he => by simp [← he] at hw
      exact sum_pos' (fun v _ => mul_nonneg (hn v) (hx v i hi))
        ⟨ω,mem_univ _,mul_pos hm (hY ω hv i hi)⟩
    have hB : 0 < B := prod_pos hE'
    let H := fun ω => Y ω / A
    let F := fun ω i => X ω i / E i
    have hH ω : 0 ≤ H ω := div_nonneg (hy ω) hA.le
    have hf ω i (hi : i ∈ T) : 0 ≤ F ω i ∧ (0 < M ω → 0 < H ω → 0 < F ω i) := by
      refine ⟨div_nonneg (hx ω i hi) (hE i hi),fun _ hh => div_pos (hY ω ?_ i hi) (hE' i hi)⟩
      simpa using (lt_div_iff₀ hA).mp hh
    have ht : (∑ ω, M ω * H ω) = 1 := by
      simp only [H,← mul_div_assoc,← sum_div]
      exact div_self hA.ne'
    have hu (i) (hi : i ∈ T) : (∑ ω, M ω * F ω i) = 1 := by
      simp only [F,← mul_div_assoc,← sum_div]
      exact div_self (hE' i hi).ne'
    have hv := logs ab h hp hH ht (base := base)
      (fun ω v e => congrArg (fun t => t / A) (ho ω v e)) hf
      (fun ω v i hi e => congrArg (fun t => t / E i) (he ω v i hi e)) hu
    apply (Real.log_le_log_iff hA hB).mp
    apply sub_nonpos.mp
    refine le_trans (le_of_eq ?_) (sub_nonpos.mpr hv)
    rw [Finset.sum_comm,← sum_sub_distrib]
    calc
      _ = ∑ ω, M ω * H ω * (Real.log A - Real.log B) := by
        rw [← Finset.sum_mul,ht,one_mul]
      _ = _ := by
        apply sum_congr rfl
        intro ω _
        change _ = (∑ i ∈ T, M ω * H ω * Real.log (F ω i)) - M ω * H ω * Real.log (H ω)
        rw [← Finset.mul_sum,← mul_sub]
        rcases (hn ω).eq_or_lt with h0|h0
        · simp [← h0]
        rcases (hH ω).eq_or_lt with h1|h1
        · simp [← h1]
        have hn' : 0 < Y ω := by simpa using (lt_div_iff₀ hA).mp h1
        have eq : ∏ i ∈ T, F ω i = Y ω / B := Finset.prod_div_distrib (X ω) E
        rw [← Real.log_prod (fun i hi => ((hf ω i hi).2 h0 h1).ne'),eq,
          Real.log_div hn'.ne' hB.ne',show H ω = Y ω / A from rfl,Real.log_div hn'.ne' hA.ne']
        ring
  · exact le_trans (le_of_not_gt hA) (prod_nonneg hE)

set_option maxHeartbeats 1200000 in
lemma weighted (ab : sep a b) (base : Equiv.Perm (Fin n)) (h : T ⊆ P)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ ω, mass p ω * ∏ i ∈ T, w (nxt (net base a b ω) P i)) ≤
      ∏ i ∈ T, ∑ ω, mass p ω * w (nxt (net base a b ω) P i) := by
  have eq (ω : Bits m) : (∏ i ∈ T, w (nxt (net base a b ω) P i)) =
      ∏ z ∈ out base a b P T ω, w z :=
    (Finset.prod_image ((pinInj _ P).mono (show (T : Set (Fin n)) ⊆ P from h))).symm
  refine productBound ab h hp (base := base) (fun ω i => w (nxt (net base a b ω) P i))
    (fun ω i _ => hw _) (fun ω v he => ?_) (fun ω v i hi he => ?_)
  · rw [eq v,eq ω,he]
  · rw [(traceEq ab (h hi) (agree he)).2]

set_option maxHeartbeats 1200000 in
lemma amgm (ht : T.Nonempty) {g : Fin n → ℝ} (hg : ∀ i ∈ T, 0 ≤ g i) :
    (∏ i ∈ T, g i) ≤ ((∑ i ∈ T, g i) / (T.card : ℝ)) ^ T.card := by
  have hp : 0 < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  have hu := Real.geom_mean_le_arith_mean T (fun _ => 1) g (fun _ _ => zero_le_one)
    (by simpa using hp) hg
  simp only [Real.rpow_one,one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] at hu
  have hn := prod_nonneg hg
  have hv := pow_le_pow_left₀ (Real.rpow_nonneg hn _) hu T.card
  rw [Real.rpow_inv_natCast_pow hn (Finset.card_pos.mpr ht).ne'] at hv
  exact hv

set_option maxHeartbeats 1200000 in
lemma closedBound (ab : sep a b) (base : Equiv.Perm (Fin n)) (h : T ⊆ P)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (ht : T.Nonempty) :
    (∑ ω, if out base a b P T ω = T then mass p ω else 0) ≤
    ((∑ i ∈ T, ∑ ω, if nxt (net base a b ω) P i ∈ T then mass p ω else 0) /
      (T.card : ℝ)) ^ T.card := by
  let w := fun z => if z ∈ T then (1 : ℝ) else 0
  have hw (z) : 0 ≤ w z := by unfold w; split <;> simp
  have hh := weighted ab base h hp w hw
  refine le_trans ?_ (hh.trans ?_)
  · apply sum_le_sum
    intro ω _
    split
    next he =>
      have h1 : (∏ i ∈ T, w (nxt (net base a b ω) P i)) = 1 := by
        apply prod_eq_one
        intro i hi
        have hm : nxt (net base a b ω) P i ∈ T := by
          have h' : nxt (net base a b ω) P i ∈ out base a b P T ω := mem_image_of_mem _ hi
          rwa [he] at h'
        exact if_pos hm
      rw [h1,mul_one]
    next => exact mul_nonneg (mass0 hp ω) (prod_nonneg fun _ _ => hw _)
  · simp only [w,mul_ite,mul_one,mul_zero]
    exact amgm ht (fun _ _ => sum_nonneg fun ω _ => by split; exact mass0 hp ω; exact le_rfl)
end TothNet
open TothNet
set_option maxHeartbeats 1200000 in

theorem Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance : (by
  classical
  exact ∀ (n m : ℕ) (base : Equiv.Perm (Fin n))
    (a b : Fin m → Fin n) (p : Fin m → ℝ)
    (P T : Finset (Fin n)),
    Function.Injective (fun z : Fin m × Bool => if z.2 then b z.1 else a z.1) →
    (∀ j, 0 ≤ p j ∧ p j ≤ 1) → T ⊆ P →
    let Ω := Fin m → Bool
    let net := fun ω : Ω => base * ((List.finRange m).map
      (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod
    let hit := fun (ω : Ω) (x : Fin n) =>
      ((List.range (n+1)).filter (fun k => decide
        (0 < k ∧ ((fun v => net ω v)^[k]) x ∈ P))).headD n
    let nextPin := fun (ω : Ω) (x : Fin n) => ((fun v => net ω v)^[hit ω x]) x
    let qs := fun (ω : Ω) (x : Fin n) =>
      ((List.range (hit ω x)).filterMap (fun k =>
        (List.finRange m).find? (fun j => decide
          (((fun v => net ω v)^[k]) x = a j ∨
           ((fun v => net ω v)^[k]) x = b j)))).eraseDups
    let recd := fun (ω : Ω) (x : Fin n) => (qs ω x).map (fun j => (j,ω j))
    let mass := fun ω : Ω => ∏ j, if ω j then p j else 1-p j
    let image := fun ω : Ω => T.image (nextPin ω)
    let KL := fun (v u : Ω → ℝ) => ∑ ω, v ω * Real.log (v ω / u ω)
    let KLr := fun (v : Ω → ℝ) (i : Fin n) =>
      ∑ l ∈ (Finset.univ.image (fun ω : Ω => recd ω i)),
        let A := ∑ ω : Ω, if recd ω i = l then v ω else 0
        let B := ∑ ω : Ω, if recd ω i = l then mass ω else 0
        A * Real.log (A/B)
    (∀ ω : Ω, Set.InjOn (nextPin ω) (P : Set (Fin n)) ∧
      ∀ i ∈ P, 0 < hit ω i ∧ hit ω i ≤ n ∧ nextPin ω i ∈ P) ∧
    (∀ (ω ω' : Ω) i, i ∈ P →
      (recd ω' i = recd ω i ↔ ∀ j ∈ qs ω i, ω' j = ω j)) ∧
    (∀ h : Finset (Fin n) → ℝ, (∀ S, 0 ≤ h S) →
      let Z := ∑ ω : Ω, mass ω * h (image ω)
      0 < Z →
      let v := fun ω : Ω => mass ω * h (image ω) / Z
      (∑ i ∈ T, KLr v i) ≤ KL v mass) ∧
    (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
      (∑ ω : Ω, mass ω * ∏ i ∈ T, w (nextPin ω i)) ≤
        ∏ i ∈ T, ∑ ω : Ω, mass ω * w (nextPin ω i)) ∧
    (∀ ω : Ω,
      (∀ i ∈ T, ∀ k : ℕ, ((fun v => net ω v)^[k]) i ∉ (P \ T)) ↔ image ω = T) ∧
    (T.Nonempty →
      (∑ ω : Ω, if image ω = T then mass ω else 0) ≤
      ((∑ i ∈ T, ∑ ω : Ω, if nextPin ω i ∈ T then mass ω else 0) /
        (T.card : ℝ)) ^ T.card)) := by
  classical
  intro n m base a b p P T ab hp h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro ω
    refine ⟨pinInj (net base a b ω) P,fun i hi => ?_⟩
    have ha := hs (net base a b ω) hi
    exact ⟨ha.1,ha.2.1,ha.2.2.1⟩
  · intro ω ω' i hi
    exact ⟨fun he => agree (base := base) (a := a) (b := b) (P := P) (i := i)
      (ω := ω) (ω' := ω') he,fun he => (traceEq ab (base := base) (ω := ω) (ω' := ω') hi he).1⟩
  · intro w hw Z hz
    exact normalized ab base h hp w hw _ rfl hz
  · exact weighted ab base h hp
  · intro ω
    exact avoid (net base a b ω) h
  · exact closedBound ab base h hp

