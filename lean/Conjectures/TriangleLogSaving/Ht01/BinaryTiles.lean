import Mathlib

/-
The author includes BinaryTiles in full from their earlier personal work.
For related results on individual tiles and branching patterns, compare
Fan, Fan and Shi, arXiv:1511.04837v3, Theorem 4.2, and Hu, Wang, Wang
and Zhu, arXiv:2611.22849, Lemma 2.3. For ordered profiles compare Sali
and Yan, arXiv:2603.18708, Definition 1.3, with the index order reversed.
-/

/-!
# Balanced cyclic factorizations in a prescribed binary alphabet

A digit profile is compressed from the leaves upwards. A branching position
has to be available in both sons, a dependent position in at least one.
Profiles retain the size of the alphabet. This construction is motivated by
Goldbach GN22 (direct sum tiles). No assertion on the distribution of primes
is assumed.
-/

open Finset
open scoped Classical

namespace BinaryTiles

abbrev Family := Finset (Finset ℕ)

/-- A parity section after dropping the low bit. -/
def sectionAt (X : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (X.filter fun x => x % 2 = b).image fun x => x / 2

def expand (X : Finset ℕ) (b : ℕ) : Finset ℕ :=
  X.image fun x => 2 * x + b

variable {X Y A B S T : Finset ℕ} {n d i j b x y : ℕ}

theorem in_section (hb : b < 2) :
    x ∈ sectionAt X b ↔ 2 * x + b ∈ X := by
  simp only [sectionAt, mem_image, mem_filter]
  constructor
  · rintro ⟨u, ⟨hu,e⟩, h⟩
    rwa [show 2*x + b = u by omega]
  · exact fun h => ⟨2*x + b, ⟨h, by omega⟩, by omega⟩

theorem card_expand (X : Finset ℕ) (b : ℕ) :
    (expand X b).card = X.card :=
  card_image_of_injective _ (fun _ _ h => by omega)

theorem sep_expand (X Y : Finset ℕ) :
    Disjoint (expand X 0) (expand Y 1) := by
  rw [disjoint_left]
  intro a h k
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  obtain ⟨y,_,e⟩ := mem_image.mp k
  omega

theorem merge_expand (X : Finset ℕ) :
    expand (sectionAt X 0) 0 ∪ expand (sectionAt X 1) 1 = X := by
  ext x
  simp only [expand, mem_union, mem_image, in_section (by decide : 0 < 2),
    in_section (by decide : 1 < 2)]
  constructor
  · rintro (⟨j,h,rfl⟩ | ⟨j,h,rfl⟩) <;> assumption
  · intro hx
    by_cases h : x % 2 = 0
    · exact .inl ⟨x / 2, by rwa [show 2*(x/2)+0=x by omega], by omega⟩
    · exact .inr ⟨x / 2, by rwa [show 2*(x/2)+1=x by omega], by omega⟩

theorem sections_card (X : Finset ℕ) :
    (sectionAt X 0).card + (sectionAt X 1).card = X.card := by
  simpa only [card_union_of_disjoint (sep_expand _ _), card_expand] using
    congrArg Finset.card (merge_expand X)

theorem section_range (h : X ⊆ range (2^(n+1))) (hb : b < 2) :
    sectionAt X b ⊆ range (2^n) := by
  intro x hx
  have := mem_range.mp (h ((in_section hb).mp hx))
  rw [pow_succ] at this
  exact mem_range.mpr (by omega)

/-- Positions are numbered in reverse. At depth n+1 position n is the low bit. -/
def fork (n : ℕ) (F G : Family) : Family :=
  (F ∪ G) ∪ (F ∩ G).image (insert n)

def profile : ℕ → Finset ℕ → Family
  | 0, X => if X.Nonempty then {∅} else ∅
  | n+1, X => fork n (profile n (sectionAt X 0)) (profile n (sectionAt X 1))

structure Closed (n : ℕ) (F : Family) : Prop where
  bound : ∀ ⦃s⦄, s ∈ F → s ⊆ range n
  down : ∀ ⦃s⦄, s ∈ F → ∀ ⦃t⦄, t ⊆ s → t ∈ F

variable {F G : Family}

theorem Closed.omit (f : Closed n F) (hs : S ∈ F) : n ∉ S :=
  fun h => (lt_irrefl n) (mem_range.mp (f.bound hs h))

theorem fork_mem (h : S ∈ fork n F G) :
    S ∈ F ∨ S ∈ G ∨ ∃ T ∈ F, T ∈ G ∧ insert n T = S := by
  simpa only [fork, mem_union, mem_image, mem_inter, and_assoc, or_assoc] using h

theorem fork_left (n : ℕ) (h : S ∈ F) : S ∈ fork n F G :=
  mem_union.mpr (.inl (mem_union.mpr (.inl h)))

theorem fork_right (n : ℕ) (h : S ∈ G) : S ∈ fork n F G :=
  mem_union.mpr (.inl (mem_union.mpr (.inr h)))

theorem fork_both (n : ℕ) (h : S ∈ F) (k : S ∈ G) : insert n S ∈ fork n F G :=
  mem_union.mpr (.inr (mem_image_of_mem _ (mem_inter.mpr ⟨h,k⟩)))

theorem Closed.forked (f : Closed n F) (g : Closed n G) : Closed (n+1) (fork n F G) := by
  constructor
  · intro s hs
    rw [range_add_one]
    rcases fork_mem hs with h | h | ⟨t,h,_,rfl⟩
    · exact (f.bound h).trans (subset_insert _ _)
    · exact (g.bound h).trans (subset_insert _ _)
    · exact insert_subset_insert n (f.bound h)
  · intro s hs u hu
    rcases fork_mem hs with h | h | ⟨t,h,k,rfl⟩
    · exact fork_left n (f.down h hu)
    · exact fork_right n (g.down h hu)
    · have sub : u.erase n ⊆ t := by
        intro a ha
        exact (mem_insert.mp (hu (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
      by_cases e : n ∈ u
      · simpa only [insert_erase e] using fork_both n (f.down h sub) (g.down k sub)
      · rw [erase_eq_of_notMem e] at sub
        exact fork_left n (f.down h sub)

theorem card_fork (f : Closed n F) (g : Closed n G) :
    (fork n F G).card = F.card + G.card := by
  have d : Disjoint (F ∪ G) ((F ∩ G).image (insert n)) := by
    rw [disjoint_left]
    intro s h k
    obtain ⟨t,_,rfl⟩ := mem_image.mp k
    rcases mem_union.mp h with h | h
    · exact f.omit h (mem_insert_self ..)
    · exact g.omit h (mem_insert_self ..)
  have inj : Set.InjOn (insert n) (↑(F ∩ G) : Set (Finset ℕ)) := by
    intro s hs t ht e
    simpa only [erase_insert (f.omit (mem_inter.mp hs).1),
      erase_insert (f.omit (mem_inter.mp ht).1)] using congrArg (fun a : Finset ℕ => a.erase n) e
  rw [fork, card_union_of_disjoint d, card_image_of_injOn inj, card_union_add_card_inter]

theorem profile_closed (n : ℕ) (X : Finset ℕ) : Closed n (profile n X) := by
  induction n generalizing X with
  | zero =>
    simp only [profile]
    split
    · constructor
      · intro s h; simp_all
      · intro s h t e
        rw [mem_singleton.mp h] at e
        exact mem_singleton.mpr (subset_empty.mp e)
    · constructor <;> simp
  | succ n ih => exact (ih _).forked (ih _)

theorem profile_card (h : X ⊆ range (2^n)) : (profile n X).card = X.card := by
  induction n generalizing X with
  | zero =>
    have : X.card ≤ 1 := by simpa using card_le_card h
    rw [profile]
    split
    · rename_i hn; have := card_pos.mpr hn
      simp only [card_singleton]
      omega
    · rename_i hn
      simp [not_nonempty_iff_eq_empty.mp hn]
  | succ n ih =>
    rw [profile, card_fork (profile_closed n _) (profile_closed n _),
      ih (section_range h (by decide : 0 < 2)), ih (section_range h (by decide : 1 < 2)),
      sections_card]

theorem branch_zero (X Y : Finset ℕ) :
    sectionAt (expand X 0 ∪ expand Y 1) 0 = X := by
  ext x
  rw [in_section (by decide : 0 < 2), mem_union]
  constructor
  · rintro (h | h)
    · obtain ⟨y,hy,e⟩ := mem_image.mp h
      rwa [show x = y by omega]
    · obtain ⟨y,_,e⟩ := mem_image.mp h
      omega
  · exact fun h => .inl (mem_image_of_mem _ h)

theorem branch_one (X Y : Finset ℕ) :
    sectionAt (expand X 0 ∪ expand Y 1) 1 = Y := by
  ext x
  rw [in_section (by decide : 1 < 2), mem_union]
  constructor
  · rintro (h | h)
    · obtain ⟨y,_,e⟩ := mem_image.mp h
      omega
    · obtain ⟨y,hy,e⟩ := mem_image.mp h
      rwa [show x = y by omega]
  · exact fun h => .inr (mem_image_of_mem _ h)

theorem expand_range (h : X ⊆ range (2^n)) (hb : b < 2) :
    expand X b ⊆ range (2^(n+1)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have := mem_range.mp (h hy)
  rw [mem_range, pow_succ]
  omega

/-- Every lower family really occurs as a profile. -/
theorem Closed.realized (f : Closed n F) :
    ∃ X ⊆ range (2^n), profile n X = F := by
  induction n generalizing F with
  | zero =>
    by_cases h : F.Nonempty
    · obtain ⟨s,hs⟩ := h
      have e (t) (ht : t ∈ F) : t = ∅ := by
        have hsub := f.bound ht
        simpa using hsub
      refine ⟨{0}, by simp, ?_⟩
      rw [profile, ite_eq_left (singleton_nonempty _)]
      exact Subset.antisymm (singleton_subset_iff.mpr ((e s hs) ▸ hs))
        (fun _ h => mem_singleton.mpr (e _ h))
    · exact ⟨∅, empty_subset _, by simp [profile, not_nonempty_iff_eq_empty.mp h]⟩
  | succ n ih =>
    let U := F.filter fun s => n ∉ s
    let V := U.filter fun s => insert n s ∈ F
    have u : Closed n U := by
      constructor
      · intro s hs x hx
        have h := mem_filter.mp hs
        exact mem_range.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp (f.bound h.1 hx)))
          (by rintro rfl; exact h.2 hx))
      · intro s hs t ht
        obtain ⟨h,k⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨f.down h ht, fun e => k (ht e)⟩
    have v : Closed n V := by
      constructor
      · exact fun _ hs => u.bound (mem_filter.mp hs).1
      · intro s hs t ht
        obtain ⟨h,k⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨u.down h ht, f.down k (insert_subset_insert n ht)⟩
    obtain ⟨x,hx,ex⟩ := ih u
    obtain ⟨y,hy,ey⟩ := ih v
    refine ⟨expand x 0 ∪ expand y 1,
      union_subset (expand_range hx (by decide)) (expand_range hy (by decide)), ?_⟩
    rw [profile, branch_zero, branch_one, ex, ey]
    ext s
    constructor
    · intro h
      rcases fork_mem h with h | h | ⟨t,_,hV,rfl⟩
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp (mem_filter.mp h).1).1
      · exact (mem_filter.mp hV).2
    · intro h
      by_cases hn : n ∈ s
      · have a : s.erase n ∈ U :=
          mem_filter.mpr ⟨f.down h (erase_subset _ _), notMem_erase _ _⟩
        have b : s.erase n ∈ V := mem_filter.mpr ⟨a, by rwa [insert_erase hn]⟩
        simpa only [insert_erase hn] using fork_both n a b
      · exact fork_left n (mem_filter.mpr ⟨h,hn⟩)

/-- Outside the marked positions each digit is fixed by the preceding digits. -/
def Tracks (n : ℕ) (A S : Finset ℕ) : Prop :=
  ∀ j < n, n-1-j ∉ S → ∀ x ∈ A, ∀ y ∈ A,
    x ≡ y [MOD 2^j] → x ≡ y [MOD 2^(j+1)]

theorem Tracks.step (h : Tracks n A S) (hj : j < n) (hs : n-1-j ∉ S)
    (hx : x ∈ A) (hy : y ∈ A)
    (e : 2*x+b ≡ 2*y+b [MOD 2^(j+1)]) :
    2*x+b ≡ 2*y+b [MOD 2^(j+1+1)] := by
  rw [pow_succ'] at e ⊢
  have a := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
    (Nat.ModEq.add_right_cancel' b e)
  exact ((h j hj hs x hx y hy a).mul_left' 2).add_right b

theorem Tracks.expand_one (h : Tracks n A S) (b : ℕ) :
    Tracks (n+1) (expand A b) S := by
  intro j hj hs u hu v hv e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  cases j with
  | zero => simp [Nat.ModEq]
  | succ j =>
    apply h.step (by omega) _ hx hy e
    rwa [show n+1-1-(j+1)=n-1-j by omega] at hs

theorem Tracks.expand_both (h : Tracks n A S) (k : Tracks n B S) :
    Tracks (n+1) (expand A 0 ∪ expand B 1) (insert n S) := by
  intro j hj hs
  cases j with
  | zero => exact False.elim (hs (by simp))
  | succ j =>
    have hs' : n+1-1-(j+1) ∉ S := fun z => hs (mem_insert_of_mem z)
    intro u hu v hv e
    have e2 : u ≡ v [MOD 2] := e.of_dvd (dvd_pow_self _ (by omega))
    rcases mem_union.mp hu with a | a <;> rcases mem_union.mp hv with c | c
    · exact h.expand_one 0 _ hj hs' u a v c e
    · obtain ⟨x,_,rfl⟩ := mem_image.mp a
      obtain ⟨y,_,rfl⟩ := mem_image.mp c
      simp [Nat.ModEq] at e2
    · obtain ⟨x,_,rfl⟩ := mem_image.mp a
      obtain ⟨y,_,rfl⟩ := mem_image.mp c
      simp [Nat.ModEq] at e2
    · exact k.expand_one 1 _ hj hs' u a v c e

theorem expand_sub (hb : b < 2) (a : A ⊆ sectionAt X b) : expand A b ⊆ X := by
  intro z h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact (in_section hb).mp (a hx)

theorem extract (h : S ∈ profile n X) :
    ∃ A ⊆ X, A.card = 2^S.card ∧ Tracks n A S := by
  induction n generalizing X S with
  | zero =>
    rw [profile] at h
    split at h
    · rename_i hx
      obtain ⟨x,hx⟩ := hx
      rw [mem_singleton.mp h]
      exact ⟨{x}, singleton_subset_iff.mpr hx, by simp, by simp [Tracks]⟩
    · simp at h
  | succ n ih =>
    rw [profile] at h
    rcases fork_mem h with a | a | ⟨t,a,b,rfl⟩
    · obtain ⟨A,p,q,r⟩ := ih a
      exact ⟨expand A 0, expand_sub (by decide) p, (card_expand ..).trans q, r.expand_one _⟩
    · obtain ⟨A,p,q,r⟩ := ih a
      exact ⟨expand A 1, expand_sub (by decide) p, (card_expand ..).trans q, r.expand_one _⟩
    · obtain ⟨A,p,q,r⟩ := ih a
      obtain ⟨B,u,v,w⟩ := ih b
      refine ⟨_, union_subset (expand_sub (by decide) p) (expand_sub (by decide) u), ?_,
        r.expand_both w⟩
      rw [card_union_of_disjoint (sep_expand _ _), card_expand, card_expand, q,v,
        card_insert_of_notMem ((profile_closed _ _).omit a), pow_succ, Nat.mul_two]

theorem Tracks.distinct (a : Tracks n A S) (b : Tracks n B T)
    (st : Disjoint S T) (ha : A ⊆ range (2^n)) (hb : B ⊆ range (2^n)) :
    Set.InjOn (fun z : ℕ × ℕ => (z.1 + z.2) % 2^n) (↑(A ×ˢ B)) := by
  rintro ⟨x,y⟩ h ⟨u,v⟩ k e
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp k
  change x ∈ A at hx
  change u ∈ A at hu
  change y ∈ B at hy
  change v ∈ B at hv
  change x + y ≡ u + v [MOD 2^n] at e
  have step (j : ℕ) (hj : j ≤ n) : x ≡ u [MOD 2^j] ∧ y ≡ v [MOD 2^j] := by
    induction j with
    | zero => simp [Nat.ModEq, Nat.mod_one]
    | succ j ih =>
      obtain ⟨r,s⟩ := ih (by omega)
      have e' := e.of_dvd (pow_dvd_pow 2 hj)
      by_cases h : n-1-j ∈ S
      · have m := b j hj (disjoint_left.mp st h) y hy v hv s
        exact ⟨m.add_right_cancel e',m⟩
      · have m := a j hj h x hx u hu r
        exact ⟨m,m.add_left_cancel e'⟩
  obtain ⟨m,l⟩ := step n le_rfl
  exact Prod.ext (m.eq_of_lt_of_lt (mem_range.mp (ha hx)) (mem_range.mp (ha hu)))
    (l.eq_of_lt_of_lt (mem_range.mp (hb hy)) (mem_range.mp (hb hv)))

/-- Encode a profile as an integer with the newest position at bit zero. -/
def rank : ℕ → Finset ℕ → ℕ
  | 0, _ => 0
  | n+1, S => 2 * rank n S + if n ∈ S then 1 else 0

theorem rank_insert (S : Finset ℕ) (h : n ≤ i) : rank n (insert i S) = rank n S := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rank, ih (by omega), mem_insert, show n ≠ i by omega, false_or]

theorem rank_complements (a : S ⊆ range n) (b : T ⊆ range n)
    (e : rank n S + rank n T + 1 = 2^n) :
    ∀ i < n, (i ∈ T ↔ i ∉ S) := by
  induction n generalizing S T with
  | zero => simp
  | succ n ih =>
    have lower {U : Finset ℕ} (h : U ⊆ range (n+1)) : U.erase n ⊆ range n := by
      intro i hi
      have e := mem_erase.mp hi
      have := mem_range.mp (h e.2)
      exact mem_range.mpr (by omega)
    have drop (U : Finset ℕ) : rank n (U.erase n) = rank n U := by
      by_cases h : n ∈ U
      · rw [← rank_insert (U.erase n) (le_refl n), insert_erase h]
      · rw [erase_eq_of_notMem h]
    rw [rank,rank,pow_succ] at e
    have k : rank n (S.erase n) + rank n (T.erase n) + 1 = 2^n := by
      rw [drop,drop]
      split_ifs at e <;> omega
    intro i hi
    by_cases h : i = n
    · subst i; split_ifs at e <;> simp_all <;> omega
    · simpa [h] using ih (lower a) (lower b) k i (by omega)

/-- Hasse coefficient at 1 of the indicator polynomial in characteristic two. -/
def moment (X : Finset ℕ) (k : ℕ) : ZMod 2 := ∑ u ∈ X, (u.choose k : ZMod 2)

variable {k r : ℕ}

theorem binary_lucas (u k : ℕ) (hb : b < 2) (hr : r < 2) :
    ((2*u+b).choose (2*k+r) : ZMod 2) = (b.choose r : ZMod 2) * u.choose k := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  have eq := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=2*u+b) (k:=2*k+r)
  rwa [show (2*u+b) % 2=b by omega, show (2*k+r) % 2=r by omega, show (2*u+b)/2=u by omega,
    show (2*k+r)/2=k by omega] at eq

theorem moment_expand (X : Finset ℕ) (k : ℕ) (hb : b < 2) (hr : r < 2) :
    moment (expand X b) (2*k+r) = (b.choose r : ZMod 2) * moment X k := by
  rw [moment, expand, sum_image (by intro x _ y _ h; change 2*x+b=2*y+b at h; omega),
    moment, mul_sum]
  exact sum_congr rfl (fun u _ => binary_lucas u k hb hr)

theorem moment_split (X : Finset ℕ) (k : ℕ) (hr : r < 2) :
    moment X (2*k+r) =
      (0 : ℕ).choose r * moment (sectionAt X 0) k +
      (1 : ℕ).choose r * moment (sectionAt X 1) k := by
  conv_lhs => rw [← merge_expand X, moment, sum_union (sep_expand _ _)]
  exact congrArg₂ (· + ·) (moment_expand _ _ (by decide : 0 < 2) hr)
    (moment_expand _ _ (by decide : 1 < 2) hr)

theorem moment_even (X : Finset ℕ) (k : ℕ) :
    moment X (2*k) = moment (sectionAt X 0) k + moment (sectionAt X 1) k := by
  simpa using moment_split X k (by decide : 0 < 2)

theorem moment_odd (X : Finset ℕ) (k : ℕ) :
    moment X (2*k+1) = moment (sectionAt X 1) k := by
  simpa using moment_split X k (by decide : 1 < 2)

def Leads (X : Finset ℕ) (k : ℕ) : Prop :=
  moment X k ≠ 0 ∧ ∀ j < k, moment X j = 0

def decode : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | n+1, k => if k % 2 = 0 then decode n (k/2) else insert n (decode n (k/2))

theorem Leads.toProfile (h : Leads X k) (hk : k < 2^n) :
    decode n k ∈ profile n X ∧ rank n (decode n k) = k := by
  induction n generalizing X k with
  | zero =>
    have hx : X.Nonempty := by
      by_contra e
      exact h.1 (by simp [moment, not_nonempty_iff_eq_empty.mp e])
    simp [decode, profile, hx, rank, show k=0 by simpa using hk]
  | succ n ih =>
    rw [pow_succ] at hk
    have hk' : k/2 < 2^n := by omega
    have hi (j) (hj : j < k/2) : moment (sectionAt X 1) j = 0 := by
      rw [← moment_odd]; exact h.2 _ (by omega)
    have lo (j) (hj : j < k/2) : moment (sectionAt X 0) j = 0 := by
      simpa only [moment_even, hi j hj, add_zero] using h.2 (2*j) (by omega)
    rw [profile, decode]
    split
    · have rank' {Y : Finset ℕ} (m : Leads Y (k/2)) :
          decode n (k/2) ∈ profile n Y ∧ rank (n+1) (decode n (k/2)) = k := by
        obtain ⟨p,e⟩ := ih m hk'
        refine ⟨p,?_⟩
        rw [rank,e, ite_eq_right ((profile_closed _ _).omit p)]
        omega
      have a := h.1
      rw [show k = 2*(k/2) by omega, moment_even] at a
      by_cases e : moment (sectionAt X 0) (k/2) = 0
      · rw [e,zero_add] at a
        obtain ⟨p,q⟩ := rank' (Y:=sectionAt X 1) ⟨a,hi⟩
        exact ⟨fork_right n p,q⟩
      · obtain ⟨p,q⟩ := rank' (Y:=sectionAt X 0) ⟨e,lo⟩
        exact ⟨fork_left n p,q⟩
    · have a := h.1
      rw [show k = 2*(k/2)+1 by omega, moment_odd] at a
      have b : moment (sectionAt X 0) (k/2) ≠ 0 := by
        intro e
        exact a (by simpa only [moment_even,e,zero_add] using h.2 (2*(k/2)) (by omega))
      obtain ⟨p,e⟩ := ih (X:=sectionAt X 0) ⟨b,lo⟩ hk'
      refine ⟨fork_both n p (ih (X:=sectionAt X 1) ⟨a,hi⟩ hk').1, ?_⟩
      rw [rank, rank_insert _ le_rfl, e, ite_eq_left (mem_insert_self ..)]
      omega

theorem choose_congr (e : x ≡ y [MOD 2^n]) (hk : k < 2^n) :
    (x.choose k : ZMod 2) = y.choose k := by
  induction n generalizing x y k with
  | zero => simp [show k=0 by simpa using hk]
  | succ n ih =>
    have e' : x % 2=y % 2 := e.of_dvd (dvd_pow_self _ (by omega))
    rw [pow_succ'] at e hk
    have z : 2 * (x/2) + x % 2 ≡ 2 * (y/2) + x % 2 [MOD 2 * 2^n] := by
      rwa [show 2 * (x/2) + x % 2 = x by omega, show 2 * (y/2) + x % 2 = y by omega]
    have a := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
      (Nat.ModEq.add_right_cancel' _ z)
    have f (u : ℕ) : (u.choose k : ZMod 2) =
        ((u % 2).choose (k % 2) : ZMod 2) * (u/2).choose (k/2) := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [f x, f y, e', ih a (by omega)]

theorem moment_range (m k : ℕ) : moment (range m) k = m.choose (k+1) := by
  induction m with
  | zero => simp [moment, Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    rw [moment, sum_range_succ, ← moment, ih, Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- The sum map is injective on all ordered pairs. It will be surjective by counting. -/
def UniqueSums (n : ℕ) (A B : Finset ℕ) : Prop :=
  Set.InjOn (fun z : ℕ × ℕ => (z.1 + z.2) % 2^n) (↑(A ×ˢ B))

theorem UniqueSums.covers (h : UniqueSums n A B) (c : A.card * B.card = 2^n) :
    (A ×ˢ B).image (fun z => (z.1 + z.2) % 2^n) = range (2^n) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  · rw [card_image_of_injOn h, card_product, c, card_range]

def conv (A B : Finset ℕ) (k : ℕ) : ZMod 2 :=
  ∑ p ∈ HasAntidiagonal.antidiagonal k, moment A p.1 * moment B p.2

theorem UniqueSums.convolution (h : UniqueSums n A B) (c : A.card * B.card = 2^n)
    (hk : k < 2^n) : conv A B k = (2^n : ℕ).choose (k+1) := by
  rw [← moment_range, moment, ← h.covers c, sum_image h]
  calc
    _ = ∑ z ∈ A ×ˢ B, ((z.1+z.2).choose k : ZMod 2) := by
      simp only [Nat.add_choose_eq, Nat.cast_sum, Nat.cast_mul]
      rw [sum_comm (s:=A ×ˢ B)]
      unfold conv
      exact sum_congr rfl fun p _ => by rw [moment, moment, sum_mul_sum, sum_product]
    _ = _ := sum_congr rfl (fun z _ => choose_congr (Nat.mod_modEq _ _).symm hk)

theorem Leads.product (h : Leads A i) (g : Leads B j) :
    conv A B (i+j) ≠ 0 := by
  unfold conv
  rw [sum_eq_single_of_mem (i,j) (HasAntidiagonal.mem_antidiagonal.mpr rfl)]
  · exact mul_ne_zero h.1 g.1
  · rintro ⟨r,s⟩ hs hne
    have e : r+s=i+j := HasAntidiagonal.mem_antidiagonal.mp hs
    change moment A r * moment B s = 0
    by_cases h' : r < i
    · rw [h.2 _ h', zero_mul]
    · have k : s < j := by
        by_contra! k
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      rw [g.2 _ k, mul_zero]

theorem exists_lead (h : moment A i ≠ 0) : ∃ r ≤ i, Leads A r := by
  have a : ∃ j, moment A j ≠ 0 := ⟨_,h⟩
  exact ⟨Nat.find a, Nat.find_min' a h, Nat.find_spec a, fun j hj => not_ne_iff.mp
    (Nat.find_min a hj)⟩

theorem UniqueSums.lead_pair (h : UniqueSums n A B) (c : A.card * B.card = 2^n) :
    ∃ i j, Leads A i ∧ Leads B j ∧ i + j + 1 = 2^n := by
  have p : 0 < 2^n := by positivity
  have a : conv A B (2^n-1) ≠ 0 := by
    rw [h.convolution c (by omega), Nat.sub_add_cancel (by omega), Nat.choose_self, Nat.cast_one]
    exact one_ne_zero
  obtain ⟨⟨r,s⟩,hrs,hne⟩ := exists_ne_zero_of_sum_ne_zero a
  have e : r+s = 2^n-1 := HasAntidiagonal.mem_antidiagonal.mp hrs
  obtain ⟨i,hi,u⟩ := exists_lead (A:=A) (i:=r) (left_ne_zero_of_mul hne)
  obtain ⟨j,hj,v⟩ := exists_lead (A:=B) (i:=s) (right_ne_zero_of_mul hne)
  refine ⟨i,j,u,v,?_⟩
  by_contra hne'
  have q := u.product v
  rw [h.convolution c (by omega)] at q
  exact q ((ZMod.natCast_eq_zero_iff ..).mpr
    (Nat.prime_two.dvd_choose_pow (by omega) hne'))

theorem profile_mono (n : ℕ) (h : X ⊆ Y) : profile n X ⊆ profile n Y := by
  induction n generalizing X Y with
  | zero =>
    by_cases a : X.Nonempty
    · simp [profile, a, a.mono h]
    · simp [profile, a]
  | succ n ih =>
    have sub (b : ℕ) : profile n (sectionAt X b) ⊆ profile n (sectionAt Y b) :=
      ih (image_subset_image (filter_subset_filter _ h))
    rw [profile, profile]
    intro s hs
    rcases fork_mem hs with a | a | ⟨u,f,g,rfl⟩
    · exact fork_left _ (sub _ a)
    · exact fork_right _ (sub _ a)
    · exact fork_both _ (sub _ f) (sub _ g)

theorem UniqueSums.iff_counts (c : A.card * B.card = 2^n) :
    UniqueSums n A B ↔ ∀ t < 2^n,
      ((A ×ˢ B).filter (fun z => (z.1+z.2) % 2^n = t)).card = 1 := by
  constructor
  · intro h t ht
    have m := mem_range.mpr ht
    rw [← h.covers c] at m
    obtain ⟨p,hp,e⟩ := mem_image.mp m
    apply card_eq_one_iff_existsUnique.mpr
    refine ⟨p,mem_filter.mpr ⟨hp,e⟩,?_⟩
    intro q hq
    obtain ⟨hq,f⟩ := mem_filter.mp hq
    exact h hq hp (f.trans e.symm)
  · intro u p hp q hq he
    have a := card_eq_one_iff_existsUnique.mp
      (u ((p.1+p.2) % 2^n) (Nat.mod_lt _ (by positivity)))
    exact a.unique (mem_filter.mpr ⟨hp,rfl⟩) (mem_filter.mpr ⟨hq,he.symm⟩)

/-- Two prescribed alphabets, with arbitrary complementary numbers of free bits. -/
def Fits (d e : ℕ) (X Y : Finset ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ⊆ X ∧ B ⊆ Y ∧ A.card = 2^d ∧ B.card = 2^e ∧
    ∀ t < 2^(d+e), ((A ×ˢ B).filter (fun z => (z.1+z.2) % 2^(d+e) = t)).card = 1

def Masks (d e : ℕ) (F G : Family) : Prop :=
  ∃ S ∈ F, ∃ T ∈ G, S.card = d ∧ T.card = e ∧ Disjoint S T

theorem card_mask_le (a : S ∈ profile n A) (b : A.card = 2^d) : S.card ≤ d := by
  obtain ⟨B,hB,hc,-⟩ := extract a
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← hc, ← b]
  exact card_le_card hB

variable {e : ℕ}

theorem Fits.masks (h : Fits d e X Y) : Masks d e (profile (d+e) X) (profile (d+e) Y) := by
  obtain ⟨A,B,hA,hB,a,b,u⟩ := h
  have c : A.card * B.card = 2^(d+e) := by rw [a,b,pow_add]
  obtain ⟨i,j,hi,hj,k⟩ := ((UniqueSums.iff_counts c).mpr u).lead_pair c
  obtain ⟨m,r⟩ := hi.toProfile (n:=d+e) (by omega)
  obtain ⟨l,s⟩ := hj.toProfile (n:=d+e) (by omega)
  let S := decode (d+e) i
  let T := decode (d+e) j
  have us : S ⊆ range (d+e) := (profile_closed _ _).bound m
  have ut : T ⊆ range (d+e) := (profile_closed _ _).bound l
  have z := rank_complements us ut (by rw [r,s,k])
  have p : Disjoint S T := by
    rw [disjoint_left]
    exact fun x hx hy => (z x (mem_range.mp (us hx))).mp hy hx
  have f : range (d+e) ⊆ S ∪ T := by
    intro x hx
    exact mem_union.mpr (or_iff_not_imp_left.mpr (z x (mem_range.mp hx)).mpr)
  have bnd : d+e ≤ S.card + T.card := by
    simpa only [card_range,card_union_of_disjoint p] using card_le_card f
  have u1 : S.card ≤ d := card_mask_le m a
  have u2 : T.card ≤ e := card_mask_le l b
  exact ⟨S,profile_mono _ hA m,T,profile_mono _ hB l,by omega,by omega,p⟩

theorem fits_iff (a : X ⊆ range (2^(d+e))) (b : Y ⊆ range (2^(d+e))) :
    Fits d e X Y ↔ Masks d e (profile (d+e) X) (profile (d+e) Y) := by
  refine ⟨Fits.masks,?_⟩
  rintro ⟨S,hS,T,hT,h,k,v⟩
  obtain ⟨A,u,ha,f⟩ := extract hS
  obtain ⟨B,w,hb,g⟩ := extract hT
  rw [h] at ha
  rw [k] at hb
  have c : A.card * B.card = 2^(d+e) := by rw [ha,hb,pow_add]
  exact ⟨A,B,u,w,ha,hb,(UniqueSums.iff_counts c).mp (f.distinct g v (u.trans a) (w.trans b))⟩

/-- A mask in each of two lower families covers every digit iff a complementary
pair can be selected, provided the masks are large enough. -/
theorem masks_of_cover (f : Closed (d+e) F) (g : Closed (d+e) G)
    (a : S ∈ F) (b : T ∈ G) (u : d ≤ S.card) (v : e ≤ T.card)
    (c : range (d+e) ⊆ S ∪ T) : Masks d e F G := by
  have w : range (d+e) \ T ⊆ S := by
    intro x hx
    obtain ⟨l,r⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (c l)).resolve_right r
  have j : (range (d+e) \ T).card ≤ d := by
    rw [card_sdiff_of_subset (g.bound b),card_range]
    omega
  obtain ⟨U,q,t,k⟩ := exists_subsuperset_card_eq w j u
  have z : range (d+e) \ U ⊆ T := by
    intro x hx
    obtain ⟨l,r⟩ := mem_sdiff.mp hx
    exact by_contradiction fun h => r (q (mem_sdiff.mpr ⟨l,h⟩))
  exact ⟨U,f.down a t,_,g.down b z,k,by
      rw [card_sdiff_of_subset (t.trans (f.bound a)),card_range,k]; omega,
    disjoint_left.mpr fun _ hu ht => (mem_sdiff.mp ht).2 hu⟩

def plain (n : ℕ) (S : Finset ℕ) : Finset (Fin n) :=
  univ.filter (fun x : Fin n => x.val ∈ S)

theorem plain_left (a : S ⊆ range n) : (plain n S).image Fin.val = S := by
  ext x
  simp only [plain, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y,h,rfl⟩; exact h
  · exact fun h => ⟨⟨x,mem_range.mp (a h)⟩,h,rfl⟩

def layer (F : Family) (j : ℕ) := F.filter (fun s => s.card = j)

theorem layer_bound (f : Closed n F) (j : ℕ) :
    (layer F j).card ≤ n.choose j := by
  have h : layer F j ⊆ powersetCard j (range n) := by
    intro s hs
    obtain ⟨m,l⟩ := mem_filter.mp hs
    exact mem_powersetCard.mpr ⟨f.bound m,l⟩
  simpa only [card_powersetCard,card_range] using card_le_card h

theorem large_bound (f : Closed (d+d) F) (u : ¬ Masks d d F F)
    (hj : d ≤ j) (lt : j < d+d) :
    (layer F j).card ≤ (d+d-1).choose j := by
  let n := d+d
  let c : Finset ℕ → Finset (Fin n) := fun s => (plain n s)ᶜ
  have inj : Set.InjOn c (↑(layer F j)) := by
    intro s hs t ht e
    have eq : plain n s = plain n t := compl_injective e
    rw [← plain_left (f.bound (mem_filter.mp hs).1), ← plain_left (f.bound (mem_filter.mp ht).1),eq]
  have inter : ((↑((layer F j).image c)) : Set (Finset (Fin n))).Intersecting := by
    intro s hs t ht dis
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hs
    obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
    obtain ⟨m,p⟩ := mem_filter.mp hS
    obtain ⟨l,q⟩ := mem_filter.mp hT
    apply u
    refine masks_of_cover f f m l (by omega) (by omega) ?_
    intro x hx
    by_contra bad
    have w := not_or.mp (mt mem_union.mpr bad)
    let a : Fin n := ⟨x,mem_range.mp hx⟩
    have r : a ∈ c S := mem_compl.mpr fun h => w.1 (mem_filter.mp h).2
    have v : a ∈ c T := mem_compl.mpr fun h => w.2 (mem_filter.mp h).2
    exact disjoint_left.mp dis r v
  have sz : Set.Sized (n-j) (↑((layer F j).image c) : Set (Finset (Fin n))) := by
    intro s hs
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hs
    obtain ⟨m,p⟩ := mem_filter.mp hS
    have e : (plain n S).card = S.card := by
      rw [← card_image_of_injective (plain n S) Fin.val_injective, plain_left (f.bound m)]
    rw [show c S = (plain n S)ᶜ from rfl,card_compl,Fintype.card_fin,e,p]
  have b := erdos_ko_rado inter sz (by dsimp [n]; omega)
  rw [card_image_of_injOn inj,show n-j-1=n-1-j by omega,
    Nat.choose_symm (show j ≤ n-1 by dsimp [n]; omega)] at b
  exact b

/-- The union of the low layers with a Boolean subcube of codimension one. -/
def barrier (d : ℕ) : Family :=
  (range (d+d)).powerset.filter fun S => S.card < d ∨ S ⊆ range (d+d-1)

theorem barrier_closed (d : ℕ) : Closed (d+d) (barrier d) := by
  constructor
  · intro s hs
    exact mem_powerset.mp (mem_filter.mp hs).1
  · intro s hs t ht
    obtain ⟨h,a⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (ht.trans (mem_powerset.mp h)),
      a.imp (lt_of_le_of_lt (card_le_card ht)) ht.trans⟩

theorem barrier_bad (hd : 0 < d) : ¬ Masks d d (barrier d) (barrier d) := by
  rintro ⟨S,h,T,k,r,s,q⟩
  have sub : S ∪ T ⊆ range (d+d-1) :=
    union_subset ((mem_filter.mp h).2.resolve_left (by omega))
      ((mem_filter.mp k).2.resolve_left (by omega))
  have b := card_le_card sub
  rw [card_union_of_disjoint q,card_range] at b
  omega

theorem barrier_layer (d j : ℕ) :
    (layer (barrier d) j).card = if j < d then (d+d).choose j else (d+d-1).choose j := by
  split
  · rename_i h
    have a : layer (barrier d) j = powersetCard j (range (d+d)) := by
      ext s
      simp only [layer,barrier,mem_filter, mem_powerset, mem_powersetCard]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,.inl (t.2.symm ▸ h)⟩,t.2⟩⟩
    rw [a,card_powersetCard,card_range]
  · rename_i h
    have a : layer (barrier d) j = powersetCard j (range (d+d-1)) := by
      ext s
      simp only [layer,barrier,mem_filter, mem_powerset, mem_powersetCard]
      exact ⟨fun t => ⟨t.1.2.resolve_left (by omega),t.2⟩,
        fun t => ⟨⟨t.1.trans (range_mono (by omega)),.inr t.1⟩,t.2⟩⟩
    rw [a,card_powersetCard,card_range]

theorem total_layers (f : Closed n F) :
    F.card = ∑ j ∈ range (n+1), (layer F j).card := by
  apply card_eq_sum_card_fiberwise (f:=Finset.card)
  intro s hs
  exact mem_range.mpr (Nat.lt_succ_iff.mpr (by simpa using card_le_card (f.bound hs)))

theorem largest_bad (f : Closed (d+d) F) (h : ¬ Masks d d F F) :
    F.card ≤ (barrier d).card := by
  rw [total_layers f, total_layers (barrier_closed d)]
  refine sum_le_sum fun j hj => ?_
  rw [barrier_layer]
  split
  · exact layer_bound f j
  · rename_i h'
    by_cases b : j < d+d
    · exact large_bound f h (by omega) b
    · have z : layer F j = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨a,r⟩ := mem_filter.mp hs
        have w : range (d+d) = s :=
          (eq_of_subset_of_card_le (f.bound a) (by rw [card_range]; omega)).symm
        exact h (masks_of_cover f f a a (by omega) (by omega) (w ▸ subset_union_left))
      rw [z,card_empty]
      exact Nat.zero_le _

theorem reflected_sum (m d : ℕ) (h : d ≤ m+1) :
    ∑ j ∈ range d, m.choose (m+1-d+j) = ∑ j ∈ range d, m.choose j := by
  rw [← sum_range_reflect (fun j => m.choose j)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  exact Nat.choose_symm_of_eq_add (by omega)

theorem central_half (d : ℕ) :
    2 * (∑ j ∈ range d, (d+d).choose j) + (d+d).choose d = 2^(d+d) := by
  have w := Nat.sum_range_choose (d+d)
  rw [show d+d+1=d+1+d by omega, sum_range_add, sum_range_succ] at w
  have e := reflected_sum (d+d) d (by omega)
  rw [show d+d+1-d = d+1 by omega] at e
  rw [e] at w
  omega

theorem upper_half (hd : 0 < d) :
    2 * (∑ i ∈ range d, (d+d-1).choose (d+i)) = 2^(d+d-1) := by
  have w := Nat.sum_range_choose (d+d-1)
  rw [show d+d-1+1=d+d by omega, sum_range_add] at w
  have e := reflected_sum (d+d-1) d (by omega)
  rw [show d+d-1+1-d=d by omega] at e
  rw [← e] at w
  omega

theorem barrier_exact (hd : 0 < d) :
    2*(barrier d).card + (d+d).choose d = 3 * 2^(d+d-1) := by
  have w := total_layers (barrier_closed d)
  rw [sum_range_succ,barrier_layer,ite_eq_right (by omega),
    Nat.choose_eq_zero_of_lt (by omega), add_zero, sum_range_add] at w
  have a : ∑ j ∈ range d, (layer (barrier d) j).card =
      ∑ j ∈ range d, (d+d).choose j := by
    exact sum_congr rfl (fun j hj => by rw [barrier_layer,ite_eq_left (mem_range.mp hj)])
  have b : ∑ j ∈ range d, (layer (barrier d) (d+j)).card =
      ∑ j ∈ range d, (d+d-1).choose (d+j) := by
    exact sum_congr rfl (fun j _ => by rw [barrier_layer,ite_eq_right (by omega)])
  rw [a,b] at w
  have u := upper_half hd
  have v := central_half d
  have p : 2^(d+d) = 2^(d+d-1) * 2 :=
    calc 2^(d+d) = 2^(d+d-1+1) := congrArg (2^·) (by omega)
         _ = _ := pow_succ _ _
  omega

/-- Sharp size threshold for a balanced cyclic factorization within one alphabet. -/
theorem sharp_threshold (hd : 0 < d) :
    (∀ X ⊆ range (2^(d+d)), 3 * 2^(d+d-1) < 2*X.card + (d+d).choose d → Fits d d X X) ∧
    ∃ X ⊆ range (2^(d+d)), 2*X.card + (d+d).choose d = 3 * 2^(d+d-1) ∧ ¬ Fits d d X X := by
  constructor
  · intro X hx h
    by_contra bad
    have b := largest_bad (profile_closed _ _) (mt (fits_iff hx hx).mpr bad)
    rw [profile_card hx] at b
    have z := barrier_exact hd
    omega
  · obtain ⟨X,hx,e⟩ := (barrier_closed d).realized
    refine ⟨X,hx,?_,?_⟩
    · rw [← profile_card hx,e,barrier_exact hd]
    · rw [fits_iff hx hx,e]
      exact barrier_bad hd

end BinaryTiles
