import Mathlib

/-!
# Internal factorizations with prescribed difference and residue counts

This builds on the author's binary host criterion for direct sum tiles.
The sections through BinaryTiles.fits_iff supply its characteristic-two
proof, with the host condition on both factors. Compare Fan, Fan and Shi,
arXiv:1511.04837v3, Theorem 4.2 (individual tiles), Hu, Wang, Wang and Zhu,
arXiv:2611.22849, Lemma 2.3 (the two branching patterns), and Sali and Yan,
arXiv:2603.18708, Definition 1.3 (ordered profiles, indices reversed).
The general host problem is L-paper-problems-prime-power-tiling-threshold.

The separation question was motivated by L-triangle-log-saving-ht01.
This proof classifies the splits that can differ and attains them all
with one pair at maximum size under exclusion of every split in one host.
The different extremum for exclusion of a balanced split alone remains open
with the prescribed correlations. No model of primes is assumed.
For related cyclic replications compare Jedrzejewski and Johnson,
arXiv:1304.6608, Theorems 2-4. We handle doubling at even order directly.
-/

namespace HomometricHost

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

end BinaryTiles

namespace DyadicLift

def inflate (X : Finset ℕ) : Finset ℕ :=
  (X.image fun x => 2*x+0) ∪ (X.image fun x => 2*x+1)

def corr (m : ℕ) (X : Finset ℕ) (h : ℕ) : ℕ :=
  (X.filter fun x => (x+h) % m ∈ X).card

def cnt (q : ℕ) (X : Finset ℕ) (r : ℕ) : ℕ :=
  (X.filter fun x => x % q = r).card

theorem inflate_disjoint (X : Finset ℕ) :
    Disjoint (X.image fun x => 2*x+0) (X.image fun x => 2*x+1) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨x, _, hx⟩ := mem_image.mp hi
  obtain ⟨y, _, hy⟩ := mem_image.mp hj
  omega

theorem inflate_card_filter (X : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((inflate X).filter p).card =
      (X.filter fun x => p (2*x+0)).card + (X.filter fun x => p (2*x+1)).card := by
  have hinj (b : ℕ) : Function.Injective (fun x : ℕ => 2*x+b) := by
    intro x y h
    dsimp only at h
    omega
  rw [inflate, filter_union, card_union_of_disjoint
    ((inflate_disjoint X).mono (filter_subset p _) (filter_subset p _)),
    filter_image, filter_image, card_image_of_injective _ (hinj 0),
    card_image_of_injective _ (hinj 1)]

theorem inflate_mem_bit (X : Finset ℕ) (x : ℕ) {b : ℕ} (hb : b < 2) :
    2*x+b ∈ inflate X ↔ x ∈ X := by
  simp only [inflate, mem_union, mem_image]
  constructor
  · rintro (⟨y, hy, he⟩ | ⟨y, hy, he⟩) <;> exact (show y = x by omega) ▸ hy
  · intro hx
    rcases (show b = 0 ∨ b = 1 by omega) with h | h
    · exact Or.inl ⟨x, hx, by rw [h]⟩
    · exact Or.inr ⟨x, hx, by rw [h]⟩

theorem inflate_mod {m : ℕ} (hm : 0 < m) (x : ℕ) {b : ℕ} (hb : b < 2) :
    (2*x+b) % (2*m) = 2*(x % m)+b := by
  have hx := Nat.mod_lt x hm
  rw [← Nat.mod_add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt
    (show 2*(x % m)+b < 2*m by omega)]

theorem corr_mod (m : ℕ) (X : Finset ℕ) (i : ℕ) :
    corr m X (i % m) = corr m X i := by
  simp only [corr, Nat.add_mod_mod]

private theorem corr_half {m : ℕ} (hm : 0 < m) (X : Finset ℕ) (b i : ℕ) :
    (X.filter fun x => (2*x+b+i) % (2*m) ∈ inflate X).card = corr m X ((i+b)/2) := by
  unfold corr
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  have hr : (i+b) % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [show 2*x+b+i = 2*(x+(i+b)/2)+(i+b) % 2 by omega,
    inflate_mod hm _ hr, inflate_mem_bit X _ hr]

/-- The two copies of each element contribute the lower and upper half shifts. -/
theorem inflate_corr_formula {m : ℕ} (hm : 0 < m) (X : Finset ℕ) (i : ℕ) :
    corr (2*m) (inflate X) i = corr m X (i/2) + corr m X ((i+1)/2) := by
  rw [corr, inflate_card_filter, corr_half hm X 0 i, corr_half hm X 1 i, Nat.add_zero]

theorem inflate_corr {m : ℕ} {X Y : Finset ℕ}
    (hm : 0 < m) (hc : ∀ i ∈ range m, corr m X i = corr m Y i) :
    ∀ i ∈ range (2*m), corr (2*m) (inflate X) i = corr (2*m) (inflate Y) i := by
  have heq (i : ℕ) : corr m X i = corr m Y i := by
    rw [← corr_mod m X i, ← corr_mod m Y i]
    exact hc _ (mem_range.mpr (Nat.mod_lt i hm))
  intro i _
  rw [inflate_corr_formula hm, inflate_corr_formula hm, heq, heq]

theorem inflate_cnt_formula {q : ℕ} (hq : 0 < q) (X : Finset ℕ) (i : ℕ) :
    cnt (2*q) (inflate X) i = cnt q X (i/2) := by
  have hbit (b : ℕ) (hb : b < 2) (x : ℕ) :
      (2*x+b) % (2*q) = i ↔ x % q = i/2 ∧ i % 2 = b := by
    rw [inflate_mod hq x hb]
    omega
  rw [cnt, inflate_card_filter]
  rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h <;>
    simp only [hbit 0 (by decide), hbit 1 (by decide), h] <;> simp [cnt]

theorem inflate_cnt {q : ℕ} {X Y : Finset ℕ}
    (hq : 0 < q) (ht : ∀ i ∈ range q, cnt q X i = cnt q Y i) :
    ∀ i ∈ range (2*q), cnt (2*q) (inflate X) i = cnt (2*q) (inflate Y) i := by
  intro i hi
  rw [inflate_cnt_formula hq, inflate_cnt_formula hq]
  have hi' := mem_range.mp hi
  exact ht _ (mem_range.mpr (by omega))

/-- Split a residue class into the classes above it at a finer modulus. -/
theorem cnt_fibers {m q : ℕ} (hm : 0 < m) (hd : q ∣ m) (X : Finset ℕ) (r : ℕ) :
    cnt q X r = ∑ i ∈ (range m).filter (fun i => i % q = r), cnt m X i := by
  have hmaps : (↑(X.filter fun x => x % q = r) : Set ℕ).MapsTo
      (fun x => x % m) ((range m).filter fun i => i % q = r) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hm),
      (Nat.mod_mod_of_dvd x hd).trans (mem_filter.mp hx).2⟩
  rw [cnt, card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl ?_
  intro i hi
  unfold cnt
  apply congrArg Finset.card
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hx, _⟩, he⟩
    exact ⟨hx, he⟩
  · rintro ⟨hx, he⟩
    refine ⟨⟨hx, ?_⟩, he⟩
    rw [← Nat.mod_mod_of_dvd x hd, he]
    exact (mem_filter.mp hi).2

theorem coarsen_cnt {m q : ℕ} {X Y : Finset ℕ} (hm : 0 < m) (hd : q ∣ m)
    (ht : ∀ i ∈ range m, cnt m X i = cnt m Y i) :
    ∀ i ∈ range q, cnt q X i = cnt q Y i := by
  intro i _
  rw [cnt_fibers hm hd, cnt_fibers hm hd]
  exact sum_congr rfl fun j hj => ht j (mem_filter.mp hj).1

end DyadicLift

open DyadicLift

namespace DyadicEnergy

open Finset

/-- Ordered pairs in the same residue class modulo `q`. -/
def energy (q : ℕ) (X : Finset ℕ) : ℕ :=
  ((X ×ˢ X).filter fun z => z.1 % q = z.2 % q).card

private theorem count_filter {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  simp

/-- For a fixed first point, the shift is a unique coordinate for the second point. -/
private theorem count_shifts {m q x : ℕ} {X : Finset ℕ}
    (hm : 0 < m) (h : q ∣ m) (a : X ⊆ range m) (hx : x < m) :
    (((range m).filter fun i => i % q = 0).filter fun i => (x + i) % m ∈ X).card =
      (X.filter fun y => x % q = y % q).card := by
  have same (i : ℕ) : i % q = 0 ↔ x % q = ((x + i) % m) % q := by
    rw [Nat.mod_mod_of_dvd _ h]
    constructor
    · intro hi
      rw [Nat.add_mod, hi, add_zero, Nat.mod_mod]
    · intro he
      have ht : x + 0 ≡ x + i [MOD q] := by
        rw [add_zero]
        exact he
      simpa [Nat.ModEq] using (Nat.ModEq.add_left_cancel' x ht).symm
  refine card_bij (fun i _ => (x + i) % m) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hir, hiX⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiX, (same i).mp (mem_filter.mp hir).2⟩
  · intro i hi j hj he
    have ht : x + i ≡ x + j [MOD m] := he
    exact (Nat.ModEq.add_left_cancel' x ht).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1)
      (mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1)
  · intro y hy
    obtain ⟨hyX, hyq⟩ := mem_filter.mp hy
    let i := (y + m - x) % m
    have e : (x + i) % m = y := by
      dsimp [i]
      rw [Nat.add_mod_mod, Nat.add_sub_of_le (show x ≤ y + m by omega),
        Nat.add_mod_right, Nat.mod_eq_of_lt (mem_range.mp (a hyX))]
    refine ⟨i, mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ hm), (same i).mpr ?_⟩, ?_⟩, e⟩
    · rw [e]
      exact hyq
    · rw [e]
      exact hyX

/-- For a divisor of the period, equal residues correspond to shifts divisible by it. -/
theorem energy_eq_sum_corr {m q : ℕ} {X : Finset ℕ}
    (hm : 0 < m) (h : q ∣ m) (a : X ⊆ range m) :
    energy q X = ∑ i ∈ (range m).filter (fun i => i % q = 0), corr m X i := by
  simp only [energy, corr, count_filter, sum_product]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  simp only [sum_boole, Nat.cast_id]
  exact (count_shifts hm h a (mem_range.mp (a hx))).symm

theorem energy_eq {m q : ℕ} {X Y : Finset ℕ} (hm : 0 < m) (h : q ∣ m)
    (a : X ⊆ range m) (b : Y ⊆ range m)
    (hc : ∀ i ∈ range m, corr m X i = corr m Y i) :
    energy q X = energy q Y := by
  rw [energy_eq_sum_corr hm h a, energy_eq_sum_corr hm h b]
  exact sum_congr rfl fun i hi => hc i (mem_filter.mp hi).1

/-- Restrict to one parity and remove the low bit. -/
def paritySection (X : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (X.filter fun x => x % 2 = b).image fun x => x / 2

private theorem mod_two_mul_iff (x y q : ℕ) :
    x % (2 * q) = y % (2 * q) ↔ x % 2 = y % 2 ∧ x / 2 % q = y / 2 % q := by
  rw [Nat.mod_mul, Nat.mod_mul (x := y)]
  omega

private theorem count_parity (q b : ℕ) (X : Finset ℕ) :
    (((X ×ˢ X).filter fun z => z.1 % (2 * q) = z.2 % (2 * q)).filter
      fun z => z.1 % 2 = b).card = energy q (paritySection X b) := by
  unfold energy paritySection
  refine card_bij (fun z _ => (z.1 / 2, z.2 / 2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product, mod_two_mul_iff] at h
    obtain ⟨⟨⟨hx, hy⟩, hxy, hq⟩, hb⟩ := h
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hx, hb⟩),
       mem_image_of_mem _ (mem_filter.mpr ⟨hy, hxy.symm.trans hb⟩)⟩, hq⟩
  · rintro ⟨x, y⟩ h ⟨u, v⟩ k e
    simp only [mem_filter, mem_product, mod_two_mul_iff] at h k
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · rintro ⟨u, v⟩ h
    simp only [mem_filter, mem_product, mem_image] at h
    obtain ⟨⟨⟨x, ⟨hx, hxb⟩, rfl⟩, ⟨y, ⟨hy, hyb⟩, rfl⟩⟩, hq⟩ := h
    refine ⟨(x, y), ?_, rfl⟩
    simp only [mem_filter, mem_product, mod_two_mul_iff]
    exact ⟨⟨⟨hx, hy⟩, hxb.trans hyb.symm, hq⟩, hxb⟩

/-- Each pair of equal residues has a common parity. Halving both entries then
identifies its class modulo `2 * q` with a class modulo `q` in that section. -/
theorem energy_split (q : ℕ) (X : Finset ℕ) :
    energy (2 * q) X = energy q (paritySection X 0) + energy q (paritySection X 1) := by
  let P := (X ×ˢ X).filter fun z => z.1 % (2 * q) = z.2 % (2 * q)
  have odd : (P.filter fun z => ¬ z.1 % 2 = 0) = P.filter fun z => z.1 % 2 = 1 := by
    apply filter_congr
    intro z _
    omega
  change P.card = _
  rw [← card_filter_add_card_filter_not (s := P) (fun z => z.1 % 2 = 0), odd]
  exact congrArg₂ (· + ·) (count_parity q 0 X) (count_parity q 1 X)

end DyadicEnergy

namespace DyadicSeed

def X : Finset ℕ := (range 32).filter fun i => Nat.testBit 978553191 i

def Y : Finset ℕ := (range 32).filter fun i => Nat.testBit 3542699571 i

theorem seed :
    X ⊆ range 32 ∧ Y ⊆ range 32 ∧ X.card = 16 ∧ Y.card = 16 ∧
    (∀ h ∈ range 32, corr 32 X h = corr 32 Y h) ∧
    (∀ i ∈ range 8, cnt 8 X i = cnt 8 Y i) := by
  decide +kernel

end DyadicSeed

namespace DyadicComplements

open Finset

/-- The points landing in `X` after a cyclic translation are as numerous as `X`. -/
private theorem shift_preimage_card {m i : ℕ} {X : Finset ℕ}
    (hm : 0 < m) (a : X ⊆ range m) (hi : i ∈ range m) :
    ((range m).filter fun x => (x + i) % m ∈ X).card = X.card := by
  refine card_bij (fun x _ => (x + i) % m) (fun _ hx => (mem_filter.mp hx).2) ?_ ?_
  · intro x hx y hy he
    have ht : x + i ≡ y + i [MOD m] := he
    exact (Nat.ModEq.add_right_cancel' i ht).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  · intro y hy
    have hil : i ≤ y + m := (mem_range.mp hi).le.trans (Nat.le_add_left _ _)
    let x := (y + m - i) % m
    have e : (x + i) % m = y := by
      dsimp [x]
      rw [Nat.mod_add_mod, Nat.sub_add_cancel hil, Nat.add_mod_right,
        Nat.mod_eq_of_lt (mem_range.mp (a hy))]
    exact ⟨x, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), e.symm ▸ hy⟩, e⟩

/-- Inclusion-exclusion for a set and its translated preimage, with no subtraction. -/
theorem complement_corr_add {m i : ℕ} {X : Finset ℕ}
    (hm : 0 < m) (a : X ⊆ range m) (hi : i ∈ range m) :
    corr m (range m \ X) i + X.card + X.card = m + corr m X i := by
  let T := (range m).filter fun x => (x + i) % m ∈ X
  have ht : T.card = X.card := shift_preimage_card hm a hi
  have hu : X ∪ T ⊆ range m := union_subset a (filter_subset _ _)
  have inside : corr m X i = (X ∩ T).card := by
    unfold corr
    congr 1
    ext x
    simp only [T, mem_filter, mem_inter]
    exact ⟨fun ⟨hx, hxi⟩ => ⟨hx, a hx, hxi⟩, fun ⟨hx, _, hxi⟩ => ⟨hx, hxi⟩⟩
  have outside : corr m (range m \ X) i = (range m \ (X ∪ T)).card := by
    unfold corr
    congr 1
    ext x
    have hxi : (x + i) % m ∈ range m := mem_range.mpr (Nat.mod_lt _ hm)
    simp only [T, mem_filter, mem_sdiff, mem_union, hxi]
    tauto
  have hc := card_union_add_card_inter X T
  rw [ht] at hc
  rw [outside, inside, Nat.add_assoc, ← hc, ← Nat.add_assoc,
    card_sdiff_add_card_eq_card hu, card_range]

theorem complement_corr {m : ℕ} {X Y : Finset ℕ}
    (hm : 0 < m) (a : X ⊆ range m) (b : Y ⊆ range m) (v : X.card = Y.card)
    (hc : ∀ i ∈ range m, corr m X i = corr m Y i) :
    ∀ i ∈ range m, corr m (range m \ X) i = corr m (range m \ Y) i := by
  intro i hi
  have hx := complement_corr_add hm a hi
  have hy := complement_corr_add hm b hi
  rw [v, hc i hi] at hx
  exact Nat.add_right_cancel (Nat.add_right_cancel (hx.trans hy.symm))

end DyadicComplements

namespace ProfileDual

open BinaryTiles

variable {n b : ℕ} {S X : Finset ℕ} {F G : BinaryTiles.Family}

theorem section_compl (hb : b < 2) :
    sectionAt (range (2^(n+1)) \ X) b = range (2^n) \ sectionAt X b := by
  ext x
  simp only [in_section hb, mem_sdiff, mem_range, pow_succ]
  exact and_congr (by omega) Iff.rfl

theorem fork_unmarked (hs : n ∉ S) :
    S ∈ fork n F G ↔ S ∈ F ∨ S ∈ G := by
  constructor
  · intro h
    rcases fork_mem h with h | h | ⟨T, _, _, rfl⟩
    · exact .inl h
    · exact .inr h
    · exact False.elim (hs (mem_insert_self ..))
  · exact fun h => h.elim (fork_left n) (fork_right n)

theorem fork_marked (f : BinaryTiles.Closed n F) (g : BinaryTiles.Closed n G)
    (hs : n ∉ S) : insert n S ∈ fork n F G ↔ S ∈ F ∧ S ∈ G := by
  constructor
  · intro h
    rcases fork_mem h with h | h | ⟨T, ht, hu, e⟩
    · exact False.elim (f.omit h (mem_insert_self ..))
    · exact False.elim (g.omit h (mem_insert_self ..))
    · have et : T = S := by
        simpa only [erase_insert (f.omit ht), erase_insert hs] using
          congrArg (fun u : Finset ℕ => u.erase n) e
      subst T
      exact ⟨ht, hu⟩
  · exact fun h => fork_both n h.1 h.2

theorem dual {n : ℕ} {X S : Finset ℕ} (a : X ⊆ range (2^n)) (b : S ⊆ range n) :
    S ∈ profile n X ↔ range n \ S ∉ profile n (range (2^n) \ X) := by
  induction n generalizing X S with
  | zero =>
    have es : S = ∅ := by simpa using b
    have hx : X ⊆ {0} := by simpa using a
    by_cases h : 0 ∈ X
    · have ex : X = {0} := Subset.antisymm hx (singleton_subset_iff.mpr h)
      simp [ex, es, profile]
    · have ex : X = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x h'
        have he : x = 0 := mem_singleton.mp (hx h')
        exact h (he ▸ h')
      simp [ex, es, profile]
  | succ n ih =>
    let T := S.erase n
    have t : T ⊆ range n := by
      intro i hi
      obtain ⟨hne, hs⟩ := mem_erase.mp hi
      have := mem_range.mp (b hs)
      exact mem_range.mpr (by omega)
    have hn : n ∉ T := notMem_erase _ _
    have hu : n ∉ range n \ T := by simp
    have hz := ih (section_range a (by decide : 0 < 2)) t
    have ho := ih (section_range a (by decide : 1 < 2)) t
    rw [profile, profile, section_compl (by decide : 0 < 2), section_compl (by decide : 1 < 2)]
    by_cases h : n ∈ S
    · have es : insert n T = S := insert_erase h
      have ec : range (n+1) \ insert n T = range n \ T := by
        ext i
        by_cases hi : i ∈ T
        · simp [hi]
        · simp [hi]
          omega
      rw [← es, ec, fork_marked (profile_closed ..) (profile_closed ..) hn,
        fork_unmarked hu, hz, ho, not_or]
    · have es : S = T := (erase_eq_of_notMem h).symm
      have ec : range (n+1) \ T = insert n (range n \ T) := by
        ext i
        by_cases hi : i = n
        · subst i
          simp [hn]
        · simp only [mem_insert, mem_sdiff, mem_range, hi, false_or]
          exact and_congr (by omega) Iff.rfl
      rw [es, ec, fork_unmarked hn, fork_marked (profile_closed ..) (profile_closed ..) hu,
        hz, ho]
      tauto

end ProfileDual

namespace BinarySeparation

open BinaryTiles

/-- A state records size, a weighted sum of pair counts, and the ordered
profile. The two children need only be retained up to equality of states. -/
abbrev Cell := ℕ × ℕ × Family

def cat (n : ℕ) (u v : Cell) : Cell :=
  (u.1 + v.1, (u.1 + v.1)^2 + 512 * (u.2.1 + v.2.1), fork n u.2.2 v.2.2)

def rows : ℕ → List Cell
  | 0 => [(0,0,∅), (1,1,{∅})]
  | n+1 => ((rows n).flatMap fun a => (rows n).map fun b => cat n a b).dedup

/-- Only equality of the energy keys is used, so a decoding lemma is unnecessary. -/
def key (a b c d : ℕ) : ℕ := a^2 + 512*(b + 512*(c + 512*(d + 512*a)))

def spectrumCode (t : ℕ) : Prop :=
  t ∈ [key 7 29 17 11, key 7 29 19 11, key 8 34 18 12, key 8 34 22 12,
    key 8 40 22 12, key 8 34 22 14, key 8 40 22 14, key 8 40 24 14] ∨
  (t > key 8 64 64 64 ∧
    t ∉ [key 9 41 21 11, key 9 41 21 17, key 9 41 33 17, key 9 65 33 17])

def can (n : ℕ) (F : Family) : Prop :=
  ∃ s ∈ F, range n \ s ∈ F

def atRank (n d : ℕ) (F : Family) : Prop :=
  ∃ s ∈ F, s.card=d ∧ range n \ s ∈ F

/-- The unordered states below the root number 2, 3, 6 and 21 in heights
zero through three. Testing every root pair suffices for modulus sixteen. -/
theorem base_check : ∀ u ∈ rows 3, ∀ v ∈ rows 3,
    let c := cat 3 u v
    atRank 4 2 c.2.2 ↔ spectrumCode c.2.1 := by
  unfold atRank spectrumCode
  decide +kernel

theorem seed_masks :
    ({1,2} : Finset ℕ) ∈ profile 5 DyadicSeed.X ∧
    ({0,3,4} : Finset ℕ) ∈ profile 5 DyadicSeed.X ∧
    ¬ can 5 (profile 5 DyadicSeed.Y) := by
  unfold can
  decide +kernel

open DyadicEnergy

variable {n d e i : ℕ} {X Y : Finset ℕ} {F : Family}

/-- A fingerprint derived from counts of pairs in common residue classes. -/
def trace (n : ℕ) (X : Finset ℕ) : ℕ :=
  ∑ i ∈ range (n+1), 512^i * energy (2^i) X

theorem shared_trace (a : X ⊆ range (2^n)) (b : Y ⊆ range (2^n))
    (h : ∀ t ∈ range (2^n), corr (2^n) X t = corr (2^n) Y t) :
    trace n X = trace n Y := by
  refine sum_congr rfl fun t ht => congrArg (512^t * ·) ?_
  exact energy_eq (by positivity) (pow_dvd_pow 2 (Nat.le_of_lt_succ (mem_range.mp ht))) a b h

theorem energy_first (X : Finset ℕ) : energy 1 X = X.card^2 := by
  rw [energy, filter_true_of_mem (by intros; omega), card_product, sq]

theorem trace_fork (n : ℕ) (X : Finset ℕ) :
    trace (n+1) X = X.card^2 +
      512 * (trace n (sectionAt X 0) + trace n (sectionAt X 1)) := by
  unfold trace
  rw [sum_range_succ', add_comm, pow_zero, pow_zero, one_mul, energy_first,
    ← sum_add_distrib, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ' 2, energy_split, pow_succ' 512, ← mul_add, mul_assoc]
  rfl

def view (n : ℕ) (X : Finset ℕ) : Cell :=
  (X.card, trace n X, profile n X)

theorem view_next (n : ℕ) (X : Finset ℕ) :
    view (n+1) X = cat n (view n (sectionAt X 0)) (view n (sectionAt X 1)) := by
  simp only [view, cat, profile, trace_fork, sections_card]

theorem exhaustive (a : X ⊆ range (2^n)) : view n X ∈ rows n := by
  induction n generalizing X with
  | zero =>
    have h : X.card ≤ 1 := by simpa using card_le_card a
    by_cases p : X.Nonempty
    · have e : X.card = 1 := by have := card_pos.mpr p; omega
      simp [rows, view, trace, profile, p, e, energy_first]
    · simp [rows, view, trace, profile, not_nonempty_iff_eq_empty.mp p, energy_first]
  | succ n ih =>
    rw [view_next, rows, List.mem_dedup, List.mem_flatMap]
    exact ⟨_, ih (section_range a (by decide : 0 < 2)),
      List.mem_map.mpr ⟨_, ih (section_range a (by decide : 1 < 2)), rfl⟩⟩

theorem four_check (a : X ⊆ range (2^4)) :
    atRank 4 2 (profile 4 X) ↔ spectrumCode (trace 4 X) := by
  have test := base_check _ (exhaustive (section_range (n:=3) a (by decide : 0 < 2)))
    _ (exhaustive (section_range (n:=3) a (by decide : 1 < 2)))
  rw [← view_next] at test
  exact test

/-- A split is internal when both factors come from the same prescribed host. -/
def tile (n : ℕ) (X : Finset ℕ) (d e : ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ⊆ X ∧ B ⊆ X ∧ A.card = 2^d ∧ B.card = 2^e ∧
    ∀ t < 2^n, ((A ×ˢ B).filter (fun z => (z.1+z.2) % 2^n = t)).card = 1

theorem tile_iff (a : X ⊆ range (2^n)) (h : d+e=n) :
    tile n X d e ↔ Masks d e (profile n X) (profile n X) := by
  subst n
  exact fits_iff a a

theorem fixed_split (a : X ⊆ range (2^n)) (h : d+e=n) :
    tile n X d e ↔ atRank n d (profile n X) := by
  have f := profile_closed n X
  rw [tile_iff a h]
  constructor
  · rintro ⟨S,u,T,v,p,q,r⟩
    have k : S ∪ T = range n :=
      eq_of_subset_of_card_le (union_subset (f.bound u) (f.bound v))
        (by rw [card_union_of_disjoint r,p,q,h,card_range])
    refine ⟨S,u,p,f.down v ?_⟩
    intro i hi
    obtain ⟨m,t⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (k.symm ▸ m : i ∈ S ∪ T)).resolve_left t
  · rintro ⟨S,u,p,v⟩
    exact ⟨_,u,_,v,p,by rw [card_sdiff_of_subset (f.bound u),card_range,p]; omega,
      disjoint_sdiff_self_right⟩

theorem can_iff (a : X ⊆ range (2^n)) :
    can n (profile n X) ↔ ∃ d e, d+e=n ∧ tile n X d e := by
  have f := profile_closed n X
  constructor
  · rintro ⟨S,u,v⟩
    have c := f.bound u
    have j : S.card + (range n \ S).card = n := by
      have := card_le_card c
      rw [card_sdiff_of_subset c, card_range]
      rw [card_range] at this
      omega
    exact ⟨_,_,j,(tile_iff a j).mpr ⟨_,u,_,v,rfl,rfl,disjoint_sdiff_self_right⟩⟩
  · rintro ⟨d,e,h,g⟩
    obtain ⟨S,u,_,v⟩ := (fixed_split a h).mp g
    exact ⟨S,u,v⟩

theorem complement_bound (f : Closed n F) (b : ¬ can n F) : 2*F.card ≤ 2^n := by
  let g := fun s : Finset ℕ => range n \ s
  have left {s : Finset ℕ} (h : s ∈ F) : g (g s) = s := by
    ext i
    simp only [g, mem_sdiff]
    have := @f.bound s h i
    tauto
  have d : Disjoint F (F.image g) := by
    rw [disjoint_left]
    rintro _ h v
    obtain ⟨s,t,rfl⟩ := mem_image.mp v
    exact b ⟨s,t,h⟩
  have inj : Set.InjOn g ↑F := by
    intro s u t v h
    exact (left u).symm.trans ((congrArg g h).trans (left v))
  have incl : F ∪ F.image g ⊆ (range n).powerset := by
    refine union_subset (fun _ h => mem_powerset.mpr (f.bound h)) ?_
    intro s h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr sdiff_subset
  simpa only [card_union_of_disjoint d,card_image_iff.mpr inj,card_powerset,
    card_range,two_mul] using card_le_card incl

theorem bad_small (a : X ⊆ range (2^n)) (b : ¬ can n (profile n X)) :
    2*X.card ≤ 2^n := by
  rw [← profile_card a]
  exact complement_bound (profile_closed n X) b

theorem swap_tile (a : X ⊆ range (2^n)) (h : d+e=n)
    (u : tile n X d e) : tile n X e d := by
  obtain ⟨S,s,T,t,w,z,p⟩ := (tile_iff a h).mp u
  exact (tile_iff a (show e+d=n by omega)).mpr ⟨T,t,S,s,z,w,p.symm⟩

theorem same_size (a : X ⊆ range (2^n)) (b : Y ⊆ range (2^n))
    (hc : ∀ t ∈ range (2^n), corr (2^n) X t = corr (2^n) Y t) :
    X.card = Y.card := by
  have z {Z : Finset ℕ} (g : Z ⊆ range (2^n)) : corr (2^n) Z 0 = Z.card := by
    rw [corr,filter_true_of_mem]
    intro x hx
    simpa only [Nat.add_zero,Nat.mod_eq_of_lt (mem_range.mp (g hx))] using hx
  exact (z a).symm.trans ((hc _ (mem_range.mpr (by positivity))).trans (z b))

/-- A parity section identifies a class modulo `m` with one modulo `2*m`. -/
theorem count_child {m b : ℕ} (hm : 0 < m) (hb : b < 2) (X : Finset ℕ) (r : ℕ) :
    cnt m (sectionAt X b) r = cnt (2*m) X (2*r+b) := by
  refine card_bij (fun x _ => 2*x+b) ?_ ?_ ?_
  · intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(in_section hb).mp u, by rw [inflate_mod hm _ hb,v]⟩
  · intro x _ y _ h
    omega
  · intro y hy
    obtain ⟨u,v⟩ := mem_filter.mp hy
    have h : y % 2 = b := by
      have := congrArg (fun z : ℕ => z % 2) v
      rw [Nat.mod_mod_of_dvd _ (by exact dvd_mul_right 2 m)] at this
      omega
    have e : 2*(y/2)+b = y := by omega
    have w := inflate_mod hm (y/2) hb
    rw [e,v] at w
    exact ⟨_,mem_filter.mpr ⟨(in_section hb).mpr (by rwa [e]),by omega⟩,e⟩

theorem profile_residue (a : X ⊆ range (2^(n+1))) (b : Y ⊆ range (2^(n+1)))
    (hc : ∀ t ∈ range (2^n), cnt (2^n) X t = cnt (2^n) Y t) :
    profile (n+1) X = profile (n+1) Y := by
  induction n generalizing X Y with
  | zero =>
    have check : ∀ P ∈ (range 2).powerset, ∀ Q ∈ (range 2).powerset,
        cnt 1 P 0 = cnt 1 Q 0 → profile 1 P = profile 1 Q := by decide +kernel
    exact check X (mem_powerset.mpr a) Y (mem_powerset.mpr b) (hc 0 (by decide))
  | succ n ih =>
    have step (i : ℕ) (hi : i < 2) :
        profile (n+1) (sectionAt X i) = profile (n+1) (sectionAt Y i) := by
      apply ih (section_range a hi) (section_range b hi)
      intro r hr
      rw [count_child (by positivity) hi,count_child (by positivity) hi, ← pow_succ']
      apply hc
      rw [mem_range,pow_succ']
      have := mem_range.mp hr
      omega
    conv_rhs => rw [profile]
    rw [profile,step 0 (by decide),step 1 (by decide)]

theorem coarse_only {r : ℕ} (a : X ⊆ range (2^n)) (b : Y ⊆ range (2^n))
    (hc : ∀ t ∈ range (2^r), cnt (2^r) X t = cnt (2^r) Y t)
    (hn : 0 < n) (w : d+e=n) (x : tile n X d e) (y : ¬ tile n Y d e) :
    r+2 ≤ n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  by_contra! h
  have ch := coarsen_cnt (q:=2^k) (by positivity)
    (pow_dvd_pow 2 (show k ≤ r by omega)) hc
  rw [tile_iff a w,profile_residue a b ch,← tile_iff b w] at x
  exact y x

theorem empty_present {n : ℕ} (a : X ⊆ range (2^n)) :
    ∅ ∈ profile n X ↔ 0 < X.card := by
  rw [← profile_card a, card_pos]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => (profile_closed n X).down h (empty_subset _)⟩

theorem low_active {n : ℕ} {F G : Family} (f : Closed n F) (g : Closed n G) :
    {n} ∈ fork n F G ↔ ∅ ∈ F ∧ ∅ ∈ G :=
  ProfileDual.fork_marked f g (notMem_empty n)

theorem higher_active {n : ℕ} {F G : Family} (a : i < n) :
    {i} ∈ fork n F G ↔ {i} ∈ F ∨ {i} ∈ G :=
  ProfileDual.fork_unmarked (by simp [a.ne'])

/-- The drop in the number of colliding ordered pairs detects each individual
branching level. Bit positions are numbered from the top. -/
theorem digit_energy {i j : ℕ} (w : i+j+1=n) (a : X ⊆ range (2^n)) :
    energy (2^(j+1)) X ≤ energy (2^j) X ∧
    ({i} ∈ profile n X ↔ energy (2^(j+1)) X < energy (2^j) X) := by
  induction j generalizing n X with
  | zero =>
    simp only [Nat.add_zero] at w
    subst n
    rw [profile,low_active (profile_closed ..) (profile_closed ..),
      empty_present (section_range a (by decide : 0<2)),
      empty_present (section_range a (by decide : 1<2)),pow_succ',pow_zero,
      energy_split,energy_first,energy_first,energy_first,← sections_card X]
    change (sectionAt X 0).card^2 + (sectionAt X 1).card^2 ≤ _ ∧
      (_ ↔ (sectionAt X 0).card^2 + (sectionAt X 1).card^2 < _)
    generalize (sectionAt X 0).card = l
    generalize (sectionAt X 1).card = r
    rw [add_sq]
    have hp : 0 < 2*l*r ↔ 0 < l ∧ 0 < r := by simp
    omega
  | succ j ih =>
    subst n
    obtain ⟨hu,u⟩ := ih rfl (section_range a (by decide : 0<2))
    obtain ⟨hv,v⟩ := ih rfl (section_range a (by decide : 1<2))
    rw [← add_assoc i j 1,profile,higher_active (by omega),u,v,pow_succ' 2 (j+1),energy_split]
    rw [pow_succ' 2 j, energy_split (2^j) X]
    rw [pow_succ' 2 j] at hu hv
    simp only [paritySection,sectionAt] at *
    omega

theorem tiny_mask {S : Finset ℕ} (a : X ⊆ range (2^n)) (b : Y ⊆ range (2^n))
    (hc : ∀ t ∈ range (2^n), corr (2^n) X t = corr (2^n) Y t) (h : S.card ≤ 1)
    (s : S ∈ profile n X) : S ∈ profile n Y := by
  rcases Nat.eq_zero_or_pos S.card with z|p
  · rw [card_eq_zero.mp z,empty_present b,← same_size a b hc,← empty_present a]
    rwa [← card_eq_zero.mp z]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card=1 by omega)
  have hi := mem_range.mp ((profile_closed n X).bound s (mem_singleton_self i))
  let j := n-1-i
  have g : i+j+1=n := by dsimp [j]; omega
  have en (r : ℕ) (v : r ≤ n) : energy (2^r) X = energy (2^r) Y :=
    energy_eq (by positivity) (pow_dvd_pow 2 v) a b hc
  rw [(digit_energy g b).2,← en (j+1) (by omega),← en j (by omega)]
  exact (digit_energy g a).2.mp s

theorem edge_split (a : X ⊆ range (2^n)) (b : Y ⊆ range (2^n))
    (hc : ∀ t ∈ range (2^n), corr (2^n) X t = corr (2^n) Y t)
    (w : d+e=n) (h : d ≤ 1) (t : tile n X d e) : tile n Y d e := by
  obtain ⟨S,p,r,q⟩ := (fixed_split a w).mp t
  have size : S.card ≤ 1 := by omega
  have sub := (profile_closed n X).bound p
  have f : range n \ (range n \ S) = S := by
    ext i
    have := @sub i
    simp only [mem_sdiff]
    tauto
  refine (fixed_split b w).mpr ⟨S,tiny_mask a b hc size p,r,?_⟩
  rw [ProfileDual.dual b sdiff_subset, f]
  rw [ProfileDual.dual a sdiff_subset, f] at q
  have eq := DyadicComplements.complement_corr (by positivity) a b (same_size a b hc) hc
  exact fun g => q (tiny_mask sdiff_subset sdiff_subset (fun i hi => (eq i hi).symm) size g)

theorem extent (a : X ⊆ range (2^n)) : inflate X ⊆ range (2^(n+1)) :=
  union_subset (expand_range a (by decide : 0<2)) (expand_range a (by decide : 1<2))

theorem double (X : Finset ℕ) : (inflate X).card = 2*X.card := by
  change (expand X 0 ∪ expand X 1).card = _
  rw [card_union_of_disjoint (sep_expand X X), card_expand, card_expand, two_mul]

theorem profile_inflate (n : ℕ) (X : Finset ℕ) :
    profile (n+1) (inflate X) = fork n (profile n X) (profile n X) := by
  change profile (n+1) (expand X 0 ∪ expand X 1) = _
  rw [profile,branch_zero,branch_one]

theorem keep_bad (h : ¬ can n (profile n X)) :
    ¬ can (n+1) (profile (n+1) (inflate X)) := by
  have f := profile_closed n X
  have drop {U} (a : U ∈ fork n (profile n X) (profile n X)) : U.erase n ∈ profile n X := by
    rcases fork_mem a with p | p | ⟨t,p,_,rfl⟩
    · exact f.down p (erase_subset ..)
    · exact f.down p (erase_subset ..)
    · rwa [erase_insert (f.omit p)]
  rw [profile_inflate]
  rintro ⟨S,a,b⟩
  apply h
  refine ⟨_,drop a,f.down (drop b) ?_⟩
  intro i hi
  obtain ⟨p,q⟩ := mem_sdiff.mp hi
  have u := mem_range.mp p
  have ne : i ≠ n := by omega
  exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_range.mpr (by omega),
    fun g => q (mem_erase.mpr ⟨ne,g⟩)⟩⟩

theorem keep_tile (a : X ⊆ range (2^n)) (h : d+e=n) (u : tile n X d e) :
    tile (n+1) (inflate X) (d+1) e := by
  obtain ⟨S,s,T,t,w,z,p⟩ := (tile_iff a h).mp u
  have f := profile_closed n X
  rw [tile_iff (extent a) (by omega),profile_inflate]
  exact ⟨_,fork_both n s s,_,fork_left n t,
    by rw [card_insert_of_notMem (f.omit s),w],z,
    disjoint_insert_left.mpr ⟨f.omit t,p⟩⟩

def broad (n : ℕ) (X : Finset ℕ) : Prop :=
  ∀ d e : ℕ, d+e=n → 2 ≤ d → 2 ≤ e → tile n X d e

theorem keep_broad (a : X ⊆ range (2^n)) (hn : 5 ≤ n) (u : broad n X) :
    broad (n+1) (inflate X) := by
  intro d e h hd he
  by_cases z : d=2
  · apply swap_tile (extent a) (show e+d=n+1 by omega)
    obtain ⟨i,rfl⟩ : ∃ i, e=i+1 := ⟨e-1,by omega⟩
    exact keep_tile a (by omega) (u _ _ (by omega) (by omega) hd)
  obtain ⟨i,rfl⟩ : ∃ i, d=i+1 := ⟨d-1,by omega⟩
  exact keep_tile a (by omega) (u _ _ (by omega) (by omega) he)

theorem base_broad : broad 5 DyadicSeed.X := by
  have a := DyadicSeed.seed.1
  have x : tile 5 DyadicSeed.X 2 3 := (tile_iff a rfl).mpr
    ⟨_,seed_masks.1,_,seed_masks.2.1,by decide,by decide,by decide⟩
  intro d e h u v
  rcases (show d=2 ∧ e=3 ∨ d=3 ∧ e=2 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact x
  · exact swap_tile a rfl x

theorem family (n : ℕ) (hn : 5 ≤ n) : ∃ X Y : Finset ℕ,
    X ⊆ range (2^n) ∧ Y ⊆ range (2^n) ∧ 2*X.card=2^n ∧ 2*Y.card=2^n ∧
    (∀ h ∈ range (2^n), corr (2^n) X h = corr (2^n) Y h) ∧
    (∀ i ∈ range (2^(n-2)), cnt (2^(n-2)) X i = cnt (2^(n-2)) Y i) ∧
    ¬ can n (profile n Y) ∧ broad n X := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨a,b,c,d,h,g⟩ := DyadicSeed.seed
    exact ⟨_,_,a,b,by rw [c]; decide,by rw [d]; decide,h,g,seed_masks.2.2,base_broad⟩
  | succ n hn ih =>
    obtain ⟨X,Y,a,b,u,v,c,q,f,g⟩ := ih
    refine ⟨_,_,extent a,extent b,?_,?_,?_,?_,keep_bad f,keep_broad a hn g⟩
    · rw [double,u,pow_succ']
    · rw [double,v,pow_succ']
    · rw [pow_succ']
      exact inflate_corr (by positivity) c
    · rw [show n+1-2=n-2+1 by omega,pow_succ']
      exact inflate_cnt (by positivity) q

theorem threshold {r : ℕ} (a : X ⊆ range (2^n)) (b : Y ⊆ range (2^n))
    (hc : ∀ t ∈ range (2^n), corr (2^n) X t = corr (2^n) Y t)
    (hq : ∀ t ∈ range (2^r), cnt (2^r) X t = cnt (2^r) Y t)
    (w : d+e=n) (x : tile n X d e) (y : ¬ tile n Y d e) :
    5 ≤ n ∧ r+2 ≤ n ∧ 2 ≤ d ∧ 2 ≤ e := by
  have u : 2 ≤ d := by
    by_contra! t
    exact y (edge_split a b hc w (by omega) x)
  have v : 2 ≤ e := by
    by_contra! t
    have p : e+d=n := by omega
    exact y (swap_tile b p (edge_split a b hc p (by omega) (swap_tile a w x)))
  refine ⟨?_,coarse_only a b hq (by omega) w x y,u,v⟩
  by_contra! h
  have hn : n=4 := by omega
  have hd : d=2 := by omega
  rw [hn,hd] at w x y
  rw [hn] at a b hc
  apply y
  rw [fixed_split b w,four_check b,← shared_trace a b hc,← four_check a,← fixed_split a w]
  exact x

/-- Agreement of circular difference counts and of one dyadic histogram. -/
def sameData (n r : ℕ) (X Y : Finset ℕ) : Prop :=
  X ⊆ range (2^n) ∧ Y ⊆ range (2^n) ∧
  (∀ h ∈ range (2^n), corr (2^n) X h = corr (2^n) Y h) ∧
  (∀ i ∈ range (2^r), cnt (2^r) X i = cnt (2^r) Y i)

def blank (n : ℕ) (Y : Finset ℕ) : Prop :=
  ∀ d e : ℕ, d+e=n → ¬ tile n Y d e

theorem spectrum (n r : ℕ) :
    (∀ X Y d e, sameData n r X Y → d+e=n → tile n X d e → ¬ tile n Y d e →
      5 ≤ n ∧ r+2 ≤ n ∧ 2 ≤ d ∧ 2 ≤ e) ∧
    (∀ Y, Y ⊆ range (2^n) → blank n Y → 2*Y.card ≤ 2^n) ∧
    (5 ≤ n → r+2 ≤ n → ∃ X Y, sameData n r X Y ∧
      2*X.card=2^n ∧ 2*Y.card=2^n ∧ blank n Y ∧ broad n X) := by
  refine ⟨fun _ _ _ _ h => threshold h.1 h.2.1 h.2.2.1 h.2.2.2,?_,?_⟩
  · intro Y a h
    apply bad_small a
    intro f
    obtain ⟨u,v,w,p⟩ := (can_iff a).mp f
    exact h _ _ w p
  · intro hn hr
    obtain ⟨X,Y,a,b,u,v,c,q,f,g⟩ := family n hn
    exact ⟨X,Y,⟨a,b,c,coarsen_cnt (by positivity) (pow_dvd_pow 2 (by omega)) q⟩,
      u,v,fun d e k x => f ((can_iff b).mpr ⟨d,e,k,x⟩),g⟩

end BinarySeparation

end HomometricHost

theorem Conjectures.PaperProblems.HomometricFactorizationSpectrum : (by
  classical
  exact ∀ n r : ℕ,
    let M := 2^n
    let I := Finset.range M
    let tile := fun (X : Finset ℕ) (d e : ℕ) =>
      ∃ A B : Finset ℕ, A ⊆ X ∧ B ⊆ X ∧ A.card = 2^d ∧ B.card = 2^e ∧
        ∀ t < M, ((A ×ˢ B).filter (fun z => (z.1 + z.2) % M = t)).card = 1
    let cor := fun (X : Finset ℕ) (h : ℕ) =>
      (X.filter fun x => (x+h) % M ∈ X).card
    let cnt := fun (X : Finset ℕ) (i : ℕ) =>
      (X.filter fun x => x % 2^r = i).card
    let same := fun X Y =>
      X ⊆ I ∧ Y ⊆ I ∧
      (∀ h ∈ I, cor X h = cor Y h) ∧
      (∀ i ∈ Finset.range (2^r), cnt X i = cnt Y i)
    let empty := fun Y => ∀ d e : ℕ, d+e=n → ¬ tile Y d e
    (∀ X Y d e, same X Y → d+e=n → tile X d e → ¬ tile Y d e →
      5 ≤ n ∧ r+2 ≤ n ∧ 2 ≤ d ∧ 2 ≤ e) ∧
    (∀ Y, Y ⊆ I → empty Y → 2*Y.card ≤ M) ∧
    (5 ≤ n → r+2 ≤ n → ∃ X Y, same X Y ∧
      2*X.card = M ∧ 2*Y.card = M ∧ empty Y ∧
      ∀ d e : ℕ, d+e=n → 2 ≤ d → 2 ≤ e → tile X d e)) :=
  HomometricHost.BinarySeparation.spectrum
