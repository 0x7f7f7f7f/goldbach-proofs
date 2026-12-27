import Mathlib

/-!
An extension criterion for almost disjoint families.

Application to Hrušák and Simon, Completely separable MAD families,
Open Problems in Topology II, Chapter 19, Problem 4. For conventions
see also The Formal Conjectures Authors, Chapter19.lean (2026,
Apache-2.0), google-deepmind/formal-conjectures revision
3bc39c3ca064f803f3c959ece04039846e6b3b33. The bound s ≤ b is an
additional hypothesis here. In that range no refinement premise is needed.

The splitting tree is inspired by Mildenberger, Raghavan and Steprāns,
Splitting families and complete separability, arXiv:1204.1810. The issue
here is to keep a prescribed almost disjoint family of unrestricted size.
We distinguish actual finite covers from covers modulo a finite set.
-/

open Set Filter Cardinal

namespace ADCompletion

abbrev Family := Set (Set ℕ)

def AD (A : Family) : Prop :=
  (∀ a ∈ A, a.Infinite) ∧ A.Pairwise fun a b => (a ∩ b).Finite

def Orth (A : Family) (x : Set ℕ) : Prop :=
  ∀ a ∈ A, (x ∩ a).Finite

def Covered (A : Family) (x : Set ℕ) : Prop :=
  ∃ F ⊆ A, F.Finite ∧ x ⊆ ⋃₀ F

def Small (A : Family) (x : Set ℕ) : Prop :=
  ∃ F ⊆ A, F.Finite ∧ (x \ ⋃₀ F).Finite

def Rest (A : Family) (x : Set ℕ) : Prop :=
  ∃ y ⊆ x, y.Infinite ∧ Orth A y

/-- The obstruction on regions of local maximality. -/
def Room (A : Family) : Prop :=
  ∀ x, ¬ Small A x → (∀ a ∈ A, ¬ a ⊆ x) → Rest A x

/-- A family with exact finite coverage or an actual included member. -/
def Saturated (A : Family) : Prop :=
  ∀ x : Set ℕ, (∃ a ∈ A, a ⊆ x) ∨ Covered A x

variable {A B D E : Family} {x y : Set ℕ}

theorem Small.sub (h : Small A x) (s : y ⊆ x) : Small A y := by
  obtain ⟨F,f,g,t⟩ := h
  exact ⟨F,f,g,t.subset (sdiff_subset_sdiff s Subset.rfl)⟩

theorem Small.enlarge (h : Small A x) (s : A ⊆ B) : Small B x := by
  obtain ⟨F,f,g,t⟩ := h
  exact ⟨F, f.trans s,g,t⟩

theorem Small.both (h : Small A x) (k : Small A y) : Small A (x ∪ y) := by
  obtain ⟨F,f,g,t⟩ := h
  obtain ⟨G,f',g',t'⟩ := k
  refine ⟨F ∪ G,union_subset f f',g.union g',(t.union t').subset ?_⟩
  rw [sUnion_union]
  grind

theorem Small.of_finite (h : x.Finite) : Small A x :=
  ⟨∅,empty_subset _,finite_empty,h.sdiff⟩

theorem Small.of_mem (a : x ∈ A) : Small A x :=
  ⟨{x},singleton_subset_iff.mpr a,finite_singleton _, by simp⟩

theorem Orth.take (h : Orth A x) (q : y ⊆ x) : Orth A y :=
  fun a ha => (h a ha).subset (inter_subset_inter_left _ q)

theorem Orth.finite_of_small (h : Orth A x) (t : Small A y) : (x ∩ y).Finite := by
  obtain ⟨F,f,g,r⟩ := t
  have e := g.biUnion (t := fun a => x ∩ a) fun a ha => h a (f ha)
  refine (r.union e).subset ?_
  rintro n ⟨hn,hy⟩
  by_cases p : n ∈ ⋃₀ F
  · obtain ⟨a,ha,t⟩ := mem_sUnion.mp p
    exact Or.inr (mem_iUnion₂.mpr ⟨a,ha,hn,t⟩)
  · exact Or.inl ⟨hy,p⟩

theorem AD.hits_finite (a : AD A) (h : Small A x) :
    {b ∈ A | (x ∩ b).Infinite}.Finite := by
  obtain ⟨F,f,g,r⟩ := h
  refine g.subset ?_
  rintro b ⟨hb,hi⟩
  by_contra bn
  have o : Orth F b := fun c hc => a.2 hb (f hc) (by rintro rfl; contradiction)
  rw [inter_comm] at hi
  exact hi (o.finite_of_small ⟨F,Subset.rfl,g,r⟩)

theorem Orth.negligible (h : Orth A x) (hi : x.Infinite) : ¬ Small A x := by
  intro t
  exact hi (by simpa using h.finite_of_small t)

theorem orth_trim (t : {a ∈ A | (x ∩ a).Infinite}.Finite) :
    ∃ F ⊆ A, F.Finite ∧ Orth A (x \ ⋃₀ F) := by
  refine ⟨{a ∈ A | (x ∩ a).Infinite},fun _ h => h.1,t,?_⟩
  intro b hb
  by_cases hi : (x ∩ b).Finite
  · exact hi.subset (by grind)
  · have a : b ∈ {a ∈ A | (x ∩ a).Infinite} := ⟨hb,hi⟩
    have h := subset_sUnion_of_mem a
    exact finite_empty.subset (by grind)

/-- A set of indices is small for eventual domination. -/
def Controlled {ι : Type} (s : Set ι) : Prop :=
  ∀ f : ι → ℕ → ℕ, ∃ g : ℕ → ℕ, ∀ a ∈ s, f a ≤ᶠ[atTop] g

section Bounds

variable {ι β : Type} {s t : Set ι}

theorem Controlled.sub (h : Controlled s) (q : t ⊆ s) : Controlled t := by
  intro f
  obtain ⟨g,hg⟩ := h f
  exact ⟨g,fun a ha => hg a (q ha)⟩

theorem Controlled.image (h : Controlled s) (f : ι → β) : Controlled (f '' s) := by
  intro z
  obtain ⟨g,hg⟩ := h (z ∘ f)
  exact ⟨g, by rintro _ ⟨a,ha,rfl⟩; exact hg a ha⟩

theorem Controlled.both (h : Controlled s) (k : Controlled t) : Controlled (s ∪ t) := by
  intro f
  obtain ⟨g,hg⟩ := h f
  obtain ⟨r,hr⟩ := k f
  refine ⟨fun n => max (g n) (r n),?_⟩
  rintro a (ha | ha)
  · exact (hg a ha).mono fun i hi => hi.trans (le_max_left _ _)
  · exact (hr a ha).mono fun i hi => hi.trans (le_max_right _ _)

theorem controlled_biUnion {v : ι → Set β} (h : Controlled s)
    (r : ∀ a ∈ s, (v a).Finite) : Controlled (⋃ a ∈ s, v a) := by
  classical
  intro f
  have ex (a : ι) (n : ℕ) : ∃ b : ℕ, ∀ z ∈ v a, a ∈ s → f z n ≤ b := by
    by_cases ha : a ∈ s
    · obtain ⟨b,hb⟩ := ((r a ha).image fun i => f i n).bddAbove
      exact ⟨b, fun z hz _ => hb (mem_image_of_mem _ hz)⟩
    · exact ⟨0,fun _ _ k => (ha k).elim⟩
  choose g hg using ex
  obtain ⟨b,hb⟩ := h g
  refine ⟨b,?_⟩
  intro z hz
  obtain ⟨a,ha,hy⟩ := mem_iUnion₂.mp hz
  exact (hb a ha).mono fun i hi => (hg a i z hy ha).trans hi

theorem controlled_nat : Controlled (univ : Set ℕ) := by
  intro f
  choose g hg using fun n : ℕ => ((finite_Iic n).image (fun i => f i n)).bddAbove
  exact ⟨g,fun a _ => (eventually_ge_atTop a).mono fun n hn =>
    hg n (mem_image_of_mem _ (show a ∈ Iic n from hn))⟩

theorem controlled_iUnion {v : ℕ → Set ι} (h : ∀ n, Controlled (v n)) :
    Controlled (⋃ n, v n) := by
  intro f
  choose g hg using fun n => h n f
  obtain ⟨b,hb⟩ := controlled_nat g
  refine ⟨b,?_⟩
  intro z hz
  obtain ⟨n,hn⟩ := mem_iUnion.mp hz
  exact (hg n z hn).trans (hb n (mem_univ _))

end Bounds

section Columns

theorem distinct_columns {W : ℕ → Family} (h : ∀ n, (W n).Infinite) :
    ∃ a : ℕ → Set ℕ, Function.Injective a ∧ ∀ n, a n ∈ W n := by
  classical
  have ex (n : ℕ) (v : ∀ j : ℕ, j < n → Set ℕ) :
      ∃ x ∈ W n, ∀ j, ∀ t : j < n, x ≠ v j t := by
    let f : Iio n → Set ℕ := fun j => v j j.property
    have hf : (range f).Finite := finite_range _
    by_contra! hb
    apply h n
    refine hf.subset ?_
    intro x hx
    obtain ⟨j,t,e⟩ := hb x hx
    exact ⟨⟨j,t⟩,e.symm⟩
  choose sel hs ht using ex
  let a := wellFounded_lt.fix (C := fun _ : ℕ => Set ℕ) sel
  have eq (n) : a n = sel n (fun j _ => a j) := wellFounded_lt.fix_eq sel n
  have ne (i j) (l : i < j) : a j ≠ a i := by
    rw [eq j]
    exact ht _ _ i l
  refine ⟨a,?_,fun n => (eq n).symm ▸ hs _ _⟩
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (ne _ _ l e.symm).elim
  · exact l
  · exact (ne _ _ l e).elim

/-- Delete bounded prefixes of each column. Every member of E then
misses all sufficiently late columns other than its own. -/
theorem clear_tails (h : Controlled E) (a : ℕ → Set ℕ)
    (q : ∀ e ∈ E, ∀ i, a i ≠ e → (a i ∩ e).Finite) :
    ∃ g : ℕ → ℕ, ∀ e ∈ E, ∀ᶠ i : ℕ in atTop,
      a i ≠ e → ∀ n ∈ a i, g i < n → n ∉ e := by
  classical
  have ex (e : Set ℕ) (i : ℕ) : ∃ r : ℕ, e ∈ E → a i ≠ e → ∀ n ∈ a i ∩ e, n ≤ r := by
    by_cases he : e ∈ E ∧ a i ≠ e
    · obtain ⟨r,hr⟩ := (q e he.1 i he.2).bddAbove
      exact ⟨r,fun _ _ _ ht => hr ht⟩
    · exact ⟨0,fun u v => (he ⟨u,v⟩).elim⟩
  choose f hf using ex
  obtain ⟨g,hg⟩ := h f
  refine ⟨g,fun e he => (hg e he).mono ?_⟩
  intro i hi ne n hn lt hn'
  exact (not_lt_of_ge ((hf e i he ne n ⟨hn,hn'⟩).trans hi)) lt

def Diagonal (X : ℕ → Set ℕ) (z : Set ℕ) : Prop :=
  z ⊆ X 0 ∧ z.Infinite ∧ ∀ n, (z \ X n).Finite

theorem diagonal_range {X : ℕ → Set ℕ} (anti : Antitone X)
    {v : ℕ → ℕ} (hv : ∀ n, v n ∈ X n) (hu : ∀ n, n < v n) :
    Diagonal X (range v) := by
  refine ⟨range_subset_iff.mpr fun n => anti (Nat.zero_le n) (hv n),
    infinite_of_forall_exists_gt fun n => ⟨_,mem_range_self n,hu n⟩, fun n => ?_⟩
  refine ((finite_Iio n).image v).subset ?_
  rintro _ ⟨⟨i,rfl⟩,t⟩
  exact mem_image_of_mem _ (show i ∈ Iio n from lt_of_not_ge fun h => t (anti h (hv i)))

theorem prefix_cut {v : ℕ → ℕ} {e : Set ℕ} (h : ∀ᶠ n in atTop, v n ∉ e) :
    (range v ∩ e).Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ((finite_Iio N).image v).subset ?_
  rintro _ ⟨⟨i,rfl⟩,t⟩
  exact mem_image_of_mem _ (show i ∈ Iio N from lt_of_not_ge fun h => hN i h t)

theorem last_hit {a : ℕ → Set ℕ} (h : Function.Injective a) (e : Set ℕ) :
    ∀ᶠ i in atTop, a i ≠ e := by
  by_cases p : ∃ j, a j = e
  · obtain ⟨j,rfl⟩ := p
    exact (eventually_gt_atTop j).mono fun _ hi => h.ne hi.ne'
  · exact .of_forall fun i hi => p ⟨i,hi⟩

end Columns

section Avoidance

variable {X : ℕ → Set ℕ}

/-- A positive sequence of requests always has an orthogonal
pseudointersection when the whole family is controlled. -/
theorem avoid_controlled (ad : AD E) (h : Controlled E)
    (anti : Antitone X) (pos : ∀ n, ¬ Small E (X n)) :
    ∃ z, Diagonal X z ∧ Orth E z := by
  classical
  by_cases every : ∀ n, {a ∈ E | (X n ∩ a).Infinite}.Infinite
  · obtain ⟨a,inj,ha⟩ := distinct_columns every
    obtain ⟨g,hg⟩ := clear_tails h a fun e he i ne => ad.2 (ha i).1 he ne
    choose v hv hu using fun n => (ha n).2.exists_gt (max n (g n))
    refine ⟨_,diagonal_range anti (fun n => (hv n).1) (fun n =>
      (le_max_left _ _).trans_lt (hu n)),?_⟩
    intro e he
    apply prefix_cut
    filter_upwards [last_hit inj e,hg e he] with i hi hk
    exact hk hi _ (hv i).2 ((le_max_right _ _).trans_lt (hu i))
  · push Not at every
    obtain ⟨n,hn⟩ := every
    obtain ⟨F,t,f,o⟩ := orth_trim hn
    have inf (i) : (X (max i n) \ ⋃₀ F).Infinite :=
      fun hfin => pos _ ⟨F,t,f,hfin⟩
    choose v hv hu using fun i => (inf i).exists_gt i
    have m : range v ⊆ X n \ ⋃₀ F :=
      range_subset_iff.mpr fun i => ⟨anti (le_max_right _ _) (hv i).1,(hv i).2⟩
    exact ⟨_,diagonal_range anti (v := v) (fun i => anti (le_max_left _ _) (hv i).1) hu,
      o.take m⟩

/-- Infinitely many prescribed columns in every request. The union of
trimmed columns still forces an infinite orthogonal witness by Room. -/
theorem avoid_columns (room : Room A)
    (ad : AD (A ∪ E)) (apart : Disjoint A E) (h : Controlled E)
    (anti : Antitone X) (first : ∀ a ∈ A, ¬ a ⊆ X 0)
    (every : ∀ n, {a ∈ A | (X n ∩ a).Infinite}.Infinite) :
    ∃ z, Diagonal X z ∧ Orth (A ∪ E) z := by
  classical
  obtain ⟨a,inj,ha⟩ := distinct_columns every
  obtain ⟨g,hg⟩ := clear_tails h a fun _ he i ne =>
    ad.2 (Or.inl (ha i).1) (Or.inr he) ne
  let C := fun i => X i ∩ a i ∩ Ioi (g i)
  let Y := ⋃ i, C i
  have start : Y ⊆ X 0 := iUnion_subset fun i n hn => anti (Nat.zero_le i) hn.1.1
  have ok : AD A :=
    ⟨fun _ hu => ad.1 _ (Or.inl hu),fun _ hu _ hv => ad.2 (Or.inl hu) (Or.inl hv)⟩
  have heavy : ¬ Small A Y := by
    intro small
    apply infinite_range_of_injective inj
    refine (ok.hits_finite small).subset ?_
    rintro _ ⟨i,rfl⟩
    refine ⟨(ha i).1,infinite_of_forall_exists_gt fun m => ?_⟩
    obtain ⟨k,hk,lt⟩ := (ha i).2.exists_gt (max m (g i))
    exact ⟨k,⟨mem_iUnion.mpr ⟨i,hk,(le_max_right _ _).trans_lt lt⟩,hk.2⟩,
      (le_max_left _ _).trans_lt lt⟩
  obtain ⟨z,zy,inf,o⟩ := room Y heavy fun b hb k => first _ hb (k.trans start)
  refine ⟨z,⟨zy.trans start,inf,fun n => ?_⟩,?_⟩
  · have cut := (finite_Iio n).biUnion (t := fun i => z ∩ a i) fun i _ => o _ (ha i).1
    refine cut.subset ?_
    rintro r ⟨hr,nt⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (zy hr)
    exact mem_iUnion₂.mpr ⟨i,lt_of_not_ge fun l => nt (anti l hi.1.1),hr,hi.1.2⟩
  · rintro e (he|he)
    · exact o _ he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hg e he)
    have cut := (finite_Iio N).biUnion (t := fun i => z ∩ a i) fun i _ => o _ (ha i).1
    refine cut.subset ?_
    rintro r ⟨hr,ht⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (zy hr)
    have ne : a i ≠ e := fun eq => disjoint_left.mp apart (ha i).1 (eq ▸ he)
    exact mem_iUnion₂.mpr ⟨i,lt_of_not_ge fun l => hN i l ne r hi.1.2 hi.2 ht,hr,hi.1.2⟩

theorem AD.restrict (d : AD D) (s : A ⊆ D) : AD A :=
  ⟨fun _ hu => d.1 _ (s hu),fun _ hu _ hv => d.2 (s hu) (s hv)⟩

/-- Diagonal avoidance of a fixed family together with a controlled set
of additional exceptions. The fixed family can have arbitrary size. -/
theorem avoid_joint (room : Room A) (ad : AD (A ∪ B)) (apart : Disjoint A B)
    (h : Controlled E) (sub : E ⊆ B)
    (anti : Antitone X) (first : ∀ a ∈ A, ¬ a ⊆ X 0)
    (pos : ∀ n, ¬ Small (A ∪ B) (X n)) :
    ∃ z, Diagonal X z ∧ Orth (A ∪ E) z := by
  classical
  by_cases every : ∀ n, {a ∈ A | (X n ∩ a).Infinite}.Infinite
  · exact avoid_columns room (ad.restrict (union_subset_union Subset.rfl sub))
      (apart.mono_right sub) h anti first every
  push Not at every
  obtain ⟨n,hn⟩ := every
  obtain ⟨F,t,f,o⟩ := orth_trim hn
  let Y := fun i => X (max i n) \ ⋃₀ F
  have sy : Antitone Y :=
    fun _ _ l => sdiff_subset_sdiff (anti (max_le_max_right _ l)) Subset.rfl
  have pos' (i) : ¬ Small E (Y i) := by
    intro s
    have cov : Small (A ∪ B) (⋃₀ F) :=
      ⟨F,t.trans subset_union_left,f,by simp⟩
    have bot := (s.enlarge (sub.trans subset_union_right)).both cov
    exact pos (max i n) (bot.sub (by unfold Y; grind))
  obtain ⟨z,⟨s,m,q⟩,p⟩ := avoid_controlled
    (ad.restrict (sub.trans subset_union_right)) h sy pos'
  have le (i) : Y i ⊆ X i := sdiff_subset.trans (anti (le_max_left i n))
  have start : Y 0 ⊆ X n \ ⋃₀ F := sdiff_subset_sdiff (anti (le_max_right 0 n)) Subset.rfl
  refine ⟨z,⟨s.trans (le 0),m,fun i =>
    (q i).subset (sdiff_subset_sdiff Subset.rfl (le i))⟩,?_⟩
  rintro e (he|he)
  · exact (o.take (s.trans start)) _ he
  · exact p _ he

end Avoidance

/-- Use both sides even when the splitter is finite or cofinite. -/
def side (s : Set ℕ) (b : Bool) := if b then s else sᶜ

theorem side_flip (s : Set ℕ) (b : Bool) : side s (!b) = (side s b)ᶜ := by
  cases b <;> simp [side]

theorem either_side {s : Set ℕ} (b : Bool) (h : Small D (x ∩ side s b))
    (k : Small D (x ∩ side s (!b))) : Small D x := by
  rw [side_flip] at k
  exact (h.both k).sub (by grind)

def SplitsLists {K : Type} (S : K → Set ℕ) : Prop :=
  ∀ W : ℕ → Set ℕ, (∀ n, (W n).Infinite) →
    ∃ i, ∀ n b, (W n ∩ side (S i) b).Infinite

section Decision

variable {K : Type} {S : K → Set ℕ}

theorem cut_positive (a : AD D) (split : SplitsLists S) (t : ¬ Small D x) :
    ∃ i, ∀ b, ¬ Small D (x ∩ side (S i) b) := by
  classical
  by_cases inf : {a ∈ D | (x ∩ a).Infinite}.Infinite
  · let v := inf.natEmbedding _
    obtain ⟨i,r⟩ := split (fun n => x ∩ (v n).val) (fun n => (v n).property.2)
    refine ⟨i,fun b sb => ?_⟩
    have inj : Function.Injective fun n => (v n).val := Subtype.val_injective.comp v.injective
    apply infinite_range_of_injective inj
    refine (a.hits_finite sb).subset ?_
    rintro _ ⟨n,rfl⟩
    exact ⟨(v n).property.1,(r n b).mono (by grind)⟩
  · obtain ⟨F,s,m,o⟩ := orth_trim (A := D) (x := x) (not_infinite.mp inf)
    obtain ⟨i,r⟩ := split (fun _ => x \ ⋃₀ F) fun _ h => t ⟨F,s,m,h⟩
    exact ⟨i,fun b h => r 0 b ((o.finite_of_small h).subset (by grind))⟩

structure Rule (D : Family) (S : K → Set ℕ) [LinearOrder K] where
  cut : Set ℕ → K
  good : ∀ x, ¬ Small D x → ∀ b, ¬ Small D (x ∩ side (S (cut x)) b)
  first : ∀ x, ¬ Small D x → ∀ j, (∀ b, ¬ Small D (x ∩ side (S j) b)) → cut x ≤ j

theorem has_rule [LinearOrder K] [WellFoundedLT K] [Nonempty K]
    (a : AD D) (split : SplitsLists S) : Nonempty (Rule D S) := by
  classical
  let P := fun x : Set ℕ => {i | ∀ b, ¬ Small D (x ∩ side (S i) b)}
  let v := fun x => if h : (P x).Nonempty then wellFounded_lt.min _ h else Classical.arbitrary K
  refine ⟨v,fun x hx => ?_,fun x hx j hj => ?_⟩
  · have e : (P x).Nonempty := cut_positive a split hx
    change v x ∈ P x
    simp only [v,dite_eq_left e]
    exact wellFounded_lt.min_mem _ _
  · have e : (P x).Nonempty := ⟨j,hj⟩
    simp only [v,dite_eq_left e]
    exact WellFoundedLT.min_le (show j ∈ P x from hj)

variable [LinearOrder K] (d : Rule D S)

def Rule.node (x : Set ℕ) (r : ℕ → Bool) : ℕ → Set ℕ
  | 0 => x
  | n + 1 =>
    let t := Rule.node x r n
    t ∩ side (S (d.cut t)) (r n)

theorem Rule.anti (r : ℕ → Bool) : Antitone (d.node x r) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [Rule.node]
  exact inter_subset_left

theorem Rule.pos (p : ¬ Small D x) (r : ℕ → Bool) (i : ℕ) :
    ¬ Small D (d.node x r i) := by
  induction i with
  | zero => exact p
  | succ i ih =>
    rw [Rule.node]
    exact d.good _ ih _

/-- A label records all decisions through the splitting coordinates. -/
structure Label (K : Type) [LinearOrder K] where
  dom : Set K
  down : IsLowerSet dom
  bit : K → Bool

def Label.extendsLabel (l u : Label K) : Prop :=
  u.dom ⊆ l.dom ∧ EqOn l.bit u.bit u.dom

def Label.clashes (l u : Label K) : Prop :=
  ∃ j ∈ l.dom, j ∈ u.dom ∧ l.bit j ≠ u.bit j

def Label.tracks (l : Label K) (S : K → Set ℕ) (z : Set ℕ) : Prop :=
  ∀ j ∈ l.dom, (z \ side (S j) (l.bit j)).Finite

theorem incompatible {l u : Label K} (h : l.clashes u) (e : l.tracks S x)
    (f : u.tracks S y) : (x ∩ y).Finite := by
  obtain ⟨j,i,k,c⟩ := h
  have flip : u.bit j = !(l.bit j) := by cases he : l.bit j <;> cases hf : u.bit j <;> simp_all
  have t := f j k
  rw [flip,side_flip] at t
  exact ((e j i).union t).subset (by grind)

def Rule.domain (x : Set ℕ) (r : ℕ → Bool) :=
  {j | ∃ n, j ≤ d.cut (d.node x r n)}

theorem Rule.make_label (p : ¬ Small D x) (r : ℕ → Bool) :
    ∃ l : Label K, l.dom = d.domain x r ∧
      (∀ j ∈ l.dom, ∃ n, Small D (d.node x r n \ side (S j) (l.bit j))) ∧
      ∀ n, l.bit (d.cut (d.node x r n)) = r n := by
  classical
  have ex (j : K) : ∃ b : Bool, j ∈ d.domain x r →
      ∃ n, Small D (d.node x r n \ side (S j) b) := by
    by_cases hj : j ∈ d.domain x r
    · obtain ⟨n,le⟩ := hj
      rcases le.eq_or_lt with he|lt
      · refine ⟨r n,fun _ => ⟨n+1,Small.of_finite ?_⟩⟩
        rw [he,Rule.node]
        exact finite_empty.subset (by grind)
      · have h : ¬∀ b, ¬ Small D (d.node x r n ∩ side (S j) b) :=
          fun all => lt.not_ge (d.first _ (d.pos p r n) _ all)
        push Not at h
        obtain ⟨b,h⟩ := h
        refine ⟨!b,fun _ => ⟨n,?_⟩⟩
        rw [side_flip,sdiff_compl]
        exact h
    · exact ⟨true,fun s => (hj s).elim⟩
  choose b h using ex
  have down : IsLowerSet (d.domain x r) := by
    rintro i j eq ⟨n,t⟩
    exact ⟨n,eq.trans t⟩
  refine ⟨⟨_,down,b⟩,rfl,h,?_⟩
  intro n
  let j := d.cut (d.node x r n)
  change b j = r n
  obtain ⟨m,t⟩ := h j ⟨n,le_rfl⟩
  by_contra ne
  have e : b j = !(r n) := by cases hb : b j <;> cases hr : r n <;> simp_all
  rw [e,side_flip,sdiff_compl] at t
  have a : d.node x r (n+1) ⊆ side (S j) (r n) := by
    rw [Rule.node]
    exact inter_subset_right
  exact d.pos p r (max m (n+1)) (t.sub (subset_inter
    (d.anti r (le_max_left _ _)) ((d.anti r (le_max_right _ _)).trans a)))

theorem Rule.path_unique {r s : ℕ → Bool} {l : Label K}
    (hr : ∀ i, l.bit (d.cut (d.node x r i)) = r i)
    (hs : ∀ i, l.bit (d.cut (d.node x s i)) = s i) :
    r = s := by
  have eq (i : ℕ) : d.node x r i = d.node x s i := by
    induction i with
    | zero => rfl
    | succ i h =>
      have t : r i = s i := by rw [← hr i,h,hs i]
      rw [Rule.node,Rule.node,h,t]
  funext i
  rw [← hr i,eq i,hs i]

abbrev Entry (K : Type) [LinearOrder K] := Set ℕ × Label K

def Separated (F : Set (Entry K)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a.2.extendsLabel b.2 → b.2.extendsLabel a.2 → a = b

theorem Rule.fresh (ord : ∀ j : K, Controlled (Iic j)) (p : ¬ Small D x)
    {F : Set (Entry K)} (lt : Cardinal.mk F < 𝔠) :
    ∃ (r : ℕ → Bool) (l : Label K), Controlled l.dom ∧
      (∀ a ∈ F, ¬ a.2.extendsLabel l) ∧
      ∀ j ∈ l.dom, ∃ n, Small D (d.node x r n \ side (S j) (l.bit j)) := by
  classical
  choose L e g bits using d.make_label p
  have branch : ∃ r, ∀ a ∈ F, ¬ a.2.extendsLabel (L r) := by
    by_contra! no
    choose a mem h using no
    let f : (ℕ → Bool) → F := fun r => ⟨a r,mem r⟩
    have mapped (r : ℕ → Bool) (i) :
        (a r).2.bit (d.cut (d.node x r i)) = r i := by
      have m : d.cut (d.node x r i) ∈ (L r).dom := by rw [e]; exact ⟨i,le_rfl⟩
      exact ((h r).2 m).trans (bits r i)
    have inj : Function.Injective f := by
      intro r s he
      have t : a r = a s := congrArg Subtype.val he
      exact d.path_unique (mapped r) (t.symm ▸ mapped s)
    have bound := Cardinal.mk_le_of_injective inj
    rw [mk_arrow,lift_id,lift_id,mk_bool,mk_nat,two_power_aleph0] at bound
    exact lt.not_ge bound
  obtain ⟨r,t⟩ := branch
  refine ⟨r,L r,?_,t,g r⟩
  rw [e]
  exact (controlled_iUnion (v := fun i => Iic (d.cut (d.node x r i)))
    fun i => ord _).sub fun j hj => mem_iUnion.mpr hj

end Decision

section Prefixes

variable {K : Type} [LinearOrder K] [WellFoundedLT K] {F : Set (Entry K)} {l : Label K}

def keys (F : Set (Entry K)) : Family := Prod.fst '' F

def prior (F : Set (Entry K)) (l : Label K) : Family :=
  keys {a ∈ F | ¬ a.2.clashes l}

omit [WellFoundedLT K] in
theorem prior_subset : prior F l ⊆ keys F :=
  image_mono fun _ h => h.1

theorem prior_controlled (sep : Separated F) (c : Controlled l.dom)
    (fresh : ∀ a ∈ F, ¬ a.2.extendsLabel l) : Controlled (prior F l) := by
  classical
  let W := fun j => {a ∈ F | a.2.dom = Iio j ∧ ¬ a.2.clashes l}
  have one (j) (u : j ∈ l.dom) : (W j).Subsingleton := by
    rintro a ⟨ha,ea,ca⟩ b ⟨hb,eb,cb⟩
    have eq (k) (hk : k ∈ Iio j) : a.2.bit k = b.2.bit k := by
      have v : k ∈ l.dom := l.down (le_of_lt hk) u
      have m : a.2.bit k = l.bit k :=
        Classical.byContradiction fun t => ca ⟨k,ea.symm ▸ hk,v,t⟩
      have n : b.2.bit k = l.bit k :=
        Classical.byContradiction fun t => cb ⟨k,eb.symm ▸ hk,v,t⟩
      exact m.trans n.symm
    apply sep a ha b hb
    · exact ⟨(eb.trans ea.symm).subset,fun {i} hi => eq i (eb ▸ hi)⟩
    · exact ⟨(ea.trans eb.symm).subset,fun {i} hi => (eq i (ea ▸ hi)).symm⟩
  refine ((controlled_biUnion (v := W) c fun j h => (one j h).finite).image Prod.fst).sub
    (image_mono ?_)
  rintro a ⟨ha,nc⟩
  have diff : (l.dom \ a.2.dom).Nonempty := by
    by_contra! h
    apply fresh a ha
    have le : l.dom ⊆ a.2.dom := sdiff_eq_empty.mp h
    exact ⟨le,fun {j} hj => Classical.byContradiction fun ne => nc ⟨j,le hj,hj,ne⟩⟩
  let j := wellFounded_lt.min _ diff
  have u : j ∈ l.dom \ a.2.dom := wellFounded_lt.min_mem _ diff
  refine mem_iUnion₂.mpr ⟨j,u.1,ha,?_,nc⟩
  ext i
  constructor
  · exact fun hi => lt_of_not_ge fun ge => u.2 (a.2.down ge hi)
  · intro lt
    by_contra n
    exact (not_le.mpr lt) (WellFoundedLT.min_le
      (show i ∈ l.dom \ a.2.dom from ⟨l.down (le_of_lt lt) u.1,n⟩))

end Prefixes

section Marked

variable {K : Type} [LinearOrder K] {S : K → Set ℕ} {l : Label K}

/-- Collect finite exceptions witnessing the forced sides of a branch. -/
theorem collect_forced {X : ℕ → Set ℕ} (hc : Controlled l.dom)
    (h : ∀ j ∈ l.dom, ∃ n, Small (A ∪ B) (X n \ side (S j) (l.bit j))) :
    ∃ E ⊆ B, Controlled E ∧
      ∀ z, Diagonal X z → Orth (A ∪ E) z → l.tracks S z := by
  classical
  unfold Small at h
  choose! n F sub fin tail using h
  let E := (⋃ j ∈ l.dom, F j) ∩ B
  have c : Controlled E := (controlled_biUnion hc fin).sub inter_subset_left
  refine ⟨E,inter_subset_right,c,?_⟩
  intro z d o j hj
  have f : F j ⊆ A ∪ E := by
    intro b hb
    rcases sub j hj hb with u|u
    · exact Or.inl u
    · exact Or.inr ⟨mem_iUnion₂.mpr ⟨j,hj,hb⟩,u⟩
  have m : Small (A ∪ E) (X (n j) \ side (S j) (l.bit j)) :=
    ⟨F j,f,fin j hj,tail j hj⟩
  exact ((d.2.2 (n j)).union (o.finite_of_small m)).subset (by grind)

/-- The geometric invariants are hereditary in the set of marked members. -/
structure State (A : Family) (S : K → Set ℕ) (F : Set (Entry K)) : Prop where
  ad : AD (A ∪ keys F)
  apart : Disjoint A (keys F)
  unique : Separated F
  signs : ∀ a ∈ F, a.2.tracks S a.1

variable {F : Set (Entry K)}

theorem State.more (h : State A S F) (inf : x.Infinite) (o : Orth (A ∪ keys F) x)
    (fresh : ∀ a ∈ F, ¬ a.2.extendsLabel l) (tracks : l.tracks S x) :
    State A S (insert (x,l) F) := by
  have e : keys (insert (x,l) F) = insert x (keys F) := image_insert_eq
  have t : A ∪ keys (insert (x,l) F) = insert x (A ∪ keys F) := by rw [e,union_insert]
  have hx : x ∉ A := fun hx => inf (by simpa using o x (Or.inl hx))
  constructor
  · rw [t]
    constructor
    · rintro _ (rfl | hh)
      · exact inf
      · exact h.ad.1 _ hh
    · rintro u (rfl | hu) v (rfl | hv) ne
      · exact (ne rfl).elim
      · exact o _ hv
      · rw [inter_comm]; exact o _ hu
      · exact h.ad.2 hu hv ne
  · rw [e, disjoint_insert_right]
    exact ⟨hx,h.apart⟩
  · rintro a (rfl|ha) b (rfl|hb) u v
    · rfl
    · exact (fresh _ hb v).elim
    · exact (fresh _ ha u).elim
    · exact h.unique _ ha _ hb u v
  · rintro a (rfl | ha)
    · exact tracks
    · exact h.signs _ ha

variable [WellFoundedLT K] [Nonempty K]

theorem State.adjoin (h : State A S F) (room : Room A)
    (split : SplitsLists S) (ord : ∀ j : K, Controlled (Iic j))
    (lt : Cardinal.mk F < 𝔠) (p : ¬ Small (A ∪ keys F) x) (none : ∀ a ∈ A, ¬ a ⊆ x) :
    ∃ a : Entry K, State A S (insert a F) ∧ a.1 ⊆ x := by
  obtain ⟨d⟩ := has_rule h.ad split
  obtain ⟨r,l,c,fresh,forcing⟩ := d.fresh ord p lt
  obtain ⟨E,s,g,track⟩ := collect_forced c forcing
  have k := g.both (prior_controlled h.unique c fresh)
  obtain ⟨z,t,o⟩ := avoid_joint room h.ad h.apart k (union_subset s prior_subset)
    (d.anti r) none (d.pos p r)
  have w : l.tracks S z := track z t fun a ha => o a (by grind)
  have orth : Orth (A ∪ keys F) z := by
    rintro a (ha | ⟨a,ha,rfl⟩)
    · exact o _ (Or.inl ha)
    by_cases hc : a.2.clashes l
    · rw [inter_comm]
      exact incompatible hc (h.signs _ ha) w
    · exact o _ (Or.inr (Or.inr ⟨a,⟨ha,hc⟩,rfl⟩))
  exact ⟨(z,l),h.more t.2.1 orth fresh w,t.1⟩

end Marked

section Recursion

variable {K : Type} [LinearOrder K] {S : K → Set ℕ}
    {F : Set (Entry K)} {u : Entry K}

theorem State.limit (ad : AD A)
    (pair : ∀ a ∈ F, ∀ b ∈ F, ∃ G, a ∈ G ∧ b ∈ G ∧ State A S G) :
    State A S F := by
  constructor
  · constructor
    · rintro x (hx|⟨a,ha,rfl⟩)
      · exact ad.1 _ hx
      obtain ⟨_,g,_,d⟩ := pair a ha a ha
      exact d.ad.1 _ (Or.inr ⟨a,g,rfl⟩)
    · rintro x (hx|⟨a,ha,rfl⟩) y (hy|⟨b,hb,rfl⟩) ne
      · exact ad.2 hx hy ne
      · obtain ⟨_,g,_,d⟩ := pair b hb b hb
        exact d.ad.2 (Or.inl hx) (Or.inr ⟨b,g,rfl⟩) ne
      · obtain ⟨_,g,_,d⟩ := pair a ha a ha
        exact d.ad.2 (Or.inr ⟨a,g,rfl⟩) (Or.inl hy) ne
      · obtain ⟨_,g,t,d⟩ := pair a ha b hb
        exact d.ad.2 (Or.inr ⟨a,g,rfl⟩) (Or.inr ⟨b,t,rfl⟩) ne
  · apply disjoint_left.mpr
    rintro x hx ⟨a,ha,rfl⟩
    obtain ⟨_,g,_,d⟩ := pair a ha a ha
    exact disjoint_left.mp d.apart hx ⟨a,g,rfl⟩
  · intro a ha b hb
    obtain ⟨_,g,t,d⟩ := pair a ha b hb
    exact d.unique a g b t
  · intro a ha
    obtain ⟨_,g,_,d⟩ := pair a ha a ha
    exact d.signs _ g

variable {J : Type} [LinearOrder J]

def before (u : Entry K) (f : J → Entry K) (i : J) :=
  insert u (f '' Iio i)

theorem fromEarlier {f : J → Entry K} {t : Set J} (start : State A S {u})
    (past : ∀ j ∈ t, State A S (insert (f j) (before u f j))) :
    State A S (insert u (f '' t)) := by
  have ad := start.ad.restrict (show A ⊆ A ∪ keys {u} from subset_union_left)
  refine State.limit ad ?_
  rintro a (rfl|⟨i,hi,rfl⟩) b (rfl|⟨j,hj,rfl⟩)
  · exact ⟨_,mem_singleton _,mem_singleton _,start⟩
  · exact ⟨_,Or.inr (mem_insert _ _),mem_insert _ _,past j hj⟩
  · exact ⟨_,mem_insert _ _,Or.inr (mem_insert _ _),past i hi⟩
  rcases lt_trichotomy i j with l|rfl|l
  · exact ⟨_,Or.inr (Or.inr ⟨i,l,rfl⟩),mem_insert _ _,past j hj⟩
  · exact ⟨_,mem_insert _ _,mem_insert _ _,past i hi⟩
  · exact ⟨_,mem_insert _ _,Or.inr (Or.inr ⟨j,l,rfl⟩),past i hi⟩

def Satisfied (A : Family) (x : Set ℕ) : Prop :=
  Small A x ∨ ∃ a ∈ A, a ⊆ x

theorem Satisfied.enlarge (h : Satisfied A x) (s : A ⊆ B) : Satisfied B x := by
  rcases h with h|⟨a,ha,t⟩
  · exact Or.inl (h.enlarge s)
  · exact Or.inr ⟨a,s ha,t⟩

variable [WellFoundedLT K] [Nonempty K]

theorem State.answer (h : State A S F) (room : Room A) (hu : u ∈ F)
    (split : SplitsLists S) (ord : ∀ j : K, Controlled (Iic j))
    (lt : Cardinal.mk F < 𝔠) (x : Set ℕ) :
    ∃ a, State A S (insert a F) ∧ Satisfied (A ∪ keys (insert a F)) x := by
  classical
  by_cases sat : Satisfied (A ∪ keys F) x
  · exact ⟨u, by rw [insert_eq_of_mem hu]; exact ⟨h,sat⟩⟩
  obtain ⟨a,t,k⟩ := h.adjoin room split ord lt
    (fun small => sat (Or.inl small))
    (fun b hb le => sat (Or.inr ⟨b,Or.inl hb,le⟩))
  exact ⟨a,t,Or.inr ⟨_,Or.inr ⟨a,mem_insert _ _,rfl⟩,k⟩⟩

variable [WellFoundedLT J]

theorem realize (start : State A S {u}) (room : Room A) (split : SplitsLists S)
    (ord : ∀ j : K, Controlled (Iic j))
    (size : ∀ i : J, Cardinal.mk (Iio i) < 𝔠)
    (Y : J → Set ℕ) :
    ∃ F, u ∈ F ∧ State A S F ∧ ∀ i, Satisfied (A ∪ keys F) (Y i) := by
  classical
  let : Nonempty (Entry K) := ⟨u⟩
  let P := fun i (F : Set (Entry K)) a =>
    State A S (insert a F) ∧ Satisfied (A ∪ keys (insert a F)) (Y i)
  let step := fun (i : J) (v : ∀ j, j < i → Entry K) =>
    Classical.epsilon (P i (insert u (range fun j : Iio i => v j j.property)))
  let f := wellFounded_lt.fix (C := fun _ : J => Entry K) step
  have ok (i : J) : P i (before u f i) (f i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have h : State A S (before u f i) :=
        fromEarlier (t := Iio i) start fun j hj => (ih j hj).1
      have lt : Cardinal.mk (before u f i) < 𝔠 := mk_insert_le.trans_lt
        (add_lt_of_lt aleph0_lt_continuum.le (mk_image_le.trans_lt (size i))
          (one_lt_aleph0.trans aleph0_lt_continuum))
      have e : f i = Classical.epsilon (P i (before u f i)) := by
        rw [show f i = step i (fun j _ => f j) from wellFounded_lt.fix_eq step i]
        simp only [step,before,image_eq_range]
      exact e.symm ▸ Classical.epsilon_spec (h.answer room (mem_insert _ _) split ord lt (Y i))
  refine ⟨_,mem_insert _ _,fromEarlier (t := univ) start (fun j _ => (ok j).1),fun i => ?_⟩
  apply (ok i).2.enlarge
  apply union_subset_union Subset.rfl
  apply image_mono
  rintro a (rfl | rfl | ⟨j,_,rfl⟩)
  · exact Or.inr ⟨i,mem_univ _,rfl⟩
  · exact mem_insert _ _
  · exact Or.inr ⟨j,mem_univ _,rfl⟩

end Recursion

def Complete (A : Family) : Prop := ∀ n : ℕ, ∃ a ∈ A, n ∈ a

def CanCover (A : Family) : Prop := Complete A ∨ ∃ z, z.Infinite ∧ Orth A z

theorem Covered.small (c : Covered A x) : Small A x := by
  obtain ⟨F,q,k,h⟩ := c
  exact ⟨F,q,k,by rw [sdiff_eq_empty.mpr h]; exact finite_empty⟩

theorem Small.cover (c : Complete A) (k : Small A x) : Covered A x := by
  choose f hf t using c
  obtain ⟨F,q,g,h⟩ := k
  refine ⟨F ∪ f '' (x \ ⋃₀ F),union_subset q (image_subset_iff.mpr fun n _ => hf n),
    g.union (h.image _),?_⟩
  intro n hn
  rw [sUnion_union]
  by_cases u : n ∈ ⋃₀ F
  · exact Or.inl u
  · exact Or.inr (mem_sUnion.mpr ⟨f n,⟨n,⟨hn,u⟩,rfl⟩,t n⟩)

theorem Saturated.complete (h : Saturated A) (d : AD A) : Complete A := by
  intro n
  rcases h {n} with ⟨a,u,s⟩|⟨F,q,_,t⟩
  · by_cases ne : a.Nonempty
    · obtain ⟨m,hm⟩ := ne
      exact ⟨a,u,mem_singleton_iff.mp (s hm) ▸ hm⟩
    · exact (ne (d.1 a u).nonempty).elim
  · obtain ⟨b,g,k⟩ := mem_sUnion.mp (t (mem_singleton n))
    exact ⟨b,q g,k⟩

theorem Saturated.maximal (h : Saturated A) (a : AD A) (hi : x.Infinite) :
    ∃ b ∈ A, (b ∩ x).Infinite := by
  rcases h x with ⟨b,hb,s⟩|c
  · exact ⟨b,hb,(a.1 b hb).mono (subset_inter Subset.rfl s)⟩
  by_contra! n
  have o : Orth A x := by intro b hb; rw [inter_comm]; exact n b hb
  exact o.negligible hi c.small

theorem extract_new (a : AD B) (sub : A ⊆ B) (hb : y ∈ B) (hn : y ∉ A)
    (inf : (x ∩ y).Infinite) : Rest A x := by
  refine ⟨x ∩ y,inter_subset_left,inf,?_⟩
  intro z hz
  exact (a.2 hb (sub hz) (fun e => hn (e ▸ hz))).subset (by grind)

theorem necessary (sub : A ⊆ B) (d : AD B) (k : Saturated B) :
    Room A ∧ CanCover A := by
  constructor
  · intro x p t
    rcases k x with ⟨y,m,q⟩|⟨F,s,h,r⟩
    · exact extract_new d sub m (fun v => t _ v q)
        ((d.1 _ m).mono (subset_inter q Subset.rfl))
    have ex : ∃ y ∈ F, y ∉ A ∧ (x ∩ y).Infinite := by
      by_contra! u
      apply p
      have hit := (h.sdiff (t := A)).biUnion (t := fun y => x ∩ y) fun y hy =>
        u y hy.1 hy.2
      refine ⟨F ∩ A,inter_subset_right,h.inter_of_left _,hit.subset ?_⟩
      rintro n ⟨hn,a⟩
      obtain ⟨b,hb,m⟩ := mem_sUnion.mp (r hn)
      exact mem_iUnion₂.mpr ⟨b,⟨hb,fun v => a (mem_sUnion.mpr ⟨b,⟨hb,v⟩,m⟩)⟩,hn,m⟩
    obtain ⟨y,v,t,inf⟩ := ex
    exact extract_new d sub (s v) t inf
  · by_cases complete : Complete A
    · exact Or.inl complete
    unfold Complete at complete
    push Not at complete
    obtain ⟨n,hn⟩ := complete
    obtain ⟨y,v,h⟩ := k.complete d n
    exact Or.inr ⟨y,d.1 _ v,fun z hz => d.2 v (sub hz) (by rintro rfl; exact hn _ hz h)⟩

theorem initial_entry {K : Type} [LinearOrder K] (S : K → Set ℕ)
    (a : AD A) (e : ∃ z, z.Infinite ∧ Orth A z) :
    ∃ u, State A S {u} ∧ Complete (A ∪ keys {u}) := by
  classical
  obtain ⟨z,inf,o⟩ := e
  let w := z ∪ (⋃₀ A)ᶜ
  have i : w.Infinite := inf.mono subset_union_left
  have f : Orth A w := by
    intro b hb
    have sb : b ⊆ ⋃₀ A := subset_sUnion_of_mem hb
    exact (o b hb).subset (by unfold w; grind)
  let l : Label K := ⟨∅,by intro _ _ _ h; exact h.elim,fun _ => false⟩
  have start : State A S ∅ := by
    refine ⟨by simpa [keys] using a, by simp [keys],?_,?_⟩
    · exact fun _ h => h.elim
    · exact fun _ h => h.elim
  have init := start.more (l := l) i (by simpa [keys] using f) (fun _ h => h.elim)
    (fun _ h => h.elim)
  refine ⟨(w,l),by simpa using init,?_⟩
  intro n
  by_cases h : n ∈ ⋃₀ A
  · obtain ⟨b,hb,hn⟩ := mem_sUnion.mp h
    exact ⟨b,Or.inl hb,hn⟩
  · exact ⟨w,Or.inr ⟨(w,l),mem_singleton _,rfl⟩,Or.inr h⟩

theorem complete_of_lists {K : Type} [LinearOrder K] [WellFoundedLT K] [Nonempty K]
    {S : K → Set ℕ} (split : SplitsLists S) (ord : ∀ j : K, Controlled (Iic j))
    (a : AD A) (t : Room A) (h : CanCover A) :
    ∃ B, A ⊆ B ∧ AD B ∧ Saturated B := by
  classical
  by_cases e : ∃ z, z.Infinite ∧ Orth A z
  · obtain ⟨u,start,cov⟩ := initial_entry S a e
    let J := (Cardinal.continuum.{0}).ord.ToType
    have card : Cardinal.mk J = 𝔠 := mk_ord_toType _
    have tset : Cardinal.mk (Set ℕ) = 𝔠 := by rw [mk_set,mk_nat,two_power_aleph0]
    let Y := Classical.choice (Cardinal.eq.mp (card.trans tset.symm))
    obtain ⟨lo,wf,eq⟩ := Cardinal.exists_ord_eq_type_lt J
    obtain ⟨F,hu,v,rest⟩ := realize start t split ord
      (fun j => (Cardinal.mk_Iio_lt j eq).trans_eq card) Y
    have full : Complete (A ∪ keys F) := by
      intro n
      obtain ⟨b,hb,m⟩ := cov n
      exact ⟨b,union_subset_union Subset.rfl
        (image_mono (singleton_subset_iff.mpr hu)) hb,m⟩
    refine ⟨_,subset_union_left,v.ad,?_⟩
    intro x
    obtain ⟨j,rfl⟩ := Y.surjective x
    exact ((rest j).imp_left (Small.cover full)).symm
  · have c := h.resolve_right e
    refine ⟨A,Subset.rfl,a,fun x => ?_⟩
    by_cases k : Small A x
    · exact Or.inr (k.cover c)
    left
    by_contra! none
    obtain ⟨y,_,inf,o⟩ := t x k none
    exact e ⟨y,inf,o⟩

section Blocks

abbrev Functions := Set (ℕ → ℕ)

def UnboundedFamily (U : Functions) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ U, ¬ f ≤ᶠ[atTop] g

def Splitting (T : Family) : Prop :=
  ∀ x : Set ℕ, x.Infinite → ∃ t ∈ T, (x ∩ t).Infinite ∧ (x \ t).Infinite

def rise (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => max (rise f n + 1) (f (n+1))

theorem rise_ge (f : ℕ → ℕ) (n : ℕ) : f n ≤ rise f n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [rise]; exact le_max_right _ _

theorem rise_growth (f : ℕ → ℕ) : StrictMono (rise f) :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_of_succ_le (le_max_left _ _)

/-- A bounding function for all sequences which eventually have short steps. -/
theorem jump_bound (g : ℕ → ℕ) (mono : StrictMono g) (ex : ∀ i, i < g i) :
    ∃ h : ℕ → ℕ, ∀ f : ℕ → ℕ, (∀ᶠ i in atTop, f (i+1) ≤ g (f i)) → f ≤ᶠ[atTop] h := by
  let b := fun n => (g^[n]) 0
  have succ (n) : b (n+1) = g (b n) := Function.iterate_succ_apply' g _ _
  have step : Monotone b := monotone_nat_of_le_succ fun n => by
    rw [succ]; exact mono.id_le _
  refine ⟨fun i => b (i+i),?_⟩
  intro f ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  have inc : StrictMono b := strictMono_nat_of_lt_succ fun n => by rw [succ]; exact ex _
  have bnd (k) : f (N+k) ≤ b (f N+k) := by
    induction k with
    | zero => simpa using inc.id_le (f N)
    | succ k ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, succ]
      exact (hN _ (Nat.le_add_right _ _)).trans (mono.monotone ih)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (f N)] with i hi hi'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact (bnd k).trans (step (by omega))

def band (f : ℕ → ℕ) (n : ℕ) := Ico (rise f n) (rise f (n+1))

def blocks (f : ℕ → ℕ) (t : Set ℕ) : Set ℕ := ⋃ n ∈ t, band f n

theorem band_side (f : ℕ → ℕ) (t : Set ℕ) (b : Bool) {n : ℕ} (h : n ∈ side t b) :
    band f n ⊆ side (blocks f t) b := by
  intro x hx
  cases b with
  | true => exact mem_iUnion₂.mpr ⟨n,h,hx⟩
  | false =>
    intro q
    obtain ⟨m,hm,e⟩ := mem_iUnion₂.mp q
    rcases lt_trichotomy m n with l|rfl|l
    · exact (not_le_of_gt e.2) (((rise_growth f).monotone l).trans hx.1)
    · exact h hm
    · exact (not_le_of_gt hx.2) (((rise_growth f).monotone l).trans e.1)

def useful (Y : ℕ → Set ℕ) (f : ℕ → ℕ) :=
  {n | ∀ i ≤ n, ∃ k ∈ Y i, k ∈ band f n}

theorem many_bands {U : Functions} (u : UnboundedFamily U)
    (Y : ℕ → Set ℕ) (inf : ∀ n, (Y n).Infinite) :
    ∃ f ∈ U, (useful Y f).Infinite := by
  choose y hy lt using fun n k => (inf n).exists_gt k
  choose b hb using fun k => ((finite_Iic k).image fun n => y n k).bddAbove
  let g := rise (fun n => b n + n + 1)
  have more (n) : b n + n + 1 ≤ g n := rise_ge (fun i => b i + i + 1) n
  obtain ⟨h,high⟩ := jump_bound g (rise_growth _) (fun n => by have := more n; omega)
  obtain ⟨f,hf,out⟩ := u h
  refine ⟨f,hf,?_⟩
  by_contra fin
  obtain ⟨N,bnd⟩ := (not_infinite.mp fin).bddAbove
  apply out
  have t : ∀ᶠ n in atTop, rise f (n+1) ≤ g (rise f n) := by
    filter_upwards [eventually_gt_atTop N] with n hn
    by_contra! h
    apply hn.not_ge
    apply bnd
    intro i hi
    have j : i ∈ Iic (rise f n) := hi.trans ((rise_growth f).id_le n)
    have le : y i (rise f n) ≤ b (rise f n) :=
      hb _ (mem_image_of_mem _ j)
    exact ⟨_,hy i _,(lt i _).le,lt_of_le_of_lt
      (le.trans ((Nat.le_add_right _ _).trans ((Nat.le_succ _).trans (more _)))) h⟩
  exact (high (rise f) t).mono fun n hn => (rise_ge f n).trans hn

theorem block_splits {U : Functions} {T : Family} (u : UnboundedFamily U)
    (s : Splitting T) : SplitsLists (fun j : U × T => blocks j.1 j.2) := by
  intro Y inf
  obtain ⟨f,hf,h⟩ := many_bands u Y inf
  obtain ⟨t,ht,p,q⟩ := s _ h
  refine ⟨(⟨f,hf⟩,⟨t,ht⟩),?_⟩
  intro i b
  have m : (useful Y f ∩ side t b).Infinite := by cases b; exact q; exact p
  refine infinite_of_forall_exists_gt fun k => ?_
  obtain ⟨n,⟨hn,j⟩,h⟩ := m.exists_gt (max i k)
  obtain ⟨x,hx,z⟩ := hn i ((le_max_left _ _).trans h.le)
  exact ⟨x,⟨hx,band_side f t b j z⟩,((le_max_right _ _).trans_lt h).trans_le
    (((rise_growth f).id_le n).trans z.1)⟩

theorem minimal_unbounded : ∃ U : Functions, UnboundedFamily U ∧
    ∀ V : Functions, UnboundedFamily V → Cardinal.mk U ≤ Cardinal.mk V := by
  let sizes : Set Cardinal.{0} := {c | ∃ U : Functions, UnboundedFamily U ∧ Cardinal.mk U = c}
  have h : sizes.Nonempty := by
    refine ⟨_,univ,?_,rfl⟩
    intro g
    refine ⟨fun n => g n + 1,mem_univ _,?_⟩
    intro t
    obtain ⟨i,m⟩ := t.exists
    exact (Nat.lt_succ_self _).not_ge m
  obtain ⟨U,u,e⟩ := show ∃ U : Functions, UnboundedFamily U ∧
      Cardinal.mk U = wellFounded_lt.min sizes h from wellFounded_lt.min_mem sizes h
  refine ⟨U,u,fun V v => ?_⟩
  rw [e]
  exact WellFoundedLT.min_le (show Cardinal.mk V ∈ sizes from ⟨V,v,rfl⟩)

theorem infinite_unbounded {U : Functions} (u : UnboundedFamily U) :
    ℵ₀ ≤ Cardinal.mk U := by
  by_contra! l
  have f := lt_aleph0_iff_set_finite.mp l
  choose g hg using fun n : ℕ => (f.image (fun i => i n)).bddAbove
  obtain ⟨z,m,q⟩ := u g
  exact q (.of_forall fun n => hg n (mem_image_of_mem _ m))

theorem control_below {K : Type} {U : Functions}
    (minim : ∀ V : Functions, UnboundedFamily V → Cardinal.mk U ≤ Cardinal.mk V)
    {t : Set K} (lt : Cardinal.mk t < Cardinal.mk U) : Controlled t := by
  classical
  intro f
  by_contra! bad
  have u : UnboundedFamily (f '' t) := by
    intro g
    obtain ⟨i,m,r⟩ := bad g
    exact ⟨f i,mem_image_of_mem _ m,r⟩
  exact lt.not_ge ((minim _ u).trans mk_image_le)

def SmallSplitting : Prop :=
  ∃ T, Splitting T ∧ ∀ U : Functions, UnboundedFamily U → Cardinal.mk T ≤ Cardinal.mk U

theorem controlled_segments {K : Type} [LinearOrder K] [WellFoundedLT K]
    {U : Functions} (big : ℵ₀ ≤ Cardinal.mk U)
    (m : ∀ V : Functions, UnboundedFamily V → Cardinal.mk U ≤ Cardinal.mk V)
    (size : Cardinal.mk K ≤ Cardinal.mk U)
    (e : (Cardinal.mk K).ord = Ordinal.type (fun x y : K => x < y)) (j : K) :
    Controlled (Iic j) := by
  apply control_below m
  rw [← insert_Iio]
  exact mk_insert_le.trans_lt (add_lt_of_lt big ((mk_Iio_lt j e).trans_le size)
    (one_lt_aleph0.trans_le big))

theorem sufficient (small : SmallSplitting) (a : AD A) (room : Room A) (h : CanCover A) :
    ∃ B, A ⊆ B ∧ AD B ∧ Saturated B := by
  classical
  obtain ⟨T,s,b⟩ := small
  obtain ⟨U,u,m⟩ := minimal_unbounded
  obtain ⟨f,hf,_⟩ := u (fun _ => 0)
  obtain ⟨t,ht,_⟩ := s univ infinite_univ
  have big := infinite_unbounded u
  have n : Nonempty (U × T) := ⟨⟨f,hf⟩,⟨t,ht⟩⟩
  have size : Cardinal.mk (U × T) ≤ Cardinal.mk U := by
    rw [mk_prod,lift_id,lift_id]
    exact mul_le_of_le big le_rfl (b U u)
  obtain ⟨lo,wf,e⟩ := Cardinal.exists_ord_eq_type_lt (U × T)
  exact complete_of_lists (block_splits u s) (controlled_segments big m size e) a room h

end Blocks

/-- Exact local criterion. No bound on the prescribed family is required. -/
theorem extension_iff (small : SmallSplitting) (a : AD A) :
    (∃ B, A ⊆ B ∧ AD B ∧ Saturated B) ↔ Room A ∧ CanCover A := by
  constructor
  · rintro ⟨B,s,d,k⟩
    exact necessary s d k
  · exact fun t => sufficient small a t.1 t.2

/-- A direct form for applications to infinite families. -/
theorem criterion (s : SmallSplitting) (ai : A.Infinite) (a : AD A) :
    (∃ B, A ⊆ B ∧ B.Infinite ∧ AD B ∧
      (∀ x : Set ℕ, x.Infinite → ∃ b ∈ B, (b ∩ x).Infinite) ∧ Saturated B) ↔
      Room A ∧ CanCover A := by
  constructor
  · rintro ⟨B,sub,_,d,_,k⟩
    exact necessary sub d k
  · intro h
    obtain ⟨B,sub,d,k⟩ := (extension_iff s a).mpr h
    exact ⟨B,sub,ai.mono sub,d,fun _ => k.maximal d,k⟩

theorem whole_positive (ai : A.Infinite) (a : AD A) :
    ¬ Small A univ := by
  intro small
  apply ai
  refine (a.hits_finite small).subset ?_
  exact fun b hb => ⟨hb,by simpa using a.1 _ hb⟩

end ADCompletion

theorem Conjectures.BookProblems.MadExtensions : (by
  classical
  exact
    let Split := fun T : Set (Set ℕ) =>
      ∀ x : Set ℕ, x.Infinite → ∃ t ∈ T, (x ∩ t).Infinite ∧ (x \ t).Infinite
    let Unbounded := fun U : Set (ℕ → ℕ) =>
      ∀ g : ℕ → ℕ, ∃ f ∈ U, ¬ Filter.EventuallyLE Filter.atTop f g
    let AD := fun A : Set (Set ℕ) =>
      (∀ a ∈ A, a.Infinite) ∧ A.Pairwise fun a b => (a ∩ b).Finite
    let Orth := fun (A : Set (Set ℕ)) (x : Set ℕ) => ∀ a ∈ A, (x ∩ a).Finite
    let Small := fun (A : Set (Set ℕ)) (x : Set ℕ) =>
      ∃ F ⊆ A, F.Finite ∧ (x \ ⋃₀ F).Finite
    let ExactMAD := fun B : Set (Set ℕ) =>
      B.Infinite ∧ AD B ∧
      (∀ x : Set ℕ, x.Infinite → ∃ b ∈ B, (b ∩ x).Infinite) ∧
      ∀ x : Set ℕ, (∃ b ∈ B, b ⊆ x) ∨ ∃ F ⊆ B, F.Finite ∧ x ⊆ ⋃₀ F
    (∃ T, Split T ∧ ∀ U, Unbounded U → Cardinal.mk T ≤ Cardinal.mk U) →
      ∀ A : Set (Set ℕ), A.Infinite → AD A →
        ((∃ B, A ⊆ B ∧ ExactMAD B) ↔
          (∀ x : Set ℕ, ¬ Small A x → (∀ a ∈ A, ¬ a ⊆ x) →
            ∃ y ⊆ x, y.Infinite ∧ Orth A y) ∧
          ((∀ n : ℕ, ∃ a ∈ A, n ∈ a) ∨ ∃ z : Set ℕ, z.Infinite ∧ Orth A z))) := by
  dsimp only
  intro s A ai m
  exact ADCompletion.criterion s ai m
