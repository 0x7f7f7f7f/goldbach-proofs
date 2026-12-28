import Mathlib

/-
Problem statement adapted from The Formal Conjectures Authors,
OpenProblemsInTopologyII.Chapter10.problem_347, Apache License 2.0.
The construction below uses finite subsets of the first uncountable ordinal.
A basic neighbourhood prescribes finitely many positive coordinates and
a thin set of negative coordinates. We first prove a bounded support lemma.
-/

noncomputable section
open Set Filter Ordinal Cardinal TopologicalSpace
namespace Remainder347

abbrev W := (ω₁ : Ordinal.{0}).ToType
abbrev Y := Finset W

lemma bounded {s : Set W} (hs : s.Countable) : ∃ i : W, ∀ x ∈ s, x < i := by
  have := hs.to_subtype
  let f (x : s) := (Ordinal.ToType.mk.symm x.val).val
  have h := Ordinal.iSup_add_one_lt_of_lt_cof (a := (ω₁ : Ordinal.{0}))
    (by rw [cof_omega_one, lt_aleph_one_iff]; exact mk_le_aleph0)
    (fun x : s => show f x < ω₁ from (Ordinal.ToType.mk.symm x.val).property)
  refine ⟨Ordinal.ToType.mk ⟨_, h⟩, fun x hx => ?_⟩
  rw [← OrderIso.symm_apply_lt]
  exact Ordinal.lt_iSup_add_one f ⟨x,hx⟩

lemma below_countable (i : W) : (Iio i).Countable := by
  let f (x : W) := (Ordinal.ToType.mk.symm x).val
  have hi : Function.Injective f :=
    fun _ _ h => Ordinal.ToType.mk.symm.injective (Subtype.ext h)
  exact ((countable_Iio_of_lt_omega_one (Ordinal.ToType.mk.symm i).property).preimage
    hi).mono fun _ h => Ordinal.ToType.mk.symm.strictMono h

def clip (i : W) (s : Y) : Y := s.filter (· < i)

lemma mem_clip {x i : W} {s : Y} : x ∈ clip i s ↔ x ∈ s ∧ x < i :=
  Finset.mem_filter

lemma clip_clip {i j : W} (h : i ≤ j) (s : Y) : clip i (clip j s) = clip i s := by
  ext x
  simp only [mem_clip]
  exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, a.2.trans_le h⟩, a.2⟩⟩

lemma clip_countable (i : W) : (Set.range (clip i)).Countable := by
  have := (below_countable i).to_subtype
  let f : Finset (Iio i) → Y := fun s => s.image Subtype.val
  apply (countable_range f).mono
  rintro _ ⟨s, rfl⟩
  let h : ∀ x ∈ clip i s, x ∈ Iio i := fun _ hx => (mem_clip.mp hx).2
  refine ⟨(clip i s).subtype (· < i), ?_⟩
  ext x
  simp only [f, Finset.mem_image, Finset.mem_subtype]
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨⟨x,h x hx⟩, hx, rfl⟩⟩

def Thin (A : Set W) : Prop :=
  A.Countable ∧ ∀ b : ℕ → W, StrictMono b →
    ∀ᶠ n in atTop, (A ∩ Ico (b n) (b (n+1))).Finite

lemma Thin.of_finite {A : Set W} (h : A.Finite) : Thin A :=
  ⟨h.countable, fun _ _ => Eventually.of_forall fun _ => h.subset inter_subset_left⟩

lemma Thin.sub {A B : Set W} (h : Thin A) (h' : B ⊆ A) : Thin B := by
  refine ⟨h.1.mono h', fun b hb => ?_⟩
  filter_upwards [h.2 b hb] with n hn using hn.subset (inter_subset_inter_left _ h')

lemma Thin.union {A B : Set W} (ha : Thin A) (hb : Thin B) : Thin (A ∪ B) := by
  refine ⟨ha.1.union hb.1, fun b h => ?_⟩
  filter_upwards [ha.2 b h, hb.2 b h] with n hn hm
  rw [union_inter_distrib_right]
  exact hn.union hm

lemma Thin.seq {a : ℕ → W} (ha : StrictMono a) : Thin (range a) := by
  refine ⟨countable_range _, fun b hb => ?_⟩
  by_cases h : ∃ n, ∀ k, a k < b n
  · obtain ⟨n,hn⟩ := h
    filter_upwards [eventually_ge_atTop n] with m hm
    apply (finite_empty : (∅ : Set W).Finite).subset
    rintro x ⟨⟨k,rfl⟩,hx⟩
    exact ((hn k).not_ge ((hb.monotone hm).trans hx.1)).elim
  · push Not at h
    refine Eventually.of_forall fun n => ?_
    obtain ⟨k,hk⟩ := h (n+1)
    apply ((finite_Iio k).image a).subset
    rintro x ⟨⟨j,rfl⟩,hx⟩
    exact ⟨j, ha.lt_iff_lt.mp (hx.2.trans_le hk), rfl⟩

lemma run_up (g : W → W) (hg : ∀ i, i < g i) (x : W) :
    ∃ b : ℕ → W, b 0 = x ∧ StrictMono b ∧ ∀ n, b (n+1) = g (b n) := by
  let b (n : ℕ) : W := Nat.rec x (fun _ y => g y) n
  exact ⟨b, rfl, strictMono_nat_of_lt_succ fun n => hg (b n), fun _ => rfl⟩

/- For any prescribed step function there is a countable bound below which
every thin set misses at least one whole step. -/
lemma gap (g : W → W) (hg : ∀ i, i < g i) :
    ∃ t : W, ∀ A, Thin A → ∃ i, g i < t ∧ Disjoint A (Ico i (g i)) := by
  choose r hr0 hr hr' using run_up g hg
  choose d hd using fun x => bounded (countable_range (r x))
  obtain ⟨x,_⟩ := bounded (countable_empty : (∅ : Set W).Countable)
  obtain ⟨b,_,hb,hb'⟩ := run_up d (fun i => by simpa only [hr0 i] using hd i _ (mem_range_self 0)) x
  obtain ⟨t,ht⟩ := bounded (countable_range b)
  refine ⟨t, fun A hA => ?_⟩
  obtain ⟨n,hn⟩ := (hA.2 b hb).exists
  have hdis : ∀ y : W, ∀ᶠ k in atTop, y ∉ Ico (r (b n) k) (g (r (b n) k)) := by
    intro y
    by_cases h : ∃ k, y < r (b n) k
    · obtain ⟨k,hk⟩ := h
      filter_upwards [eventually_ge_atTop k] with m hm
      exact fun hy => hk.not_ge (((hr _).monotone hm).trans hy.1)
    · push Not at h
      exact Eventually.of_forall fun k hy => hy.2.not_ge (hr' (b n) k ▸ h (k+1))
  obtain ⟨k,hk⟩ := (eventually_all_finite hn |>.mpr fun y _ => hdis y).exists
  have hu : g (r (b n) k) < b (n+1) := by
    rw [hb', ← hr']
    exact hd _ _ (mem_range_self _)
  refine ⟨r (b n) k, hu.trans (ht _ (mem_range_self _)), disjoint_left.mpr ?_⟩
  intro y hy hz
  apply hk y ⟨hy, _, hz.2.trans hu⟩ hz
  simpa only [hr0 (b n)] using (((hr (b n)).monotone (Nat.zero_le k)).trans hz.1)

def box (s : Y) (A : Set W) : Set Y :=
  {u | s ⊆ u ∧ ∀ x ∈ u, x ∉ A}

def Region (U : Set Y) : Prop :=
  ∀ s ∈ U, ∃ A, Thin A ∧ s ∈ box s A ∧ box s A ⊆ U

lemma region_box (s : Y) {A : Set W} (h : Thin A) : Region (box s A) :=
  fun _ hs => ⟨A,h,⟨Finset.Subset.refl _,hs.2⟩,fun _ hu => ⟨hs.1.trans hu.1,hu.2⟩⟩

lemma region_univ : Region univ :=
  fun _ _ => ⟨∅,Thin.of_finite finite_empty,
    ⟨Finset.Subset.refl _,fun _ _ => notMem_empty _⟩,subset_univ _⟩

lemma Region.inter {U V : Set Y} (hU : Region U) (hV : Region V) : Region (U ∩ V) := by
  intro s hs
  obtain ⟨A,hA,ha,ha'⟩ := hU s hs.1
  obtain ⟨B,hB,hb,hb'⟩ := hV s hs.2
  refine ⟨A ∪ B,hA.union hB,⟨ha.1,fun x hx => ?_⟩,fun u hu => ?_⟩
  · exact fun h => h.elim (ha.2 x hx) (hb.2 x hx)
  · exact ⟨ha' ⟨hu.1,fun x hx h => hu.2 x hx (Or.inl h)⟩,
      hb' ⟨hu.1,fun x hx h => hu.2 x hx (Or.inr h)⟩⟩

def outside (U : Set Y) : Set Y :=
  {s | ∃ V, Region V ∧ s ∈ V ∧ Disjoint V U}

lemma region_outside (U : Set Y) : Region (outside U) := by
  rintro s ⟨V,hV,hs,h⟩
  obtain ⟨A,hA,ha,ha'⟩ := hV s hs
  exact ⟨A,hA,ha,fun _ hx => ⟨V,hV,ha' hx,h⟩⟩

lemma outside_disjoint (U : Set Y) : Disjoint (outside U) U := by
  apply disjoint_left.mpr
  rintro s ⟨V,_,hs,h⟩
  exact disjoint_left.mp h hs

def BaseIn (U : Set Y) (s : Y) (A : Set W) : Prop :=
  Thin A ∧ s ∈ box s A ∧ box s A ⊆ U

def Limited (t : W) (U : Set Y) : Set Y :=
  {u | ∃ s A, BaseIn U s A ∧ (↑s : Set W) ∪ A ⊆ Iio t ∧ u ∈ box s A}

lemma region_limited (t : W) (U : Set Y) : Region (Limited t U) := by
  rintro u ⟨s,A,h,ht,hu⟩
  obtain ⟨B,hB,hb,hb'⟩ := region_box s h.1 u hu
  exact ⟨B,hB,hb,fun _ hv => ⟨s,A,h,ht,hb' hv⟩⟩

lemma limited_sub (t : W) (U : Set Y) : Limited t U ⊆ U := by
  rintro _ ⟨_,_,h,_,hu⟩
  exact h.2.2 hu

lemma limited_clip (t : W) (U : Set Y) {u v : Y}
    (e : clip t u = clip t v) (h : u ∈ Limited t U) : v ∈ Limited t U := by
  obtain ⟨s,A,h,ht,hu⟩ := h
  refine ⟨s,A,h,ht,fun x hx => ?_,fun x hx hA => ?_⟩
  · have h' : x ∈ clip t u := mem_clip.mpr ⟨hu.1 hx,ht (Or.inl hx)⟩
    rw [e] at h'
    exact (mem_clip.mp h').1
  · have h' : x ∈ clip t v := mem_clip.mpr ⟨hx,ht (Or.inr hA)⟩
    rw [← e] at h'
    exact hu.2 x (mem_clip.mp h').1 hA

lemma step (U : Set Y) (i : W) :
    ∃ j, i < j ∧ ∀ s A, BaseIn U s A →
      ∃ p B, BaseIn U p B ∧ clip i p = clip i s ∧ (↑p : Set W) ∪ B ⊆ Iio j := by
  let R : Set Y := {r | ∃ s A, BaseIn U s A ∧ clip i s = r}
  have hR : R.Countable := (clip_countable i).mono (by
    rintro _ ⟨s,_,_,rfl⟩
    exact mem_range_self _)
  have := hR.to_subtype
  choose p B hp he using fun r : R => r.property
  have h : (⋃ r : R, (↑(p r) : Set W) ∪ B r).Countable :=
    countable_iUnion fun r => (p r).finite_toSet.countable.union (hp r).1.1
  obtain ⟨j,hj⟩ := bounded (h.insert i)
  refine ⟨j,hj i (mem_insert _ _), fun s A hs => ?_⟩
  let r : R := ⟨clip i s,s,A,hs,rfl⟩
  exact ⟨p r,B r,hp r,he r,fun x hx => hj x (Or.inr (mem_iUnion.mpr ⟨r,hx⟩))⟩

lemma support (U : Set Y) (hU : Region U) :
    ∃ t, Disjoint U (outside (Limited t U)) := by
  choose g hg hg' using step U
  obtain ⟨t,ht⟩ := gap g hg
  refine ⟨t,disjoint_left.mpr ?_⟩
  intro s hs ho
  obtain ⟨A,hA,ha,ha'⟩ := (hU.inter (region_outside _)) s ⟨hs,ho⟩
  obtain ⟨i,hi,hd⟩ := ht _ ((Thin.of_finite s.finite_toSet).union hA)
  obtain ⟨p,B,hp,he,hb⟩ := hg' i s A ⟨hA,ha,fun _ h => (ha' h).1⟩
  have low {x : W} (h : x ∈ (↑s : Set W) ∪ A) (h' : x ∈ (↑p : Set W) ∪ B) : x < i :=
    lt_of_not_ge fun hxi => disjoint_left.mp hd h ⟨hxi,hb h'⟩
  have hs' : s ∪ p ∈ box s A := by
    refine ⟨Finset.subset_union_left,fun x hx hxA => ?_⟩
    rcases Finset.mem_union.mp hx with hx|hx
    · exact ha.2 x hx hxA
    have hx' : x ∈ clip i p := mem_clip.mpr ⟨hx,low (Or.inr hxA) (Or.inl hx)⟩
    rw [he] at hx'
    exact ha.2 x (mem_clip.mp hx').1 hxA
  have hp' : s ∪ p ∈ box p B := by
    refine ⟨Finset.subset_union_right,fun x hx hxB => ?_⟩
    rcases Finset.mem_union.mp hx with hx|hx
    · have hx' : x ∈ clip i s := mem_clip.mpr ⟨hx,low (Or.inl hx) (Or.inr hxB)⟩
      rw [← he] at hx'
      exact hp.2.1.2 x (mem_clip.mp hx').1 hxB
    exact hp.2.1.2 x hx hxB
  exact disjoint_left.mp (outside_disjoint _) (ha' hs').2
    ⟨p,B,hp,fun _ h => lt_trans (hb h) hi,hp'⟩


/- A common ultrafilter at the empty set. It meets all dense open sets,
so adjoining any fixed finite set gives a maximal open filter. -/
def Thick (D : Set Y) : Prop :=
  ∀ V, Region V → V.Nonempty → ∃ E, Region E ∧ E.Nonempty ∧ E ⊆ V ∧ E ⊆ D

lemma Thick.inter {D E : Set Y} (hD : Thick D) (hE : Thick E) : Thick (D ∩ E) := by
  intro V hV hv
  obtain ⟨P,hP,hp,hpV,hpD⟩ := hD V hV hv
  obtain ⟨Q,hQ,hq,hqP,hqE⟩ := hE P hP hp
  exact ⟨Q,hQ,hq,hqP.trans hpV,subset_inter (hqP.trans hpD) hqE⟩

lemma thick_univ : Thick univ :=
  fun V hV hv => ⟨V,hV,hv,Subset.rfl,subset_univ _⟩

def germ : Filter Y where
  sets := {S | ∃ A D, Thin A ∧ Thick D ∧ box ∅ A ∩ D ⊆ S}
  univ_sets := ⟨∅,univ,Thin.of_finite finite_empty,thick_univ,subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨A,D,hA,hD,h⟩ hs
    exact ⟨A,D,hA,hD,h.trans hs⟩
  inter_sets := by
    rintro _ _ ⟨A,D,hA,hD,h⟩ ⟨B,E,hB,hE,h'⟩
    refine ⟨A ∪ B,D ∩ E,hA.union hB,hD.inter hE,fun x hx => ?_⟩
    exact ⟨h ⟨⟨hx.1.1,fun a ha h => hx.1.2 a ha (Or.inl h)⟩,hx.2.1⟩,
      h' ⟨⟨hx.1.1,fun a ha h => hx.1.2 a ha (Or.inr h)⟩,hx.2.2⟩⟩

lemma germ_ne : germ.NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  have he : ∅ ∈ germ := h.symm ▸ (show (∅ : Set Y) ∈ (⊥ : Filter Y) from mem_bot)
  obtain ⟨A,D,hA,hD,hs⟩ := he
  have hn : (box ∅ A).Nonempty :=
    ⟨∅,Finset.Subset.refl _,fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨_,_,⟨x,hx⟩,h1,h2⟩ := hD _ (region_box _ hA) hn
  exact hs ⟨h1 hx,h2 hx⟩

def probe : Ultrafilter Y := @Ultrafilter.of _ germ germ_ne

lemma probe_le : (probe : Filter Y) ≤ germ := @Ultrafilter.of_le _ germ germ_ne

def sees (U : Set Y) (s : Y) : Prop := ∀ᶠ v in probe, s ∪ v ∈ U

lemma sees_of_mem {U : Set Y} (hU : Region U) {s : Y} (hs : s ∈ U) : sees U s := by
  obtain ⟨A,hA,ha,ha'⟩ := hU s hs
  apply probe_le
  refine ⟨A,univ,hA,thick_univ,fun v hv => ha' ⟨Finset.subset_union_left,?_⟩⟩
  intro x hx
  exact (Finset.mem_union.mp hx).elim (ha.2 x) (hv.1.2 x)

lemma pre_region (s : Y) {U : Set Y} (hU : Region U) :
    Region {v : Y | s ∪ v ∈ U} := by
  intro v hv
  obtain ⟨A,hA,ha,ha'⟩ := hU (s ∪ v) hv
  refine ⟨A,hA,⟨Finset.Subset.refl _,fun x hx =>
    ha.2 x (Finset.mem_union_right _ hx)⟩,fun u hu => ha' ⟨?_,?_⟩⟩
  · exact Finset.union_subset_union (Finset.Subset.refl _) hu.1
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact ha.2 x (Finset.mem_union_left _ h)
    exact hu.2 x h

lemma image_region (s : Y) {V : Set Y} (hV : Region V) :
    Region ((fun v : Y => s ∪ v) '' V) := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨A,hA,ha,ha'⟩ := hV v hv
  refine ⟨A \ (↑s : Set W),hA.sub sdiff_subset,⟨Finset.Subset.refl _,?_⟩,?_⟩
  · intro x hx hx'
    exact (Finset.mem_union.mp hx).elim hx'.2 (fun h => ha.2 x h hx'.1)
  · intro u hu
    refine ⟨v ∪ (u \ s),ha' ⟨Finset.subset_union_left,?_⟩,?_⟩
    · intro x hx hxA
      rcases Finset.mem_union.mp hx with h|h
      · exact ha.2 x h hxA
      exact hu.2 x (Finset.mem_sdiff.mp h).1 ⟨hxA,(Finset.mem_sdiff.mp h).2⟩
    · change s ∪ (v ∪ (u \ s)) = u
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (h|h|h)
        · exact hu.1 (Finset.mem_union_left _ h)
        · exact hu.1 (Finset.mem_union_right _ h)
        exact h.1
      · intro h
        by_cases hx : x ∈ s
        · exact Or.inl hx
        exact Or.inr (Or.inr ⟨h,hx⟩)

lemma sees_or {U : Set Y} (hU : Region U) (s : Y) :
    sees U s ∨ sees (outside U) s := by
  have hd : Thick ({v : Y | s ∪ v ∈ U} ∪ {v : Y | s ∪ v ∈ outside U}) := by
    intro V hV hv
    by_cases h : (V ∩ {v : Y | s ∪ v ∈ U}).Nonempty
    · exact ⟨_,hV.inter (pre_region s hU), h,inter_subset_left,
        fun _ ha => Or.inl ha.2⟩
    refine ⟨V,hV,hv,Subset.rfl,fun v h' => Or.inr
      ⟨_,image_region s hV,⟨v,h',rfl⟩,disjoint_left.mpr ?_⟩⟩
    rintro _ ⟨w,hw,rfl⟩ hu
    exact h ⟨w,hw,hu⟩
  apply Ultrafilter.union_mem_iff.mp
  exact probe_le ⟨∅,_,Thin.of_finite finite_empty,hd,inter_subset_right⟩

lemma sees_cut {U : Set Y} (hU : Region U) :
    ∃ t, ∀ u v, clip t u = clip t v → sees U u → sees U v := by
  obtain ⟨t,ht⟩ := support U hU
  refine ⟨t,fun u v e hu => ?_⟩
  rcases sees_or (region_limited t U) u with h|h
  · unfold sees at h ⊢
    filter_upwards [h] with w hw
    have he : clip t (u ∪ w) = clip t (v ∪ w) := by
      unfold clip at e ⊢
      rw [Finset.filter_union,Finset.filter_union,e]
    exact limited_sub t U (limited_clip t U he hw)
  · obtain ⟨w,hw,hw'⟩ := (Filter.Eventually.and hu h).exists
    exact (disjoint_left.mp ht hw hw').elim

/- At stage i each finite pattern below i occurs infinitely often. The
restrictions to each earlier segment eventually agree exactly. -/
abbrev Row := ℕ → Y

def Rich (i : W) (r : Row) : Prop :=
  ∀ s : Y, ∃ᶠ n in atTop, clip i (r n) = clip i s

def Agrees (i : W) (r p : Row) : Prop :=
  ∀ᶠ n in atTop, clip i (r n) = clip i (p n)

def Consistent (i : W) (p : Iio i → Row) : Prop :=
  (∀ a, Rich a.val (p a)) ∧
  ∀ a b, a < b → Agrees a.val (p b) (p a)

def MatchAt {i : W} (p : Iio i → Row) (L : Finset (Iio i)) (n : ℕ) (s : Y) : Prop :=
  ∀ a ∈ L, clip a.val s = clip a.val (p a n)

lemma finite_match {i : W} {p : Iio i → Row} (hp : Consistent i p)
    (L : Finset (Iio i)) (s : Y) :
    (∀ᶠ n in atTop, ∃ v, MatchAt p L n v) ∧ (∃ᶠ n in atTop, MatchAt p L n s) := by
  by_cases h : L.Nonempty
  · let b := L.max' h
    have he : ∀ᶠ n in atTop, MatchAt p L n (p b n) := by
      unfold MatchAt
      apply L.eventually_all.mpr
      intro a ha
      rcases (show a ≤ b from Finset.le_max' L a ha).lt_or_eq with hab|rfl
      · exact hp.2 _ _ hab
      exact Eventually.of_forall fun _ => rfl
    refine ⟨he.mono fun n hn => ⟨p b n,hn⟩, ?_⟩
    apply ((hp.1 b s).and_eventually he).mono
    rintro n ⟨hn,he'⟩ a ha
    have hab : a.val ≤ b.val := Finset.le_max' L a ha
    rw [← he' a ha, ← clip_clip hab (p b n), hn, clip_clip hab]
  · have hall (n : ℕ) : MatchAt p L n s := fun a ha => (h ⟨a,ha⟩).elim
    exact ⟨Eventually.of_forall fun n => ⟨s,hall n⟩,(Eventually.of_forall hall).frequently⟩

lemma choose_row {i : W} {p : Iio i → Row} (hp : Consistent i p) :
    ∃ r, Rich i r ∧ ∀ a : Iio i, Agrees a.val r (p a) := by
  classical
  have := (below_countable i).to_subtype
  obtain ⟨L,hL,ht⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset (Iio i))
  obtain ⟨q,hq⟩ := (clip_countable i).exists_surjective (range_nonempty _)
  let v (m : ℕ) : Y := (q (Nat.unpair m).1).val
  have hn (m : ℕ) : ∃ᶠ n in atTop, MatchAt p (L m) n (v m) ∧
      ∀ k ≥ n, ∃ u, MatchAt p (L m) k u := by
    obtain ⟨ha,hb⟩ := finite_match hp (L m) (v m)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ha
    exact (hb.and_eventually (eventually_ge_atTop N)).mono fun _ h =>
      ⟨h.1,fun k hk => hN k (h.2.trans hk)⟩
  obtain ⟨f,hf,hf'⟩ := extraction_forall_of_frequently hn
  let index (n : ℕ) := Nat.findGreatest (fun m => f m ≤ n) n
  have ih {m n} (h : f m ≤ n) : m ≤ index n ∧ f (index n) ≤ n :=
    ⟨Nat.le_findGreatest (hf.le_apply.trans h) h,
      Nat.findGreatest_spec (P := fun k => f k ≤ n) (hf.le_apply.trans h) h⟩
  have hi (m : ℕ) : index (f m) = m :=
    le_antisymm (hf.le_iff_le.mp (ih (le_refl (f m))).2) (ih (le_refl (f m))).1
  have ch (n : ℕ) : ∃ u : Y, (f (index n) = n → u = v (index n)) ∧
      (f (index n) ≤ n → MatchAt p (L (index n)) n u) := by
    by_cases h : f (index n) = n
    · refine ⟨v (index n),fun _ => rfl,fun _ => ?_⟩
      have he := (hf' (index n)).1
      rwa [h] at he
    by_cases h' : f (index n) ≤ n
    · obtain ⟨u,hu⟩ := (hf' (index n)).2 n h'
      exact ⟨u,fun he => (h he).elim,fun _ => hu⟩
    exact ⟨∅,fun he => (h he).elim,fun he => (h' he).elim⟩
  choose r hr hr' using ch
  refine ⟨r,fun s => frequently_atTop.mpr fun N => ?_,fun a => ?_⟩
  · obtain ⟨j,hj⟩ := hq ⟨clip i s,mem_range_self _⟩
    let m := Nat.pair j N
    have he := hr (f m)
    rw [hi] at he
    refine ⟨f m,(Nat.right_le_pair j N).trans hf.le_apply,?_⟩
    rw [he rfl]
    simp only [v,m,Nat.unpair_pair,hj]
    exact clip_clip le_rfl s
  · obtain ⟨m,hm⟩ := (ht.eventually (eventually_ge_atTop ({a} : Finset (Iio i)))).exists
    unfold Agrees
    filter_upwards [eventually_ge_atTop (f m)] with n hn'
    exact hr' n (ih hn').2 a ((hL (ih hn').1) (hm (Finset.mem_singleton_self a)))

lemma rows_exist : ∃ r : W → Row, (∀ i, Rich i (r i)) ∧
    ∀ i j, i < j → Agrees i (r j) (r i) := by
  have h (i : W) (p : Iio i → Row) :
      ∃ r, Consistent i p → Rich i r ∧ ∀ a : Iio i, Agrees a.val r (p a) := by
    by_cases h : Consistent i p
    · obtain ⟨r,hr⟩ := choose_row h
      exact ⟨r,fun _ => hr⟩
    exact ⟨fun _ => ∅,fun e => (h e).elim⟩
  choose F hF using h
  let G (i : W) (p : ∀ j : W, j < i → Row) := F i (fun a => p a.val a.property)
  let wf : WellFounded ((· < ·) : W → W → Prop) := wellFounded_lt
  let r : W → Row := wf.fix (C := fun _ => Row) G
  have hr (i : W) : Rich i (r i) ∧ ∀ j, j < i → Agrees j (r i) (r j) := by
    induction i using wf.induction with
    | h i ih =>
      have hc : Consistent i (fun a => r a.val) :=
        ⟨fun a => (ih _ a.property).1,fun a b hab => (ih _ b.property).2 _ hab⟩
      have he : r i = F i (fun a => r a.val) := wf.fix_eq G i
      rw [he]
      exact ⟨(hF _ _ hc).1,fun j hj => (hF _ _ hc).2 ⟨j,hj⟩⟩
  exact ⟨r,fun i => (hr i).1,fun i j => (hr j).2 i⟩

def rows := rows_exist.choose

lemma rich (i : W) : Rich i (rows i) := rows_exist.choose_spec.1 i

lemma agree {i j : W} (h : i ≤ j) : Agrees i (rows j) (rows i) := by
  rcases h.lt_or_eq with h|rfl
  · exact rows_exist.choose_spec.2 i j h
  exact Eventually.of_forall fun _ => rfl

/- Identifying the points of the given remainder with free ultrafilters. -/
abbrev R := {x : StoneCech ℕ // x ∉ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)}

def toUltra : StoneCech ℕ → Ultrafilter ℕ :=
  stoneCechExtend (show Continuous (pure : ℕ → Ultrafilter ℕ) from continuous_of_discreteTopology)

lemma cont_toUltra : Continuous toUltra := continuous_stoneCechExtend _

lemma toUltra_unit (n : ℕ) : toUltra (stoneCechUnit n) = pure n :=
  stoneCechExtend_stoneCechUnit _ _

def back : Ultrafilter ℕ → StoneCech ℕ := Ultrafilter.extend stoneCechUnit

lemma back_to (x : StoneCech ℕ) : back (toUltra x) = x := by
  have e : back ∘ toUltra = id := by
    apply stoneCech_hom_ext ((continuous_ultrafilter_extend _).comp cont_toUltra) continuous_id
    funext n
    simp only [Function.comp_apply, toUltra_unit, ultrafilter_extend_pure, id_eq]
  exact congrFun e x

lemma to_back (p : Ultrafilter ℕ) : toUltra (back p) = p := by
  have e : toUltra ∘ back = id := by
    apply denseRange_pure.equalizer (cont_toUltra.comp (continuous_ultrafilter_extend _)) continuous_id
    funext n
    simp only [Function.comp_apply, ultrafilter_extend_pure, toUltra_unit, id_eq]
  exact congrFun e p

def along (p : R) : Ultrafilter ℕ := toUltra p.val

lemma along_le (p : R) : (along p : Filter ℕ) ≤ atTop := by
  rcases (along p).le_cofinite_or_eq_pure with h|⟨n,h⟩
  · exact h.trans_eq Nat.cofinite_eq_atTop
  apply (p.property ⟨n,?_⟩).elim
  rw [← back_to p.val, show toUltra p.val = pure n from h]
  exact (ultrafilter_extend_pure stoneCechUnit n).symm

lemma realize {P : ℕ → Prop} (hp : ∃ᶠ n in atTop, P n) :
    ∃ p : R, ∀ᶠ n in along p, P n := by
  obtain ⟨u,hu⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hp)
  obtain ⟨ht,hm⟩ := le_inf_iff.mp hu
  have hb : back u ∉ Set.range (stoneCechUnit : ℕ → StoneCech ℕ) := by
    rintro ⟨n,hn⟩
    have he : u = pure n := by rw [← to_back u, ← hn,toUltra_unit]
    have hne : {k : ℕ | n < k} ∈ u := ht (eventually_gt_atTop n)
    rw [he] at hne
    exact (lt_irrefl n) (Ultrafilter.mem_pure.mp hne)
  refine ⟨⟨back u,hb⟩,?_⟩
  change {n | P n} ∈ toUltra (back u)
  rw [to_back]
  exact le_principal_iff.mp hm

/- A region is evaluated at any sufficiently large stage. -/
lemma has_level (U : Set Y) :
    ∃ i, Region U → ∀ u v, clip i u = clip i v → sees U u → sees U v := by
  by_cases h : Region U
  · obtain ⟨i,hi⟩ := sees_cut h
    exact ⟨i,fun _ => hi⟩
  obtain ⟨i,_⟩ := bounded (countable_empty : (∅ : Set W).Countable)
  exact ⟨i,fun h' => (h h').elim⟩

def level (U : Set Y) := (has_level U).choose

def view (p : R) : Set (Set Y) :=
  {U | Region U ∧ ∀ᶠ n in along p, sees U (rows (level U) n)}

lemma readAt (p : R) {U : Set Y} (hU : Region U) {i : W} (hi : level U ≤ i) :
    U ∈ view p ↔ ∀ᶠ n in along p, sees U (rows i n) := by
  have e : ∀ᶠ n in along p, clip (level U) (rows i n) = clip (level U) (rows (level U) n) :=
    Filter.Eventually.filter_mono (along_le p) (agree hi)
  have h := (has_level U).choose_spec hU
  constructor
  · intro hu
    exact (hu.2.and e).mono fun _ he => h _ _ he.2.symm he.1
  · intro hu
    exact ⟨hU,(hu.and e).mono fun _ he => h _ _ he.2 he.1⟩

lemma realized {U : Set Y} (hU : Region U) (hne : U.Nonempty) : ∃ p, U ∈ view p := by
  obtain ⟨s,hs⟩ := hne
  have h : ∃ᶠ n in atTop, sees U (rows (level U) n) :=
    (rich (level U) s).mono fun _ e =>
      (has_level U).choose_spec hU _ _ e.symm (sees_of_mem hU hs)
  obtain ⟨p,hp⟩ := realize h
  exact ⟨p,hU,hp⟩

lemma view_nonempty {U : Set Y} {p : R} (hu : U ∈ view p) : U.Nonempty := by
  obtain ⟨n,hn⟩ := hu.2.exists
  obtain ⟨v,hv⟩ := Filter.Eventually.exists hn
  exact ⟨_,hv⟩

lemma view_mono {p : R} {U V : Set Y} (hu : U ∈ view p) (hV : Region V)
    (h : U ⊆ V) : V ∈ view p := by
  apply (readAt p hV (le_max_right (level U) _)).mpr
  exact ((readAt p hu.1 (le_max_left _ (level V))).mp hu).mono
    fun _ hn => Filter.Eventually.mono hn fun _ hv => h hv

lemma view_inter {p : R} {U V : Set Y} (hu : U ∈ view p) (hv : V ∈ view p) :
    U ∩ V ∈ view p := by
  let i := max (max (level U) (level V)) (level (U ∩ V))
  have e : max (level U) (level V) ≤ i := le_max_left _ _
  have h1 := (readAt p hu.1 ((le_max_left _ _).trans e)).mp hu
  have h2 := (readAt p hv.1 ((le_max_right _ _).trans e)).mp hv
  apply (readAt p (hu.1.inter hv.1) (show level (U ∩ V) ≤ i from le_max_right _ _)).mpr
  exact (h1.and h2).mono fun _ hn => Filter.Eventually.and hn.1 hn.2

lemma view_outside {p : R} {U : Set Y} (hU : Region U) (h : U ∉ view p) :
    outside U ∈ view p := by
  let i := max (level U) (level (outside U))
  have e : level U ≤ i := le_max_left _ _
  have h' : ¬ ∀ᶠ n in along p, sees U (rows i n) := fun hu => h ((readAt p hU e).mpr hu)
  have hc : ∀ᶠ n in along p, ¬ sees U (rows i n) :=
    Ultrafilter.compl_mem_iff_notMem.mpr h'
  apply (readAt p (region_outside U) (show level (outside U) ≤ i from le_max_right _ _)).mpr
  exact hc.mono fun _ hn => (sees_or hU _).resolve_left hn

/- Take the image with the topology given by membership in regions. -/
structure K where
  carrier : Set (Set Y)
  witness : ∃ p, view p = carrier

def project (p : R) : K := ⟨view p,p,rfl⟩

lemma onto : Function.Surjective project := by
  rintro ⟨_,p,rfl⟩
  exact ⟨p,rfl⟩

def chart (U : Set Y) : Set K := {x | U ∈ x.carrier}

def atlas : Set (Set K) := chart '' {U | Region U}

instance : TopologicalSpace K := generateFrom atlas

lemma chart_univ : chart Set.univ = Set.univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨p,rfl⟩ := onto x
  exact ⟨region_univ,Eventually.of_forall fun _ => sees_of_mem region_univ (mem_univ _)⟩

lemma chart_mono {U V : Set Y} (hV : Region V) (h : U ⊆ V) : chart U ⊆ chart V := by
  intro x hx
  obtain ⟨p,rfl⟩ := onto x
  exact view_mono hx hV h

lemma in_both {U V : Set Y} {x : K} (hu : x ∈ chart U) (hv : x ∈ chart V) :
    (U ∩ V).Nonempty := by
  obtain ⟨p,rfl⟩ := onto x
  exact view_nonempty (view_inter hu hv)

lemma chart_meets {U V : Set Y} (hU : Region U) (hV : Region V) (h : (U ∩ V).Nonempty) :
    (chart U ∩ chart V).Nonempty := by
  obtain ⟨p,hp⟩ := realized (hU.inter hV) h
  exact ⟨project p,view_mono hp hU inter_subset_left,view_mono hp hV inter_subset_right⟩

lemma chart_inter {U V : Set Y} (hU : Region U) (hV : Region V) :
    chart (U ∩ V) = chart U ∩ chart V := by
  apply Subset.antisymm (subset_inter (chart_mono hU inter_subset_left)
    (chart_mono hV inter_subset_right))
  intro x hx
  obtain ⟨p,rfl⟩ := onto x
  exact view_inter hx.1 hx.2

lemma basis : IsTopologicalBasis atlas := by
  apply isTopologicalBasis_of_subbasis_of_finiteInter rfl
  refine ⟨⟨univ,region_univ,chart_univ⟩,?_⟩
  rintro _ ⟨U,hU,rfl⟩ _ ⟨V,hV,rfl⟩
  exact ⟨U ∩ V,Region.inter hU hV,chart_inter hU hV⟩

lemma chart_open {U : Set Y} (h : Region U) : IsOpen (chart U) :=
  basis.isOpen ⟨U,h,rfl⟩

lemma chart_compl {U : Set Y} (h : Region U) : (chart U)ᶜ = chart (outside U) := by
  ext x
  constructor
  · obtain ⟨p,rfl⟩ := onto x
    exact fun hx => view_outside h hx
  · intro hx hu
    obtain ⟨_,hv,hw⟩ := in_both hx hu
    exact disjoint_left.mp (outside_disjoint _) hv hw

lemma chart_closed {U : Set Y} (h : Region U) : IsClosed (chart U) := by
  rw [← isOpen_compl_iff,chart_compl h]
  exact chart_open (region_outside _)

lemma project_continuous : Continuous project := by
  apply basis.continuous_iff.mpr
  rintro _ ⟨U,hU,rfl⟩
  let S := {n | sees U (rows (level U) n)}
  have e : project ⁻¹' chart U = along ⁻¹' {p | S ∈ p} := by
    ext p
    exact ⟨fun hp => hp.2,fun hp => ⟨hU,hp⟩⟩
  rw [e]
  exact (ultrafilter_isOpen_basic S).preimage (cont_toUltra.comp continuous_subtype_val)

lemma chart_region {x : K} {U : Set Y} (h : x ∈ chart U) : Region U := by
  obtain ⟨p,rfl⟩ := onto x
  exact (show U ∈ view p from h).1

lemma hausdorff : T2Space K := by
  constructor
  intro x y h
  have he : x.carrier ≠ y.carrier := by
    intro e
    apply h
    obtain ⟨s,hs⟩ := x
    obtain ⟨t,ht⟩ := y
    change s = t at e
    subst t
    rfl
  obtain ⟨U,hu⟩ := not_forall.mp (mt Set.ext he)
  by_cases hx : x ∈ chart U
  · have hU := chart_region hx
    have hy : y ∉ chart U := fun hy => hu ⟨fun _ => hy,fun _ => hx⟩
    exact ⟨chart U,(chart U)ᶜ,chart_open hU,(chart_closed hU).isOpen_compl,hx,hy,
      disjoint_compl_right⟩
  · have hy : y ∈ chart U := by
      by_contra hy
      exact hu ⟨fun h => (hx h).elim,fun h => (hy h).elim⟩
    have hU := chart_region hy
    exact ⟨(chart U)ᶜ,chart U,(chart_closed hU).isOpen_compl,chart_open hU,hx,hy,
      disjoint_compl_left⟩

lemma disconnected : ExtremallyDisconnected K := by
  constructor
  intro O hO
  let D : Set Y := {s | ∃ U, Region U ∧ chart U ⊆ O ∧ s ∈ U}
  have hD : Region D := by
    rintro s ⟨U,hU,hu,hs⟩
    obtain ⟨A,hA,ha,ha'⟩ := hU s hs
    exact ⟨A,hA,ha,fun _ hx => ⟨U,hU,hu,ha' hx⟩⟩
  have e : closure O = chart D := by
    refine Subset.antisymm (closure_minimal ?_ (chart_closed hD)) ?_
    · intro x hx
      obtain ⟨_,⟨U,hU,rfl⟩,hx',hu⟩ := basis.isOpen_iff.mp hO x hx
      exact chart_mono hD (fun s hs => ⟨U,hU,hu,hs⟩) hx'
    · intro x hx
      apply mem_closure_iff.mpr
      intro V hV hv
      obtain ⟨_,⟨B,hB,rfl⟩,hx',hb⟩ := basis.isOpen_iff.mp hV x hv
      obtain ⟨s,hs,U,hU,hu,hs'⟩ := in_both hx' hx
      obtain ⟨y,hy,hy'⟩ := chart_meets hB hU ⟨s,hs,hs'⟩
      exact ⟨y,hb hy,hu hy'⟩
  rw [e]
  exact chart_open hD

/- For a proposed dense sequence pick one coordinate missed by all points
with bounded support. Each remaining point can be excluded using a single
coordinate, and these coordinates can be chosen in strictly increasing order. -/
def hit (i : W) := chart (box {i} ∅)

lemma diagonal (q : ℕ → K) :
    ∃ x : W, ∃ a : ℕ → W, StrictMono a ∧ (∀ n, x < a n) ∧
      ∀ n, q n ∈ hit x → q n ∈ hit (a n) := by
  let S (n : ℕ) := {i | q n ∈ hit i}
  let B (n : ℕ) := {i | i ∈ S n ∧ (S n).Countable}
  have hc (n : ℕ) : (B n).Countable := by
    by_cases h : (S n).Countable
    · exact h.mono fun _ hi => hi.1
    exact countable_empty.mono fun _ hi => (h hi.2).elim
  obtain ⟨x,hx⟩ := bounded (countable_iUnion hc)
  have h (n : ℕ) (b : W) : ∃ i, b < i ∧ (q n ∈ hit x → q n ∈ hit i) := by
    by_cases hq : q n ∈ hit x
    · have hn : ¬ (S n).Countable := fun hs =>
        (lt_irrefl x) (hx x (mem_iUnion.mpr ⟨n,hq,hs⟩))
      by_contra h'
      apply hn
      apply ((below_countable b).insert b).mono
      intro i hi
      rcases lt_trichotomy i b with h|h|h
      · exact Or.inr h
      · exact Or.inl h
      exact (h' ⟨i,h,fun _ => hi⟩).elim
    obtain ⟨j,hj⟩ := bounded (countable_singleton b)
    exact ⟨j,hj b rfl,fun h => (hq h).elim⟩
  choose f hf hf' using h
  let a (n : ℕ) : W := Nat.rec (f 0 x) (fun k y => f (k+1) y) n
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n => hf (n+1) (a n)
  refine ⟨x,a,ha,fun n => (show x < a 0 from hf 0 x).trans_le
    (ha.monotone (Nat.zero_le n)),?_⟩
  intro n
  cases n with
  | zero => exact hf' 0 x
  | succ n => exact hf' (n+1) (a n)

lemma nonseparable : ¬ SeparableSpace K := by
  intro h
  obtain ⟨p,_⟩ := realized region_univ ⟨∅,mem_univ _⟩
  have : Nonempty K := ⟨project p⟩
  obtain ⟨q,hq⟩ := exists_dense_seq K
  obtain ⟨x,a,ha,hx,he⟩ := diagonal q
  let U := box {x} (range a)
  have hU : Region U := region_box _ (Thin.seq ha)
  have hne : U.Nonempty := by
    refine ⟨{x},Finset.Subset.refl _,?_⟩
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    rintro ⟨n,hn⟩
    exact (hx n).ne hn.symm
  obtain ⟨p',hp'⟩ := realized hU hne
  obtain ⟨_,hu,n,rfl⟩ := dense_iff_inter_open.mp hq (chart U) (chart_open hU)
    ⟨project p',hp'⟩
  have hh : q n ∈ hit x := chart_mono (region_box _ (Thin.of_finite finite_empty))
    (show U ⊆ box {x} ∅ from fun _ h => ⟨h.1,fun _ _ => notMem_empty _⟩) hu
  obtain ⟨s,hs,hs'⟩ := in_both hu (he n hh)
  exact hs.2 (a n) (hs'.1 (Finset.mem_singleton_self _)) (mem_range_self _)

end Remainder347

open Remainder347

theorem Conjectures.Cuts.Refute0a0cfddddbd9b53464ea6b2d : ¬ (by
  classical
  exact
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → ExtremallyDisconnected X →
          (∃ f : {x : StoneCech ℕ // x ∉ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)} → X,
            Continuous f ∧ Function.Surjective f) → TopologicalSpace.SeparableSpace X) := by
  intro h
  exact nonseparable (h K inferInstance hausdorff disconnected
    ⟨project,project_continuous,onto⟩)

end

