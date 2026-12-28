import Mathlib

open Set Function Filter Topology
open Cardinal hiding univ
open scoped Cardinal
noncomputable section
namespace BP472
abbrev W := (ℵ₁ : Cardinal.{0}).ord.ToType

/- The finite choices below are based on Shapirovskii, Maps onto Tikhonov
cubes, Lemma 2. The use of a local pi-base in a decreasing intersection
is inspired by Juhasz and Szentmiklossy, Convergent free sequences in
compact spaces, Theorem 1.2. -/

variable {X : Type} [TopologicalSpace X]

def Short (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (A : Set X), x ∉ A → ℵ₁ ≤ #A → Cardinal.IsRegular (#A) →
    ¬ ∀ U : Set X, IsOpen U → x ∈ U → #(A \ U : Set X) < #A

theorem sizeW : #W = ℵ₁ := mk_ord_toType _

theorem cofW : Order.cof W = ℵ₁ :=
  (Ordinal.cof_toType _).trans isRegular_aleph_one.cof_ord

theorem bigW : ℵ₀ < Order.cof W := aleph0_lt_aleph_one.trans_eq cofW.symm

theorem smallW (i : W) : (Iio i).Countable := by
  apply le_aleph0_iff_set_countable.mp
  apply lt_aleph_one_iff.mp
  exact (mk_Iio_lt i (by rw [sizeW, Ordinal.type_toType])).trans_eq sizeW

theorem bound {I J : Type} [LinearOrder I] (hi : ℵ₀ < Order.cof I)
    [Countable J] (f : J → I) : ∃ i, ∀ j, f j < i := by
  have h : #(range f) < Order.cof I :=
    (mk_range_le.trans (mk_le_aleph0_iff.mpr inferInstance)).trans_lt hi
  obtain ⟨i, h⟩ := not_isCofinal_iff.mp (fun hc => h.not_ge (Order.cof_le hc))
  exact ⟨i, fun j => h _ (mem_range_self _)⟩

theorem eventually_eq [T2Space X] (hs : Short X)
    {I : Type} [LinearOrder I] [WellFoundedLT I] (hi : ℵ₀ < Order.cof I)
    (p : X) (f : I → X)
    (conv : ∀ U, IsOpen U → p ∈ U → ∃ i, ∀ j, i ≤ j → f j ∈ U)
    (hne : ∀ i, f i ≠ p) : False := by
  classical
  obtain ⟨s, hco, ho⟩ := Ordinal.exists_ord_cof_eq I
  have sz : #s = Order.cof I := by
    simpa using congrArg Ordinal.card ho
  let A := f '' s
  have hp : p ∉ A := by
    rintro ⟨i, _, e⟩
    exact hne i e
  have br (x : A) : ∃ i, ∀ j, i ≤ j → f j ≠ x.val :=
    conv {x.val}ᶜ isClosed_singleton.isOpen_compl (fun e => hp ((show p = x.val from e).symm ▸ x.2))
  choose g hg using br
  have hcg : IsCofinal (range g) := by
    intro i
    obtain ⟨j, hj, hij⟩ := hco i
    let x : A := ⟨f j, j, hj, rfl⟩
    exact ⟨g x, mem_range_self _, hij.trans (le_of_not_ge fun h => hg x j h rfl)⟩
  have ha : #A = Order.cof I :=
    (mk_image_le.trans_eq sz).antisymm ((Order.cof_le hcg).trans mk_range_le)
  apply hs p A hp ((aleph_one_le_iff.mpr hi).trans_eq ha.symm)
    (by rw [ha]; exact ⟨hi.le, (Order.cof_ord_cof I).ge⟩)
  intro U hu hx
  obtain ⟨i, h⟩ := conv U hu hx
  obtain ⟨j, hj, hij⟩ := hco i
  let k : s := ⟨j, hj⟩
  have sub : A \ U ⊆ (fun a : s => f a.val) '' Iio k := by
    rintro x ⟨⟨a, ha', rfl⟩, hn⟩
    exact ⟨⟨a, ha'⟩, show a < j from lt_of_not_ge fun h' => hn (h a (hij.trans h')), rfl⟩
  rw [ha, ← sz]
  exact ((mk_le_mk_of_subset sub).trans mk_image_le).trans_lt (mk_Iio_lt k (by rw [sz, ho]))

theorem steps {I Y : Type} [LinearOrder I] [WellFoundedLT I]
    (P : ∀ i : I, (∀ j, j < i → Y) → Y → Prop)
    (pick : ∀ i g, ∃ y, P i g y) :
    ∃ f : I → Y, ∀ i, P i (fun j _ => f j) (f i) := by
  choose F hF using pick
  let f : I → Y := wellFounded_lt.fix (C := fun _ : I => Y) F
  refine ⟨f, fun i => ?_⟩
  have e : f i = F i (fun j _ => f j) := WellFounded.fix_eq wellFounded_lt F i
  rw [e]
  exact hF _ _

variable [CompactSpace X] [T2Space X]

def PiAt (K : Set X) (p : X) (B : ℕ → Set X) : Prop :=
  (∀ n, IsOpen (B n) ∧ (K ∩ B n).Nonempty) ∧
  ∀ V, IsOpen V → p ∈ V → ∃ n, K ∩ B n ⊆ V

def compatible (s : Finset (W × ℕ)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a.1 = b.1 → a.2 = b.2

def cell (A : W → ℕ → Set X) (s : Finset (W × ℕ)) : Set X :=
  {x | ∀ a ∈ s, x ∈ A a.1 a.2}

omit [CompactSpace X] [T2Space X] in
theorem cell_closed {A : W → ℕ → Set X} (hA : ∀ i n, IsClosed (A i n))
    (s : Finset (W × ℕ)) : IsClosed (cell A s) := by
  simp only [cell, ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ => hA _ _

theorem split_family {K : Set X} (hc : IsClosed K) (hk : K.Nonempty)
    (hn : ¬ ∃ p ∈ K, ∃ B, PiAt K p B)
    (D : Set (Set X)) (hd : D.Countable) :
    ∃ A : ℕ → Set X, (∀ n, IsOpen (A n)) ∧
      (∀ x ∈ K, ∃ n, x ∉ closure (A n)) ∧
      ∀ V ∈ D, IsOpen V → (K ∩ V).Nonempty → ∀ n, (K ∩ V ∩ A n).Nonempty := by
  classical
  have pick (x : K) : ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      ∀ V ∈ D, IsOpen V → (K ∩ V).Nonempty → ¬ K ∩ V ⊆ U := by
    by_contra! h
    let E := {V ∈ D | IsOpen V ∧ (K ∩ V).Nonempty}
    obtain ⟨V, hv, ho, hne, _⟩ := h univ isOpen_univ (mem_univ _)
    obtain ⟨B, hb⟩ := (hd.mono (show E ⊆ D from fun _ h' => h'.1)).exists_eq_range
      (show E.Nonempty from ⟨V, hv, ho, hne⟩)
    refine hn ⟨x, x.2, B, fun n => ?_, fun U hu hx => ?_⟩
    · exact (show B n ∈ E by rw [hb]; exact mem_range_self _).2
    · obtain ⟨T, ht, ht', ht'', hs⟩ := h U hu hx
      obtain ⟨n, rfl⟩ := (show T ∈ range B from hb ▸ (show T ∈ E from ⟨ht, ht', ht''⟩))
      exact ⟨n, hs⟩
  choose U ho hx hD using pick
  have shrink (x : K) : ∃ G, IsOpen G ∧ x.val ∈ G ∧ closure G ⊆ U x := by
    obtain ⟨C, hc', hc'', hsub⟩ := exists_mem_nhds_isClosed_subset ((ho x).mem_nhds (hx x))
    exact ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.mpr hc',
      (closure_minimal interior_subset hc'').trans hsub⟩
  choose G hgo hgm hgs using shrink
  obtain ⟨t, ht⟩ := hc.isCompact.elim_finite_subcover G hgo
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩, hgm _⟩)
  obtain ⟨x, hx'⟩ := hk
  obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp (ht hx')
  obtain ⟨b, hb⟩ := t.finite_toSet.countable.exists_eq_range (show (t : Set K).Nonempty from ⟨a, ha⟩)
  refine ⟨fun n => (closure (G (b n)))ᶜ, fun n => isClosed_closure.isOpen_compl,
    fun y hy => ?_, fun V hv hv' hv'' n => ?_⟩
  · obtain ⟨i, hi, hgi⟩ := mem_iUnion₂.mp (ht hy)
    obtain ⟨n, rfl⟩ := (show i ∈ range b by rw [← hb]; exact hi)
    exact ⟨n, fun h => (closure_minimal (compl_subset_compl.mpr subset_closure)
      (hgo (b n)).isClosed_compl h) hgi⟩
  · obtain ⟨y, hy, hny⟩ := Set.not_subset.mp (hD (b n) V hv hv' hv'')
    exact ⟨y, hy, fun h => hny (hgs _ h)⟩

theorem choices {K : Set X} (hc : IsClosed K) (hk : K.Nonempty)
    (hn : ¬ ∃ p ∈ K, ∃ B, PiAt K p B) :
    ∃ A : W → ℕ → Set X, (∀ i n, IsClosed (A i n)) ∧
      (∀ x ∈ K, ∀ i, ∃ n, x ∉ A i n) ∧
      ∀ s, compatible s → (K ∩ cell A s).Nonempty := by
  classical
  let D (i : W) (g : ∀ j, j < i → ℕ → Set X) : Set (Set X) :=
    range fun t : Finset (Iio i × ℕ) => ⋂ a ∈ t, g a.1 a.1.2 a.2
  have hd (i : W) (g : ∀ j, j < i → ℕ → Set X) : (D i g).Countable := by
    have := (smallW i).to_subtype
    exact countable_range _
  obtain ⟨B, hb⟩ := steps (I := W) (Y := ℕ → Set X)
    (fun i g A => (∀ n, IsOpen (A n)) ∧ (∀ x ∈ K, ∃ n, x ∉ closure (A n)) ∧
      ∀ V ∈ D i g, IsOpen V → (K ∩ V).Nonempty → ∀ n, (K ∩ V ∩ A n).Nonempty)
    (fun i g => split_family hc hk hn _ (hd i g))
  refine ⟨fun i n => closure (B i n), fun _ _ => isClosed_closure,
    fun x hx i => (hb i).2.1 x hx, fun s hs => ?_⟩
  suffices (K ∩ cell B s).Nonempty by
    obtain ⟨x, hx, hx'⟩ := this
    exact ⟨x, hx, fun a ha => subset_closure (hx' a ha)⟩
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · obtain ⟨x, hx⟩ := hk
      exact ⟨x, hx, by simp [cell, h]⟩
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image Prod.fst h
    let t := s.erase a
    have ht : t ⊆ s := Finset.erase_subset _ _
    have lt (b : W × ℕ) (hbt : b ∈ t) : b.1 < a.1 := by
      apply lt_of_le_of_ne (hmax b (ht hbt))
      exact fun e => (Finset.mem_erase.mp hbt).1 (Prod.ext e (hs b (ht hbt) a ha e))
    let l : t → Iio a.1 × ℕ := fun b => (⟨b.val.1, lt b b.2⟩, b.val.2)
    have hv : cell B t ∈ D a.1 (fun j _ => B j) := by
      refine ⟨Finset.univ.image l, ?_⟩
      ext x
      constructor
      · intro h b hb'
        exact mem_iInter₂.mp h (l ⟨b,hb'⟩)
          (Finset.mem_image.mpr ⟨⟨b,hb'⟩, Finset.mem_univ _, rfl⟩)
      · intro h
        apply mem_iInter₂.mpr
        intro b hmem
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hmem
        exact h c.val c.2
    have op : IsOpen (cell B t) := by
      simp only [cell, ofPred_forall]
      exact isOpen_biInter_finset fun b _ => (hb _).1 _
    have ne := ih t (Finset.erase_ssubset ha) (fun b hb' c hc' => hs b (ht hb') c (ht hc'))
    obtain ⟨x, ⟨hx, hx'⟩, hx''⟩ := (hb _).2.2 _ hv op ne a.2
    refine ⟨x, hx, fun b hb' => ?_⟩
    by_cases e : b = a
    · exact e.symm ▸ hx''
    · exact hx' b (Finset.mem_erase.mpr ⟨e, hb'⟩)

abbrev Cond := Finset (W × ℕ)

theorem compat_mono {s t : Cond} (hs : compatible s) (h : t ⊆ s) : compatible t :=
  fun a ha b hb => hs a (h ha) b (h hb)

theorem compat_union {s t : Cond} (hs : compatible s) (ht : compatible t)
    (h : ∀ a ∈ s, ∀ b ∈ t, a.1 = b.1 → a.2 = b.2) : compatible (s ∪ t) := by
  intro a ha b hb e
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact hs _ ha _ hb e
  · exact h _ ha _ hb e
  · exact (h _ hb _ ha e.symm).symm
  · exact ht _ ha _ hb e

theorem countable_tests {α β : Type} (bad : α → Set β) (hb : ∀ a, (bad a).Countable)
    (D : Set α) : ∃ C ⊆ D, C.Countable ∧
      ∀ s : Finset β, (∃ a ∈ D, ∀ b ∈ s, b ∉ bad a) → ∃ a ∈ C, ∀ b ∈ s, b ∉ bad a := by
  classical
  have aux (n : ℕ) (E : Set α) : ∃ C ⊆ E, C.Countable ∧
      ∀ s : Finset β, s.card ≤ n → (∃ a ∈ E, ∀ b ∈ s, b ∉ bad a) →
        ∃ a ∈ C, ∀ b ∈ s, b ∉ bad a := by
    induction n generalizing E with
    | zero =>
      rcases E.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨∅, Subset.rfl, countable_empty, by simp⟩
      refine ⟨{a}, singleton_subset_iff.mpr ha, countable_singleton _, fun s h _ => ⟨a, rfl, ?_⟩⟩
      simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
    | succ n ih =>
      rcases E.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨∅, Subset.rfl, countable_empty, by simp⟩
      choose C sub ct hit using fun b : β => ih {x ∈ E | b ∉ bad x}
      refine ⟨insert a (⋃ b ∈ bad a, C b), insert_subset ha
        (iUnion₂_subset fun b _ => (sub b).trans (sep_subset _ _)),
        ((hb a).biUnion (fun b _ => ct b)).insert _, ?_⟩
      rintro s h ⟨x, hx, he⟩
      by_cases h' : ∀ b ∈ s, b ∉ bad a
      · exact ⟨a, mem_insert _ _, h'⟩
      push Not at h'
      obtain ⟨b, hbs, hba⟩ := h'
      obtain ⟨z, hz, htest⟩ := hit b (s.erase b)
        (by rw [Finset.card_erase_of_mem hbs]; omega)
        ⟨x, ⟨hx, he b hbs⟩, fun c hc => he c (Finset.mem_of_mem_erase hc)⟩
      refine ⟨z, mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨b,hba,hz⟩), fun c hc => ?_⟩
      by_cases e : c = b
      · exact e.symm ▸ (sub b hz).2
      · exact htest c (Finset.mem_erase.mpr ⟨e,hc⟩)
  choose C sub ct hit using fun n => aux n D
  refine ⟨⋃ n, C n, iUnion_subset sub, countable_iUnion ct, fun s h => ?_⟩
  obtain ⟨a, ha, h'⟩ := hit s.card s le_rfl h
  exact ⟨a, mem_iUnion.mpr ⟨_, ha⟩, h'⟩

theorem predense (D : Set Cond) (hd : ∀ t ∈ D, compatible t) :
    ∃ C ⊆ D, C.Countable ∧ ∀ s ∈ D, ∃ t ∈ C, compatible (s ∪ t) := by
  let bad (t : Cond) := {a : W × ℕ | ∃ b ∈ t, a.1 = b.1 ∧ a.2 ≠ b.2}
  have hc (t : Cond) : (bad t).Countable := by
    refine ((t.finite_toSet.countable.prod (countable_univ (α := ℕ))).image
      (fun b => (b.1.1, b.2))).mono ?_
    rintro a ⟨b, hb, he, _⟩
    exact ⟨(b,a.2), ⟨hb,trivial⟩, Prod.ext he.symm rfl⟩
  obtain ⟨C, sub, ct, hit⟩ := countable_tests bad hc D
  refine ⟨C, sub, ct, fun s hs => ?_⟩
  obtain ⟨t, ht, h⟩ := hit s ⟨s, hs, fun a ha => by
    rintro ⟨b,hb,e,ne⟩
    exact ne (hd s hs _ ha _ hb e)⟩
  exact ⟨t, ht, compat_union (hd s hs) (hd _ (sub ht)) fun a ha b hb e =>
    Classical.byContradiction fun ne => h a ha ⟨b,hb,e,ne⟩⟩

omit [T2Space X] in
theorem minimal_support {K : Set X} (hc : IsClosed K) {A : W → ℕ → Set X}
    (hA : ∀ i n, IsClosed (A i n)) (hit : ∀ s, compatible s → (K ∩ cell A s).Nonempty) :
    ∃ H ⊆ K, IsClosed H ∧ (∀ s, compatible s → (H ∩ cell A s).Nonempty) ∧
      ∀ V, IsOpen V → (H ∩ V).Nonempty → ∃ t, compatible t ∧ H ∩ cell A t ⊆ V := by
  let S := {H : Set X | IsClosed H ∧ ∀ s, compatible s → (H ∩ cell A s).Nonempty}
  have chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c sub ht hn
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun _ hu => (sub hu).1, fun s hs => ?_⟩,
      fun u hu => sInter_subset_of_mem hu⟩
    have := hn.to_subtype
    let F (u : c) := u.val ∩ cell A s
    have hcl (u : c) : IsClosed (F u) := (sub u.2).1.inter (cell_closed hA s)
    have dir : Directed (· ⊇ ·) F := by
      intro u v
      rcases ht.total u.2 v.2 with h | h
      · exact ⟨u, Subset.rfl, inter_subset_inter_left _ h⟩
      · exact ⟨v, inter_subset_inter_left _ h, Subset.rfl⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F dir
      (fun u => (sub u.2).2 s hs) (fun u => (hcl u).isCompact) hcl
    obtain ⟨u, hu⟩ := hn
    exact ⟨x, mem_sInter.mpr fun v hv => (mem_iInter.mp hx ⟨v,hv⟩).1,
      (mem_iInter.mp hx ⟨u,hu⟩).2⟩
  obtain ⟨H, hk, hmin⟩ := zorn_superset_nonempty S chain K ⟨hc, hit⟩
  refine ⟨H, hk, hmin.1.1, hmin.1.2, ?_⟩
  rintro V hv ⟨x, hx, hxv⟩
  by_contra! h
  have h' : H ∩ Vᶜ ∈ S := by
    refine ⟨hmin.1.1.inter hv.isClosed_compl, fun s hs => ?_⟩
    obtain ⟨z, ⟨hz,hza⟩, hnv⟩ := not_subset.mp (h s hs)
    exact ⟨z, ⟨hz,hnv⟩, hza⟩
  exact (show x ∈ H ∩ Vᶜ from (hmin.eq_of_subset h' inter_subset_left).symm ▸ hx).2 hxv

theorem countable_pi (hs : Short X) {K : Set X} (hc : IsClosed K) (hk : K.Nonempty) :
    ∃ p ∈ K, ∃ B, PiAt K p B := by
  classical
  by_contra hn
  obtain ⟨A, hA, avoid, hit⟩ := choices hc hk hn
  obtain ⟨H, sub, hH, meet, force⟩ := minimal_support hc hA hit
  obtain ⟨p, hp, _⟩ := meet ∅ (by simp [compatible])
  let D (V : Set X) := {s : Cond | compatible s ∧ H ∩ cell A s ⊆ V}
  choose C csub cct ch using fun V => predense (D V) fun _ h => h.1
  let J := {U : Set X // IsClosed U ∧ p ∈ interior U}
  let V (u : J) := interior u.val
  have ub (u : J) : ∃ i : W, ∀ t ∈ C (V u), ∀ a ∈ t, a.1 < i := by
    have ct := (cct (V u)).biUnion (fun t _ => t.finite_toSet.countable)
    have := ct.to_subtype
    obtain ⟨i, hi⟩ := bound bigW (fun a : (⋃ t ∈ C (V u), (t : Set (W × ℕ))) => a.val.1)
    exact ⟨i, fun t ht a ha => hi ⟨a, mem_iUnion₂.mpr ⟨t, ht, ha⟩⟩⟩
  choose r hr using ub
  have point (i : W) : ∃ x : X, x ≠ p ∧ ∀ u : J, r u ≤ i → x ∈ u.val := by
    obtain ⟨n, hn⟩ := avoid p (sub hp) i
    let L := {u : J // r u ≤ i}
    have finite (s : Finset L) :
        (H ∩ A i n ∩ ⋂ u ∈ s, u.val.val).Nonempty := by
      obtain ⟨q, hq, fq⟩ := force (⋂ u ∈ s, V u.val)
        (isOpen_biInter_finset fun _ _ => isOpen_interior)
        ⟨p,hp, mem_iInter₂.mpr fun u _ => u.val.2.2⟩
      have grow (t : Finset L) (ht : t ⊆ s) :
          ∃ b : Cond, compatible (q ∪ b) ∧ (∀ a ∈ b, a.1 < i) ∧
            ∀ u ∈ t, H ∩ cell A b ⊆ V u.val := by
        induction t using Finset.induction_on with
        | empty => exact ⟨∅, by simpa using hq, by simp, by simp⟩
        | @insert u t _ ih =>
          obtain ⟨b, hb, hlt, hforce⟩ := ih (Finset.subset_insert _ _ |>.trans ht)
          have hmem : q ∪ b ∈ D (V u.val) := by
            refine ⟨hb, fun x hx => mem_iInter₂.mp (fq ⟨hx.1, ?_⟩) u
              (ht (Finset.mem_insert_self _ _))⟩
            exact fun a ha => hx.2 _ (Finset.mem_union_left _ ha)
          obtain ⟨d, hd, hd'⟩ := ch _ _ hmem
          refine ⟨b ∪ d, by rwa [← Finset.union_assoc], fun a ha => ?_, fun v hv x hx => ?_⟩
          · rcases Finset.mem_union.mp ha with h | h
            · exact hlt _ h
            · exact (hr _ _ hd _ h).trans_le u.2
          · rcases Finset.mem_insert.mp hv with rfl | h
            · exact (csub _ hd).2 ⟨hx.1, fun a ha => hx.2 _ (Finset.mem_union_right _ ha)⟩
            · exact hforce _ h ⟨hx.1, fun a ha => hx.2 _ (Finset.mem_union_left _ ha)⟩
      obtain ⟨b, hb, hlt, hforce⟩ := grow s (Finset.Subset.refl _)
      have good : compatible (insert (i,n) b) := by
        rw [← Finset.singleton_union]
        refine compat_union (by simp [compatible]) (compat_mono hb (Finset.subset_union_right)) ?_
        intro a ha c hc' e
        obtain rfl := Finset.mem_singleton.mp ha
        exact ((hlt _ hc').ne e.symm).elim
      obtain ⟨x, hx, hx'⟩ := meet _ good
      exact ⟨x, ⟨hx, hx' (i,n) (Finset.mem_insert_self _ _)⟩, mem_iInter₂.mpr fun u hu =>
        interior_subset (hforce _ hu ⟨hx, fun a ha => hx' _ (Finset.mem_insert_of_mem ha)⟩)⟩
    obtain ⟨x, hx, hx'⟩ := (hH.inter (hA i n)).isCompact.inter_iInter_nonempty
      (fun u : L => u.val.val) (fun u => u.val.2.1) finite
    exact ⟨x, fun e => hn (e ▸ hx.2), fun u hu => mem_iInter.mp hx' ⟨u,hu⟩⟩
  choose f hf he using point
  apply eventually_eq hs bigW p f _ hf
  intro U hu hx
  obtain ⟨T, ht, ht', htU⟩ := exists_mem_nhds_isClosed_subset (hu.mem_nhds hx)
  let u : J := ⟨T, ht', mem_interior_iff_mem_nhds.mpr ht⟩
  exact ⟨r u, fun i hi => htU (he i u hi)⟩

/- If the intersection is approached along a well order of uncountable
cofinality, countably many tests inside one stage suffice to force a
closed set to meet the intersection. -/
theorem capture (hs : Short X) {I : Type} [LinearOrder I] [WellFoundedLT I]
    (hi : ℵ₀ < Order.cof I) (F : I → Set X) (cl : ∀ i, IsClosed (F i))
    (anti : Antitone F) {K : Set X} (eq : K = ⋂ i, F i)
    {p : X} (hp : p ∈ K) (B : ℕ → Set X) (bc : ∀ n, IsClosed (B n))
    (base : ∀ V, IsOpen V → p ∈ V → ∃ n, K ∩ B n ⊆ V) :
    ∃ i, ∀ G : Set X, IsClosed G → G ⊆ F i → (∀ n, (G ∩ B n).Nonempty) →
      (G ∩ K).Nonempty := by
  classical
  have : Nonempty I := Order.cof_ne_zero_iff.mp (aleph0_pos.trans hi).ne'
  by_contra h
  push Not at h
  choose G gc sub meet miss using h
  let J := {U : Set X // IsOpen U ∧ p ∈ U}
  let good (i : I) (u : J) := ∀ n, K ∩ B n ⊆ u.val → F i ∩ B n ⊆ u.val
  have eventuallyGood (u : J) : ∃ i, ∀ j, i ≤ j → good j u := by
    have aux (n : ℕ) : ∃ i, K ∩ B n ⊆ u.val → F i ∩ B n ⊆ u.val := by
      by_cases hb : K ∩ B n ⊆ u.val
      · have sep : Disjoint (B n ∩ u.valᶜ) (⋂ i, F i) := by
          rw [← eq]
          exact disjoint_left.mpr fun _ h1 h2 => h1.2 (hb ⟨h2,h1.1⟩)
        obtain ⟨i, hdis⟩ := ((bc n).inter u.2.1.isClosed_compl).isCompact.elim_directed_family_closed
          F cl sep (fun a b => ⟨max a b, anti (le_max_left _ _), anti (le_max_right _ _)⟩)
        exact ⟨i, fun _ x hx => Classical.byContradiction fun hn =>
          disjoint_left.mp hdis ⟨hx.2,hn⟩ hx.1⟩
      exact ⟨Classical.arbitrary I, fun e => (hb e).elim⟩
    choose a ha using aux
    obtain ⟨i, hlt⟩ := bound hi a
    exact ⟨i, fun j hj n hn => (inter_subset_inter_left _ (anti ((hlt n).le.trans hj))).trans
      (ha n hn)⟩
  have pick (i : I) : ∃ x ∈ G i, ∀ u : J, good i u → x ∈ closure u.val := by
    let L := {u : J // good i u}
    have aux (s : Finset L) :
        (G i ∩ ⋂ u ∈ s, closure u.val.val).Nonempty := by
      obtain ⟨n, hn⟩ := base (⋂ u ∈ s, u.val.val)
        (isOpen_biInter_finset fun u _ => u.val.2.1) (mem_iInter₂.mpr fun u _ => u.val.2.2)
      obtain ⟨x, hx, hb⟩ := meet i n
      exact ⟨x, hx, mem_iInter₂.mpr fun u hu => subset_closure (u.2 n
        (fun _ h' => mem_iInter₂.mp (hn h') u hu) ⟨sub i hx,hb⟩)⟩
    obtain ⟨x, hx, he⟩ := (gc i).isCompact.inter_iInter_nonempty
      (fun u : L => closure u.val.val) (fun _ => isClosed_closure) aux
    exact ⟨x, hx, fun u hu => mem_iInter.mp he ⟨u,hu⟩⟩
  choose f hf he using pick
  refine eventually_eq hs hi p f ?_ ?_
  · intro U hu hx
    obtain ⟨T, ht, ht', htU⟩ := exists_mem_nhds_isClosed_subset (hu.mem_nhds hx)
    let u : J := ⟨interior T, isOpen_interior, mem_interior_iff_mem_nhds.mpr ht⟩
    obtain ⟨i, hgood⟩ := eventuallyGood u
    exact ⟨i, fun j hle => htU (closure_minimal interior_subset ht' (he j u (hgood _ hle)))⟩
  · intro i e
    have hm : (G i ∩ K).Nonempty := ⟨p, e ▸ hf i, hp⟩
    rw [miss i] at hm
    exact not_nonempty_empty hm

theorem pi_closed (hs : Short X) {K : Set X} (hc : IsClosed K) (hk : K.Nonempty)
    (D : Set (Set X)) (basis : ∀ U, IsOpen U → (K ∩ U).Nonempty →
      ∃ B ∈ D, IsClosed B ∧ (K ∩ B).Nonempty ∧ K ∩ B ⊆ U) :
    ∃ p ∈ K, ∃ B : ℕ → Set X, (∀ n, B n ∈ D ∧ IsClosed (B n) ∧ (K ∩ B n).Nonempty) ∧
      ∀ V, IsOpen V → p ∈ V → ∃ n, K ∩ B n ⊆ V := by
  obtain ⟨p,hp,A,ha,h⟩ := countable_pi hs hc hk
  choose B hb hc' hne sub using fun n => basis (A n) (ha n).1 (ha n).2
  refine ⟨p,hp,B,fun n => ⟨hb n,hc' n,hne n⟩,fun V hv hx => ?_⟩
  obtain ⟨n,hn⟩ := h V hv hx
  exact ⟨n,(subset_inter inter_subset_left (sub n)).trans hn⟩

theorem closed_ball {K : Set X} (U : Set X) (hu : IsOpen U) (hne : (K ∩ U).Nonempty) :
    ∃ G, IsOpen G ∧ (K ∩ G).Nonempty ∧ closure G ⊆ U := by
  obtain ⟨x,hx,hxu⟩ := hne
  obtain ⟨T, ht, ht', htU⟩ := exists_mem_nhds_isClosed_subset (hu.mem_nhds hxu)
  exact ⟨interior T, isOpen_interior, ⟨x,hx,mem_interior_iff_mem_nhds.mpr ht⟩,
    (closure_minimal interior_subset ht').trans htU⟩

theorem union_bound {I Y : Type} (A : I → Set Y)
    (hi : #I ≤ 𝔠) (ha : ∀ i, #(A i) ≤ 𝔠) : #(⋃ i, A i) ≤ 𝔠 :=
  (mk_iUnion_le A).trans ((mul_le_mul' hi (ciSup_le' ha)).trans_eq continuum_mul_self)

theorem pair_bound {I Y : Type} (hi : #I ≤ 𝔠) (hy : #Y ≤ 𝔠) : #(I × Y) ≤ 𝔠 := by
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' hi hy).trans_eq continuum_mul_self

theorem arrow_bound {I Y : Type} (hi : #I ≤ ℵ₀) (hy : #Y ≤ 𝔠) : #(I → Y) ≤ 𝔠 := by
  rw [mk_arrow, lift_id, lift_id]
  exact ((power_le_power_right hy).trans
    (power_le_power_left (aleph0_pos.trans_le aleph0_le_continuum).ne' hi)).trans_eq
    continuum_power_aleph0

def part (Z : Set X) (S : Set C(X, ℝ)) (x : X) : Set X :=
  {y ∈ Z | ∀ f ∈ S, f y = f x}

omit [CompactSpace X] [T2Space X] in
theorem part_closed {Z : Set X} (hz : IsClosed Z) (S : Set C(X, ℝ)) (x : X) :
    IsClosed (part Z S x) := by
  change IsClosed (Z ∩ {y | ∀ f ∈ S, f y = f x})
  simp only [ofPred_forall]
  exact hz.inter (isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq f.continuous continuous_const)

omit [CompactSpace X] [T2Space X] in
theorem part_eq {Z : Set X} {S : Set C(X, ℝ)} {x y z : X}
    (hx : z ∈ part Z S x) (hy : z ∈ part Z S y) : part Z S x = part Z S y := by
  have h (f : C(X, ℝ)) (hf : f ∈ S) : f x = f y := (hx.2 f hf).symm.trans (hy.2 f hf)
  exact Set.ext fun _ => ⟨fun a => ⟨a.1, fun f hf => (a.2 f hf).trans (h f hf)⟩,
    fun a => ⟨a.1, fun f hf => (a.2 f hf).trans (h f hf).symm⟩⟩

omit [CompactSpace X] [T2Space X] in
theorem part_self {Z : Set X} {x : X} (hx : x ∈ Z) (S : Set C(X, ℝ)) : x ∈ part Z S x :=
  ⟨hx,fun _ _ => rfl⟩

def TestFamily (Z : Set X) (D : Set (Set X)) : Prop :=
  ∀ K ⊆ Z, ∀ U, IsOpen U → (K ∩ U).Nonempty →
    ∃ B ∈ D, IsClosed B ∧ (K ∩ B).Nonempty ∧ K ∩ B ⊆ U

/- The point of the counting argument is that a fiber has a code consisting
of a single earlier fiber and a countable sequence from D. -/
theorem count_parts (hs : Short X) {Z : Set X} (hz : IsClosed Z)
    {D : Set (Set X)} (hd : #D ≤ 𝔠) (test : TestFamily Z D)
    {S : Set C(X, ℝ)} {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hi : #I ≤ 𝔠) (T : I → Set C(X, ℝ)) (mono : Monotone T) (cover : S = ⋃ i, T i)
    (ht : ∀ i, #(part Z (T i) '' Z) ≤ 𝔠) : #(part Z S '' Z) ≤ 𝔠 := by
  classical
  let Y := part Z S '' Z
  let E := ⋃ i, part Z (T i) '' Z
  have he : #E ≤ 𝔠 := union_bound _ hi ht
  have rep (K : Y) : ∃ x ∈ Z, part Z S x = K.val := K.2
  choose x hx ex using rep
  let F (K : Y) (i : I) := part Z (T i) (x K)
  have small (K : Y) (i : I) : F K i ∈ E :=
    mem_iUnion.mpr ⟨i, x K, hx K, rfl⟩
  have anti (K : Y) : Antitone (F K) :=
    fun _ _ hij _ h => ⟨h.1, fun f hf => h.2 f (mono hij hf)⟩
  have eq (K : Y) : K.val = ⋂ i, F K i := by
    rw [← ex K]
    ext y
    refine ⟨fun h => mem_iInter.mpr fun i => ⟨h.1, fun f hf => h.2 f ?_⟩,
      fun h => ⟨(mem_iInter.mp h (Classical.arbitrary I)).1, fun f hf => ?_⟩⟩
    · exact cover.symm ▸ mem_iUnion.mpr ⟨i,hf⟩
    · obtain ⟨i,hi'⟩ := mem_iUnion.mp (show f ∈ ⋃ i, T i by rwa [← cover])
      exact (mem_iInter.mp h i).2 f hi'
  rcases le_or_gt (Order.cof I) ℵ₀ with hco | hco
  · obtain ⟨u, hu, hsz⟩ := Order.exists_cof_eq I
    let code (K : Y) (i : u) : E := ⟨F K i, small K i⟩
    have dec (K : Y) : K.val = ⋂ i : u, (code K i).val := by
      rw [eq]
      apply Subset.antisymm
      · exact subset_iInter fun i => iInter_subset _ i.val
      · refine subset_iInter fun j => ?_
        obtain ⟨k,hk,hjk⟩ := hu j
        exact (iInter_subset (fun i : u => (code K i).val) ⟨k,hk⟩).trans (anti K hjk)
    have inj : Injective code := fun K L h => Subtype.ext (by rw [dec K, dec L, h])
    exact (mk_le_of_injective inj).trans (arrow_bound (hsz.le.trans hco) he)
  have cl (K : Y) (i : I) : IsClosed (F K i) := part_closed hz _ _
  have inc (K : Y) : K.val ⊆ Z := by
    rw [← ex K]
    exact fun _ h => h.1
  have ne (K : Y) : K.val.Nonempty := ⟨x K, (ex K) ▸ part_self (hx K) S⟩
  have get (K : Y) : ∃ a : E, ∃ b : ℕ → D,
      K.val ⊆ a.val ∧ (∀ n, (K.val ∩ (b n).val).Nonempty) ∧
      ∀ L : Y, L.val ⊆ a.val → (∀ n, (L.val ∩ (b n).val).Nonempty) → L = K := by
    have closed (L : Y) : IsClosed L.val := (eq L).symm ▸ isClosed_iInter (cl L)
    obtain ⟨p,hp,B,hb,base⟩ := pi_closed hs (closed K) (ne K) D (test _ (inc K))
    obtain ⟨i, h⟩ := capture hs hco (F K) (cl K) (anti K) (eq K) hp B
      (fun n => (hb n).2.1) base
    refine ⟨⟨_,small K i⟩, fun n => ⟨_,(hb n).1⟩, ?_, fun n => ?_, fun L sub meet => ?_⟩
    · exact (eq K).le.trans (iInter_subset _ i)
    · exact (hb n).2.2
    · obtain ⟨z,hl,hk⟩ := h L.val (closed L) sub meet
      apply Subtype.ext
      rw [← ex L] at hl
      rw [← ex K] at hk
      rw [← ex L, ← ex K]
      exact part_eq hl hk
  choose a b hc hm uniq using get
  have inj : Injective (fun K => (a K,b K)) := by
    intro K L h
    obtain ⟨e, e'⟩ := Prod.mk.inj h
    exact uniq L K (e ▸ hc K) (e' ▸ hm K)
  exact (mk_le_of_injective inj).trans (pair_bound he (arrow_bound (mk_le_aleph0_iff.mpr
    inferInstance) hd))

theorem projections (hs : Short X) {Z : Set X} (hz : IsClosed Z)
    {D : Set (Set X)} (hd : #D ≤ 𝔠) (test : TestFamily Z D)
    (S : Set C(X, ℝ)) (sz : #S ≤ 𝔠) : #(part Z S '' Z) ≤ 𝔠 := by
  classical
  generalize hk : #S = κ
  induction κ using WellFoundedLT.induction generalizing S with
  | ind κ ih =>
    by_cases sm : #S ≤ ℵ₀
    · let P (g : S → ℝ) := {y ∈ Z | ∀ f : S, f.val y = g f}
      have h : part Z S '' Z ⊆ range P := by
        rintro _ ⟨x,_,rfl⟩
        refine ⟨fun f => f.val x, Set.ext fun y =>
          ⟨fun a => ⟨a.1, fun f hf => a.2 ⟨f,hf⟩⟩, fun a => ⟨a.1, fun f => a.2 _ f.2⟩⟩⟩
      exact ((mk_le_mk_of_subset h).trans mk_range_le).trans (arrow_bound sm mk_real.le)
    let I := (#S).ord.ToType
    have se : #I = #S := mk_ord_toType _
    have : Nonempty I := Cardinal.nonempty_ord_toType (aleph0_pos.trans (not_le.mp sm)).ne'
    let e : I ≃ S := Classical.choice (Cardinal.eq.mp se)
    let T (i : I) := (fun j => (e j).val) '' Iic i
    have cover : S = ⋃ i, T i := by
      ext f
      constructor
      · intro hf
        let j := e.symm ⟨f,hf⟩
        exact mem_iUnion.mpr ⟨j,j,mem_Iic.mpr (le_refl j),congrArg Subtype.val (e.apply_symm_apply ⟨f,hf⟩)⟩
      · rintro h
        obtain ⟨i,j,_,rfl⟩ := mem_iUnion.mp h
        exact (e j).2
    refine count_parts hs hz hd test (se.le.trans sz) T (fun _ _ h =>
      image_mono (Iic_subset_Iic.mpr h)) cover (fun i => ?_)
    have lt : #(T i) < #S := (mk_image_le.trans_lt (mk_Iic_lt i
      (by rw [se, Ordinal.type_toType]) ((not_le.mp sm).le.trans_eq se.symm))).trans_eq se
    apply ih _ (lt.trans_eq hk) (T i) <;> first | exact lt.le.trans sz | rfl

omit [CompactSpace X] [T2Space X] in
theorem inter_cl {U A : Set X} {x : X} (hu : IsOpen U) (hx : x ∈ U)
    (hc : x ∈ closure A) : x ∈ closure (U ∩ A) := by
  apply mem_closure_iff.mpr
  intro V hv hx'
  obtain ⟨z,⟨hz,hz'⟩,ha⟩ := mem_closure_iff.mp hc _ (hv.inter hu) ⟨hx',hx⟩
  exact ⟨z,hz,hz',ha⟩


theorem tame (hs : Short X) {M : Set X} (hm : M.Countable) : #(closure M) ≤ 𝔠 := by
  classical
  let D := closure '' 𝒫 M
  have hd : #D ≤ 𝔠 := by
    refine mk_image_le.trans ?_
    rw [mk_powerset]
    exact power_le_power_left (OfNat.ofNat_ne_zero 2) (le_aleph0_iff_set_countable.mpr hm)
  have test : TestFamily (closure M) D := by
    intro K sub U hu hne
    obtain ⟨G, hg, ⟨x,hx,hg'⟩, hgu⟩ := closed_ball U hu hne
    refine ⟨closure (G ∩ M), ⟨_,inter_subset_right,rfl⟩, isClosed_closure, ?_,
      inter_subset_right.trans ((closure_mono inter_subset_left).trans hgu)⟩
    exact ⟨x,hx,inter_cl hg hg' (sub hx)⟩
  let restriction (f : C(X, ℝ)) (a : M) := f a
  have get (v : range restriction) : ∃ f : C(X, ℝ), restriction f = v.val := v.2
  choose g hg using get
  have small : #(range g) ≤ 𝔠 := mk_range_le.trans ((mk_set_le (range restriction)).trans
    (arrow_bound (le_aleph0_iff_set_countable.mpr hm) mk_real.le))
  have inj : InjOn (part (closure M) (range g)) (closure M) := by
    intro x hx y hy hxy
    by_contra hn
    obtain ⟨f, hf, hf', _⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x)) (isClosed_singleton (x := y)) (disjoint_singleton.mpr hn)
    let v : range restriction := ⟨_,mem_range_self f⟩
    have e : EqOn (g v) f (closure M) :=
      Set.EqOn.closure (fun z hz => congrFun (hg v) ⟨z,hz⟩) (g v).continuous f.continuous
    have h : x ∈ part (closure M) (range g) y := hxy.le (part_self hx _)
    have h0 : f x = 0 := hf (mem_singleton _)
    have h1 : f y = 1 := hf' (mem_singleton _)
    exact zero_ne_one (α := ℝ) (h0.symm.trans ((e hx).symm.trans
      ((h.2 _ (mem_range_self v)).trans ((e hy).trans h1))))
  rw [← mk_image_eq_of_injOn _ _ inj]
  exact projections hs isClosed_closure hd test _ small

/- An omega-one sequence avoiding p has a point other than p in
the closure of an initial segment and in the closure of every tail. -/
theorem overlap (hs : Short X) (p : X) (f : W → X) (hne : ∀ i, f i ≠ p) :
    ∃ i, ∃ y ∈ closure (f '' Iio i), y ≠ p ∧ ∀ j, y ∈ closure (f '' Ici j) := by
  classical
  have : Nonempty W := Order.cof_ne_zero_iff.mp (aleph0_pos.trans bigW).ne'
  let T (i : W) := closure (f '' Ici i)
  have mt : Antitone T := fun _ _ hij => closure_mono (image_mono (Ici_subset_Ici.mpr hij))
  have aux : ∃ y ∈ ⋂ i, T i, y ≠ p := by
    by_contra! h
    apply eventually_eq hs bigW p f _ hne
    intro U hu hp
    have hd : Disjoint Uᶜ (⋂ i, T i) :=
      disjoint_left.mpr fun x hx hm => hx (by rwa [h x hm])
    obtain ⟨i, hi⟩ := hu.isClosed_compl.isCompact.elim_directed_family_closed T
      (fun _ => isClosed_closure) hd
      (fun a b => ⟨max a b, mt (le_max_left _ _), mt (le_max_right _ _)⟩)
    exact ⟨i, fun j hj => Classical.byContradiction fun hn =>
      disjoint_left.mp hi hn (subset_closure ⟨j,hj,rfl⟩)⟩
  obtain ⟨y, hy, hyp⟩ := aux
  obtain ⟨U,V,hu,hv,hyu,hpv,hd⟩ := t2_separation hyp
  let F (i : W) := closure (f '' Ici i ∩ U)
  have cl (i : W) : IsClosed (F i) := isClosed_closure
  have anti : Antitone F := fun _ _ hij =>
    closure_mono (inter_subset_inter_left _ (image_mono (Ici_subset_Ici.mpr hij)))
  let K := ⋂ i, F i
  have hmk : y ∈ K := mem_iInter.mpr fun i => by
    rw [show F i = closure (U ∩ f '' Ici i) by unfold F; rw [inter_comm]]
    exact inter_cl hu hyu (mem_iInter.mp hy i)
  obtain ⟨q,hq,B,hb,base⟩ := countable_pi hs (isClosed_iInter cl) ⟨y,hmk⟩
  choose G go gm gs using fun n => closed_ball (B n) (hb n).1 (hb n).2
  have pb (R : Set X) (hr : IsOpen R) (hx : q ∈ R) :
      ∃ n, K ∩ closure (G n) ⊆ R := by
    obtain ⟨n, hn⟩ := base _ hr hx
    exact ⟨n,(inter_subset_inter_right _ (gs n)).trans hn⟩
  obtain ⟨i,hi⟩ := capture hs bigW F cl anti rfl hq (fun n => closure (G n))
    (fun _ => isClosed_closure) pb
  have pick (n : ℕ) : ∃ j : W, i ≤ j ∧ f j ∈ U ∧ f j ∈ G n := by
    obtain ⟨x,hx,hx'⟩ := gm n
    obtain ⟨_,hg,⟨j,hj,rfl⟩,hj'⟩ :=
      mem_closure_iff.mp (mem_iInter.mp hx i) (G n) (go n) hx'
    exact ⟨j,hj,hj',hg⟩
  choose a ha hm hg using pick
  obtain ⟨k,hk⟩ := bound bigW a
  let R := closure (range (f ∘ a))
  have sub : R ⊆ F i := closure_mono (by
    rintro _ ⟨n,rfl⟩
    exact ⟨⟨a n, ha n,rfl⟩, hm n⟩)
  obtain ⟨z,hz,hzk⟩ := hi R isClosed_closure sub (fun n =>
    ⟨f (a n),subset_closure (mem_range_self (f := f ∘ a) n),subset_closure (hg n)⟩)
  have hh : f '' Ici i ∩ U ⊆ Vᶜ := fun _ h h' => disjoint_left.mp hd h.2 h'
  have hzu : z ∈ Vᶜ := closure_minimal hh hv.isClosed_compl (sub hz)
  refine ⟨k,z,closure_mono ?_ hz, fun e => hzu (e.symm ▸ hpv), fun j =>
    closure_mono inter_subset_left (mem_iInter.mp hzk j)⟩
  rintro _ ⟨n,rfl⟩
  exact ⟨a n,hk n,rfl⟩

theorem small_separation (hs : Short X) (p : X) :
    ∃ D : Set (Set X), #D ≤ 𝔠 ∧ (∀ U ∈ D, IsOpen U ∧ p ∈ U) ∧
      ∀ y, y ≠ p → ∃ U ∈ D, y ∉ U := by
  classical
  let N := {U : Set X | IsOpen U ∧ p ∈ U}
  by_contra h
  have avoid (D : Set (Set X)) (hd : #D ≤ 𝔠) (hn : D ⊆ N) :
      ∃ y, y ≠ p ∧ ∀ U ∈ D, y ∈ U := by
    by_contra! hn'
    exact h ⟨D,hd,fun _ hu => hn hu,hn'⟩
  have select (y : X) : ∃ U ∈ N, y ≠ p → y ∉ closure U := by
    by_cases e : y = p
    · exact ⟨univ,⟨isOpen_univ,trivial⟩,fun he => (he e).elim⟩
    obtain ⟨U,V,hu,hv,hpu,hyv,hd⟩ := t2_separation (Ne.symm e)
    have huv : U ⊆ Vᶜ := fun _ hu' hv' => disjoint_left.mp hd hu' hv'
    exact ⟨U,⟨hu,hpu⟩,fun _ hcl => closure_minimal huv hv.isClosed_compl hcl hyv⟩
  choose U hu sep using select
  let A (i : W) (g : ∀ j, j < i → X) := closure (range fun j : Iio i => g j j.2)
  let D (i : W) (g : ∀ j, j < i → X) :=
    ⋃ j : Iic i, U '' A j (fun k hk => g k (hk.trans_le j.2))
  have sm (i : W) (g : ∀ j, j < i → X) : #(D i g) ≤ 𝔠 := by
    apply union_bound
    · exact (mk_set_le _).trans (sizeW.le.trans aleph_one_le_continuum)
    · intro j
      have := (smallW j.val).to_subtype
      exact mk_image_le.trans (tame hs (countable_range _))
  have sub (i : W) (g : ∀ j, j < i → X) : D i g ⊆ N := by
    refine iUnion_subset fun _ => ?_
    rintro _ ⟨y,_,rfl⟩
    exact hu y
  obtain ⟨f,hf⟩ := steps (I := W) (Y := X)
    (fun i g x => x ≠ p ∧ ∀ V ∈ D i g, x ∈ V)
    (fun i g => avoid _ (sm i g) (sub i g))
  obtain ⟨i,y,hy,hne,hcl⟩ := overlap hs p f fun i => (hf i).1
  apply sep y hne
  refine closure_mono ?_ (hcl i)
  rintro _ ⟨j,hj,rfl⟩
  refine (hf j).2 _ (mem_iUnion.mpr ⟨⟨i,hj⟩,y,?_,rfl⟩)
  have inc : f '' Iio i ⊆ range (fun k : Iio i => f k.val) := by
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨⟨k,hk⟩,rfl⟩
  exact closure_mono inc hy

theorem closed_of_countable (hs : Short X) (H : Set X)
    (hc : ∀ A ⊆ H, A.Countable → closure A ⊆ H) : IsClosed H := by
  classical
  apply closure_subset_iff_isClosed.mp
  intro p hp
  by_contra hn
  have sep (A : Set X) : ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      (p ∉ closure A → Disjoint (closure A) (closure V)) := by
    by_cases h : p ∈ closure A
    · exact ⟨univ,isOpen_univ,trivial,fun e => (e h).elim⟩
    obtain ⟨T,ht,ht',htA⟩ := exists_mem_nhds_isClosed_subset
      (isClosed_closure.isOpen_compl.mem_nhds h)
    exact ⟨interior T,isOpen_interior,mem_interior_iff_mem_nhds.mpr ht,fun _ =>
      disjoint_left.mpr fun _ ha hv => htA (closure_minimal interior_subset ht' hv) ha⟩
  choose V vo vp vd using sep
  let P (i : W) (g : ∀ j, j < i → X) := range fun j : Iio i => g j j.2
  have pick (i : W) (g : ∀ j, j < i → X) :
      ∃ x ∈ H, ∀ j : Iic i, x ∈ closure (V (P j (fun k hk => g k (hk.trans_le j.2)))) := by
    let B (j : Iic i) := V (P j (fun k hk => g k (hk.trans_le j.2)))
    have aux (s : Finset (Iic i)) : ∃ x ∈ H, ∀ j ∈ s, x ∈ B j := by
      obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp hp (⋂ j ∈ s, B j)
        (isOpen_biInter_finset fun _ _ => vo _) (mem_iInter₂.mpr fun _ _ => vp _)
      exact ⟨x,hx',mem_iInter₂.mp hx⟩
    choose a ha ha' using aux
    have : Countable (Iic i) := by
      rw [← insert_Iio]
      exact ((smallW i).insert i).to_subtype
    obtain ⟨x,hx,h⟩ := isClosed_closure.isCompact.inter_iInter_nonempty
      (s := closure (range a)) (fun j => closure (B j)) (fun _ => isClosed_closure)
      (fun s => ⟨a s,subset_closure (mem_range_self _),
        mem_iInter₂.mpr fun j hj => subset_closure (ha' s j hj)⟩)
    exact ⟨x,hc _ (range_subset_iff.mpr ha) (countable_range _) hx,mem_iInter.mp h⟩
  obtain ⟨f,hf⟩ := steps (I := W) (Y := X) (fun i g x =>
    x ∈ H ∧ ∀ j : Iic i, x ∈ closure (V (P j (fun k hk => g k (hk.trans_le j.2))))) pick
  obtain ⟨i,y,hy,_,ht⟩ := overlap hs p f fun i e => hn (e ▸ (hf i).1)
  let A := P i (fun j _ => f j)
  have ha : A.Countable := by
    have := (smallW i).to_subtype
    exact countable_range _
  have sub : A ⊆ H := range_subset_iff.mpr fun j => (hf _).1
  have inc : f '' Iio i ⊆ A := by
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨⟨k,hk⟩,rfl⟩
  have tail : f '' Ici i ⊆ closure (V A) := by
    rintro _ ⟨j,hj,rfl⟩
    exact (hf j).2 ⟨i,hj⟩
  exact disjoint_left.mp (vd A (fun hm => hn (hc _ sub ha hm))) (closure_mono inc hy)
    (closure_minimal tail isClosed_closure (ht i))

/- A closing-off argument using only countable subsets at each stage. -/
def css {Y : Type} (s : Set Y) := {t : Set Y | t ⊆ s ∧ t.Countable}

theorem css_bound {Y : Type} {s : Set Y} (h : #s ≤ 𝔠) : #(css s) ≤ 𝔠 := by
  let code (t : css s) : {u : Set s // #u ≤ ℵ₀} :=
    ⟨Subtype.val ⁻¹' t.val, le_aleph0_iff_set_countable.mpr
      (t.2.2.preimage Subtype.val_injective)⟩
  have inj : Injective code := by
    intro t u e
    have eq : (Subtype.val : s → Y) ⁻¹' t.val = Subtype.val ⁻¹' u.val := congrArg Subtype.val e
    apply Subtype.ext
    ext y
    by_cases hy : y ∈ s
    · exact Set.ext_iff.mp eq ⟨y,hy⟩
    · exact iff_of_false (fun ht => hy (t.2.1 ht)) (fun hu => hy (u.2.1 hu))
  exact (mk_le_of_injective inj).trans ((mk_bounded_set_le s ℵ₀).trans
    ((power_le_power_right (max_le h aleph0_le_continuum)).trans_eq continuum_power_aleph0))

theorem cardinal_bound (hs : Short X) : #X ≤ 𝔠 := by
  classical
  choose U us un usep using small_separation hs
  let N (s : Set X) := ⋃ x : s, U x
  let rich (s : Set X) := (∀ A ∈ css s, closure A ⊆ s) ∧
    ∀ D ∈ css (N s), (⋃₀ D)ᶜ.Nonempty → (s \ ⋃₀ D).Nonempty
  let Small := {s : Set X // #s ≤ 𝔠}
  have extend (s : Small) : ∃ t : Small,
      (∀ A ∈ css s.val, closure A ⊆ t.val) ∧
      ∀ D ∈ css (N s.val), (⋃₀ D)ᶜ.Nonempty → (t.val \ ⋃₀ D).Nonempty := by
    let J := {D ∈ css (N s.val) | (⋃₀ D)ᶜ.Nonempty}
    have hj : #J ≤ 𝔠 := (mk_le_mk_of_subset (sep_subset _ _)).trans
      (css_bound (union_bound _ s.2 fun x => us x))
    choose z hz using fun d : J => d.2.2
    let L := ⋃ a : css s.val, closure a.val
    have hl : #L ≤ 𝔠 := union_bound _ (css_bound s.2) (fun a => tame hs a.2.2)
    have h : #(L ∪ range z : Set X) ≤ 𝔠 := (mk_union_le _ _).trans
      ((add_le_add hl (mk_range_le.trans hj)).trans_eq continuum_add_self)
    refine ⟨⟨_,h⟩,fun A ha x hx => Or.inl (mem_iUnion.mpr ⟨⟨A,ha⟩,hx⟩),fun D hd he => ?_⟩
    let d : J := ⟨D,hd,he⟩
    exact ⟨z d, Or.inr (mem_range_self _), hz d⟩
  let prev (i : W) (g : ∀ j, j < i → Small) : Small :=
    ⟨⋃ j : Iio i, (g j j.2).val,
      union_bound _ ((mk_set_le _).trans (sizeW.le.trans aleph_one_le_continuum))
        (fun j => (g j j.2).2)⟩
  obtain ⟨f,hf⟩ := steps (I := W) (Y := Small)
    (fun i g t => (∀ A ∈ css (prev i g).val, closure A ⊆ t.val) ∧
       ∀ D ∈ css (N (prev i g).val), (⋃₀ D)ᶜ.Nonempty → (t.val \ ⋃₀ D).Nonempty)
    (fun i g => extend (prev i g))
  let H := ⋃ i, (f i).val
  let P (i : W) := (prev i fun j _ => f j).val
  have stage (A : Set X) (ha : A ⊆ H) (ct : A.Countable) : ∃ i, A ⊆ P i := by
    have := ct.to_subtype
    choose a h using fun x : A => mem_iUnion.mp (ha x.2)
    obtain ⟨i,hi⟩ := bound bigW a
    exact ⟨i,fun x hx => mem_iUnion.mpr ⟨⟨_,hi ⟨x,hx⟩⟩,h ⟨x,hx⟩⟩⟩
  have hr : rich H := by
    constructor
    · rintro A ⟨sub,ct⟩
      obtain ⟨i,hi⟩ := stage A sub ct
      exact ((hf i).1 A ⟨hi,ct⟩).trans (subset_iUnion (fun j => (f j).val) i)
    · rintro D ⟨sub,ct⟩ he
      choose a h using fun V : D => mem_iUnion.mp (sub V.2)
      have := ct.to_subtype
      obtain ⟨i,hi⟩ := stage (range fun V => (a V).val)
        (range_subset_iff.mpr fun V => (a V).2) (countable_range _)
      have inc : D ⊆ N (P i) := fun V hv => mem_iUnion.mpr
        ⟨⟨_,hi (mem_range_self ⟨V,hv⟩)⟩,h ⟨V,hv⟩⟩
      obtain ⟨x,hx,hx'⟩ := (hf i).2 D ⟨inc,ct⟩ he
      exact ⟨x,mem_iUnion.mpr ⟨i,hx⟩,hx'⟩
  have hcl := closed_of_countable hs H (fun A sub ct => hr.1 A ⟨sub,ct⟩)
  have all : H = univ := by
    apply eq_univ_of_forall
    intro p
    by_contra hn
    choose V hv he using fun x : H => usep x.val p (fun e => hn (e.symm ▸ x.2))
    obtain ⟨t, ht⟩ := hcl.isCompact.elim_finite_subcover V
      (fun x => (un _ _ (hv x)).1)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(un _ _ (hv ⟨x,hx⟩)).2⟩)
    let D := V '' (t : Set H)
    have hd : D ∈ css (N H) := by
      refine ⟨?_,t.finite_toSet.countable.image _⟩
      rintro _ ⟨x,_,rfl⟩
      exact mem_iUnion.mpr ⟨x,hv x⟩
    have hp : p ∈ (⋃₀ D)ᶜ := by
      rintro hm
      obtain ⟨_,⟨x,_,rfl⟩,hx⟩ := mem_sUnion.mp hm
      exact he x hx
    obtain ⟨x,hx,hx'⟩ := hr.2 D hd ⟨p,hp⟩
    obtain ⟨a,ha,ham⟩ := mem_iUnion₂.mp (ht hx)
    exact hx' (mem_sUnion.mpr ⟨V a,⟨a,ha,rfl⟩,ham⟩)
  have hsize : #H ≤ 𝔠 := union_bound _ (sizeW.le.trans aleph_one_le_continuum) (fun i => (f i).2)
  simpa only [all, mk_univ] using hsize

end BP472
end

theorem Conjectures.BookProblems.BookProblem472 : (by
  classical
  exact
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
          (∀ (x : (X)) (A : Set (X)), x ∉ A → (Cardinal.aleph 1) ≤ (Cardinal.mk A) → Cardinal.IsRegular ((Cardinal.mk A)) → ¬ (∀ U : Set X, IsOpen U → x ∈ U → (Cardinal.mk (A \ U : Set X)) < (Cardinal.mk A))) → (Cardinal.mk X) ≤ Cardinal.continuum) := by
  intro X t hT hC h
  exact BP472.cardinal_bound (X := X) h
