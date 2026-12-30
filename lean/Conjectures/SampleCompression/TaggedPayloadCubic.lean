import Mathlib

namespace TaggedPayload

def works (k b : ℕ) : Prop :=
    ∀ (P : Type) [Finite P], ∃ decode : Finset P → Bool × Finset P,
      ∀ S : Finset P, S.card = b+1 → ∀ T ⊆ S, T.card ≤ k →
        ∀ i : Bool, ∃ U : Finset P, T ⊆ U ∧ U ⊆ S ∧ U.card ≤ b ∧ decode U = (i,T)

def gap (T : Finset ℕ) (x : ℕ) : ℕ := (T.filter (· < x)).card

def support (T U : Finset ℕ) : Finset ℕ := (U \ T).image (gap T)

end TaggedPayload


namespace TaggedPayload
open Finset
variable {P : Type} [LinearOrder P]

def cutRank (S : Finset P) (x : P) : ℕ := (S.filter (· < x)).card

lemma cutRank_mono {S : Finset P} {x y : P} (hx : x ∈ S) (hxy : x < y) :
    cutRank S x < cutRank S y := by
  refine card_lt_card ⟨?_,?_⟩
  · intro z hz
    obtain ⟨hz,hzx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hzx.trans hxy⟩
  · intro h
    exact lt_irrefl x (mem_filter.mp (h (mem_filter.mpr ⟨hx,hxy⟩))).2

lemma cutRank_inj (S : Finset P) : Set.InjOn (cutRank S) (S : Set P) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · exact ((cutRank_mono hx h).ne he).elim
  · exact h
  · exact ((cutRank_mono hy h).ne he.symm).elim

def blockIn (U : Finset P) (i m : ℕ) : Finset P :=
  U.filter (fun x => cutRank U x ∈ Ico i (i + m))

lemma blockIn_card_le (U : Finset P) (i m : ℕ) :
    (blockIn U i m).card ≤ m := by
  have h : (blockIn U i m).card ≤ (Ico i (i + m)).card := by
    apply card_le_card_of_injOn (cutRank U)
    · exact fun _ hx => (mem_filter.mp hx).2
    · exact (cutRank_inj U).mono (fun _ hx => (mem_filter.mp hx).1)
  simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using h

lemma inserted_block {T A : Finset P} {i : ℕ} (h : Disjoint T A)
    (ha : ∀ x ∈ A, cutRank T x = i) :
    blockIn (T ∪ A) i A.card = A := by
  symm
  refine eq_of_subset_of_card_le ?_ (blockIn_card_le _ _ _)
  intro x hx
  have ht : (A.filter (· < x)).card < A.card := by
    refine card_lt_card ⟨filter_subset _ _,fun hs => ?_⟩
    exact lt_irrefl x (mem_filter.mp (hs hx)).2
  refine mem_filter.mpr ⟨mem_union_right _ hx,?_⟩
  rw [mem_Ico, cutRank, filter_union,
    card_union_of_disjoint (disjoint_filter_filter h), show (T.filter (· < x)).card = i from ha x hx]
  omega

end TaggedPayload


namespace TaggedPayload

open Finset

lemma gap_lt {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : gap S x < S.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun h => lt_irrefl x (mem_filter.mp (h hx)).2⟩

lemma gap_inj (S : Finset ℕ) : Set.InjOn (gap S) (S : Set ℕ) := cutRank_inj S

lemma gap_image (S : Finset ℕ) : S.image (gap S) = range S.card := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (gap_lt hx)
  · rw [card_range, card_image_of_injOn (gap_inj S)]

lemma index_cut {j y : ℕ} {f : ℕ → ℕ} (hf : StrictMono f) :
    let J := (range j).filter (fun r => f r < y)
    J = range J.card := by
  intro J
  refine eq_of_subset_of_card_le ?_ (by rw [card_range])
  intro r hr
  obtain ⟨hrj,hrf⟩ := mem_filter.mp hr
  have hsub : range (r+1) ⊆ J := by
    intro a ha
    have har : a ≤ r := Nat.le_of_lt_succ (mem_range.mp ha)
    exact mem_filter.mpr ⟨mem_range.mpr (har.trans_lt (mem_range.mp hrj)),
      (hf.monotone har).trans_lt hrf⟩
  have h := card_le_card hsub
  rw [card_range] at h
  exact mem_range.mpr h

lemma gap_iff {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) :
    gap S x < gap S y ↔ x < y := by
  refine ⟨fun h => lt_of_not_ge fun he => ?_, cutRank_mono hx⟩
  rcases he.eq_or_lt with e|hl
  · exact h.ne (congrArg _ e.symm)
  · exact h.not_ge (le_of_lt (cutRank_mono hy hl))

end TaggedPayload


namespace TaggedPayload

open Finset

lemma select_cuts (S : Finset ℕ) (j : ℕ) (p : ℕ → ℕ) (hp : Monotone p)
    (hz : p 0 = 0) (hl : j+p (j+1) = S.card) :
    ∃ T ⊆ S, T.card = j ∧ ∀ x ∈ S, x ∉ T →
      gap T x + p (gap T x) ≤ gap S x ∧ gap S x < gap T x + p (gap T x + 1) := by
  let f : ℕ → ℕ := fun i => i + p (i+1)
  have hf : StrictMono f := by
    intro r s h
    exact Nat.add_lt_add_of_lt_of_le h (hp (Nat.succ_le_succ h.le))
  have he : ∀ r ∈ range j, ∃ x ∈ S, gap S x = f r := by
    intro r hr
    apply mem_image.mp
    rw [gap_image, mem_range, ← hl]
    exact hf (mem_range.mp hr)
  choose! g hg hrank using he
  have hi : Set.InjOn g (range j : Set ℕ) := by
    intro a ha b hb hab
    apply hf.injective
    rw [← hrank a ha, ← hrank b hb, hab]
  let T := (range j).image g
  have hT : T ⊆ S := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact hg r hr
  have ht : T.card = j := (card_image_of_injOn hi).trans (card_range j)
  refine ⟨T,hT,ht,?_⟩
  intro x hx hnx
  let J := (range j).filter fun r => f r < gap S x
  have hcut : T.filter (· < x) = J.image g := by
    ext z
    constructor
    · intro hz'
      obtain ⟨hzT,hzx⟩ := mem_filter.mp hz'
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hzT
      refine mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,?_⟩,rfl⟩
      rw [← hrank r hr]
      exact (gap_iff (hg r hr) hx).mpr hzx
    · intro hz'
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hz'
      obtain ⟨hrj,hr'⟩ := mem_filter.mp hr
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨r,hrj,rfl⟩,(gap_iff (hg r hrj) hx).mp ?_⟩
      rwa [hrank r hrj]
  have hh : gap T x = J.card := by
    rw [gap, hcut, card_image_of_injOn (hi.mono (filter_subset _ _))]
  have hJ : J = range (gap T x) := by
    rw [hh]
    exact index_cut hf
  have hij : gap T x ≤ j := by
    rw [hh]
    exact (card_le_card (filter_subset _ _)).trans_eq (card_range j)
  constructor
  · cases heq : gap T x with
    | zero => simp [hz]
    | succ r =>
      have hmem : r ∈ J := by rw [hJ, heq, mem_range]; omega
      have hlt : r + p (r+1) < gap S x := (mem_filter.mp hmem).2
      omega
  · rcases hij.eq_or_lt with hj|hj
    · rw [hj, hl]
      exact gap_lt hx
    · have hnot : gap T x ∉ J := by rw [hJ]; simp
      have hle : gap S x ≤ f (gap T x) :=
        le_of_not_gt (fun hgt => hnot (mem_filter.mpr ⟨mem_range.mpr hj,hgt⟩))
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hj' := mem_range.mpr hj
      have he' : x = g (gap T x) :=
        gap_inj S hx (hg _ hj') (heq.trans (hrank _ hj').symm)
      exact hnx (mem_image.mpr ⟨_,hj',he'.symm⟩)

end TaggedPayload


namespace TaggedPayload
open Finset
variable {P : Type} [LinearOrder P]

def gapDecode (k : ℕ) (U : Finset P) : Bool × Finset P :=
  if U.card ≤ k then (false,U)
  else
    let q := U.card - (k+1)
    (true,U \ blockIn U (q % (k+1)) (U.card - q / (k+1)))

lemma decoder_recovers {k i : ℕ} {T A : Finset P}
    (hi : i < k+1) (h : Disjoint T A) (ha : ∀ x ∈ A, cutRank T x = i)
    (hm : A.card = k+1+i+k*T.card) :
    gapDecode k (T ∪ A) = (true,T) := by
  have hU : (T ∪ A).card = T.card + A.card := card_union_of_disjoint h
  have hl : k < (T ∪ A).card := by omega
  have he : (T ∪ A).card - (k+1) = i + (k+1)*T.card := by
    rw [add_mul,one_mul]
    omega
  have hp : 0 < k+1 := Nat.succ_pos _
  rw [gapDecode, ite_eq_right hl.not_ge]
  dsimp only
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi, zero_add,
    show (T ∪ A).card - T.card = A.card by omega, inserted_block h ha,
    union_sdiff_cancel_right h]

lemma large_gap {k : ℕ} {S T : Finset P}
    (hs : S.card = k+(k+1)^3+1) (ht : T ⊆ S) (hj : T.card ≤ k) :
    ∃ i < k+1, (k+1)^2 ≤ ((S \ T).filter (fun x => cutRank T x = i)).card := by
  have hf : ∀ x ∈ S \ T, cutRank T x ∈ range (k+1) := by
    intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans hj))
  have hbound : (range (k+1)).card * (k+1)^2 ≤ (S \ T).card := by
    rw [card_range,card_sdiff_of_subset ht, hs, ← pow_succ', show 2+1=3 by rfl]
    omega
  obtain ⟨i,hi,hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hf
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) hbound
  exact ⟨i,mem_range.mp hi,hc⟩

lemma true_code {k : ℕ} {S T : Finset P}
    (hs : S.card = k+(k+1)^3+1) (ht : T ⊆ S) (hj : T.card ≤ k) :
    ∃ U : Finset P, T ⊆ U ∧ U ⊆ S ∧ U.card ≤ k+(k+1)^3 ∧ gapDecode k U = (true,T) := by
  obtain ⟨i,hi,hc⟩ := large_gap hs ht hj
  have hm : k+1+i+k*T.card ≤ (k+1)^2 := by
    have hmul := Nat.mul_le_mul_left k hj
    rw [show (k+1)^2 = k+1+k+k*k by ring]
    omega
  obtain ⟨A,hA,he⟩ := exists_subset_card_eq (hm.trans hc)
  have ha : A ⊆ S \ T := hA.trans (filter_subset _ _)
  have h : Disjoint T A := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (ha hy)).2 hx
  refine ⟨T ∪ A,subset_union_left,union_subset ht (ha.trans sdiff_subset),?_,
    decoder_recovers hi h (fun _ hx => (mem_filter.mp (hA hx)).2) he⟩
  rw [card_union_of_disjoint h, he]
  exact Nat.add_le_add hj (hm.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))

lemma upper (k : ℕ) : works k (k+(k+1)^3) := by
  intro Q hQ
  let _ := Fintype.ofFinite Q
  let _ := LinearOrder.lift' (Fintype.equivFin Q) (Fintype.equivFin Q).injective
  refine ⟨gapDecode k, ?_⟩
  intro S hs T ht hj i
  cases i with
  | false => exact ⟨T,Subset.rfl,ht,hj.trans (Nat.le_add_right _ _),by rw [gapDecode,ite_eq_left hj]⟩
  | true => exact true_code hs ht hj

end TaggedPayload


namespace TpRam

open Filter Finset

variable {C : Type} [Finite C]

noncomputable def uf : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

theorem uniform_choice {P : ℕ → C → Prop} (h : ∀ i, ∃ c, P i c) :
    ∃ c, ∀ᶠ i in uf, P i c := by
  unfold uf
  have hf : ∃ᶠ i in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), ∃ c, P i c :=
    (Eventually.of_forall h).frequently
  obtain ⟨c,hc⟩ := frequently_exists.mp hf
  exact ⟨c, Ultrafilter.frequently_iff_eventually.mp hc⟩

def stable (f : Finset ℕ → C) (c : C) : ℕ → Finset ℕ → Prop
  | 0, T => f T = c
  | r+1, T => ∀ᶠ x in uf, stable f c r (insert x T)

theorem stable_choice (f : Finset ℕ → C) (r : ℕ) (T : Finset ℕ) :
    ∃ c, stable f c r T := by
  induction r generalizing T with
  | zero => exact ⟨f T,rfl⟩
  | succ r ih =>
    simp only [stable]
    exact uniform_choice (fun x => ih (insert x T))

omit [Finite C] in
theorem extend_coloring (f : Finset ℕ → C) (a : ℕ → C)
    (ha : ∀ r, stable f (a r) r ∅) (b m : ℕ) :
    ∃ S : Finset ℕ, S.card = m ∧
      ∀ T ⊆ S, ∀ r : ℕ, T.card + r ≤ b → stable f (a (T.card+r)) r T := by
  induction m with
  | zero =>
    refine ⟨∅,rfl,?_⟩
    intro T hT r _
    rw [subset_empty.mp hT, card_empty, zero_add]
    exact ha r
  | succ m ih =>
    obtain ⟨S,hS,good⟩ := ih
    have hx : ∀ᶠ x in uf, ∀ i ∈ S, i < x := by
      apply (eventually_all_finset S).mpr
      intro i _
      exact (eventually_gt_atTop i).filter_mono (Ultrafilter.of_le atTop)
    have hu : ∀ᶠ x in uf, ∀ T ∈ S.powerset, ∀ r ∈ range (b+1),
        T.card + (r+1) ≤ b → stable f (a (T.card+(r+1))) r (insert x T) := by
      refine (eventually_all_finset _).mpr fun T hT => ?_
      refine (eventually_all_finset _).mpr fun r _ => ?_
      by_cases h : T.card + (r+1) ≤ b
      · have hb := good T (mem_powerset.mp hT) (r+1) h
        rw [stable] at hb
        exact hb.mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ hh => (h hh).elim
    have : uf.NeBot := by unfold uf; infer_instance
    obtain ⟨x,hx,hu⟩ := (hx.and hu).exists
    have nx : x ∉ S := fun h => lt_irrefl x (hx x h)
    refine ⟨insert x S, by rw [card_insert_of_notMem nx,hS],?_⟩
    intro T hT r hr
    by_cases h : x ∈ T
    · have hs : T.erase x ⊆ S := by
        intro u hu
        exact (mem_insert.mp (hT (mem_erase.mp hu).2)).resolve_left (mem_erase.mp hu).1
      have he : T.card + r = (T.erase x).card + (r+1) := by
        rw [card_erase_of_mem h]
        have := card_pos.mpr ⟨x,h⟩
        omega
      rw [he] at hr ⊢
      simpa only [insert_erase h] using
        hu (T.erase x) (mem_powerset.mpr hs) r (mem_range.mpr (by omega)) hr
    · exact good T (fun i hi =>
        (mem_insert.mp (hT hi)).resolve_left (by rintro rfl; exact h hi)) r hr

theorem monochromatic (f : Finset ℕ → C) (b : ℕ) :
    ∃ (S : Finset ℕ) (a : ℕ → C), S.card = b ∧ ∀ T ⊆ S, f T = a T.card := by
  choose a ha using fun r => stable_choice f r ∅
  obtain ⟨S,hS,h⟩ := extend_coloring f a ha b b
  refine ⟨S,a,hS,fun T ht => ?_⟩
  exact h T ht 0 ((card_le_card ht).trans_eq hS)

theorem finite_monochromatic (f : ℕ → Finset ℕ → C) (b : ℕ) :
    ∃ (S : Finset ℕ) (m : ℕ) (a : ℕ → C), S.card = b ∧ S ⊆ range m ∧
      ∀ T ⊆ S, f m T = a T.card := by
  have hh (T : Finset ℕ) : ∃ c, ∀ᶠ m in uf, f m T = c :=
    uniform_choice (fun m => ⟨f m T, rfl⟩)
  choose g hg using hh
  obtain ⟨S,a,hS,ha⟩ := monochromatic g b
  have hu : ∀ᶠ m in uf, ∀ i ∈ S, i < m := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    exact (eventually_gt_atTop i).filter_mono (Ultrafilter.of_le atTop)
  have hb : ∀ᶠ m in uf, ∀ T ∈ S.powerset, f m T = g T :=
    (eventually_all_finset _).mpr fun T _ => hg T
  have : uf.NeBot := by unfold uf; infer_instance
  obtain ⟨m,hm,hc⟩ := (hu.and hb).exists
  refine ⟨S,m,a,hS,fun i hi => mem_range.mpr (hm i hi),fun T ht => ?_⟩
  exact (hc T (mem_powerset.mpr ht)).trans (ha T ht)

end TpRam


namespace TaggedPayload

open Finset

theorem restrict_decode {k b : ℕ} (h : works k b) (m : ℕ) :
    ∃ D : Finset ℕ → Bool × Finset ℕ, ∀ S ⊆ range m, S.card = b+1 →
      ∀ T ⊆ S, T.card ≤ k → ∀ i : Bool, ∃ U, T ⊆ U ∧ U ⊆ S ∧ U.card ≤ b ∧
        D U = (i,T) := by
  let p := fun x : ℕ => x ∈ range m
  let e := Function.Embedding.subtype p
  have ef {T : Finset ℕ} (hT : T ⊆ range m) :
      (Finset.subtype p T).map e = T :=
    Finset.subtype_map_of_mem (p := p) (fun _ h => hT h)
  have ec {T : Finset ℕ} (hT : T ⊆ range m) : (Finset.subtype p T).card = T.card :=
    (card_map e).symm.trans (congrArg Finset.card (ef hT))
  obtain ⟨d,hd⟩ := h (↥(range m))
  let D (U : Finset ℕ) := ((d (Finset.subtype p U)).1, (d (Finset.subtype p U)).2.map e)
  refine ⟨D,?_⟩
  intro S hS hc T hT ht i
  have hm : T ⊆ range m := hT.trans hS
  obtain ⟨V,htv,hvs,hv,hdv⟩ :=
    hd (Finset.subtype p S) ((ec hS).trans hc) (Finset.subtype p T)
      (subtype_mono hT) ((ec hm).trans_le ht) i
  refine ⟨V.map e, ?_, ?_, by rwa [card_map], ?_⟩
  · have hv' := map_subset_map (f := e) |>.mpr htv
    rwa [ef hm] at hv'
  · have hv' := map_subset_map (f := e) |>.mpr hvs
    rwa [ef hS] at hv'
  · have he : Finset.subtype p (V.map e) = V := by
      ext x
      rw [mem_subtype]
      exact mem_map' e
    dsimp only [D]
    rw [he,hdv,ef hm]

end TaggedPayload


namespace TaggedPayload

open Finset

abbrev RamColor (k : ℕ) := Bool × ↥(range (k+1)) × ↥((range (k+1)).powerset)

def ramColor (k : ℕ) (U : Finset ℕ) (w : Bool × Finset ℕ) : RamColor k :=
  if h : w.2.card ≤ k then
    (w.1, ⟨w.2.card,mem_range.mpr (by omega)⟩, ⟨support w.2 U, by
      apply mem_powerset.mpr
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr ((card_filter_le _ _).trans_lt (by omega))⟩)
  else (false, ⟨0,mem_range.mpr (by omega)⟩, ⟨∅,mem_powerset.mpr (empty_subset _)⟩)

def unpack {k : ℕ} (c : RamColor k) : Bool × ℕ × Finset ℕ :=
  (c.1,c.2.1.val,c.2.2.val)

lemma ramsey {k b : ℕ} (h : works k b) :
    ∃ (S : Finset ℕ) (code : ℕ → Bool × ℕ × Finset ℕ), S.card = b+1 ∧
      ∀ T ⊆ S, T.card ≤ k → ∀ i : Bool, ∃ U, T ⊆ U ∧ U ⊆ S ∧ U.card ≤ b ∧
        code U.card = (i,T.card,support T U) := by
  choose d hd using restrict_decode h
  obtain ⟨S,m,a,hS,hm,ha⟩ :=
    TpRam.finite_monochromatic (fun m U => ramColor k U (d m U)) (b+1)
  refine ⟨S,fun n => unpack (a n),hS,?_⟩
  intro T hT ht i
  obtain ⟨U,htu,hus,hu,hdU⟩ := hd m S hm hS T hT ht i
  refine ⟨U,htu,hus,hu,?_⟩
  change unpack (a U.card) = _
  rw [← ha U hus,hdU]
  simp only [ramColor, ht, dite_true, unpack]

end TaggedPayload


namespace TaggedPayload
open Finset

lemma works_imp_le {k b : ℕ} (h : works k b) : k ≤ b := by
  by_contra! hk
  obtain ⟨decode,hdecode⟩ := h (Fin (b+1))
  have hs : (univ : Finset (Fin (b+1))).card = b+1 := by simp
  obtain ⟨U,hU,_,hc,_⟩ :=
    hdecode univ hs univ Subset.rfl (hs.le.trans hk) false
  have hu := card_le_card hU
  omega

end TaggedPayload


namespace TaggedPayload
open Finset

lemma build_families {k b : ℕ} (hkb : k ≤ b)
    (hR : ∃ (S : Finset ℕ) (code : ℕ → Bool × ℕ × Finset ℕ), S.card = b+1 ∧
      ∀ T ⊆ S, T.card ≤ k → ∀ i : Bool, ∃ U, T ⊆ U ∧ U ⊆ S ∧ U.card ≤ b ∧
        code U.card = (i,T.card,support T U))
    (hP : ∀ (S V : Finset ℕ) (j d : ℕ), j ≤ S.card → V ⊆ range (j+1) →
       S.card ≤ j+d*V.card → ∃ T ⊆ S, T.card = j ∧
       ∀ U ⊆ S, T ⊆ U → support T U ⊆ V ∧ U.card ≤ j + d * (support T U).card) :
    ∃ (L : ℕ → Finset ℕ) (D : ℕ → Finset ℕ),
    (∀ j ∈ Icc ((k+1)/2) k, ∀ j' ∈ Icc ((k+1)/2) k, j ≠ j' → Disjoint (L j) (L j')) ∧
    (∀ j ∈ Icc ((k+1)/2) k, ∀ l ∈ L j, l ≤ b ∧ (D l).Nonempty ∧
       D l ⊆ range (j+1) ∧ l ≤ j + (8*(b+1)/k+1) * (D l).card) ∧
    (∀ j ∈ Icc ((k+1)/2) k, ∀ V ⊆ range (j+1),
       b+1 ≤ j+(8*(b+1)/k+1)*V.card → ∃ l ∈ L j, D l ⊆ V) := by
  classical
  obtain ⟨S,code,hS,hcode⟩ := hR
  let d := 8*(b+1)/k+1
  let D := fun l => (code l).2.2
  let L := fun j => (range (b+1)).filter (fun l =>
    (code l).2.1 = j ∧ (D l).Nonempty ∧ D l ⊆ range (j+1) ∧
    l ≤ j + d * (D l).card)
  refine ⟨L,D,?_,?_,?_⟩
  · intro j _ j' _ hne
    apply disjoint_left.mpr
    intro l hl hl'
    exact hne ((mem_filter.mp hl).2.1.symm.trans (mem_filter.mp hl').2.1)
  · intro j _ l hl
    obtain ⟨hlb,_,hrest⟩ := mem_filter.mp hl
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hlb), hrest⟩
  · intro j hj V hV hsize
    have hjk := (mem_Icc.mp hj).2
    obtain ⟨T,ht,htc,hu⟩ := hP S V j d (by omega) hV (hS.le.trans hsize)
    obtain ⟨U,htu,hus,hb,he⟩ := hcode T ht (htc.le.trans hjk) (!(code j).1)
    rw [htc] at he
    obtain ⟨hsub,hcard⟩ := hu U hus htu
    have hne : U.card ≠ j := by
      intro hh
      have htag := congrArg Prod.fst he
      rw [hh] at htag
      exact Bool.not_ne_self _ htag.symm
    have hpos : (support T U).Nonempty := by
      apply card_pos.mp
      by_contra! hzero
      rw [Nat.eq_zero_of_le_zero hzero,mul_zero,add_zero] at hcard
      have hle := card_le_card htu
      omega
    refine ⟨U.card,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb),?_⟩,?_⟩
    · dsimp only [D]
      rw [he]
      exact ⟨rfl,hpos,hsub.trans hV,hcard⟩
    · dsimp only [D]
      rw [he]
      exact hsub

end TaggedPayload


open Finset
namespace TaggedPayload

lemma weight_one_support {D A : Finset ℕ} (hD : D ⊆ A) :
    (∑ V ∈ A.powerset, if D ⊆ V then (1 : ℝ) else 0) =
       (A.powerset.card : ℝ) * (1/2 : ℝ)^D.card := by
  have h : A.powerset.filter (fun V => D ⊆ V) = Icc D A := by
    ext V
    simp only [mem_filter, mem_powerset, mem_Icc, and_comm]
  rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_one, card_Icc_finset hD, card_powerset]
  push_cast
  rw [one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity),
    ← pow_add, Nat.sub_add_cancel (card_le_card hD)]

lemma avg_support (A L : Finset ℕ) (D : ℕ → Finset ℕ)
    (hD : ∀ l ∈ L, D l ⊆ A) :
    (∑ V ∈ A.powerset, ((L.filter (fun l => D l ⊆ V)).card : ℝ)) =
       (A.powerset.card : ℝ) * ∑ l ∈ L, (1/2 : ℝ)^(D l).card := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun l hl => weight_one_support (hD l hl)

lemma avg_subset_size (A : Finset ℕ) :
    (∑ V ∈ A.powerset, (V.card : ℝ)) =
       (A.powerset.card : ℝ) * ((A.card : ℝ)/2) := by
  have hw := avg_support A A (fun l => {l}) (fun _ hl => singleton_subset_iff.mpr hl)
  refine (sum_congr rfl ?_).trans (hw.trans ?_)
  · intro V hV
    have he : A.filter (fun l => ({l} : Finset ℕ) ⊆ V) = V := by
      ext l
      simp only [mem_filter, singleton_subset_iff]
      exact and_iff_right_of_imp (fun hl => mem_powerset.mp hV hl)
    rw [he]
  · simp only [card_singleton, pow_one, sum_const, nsmul_eq_mul]
    ring

end TaggedPayload



open Finset
namespace TaggedPayload

lemma drop_one_point {k b d j : ℕ} (hd : 8 * (b+1) ≤ d * k)
    (L : Finset ℕ) (D : ℕ → Finset ℕ)
    (hn : ∀ l ∈ L, (D l).Nonempty)
    (hcov : ∀ V ⊆ range (j+1), b+1 ≤ j+d*V.card → ∃ l ∈ L, D l ⊆ V)
    (V : Finset ℕ) (hV : V ⊆ range (j+1)) :
    8*V.card ≤ k + 8*(L.filter (fun l => D l ⊆ V)).card := by
  classical
  let B := L.filter (fun l => D l ⊆ V)
  let x (l : ℕ) := if h : l ∈ L then (hn l h).choose else 0
  let W := V \ B.image x
  have hW : W ⊆ V := sdiff_subset
  have hsmall : j + d*W.card < b+1 := by
    by_contra! h
    obtain ⟨l,hl,hD⟩ := hcov W (hW.trans hV) h
    have hx : x l ∈ D l := by
      simp only [x, dite_eq_left hl]
      exact (hn l hl).choose_spec
    have hlB : l ∈ B := mem_filter.mpr ⟨hl,hD.trans hW⟩
    exact (mem_sdiff.mp (hD hx)).2 (mem_image_of_mem x hlB)
  have hm : d * (8*W.card) < d * k := by
    refine lt_of_lt_of_le ?_ hd
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
  have hcard : V.card ≤ W.card + B.card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_image_le (f := x)) _)
  have hx := Nat.lt_of_mul_lt_mul_left hm
  change 8*V.card ≤ k + 8*B.card
  omega

end TaggedPayload



open Finset
namespace TaggedPayload

lemma geometric_layers (m : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ i ∈ range m, (1/2 : ℝ)^(i/d)) ≤ 2*d := by
  let g := fun i : ℕ => (1/2 : ℝ)^(i/d)
  have h1 : (∑ i ∈ range d, g i) = (d : ℝ) := by
    calc
      _ = ∑ _ ∈ range d, (1 : ℝ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [show g i = (1/2 : ℝ)^(i/d) from rfl, Nat.div_eq_of_lt (mem_range.mp hi), pow_zero]
      _ = _ := by simp
  have hs : (∑ i ∈ range (d + m), g i) = (d : ℝ) + (∑ i ∈ range m, g i) * (1/2) := by
    rw [sum_range_add, h1, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [g, Nat.add_div_left _ hd, pow_succ]
  have hin : (∑ i ∈ range m, g i) ≤ (∑ i ∈ range (d + m), g i) := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _))
      (fun i _ _ => by unfold g; positivity)
  rw [hs] at hin
  change (∑ i ∈ range m, g i) ≤ 2*d
  linarith

lemma all_length_weight {k b d : ℕ} (hkb : k ≤ b) (hd : 0 < d) :
    (∑ l ∈ range (b+1), (1/2 : ℝ)^((l-k)/d)) ≤ (k : ℝ) + 2*d := by
  have he : b+1 = k + (b+1-k) := by omega
  conv_lhs => rw [he, sum_range_add]
  apply add_le_add
  · apply le_of_eq
    calc
      _ = ∑ _ ∈ range k, (1 : ℝ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [Nat.sub_eq_zero_of_le (mem_range.mp hi).le, Nat.zero_div, pow_zero]
      _ = (k : ℝ) := by simp
  · simpa only [Nat.add_sub_cancel_left] using geometric_layers (b+1-k) hd

end TaggedPayload



open Finset
namespace TaggedPayload

lemma row_weight {k b d j : ℕ} (hd : 8 * (b+1) ≤ d * k) (hd0 : 0 < d)
    (hj : j ∈ Icc ((k+1)/2) k) (L : Finset ℕ) (D : ℕ → Finset ℕ)
    (hsize : ∀ l ∈ L, l ≤ b ∧ (D l).Nonempty ∧ D l ⊆ range (j+1) ∧
      l ≤ j + d * (D l).card)
    (hcov : ∀ V ⊆ range (j+1), b+1 ≤ j+d*V.card → ∃ l ∈ L, D l ⊆ V) :
    (k : ℝ) ≤ 8 * ∑ l ∈ L, (1/2 : ℝ)^((l-k)/d) := by
  let A := range (j+1)
  let P := A.powerset
  let B (V : Finset ℕ) := L.filter (fun l => D l ⊆ V)
  have ht : (∑ V ∈ P, 8 * (V.card : ℝ)) ≤
      ∑ V ∈ P, ((k : ℝ) + 8 * ((B V).card : ℝ)) := by
    refine sum_le_sum fun V hV => ?_
    exact_mod_cast drop_one_point hd L D (fun l hl => (hsize l hl).2.1) hcov
      V (mem_powerset.mp hV)
  have hs : (∑ V ∈ P, ((B V).card : ℝ)) =
      P.card * ∑ l ∈ L, (1/2 : ℝ)^(D l).card :=
    avg_support A L D (fun l hl => (hsize l hl).2.2.1)
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hs] at ht
  unfold P at ht
  rw [avg_subset_size] at ht
  have hp : 0 < (A.powerset.card : ℝ) := by
    rw [card_powerset]
    positivity
  have hj' : 2 * k ≤ 4 * A.card := by
    have := (mem_Icc.mp hj).1
    unfold A
    rw [card_range]
    omega
  have hjr : 2 * (k : ℝ) ≤ 4 * (A.card : ℝ) := by exact_mod_cast hj'
  calc
    (k : ℝ) ≤ 8 * ∑ l ∈ L, (1/2 : ℝ)^(D l).card := by
      apply le_of_mul_le_mul_left _ hp
      linarith [mul_le_mul_of_nonneg_left hjr hp.le]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun l hl => ?_) (by norm_num)
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      have hx := (hsize l hl).2.2.2
      have hle : l-k ≤ d * (D l).card := by
        have := (mem_Icc.mp hj).2
        omega
      exact (Nat.div_le_div_right hle).trans (Nat.mul_div_cancel_left _ hd0).le

end TaggedPayload



open Finset
namespace TaggedPayload

lemma cubic_count {k b : ℕ} (hk : 1 ≤ k) (hkb : k ≤ b)
    (L : ℕ → Finset ℕ) (D : ℕ → Finset ℕ)
    (hdis : ∀ j ∈ Icc ((k+1)/2) k, ∀ j' ∈ Icc ((k+1)/2) k, j ≠ j' → Disjoint (L j) (L j'))
    (hsize : ∀ j ∈ Icc ((k+1)/2) k, ∀ l ∈ L j, l ≤ b ∧ (D l).Nonempty ∧
       D l ⊆ range (j+1) ∧ l ≤ j + (8*(b+1)/k+1) * (D l).card)
    (hcov : ∀ j ∈ Icc ((k+1)/2) k, ∀ V ⊆ range (j+1),
       b+1 ≤ j+(8*(b+1)/k+1)*V.card → ∃ l ∈ L j, D l ⊆ V) :
    k^3 ≤ 2048*b := by
  let J := Icc ((k+1)/2) k
  let d := 8*(b+1)/k+1
  let W (l : ℕ) := (1/2 : ℝ)^((l-k)/d)
  have hd0 : 0 < d := Nat.succ_pos _
  have hd : 8*(b+1) ≤ d*k :=
    ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (8*(b+1)/k))).le
  have hp : (J : Set ℕ).PairwiseDisjoint L := by
    intro i hi j hj hij
    exact hdis i hi j hj hij
  have hJ : J.biUnion L ⊆ range (b+1) := by
    intro l hl
    obtain ⟨j,hj,hjl⟩ := mem_biUnion.mp hl
    exact mem_range.mpr (Nat.lt_succ_of_le (hsize j hj l hjl).1)
  have ht : (J.card : ℝ)*k ≤ 8*((k : ℝ) + 2*d) := by
    calc
      _ = ∑ _ ∈ J, (k : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ J, 8 * ∑ l ∈ L j, W l :=
        sum_le_sum fun j hj => row_weight hd hd0 hj (L j) D (hsize j hj) (hcov j hj)
      _ = 8 * ∑ l ∈ J.biUnion L, W l := by rw [sum_biUnion hp, mul_sum]
      _ ≤ 8 * ∑ l ∈ range (b+1), W l := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hJ ?_) (by norm_num)
        exact fun l _ _ => by unfold W; positivity
      _ ≤ _ := mul_le_mul_of_nonneg_left (all_length_weight hkb hd0) (by norm_num)
  have htn : J.card*k ≤ 8*(k+2*d) := by exact_mod_cast ht
  have hlen : k ≤ 2*J.card := by unfold J; rw [Nat.card_Icc]; omega
  have hsq : k^2 ≤ 16*k + 32*d := by
    nlinarith only [htn, Nat.mul_le_mul_right k hlen]
  have hdk : d*k ≤ 17*b := by
    unfold d
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self (8*(b+1)) k
    omega
  by_cases h : k ≤ 32
  · have he : k^2 ≤ 32^2 := Nat.pow_le_pow_left h _
    nlinarith only [Nat.mul_le_mul_right k he, hkb, Nat.zero_le b]
  · have h' : 32 ≤ k := by omega
    nlinarith only [Nat.mul_le_mul_right k hsq, Nat.mul_le_mul_right (k^2) h', hdk, Nat.zero_le b]

end TaggedPayload



namespace TaggedPayload
open Finset

lemma gap_step (V : Finset ℕ) (r : ℕ) :
    gap V (r+1) = gap V r + if r ∈ V then 1 else 0 := by
  unfold gap
  by_cases hr : r ∈ V
  · have hv : V.filter (· < r+1) = insert r (V.filter (· < r)) := by
      ext x
      rw [mem_filter,mem_insert,mem_filter]
      constructor
      · rintro ⟨hx,hx'⟩
        by_cases he : x = r
        · exact Or.inl he
        · exact Or.inr ⟨hx,by omega⟩
      · rintro (rfl | ⟨hx,hx'⟩)
        · exact ⟨hr, Nat.lt_succ_self _⟩
        · exact ⟨hx,by omega⟩
    rw [hv,card_insert_of_notMem (by simp),ite_eq_left hr]
  · have hv : V.filter (· < r+1) = V.filter (· < r) := by
      ext x
      rw [mem_filter,mem_filter]
      constructor
      · rintro ⟨hx,hx'⟩
        have hne : x ≠ r := fun he => hr (he ▸ hx)
        exact ⟨hx,by omega⟩
      · exact fun h => ⟨h.1,Nat.lt_succ_of_lt h.2⟩
    rw [hv,ite_eq_right hr,add_zero]

lemma packing (hc : ∀ (S : Finset ℕ) (j : ℕ) (p : ℕ → ℕ), Monotone p →
    p 0 = 0 → j+p (j+1) = S.card →
    ∃ T ⊆ S, T.card = j ∧ ∀ x ∈ S, x ∉ T →
      gap T x + p (gap T x) ≤ gap S x ∧ gap S x < gap T x + p (gap T x + 1)) :
    ∀ (S V : Finset ℕ) (j d : ℕ), j ≤ S.card → V ⊆ range (j+1) →
       S.card ≤ j+d*V.card → ∃ T ⊆ S, T.card = j ∧
       ∀ U ⊆ S, T ⊆ U → support T U ⊆ V ∧ U.card ≤ j + d * (support T U).card := by
  intro S V j d hj hV hsize
  let p := fun r => min (S.card - j) (d * gap V r)
  have hp : Monotone p := by
    intro r t hrt
    refine min_le_min_left _ (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le hrt⟩
  have hzero : p 0 = 0 := by simp [p,gap]
  have hend : j + p (j+1) = S.card := by
    have hv : V.filter (· < j+1) = V :=
      filter_eq_self.mpr (fun _ hx => mem_range.mp (hV hx))
    dsimp only [p,gap]
    rw [hv]
    omega
  have hstep (r : ℕ) (hr : p r < p (r+1)) : r ∈ V ∧ p (r+1) ≤ p r + d := by
    dsimp only [p] at hr ⊢
    rw [gap_step, mul_add] at hr ⊢
    by_cases h : r ∈ V
    · rw [ite_eq_left h, mul_one] at hr ⊢
      exact ⟨h, by omega⟩
    · rw [ite_eq_right h,mul_zero] at hr
      omega
  obtain ⟨T,ht,htc,hcuts⟩ := hc S j p hp hzero hend
  refine ⟨T,ht,htc,?_⟩
  intro U hu htu
  have hloc {x : ℕ} (hx : x ∈ U \ T) :
      gap T x ∈ V ∧ gap T x + p (gap T x) ≤ gap S x ∧
        gap S x - (gap T x + p (gap T x)) < d := by
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hl,hr⟩ := hcuts x (hu hx) hx'
    obtain ⟨hin,hle⟩ := hstep (gap T x) (by omega)
    exact ⟨hin,hl,by omega⟩
  constructor
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (hloc hx).1
  · let f := fun x => (gap T x, gap S x - (gap T x + p (gap T x)))
    have hb : (U \ T).card ≤ (support T U ×ˢ range d).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        exact mem_product.mpr ⟨mem_image_of_mem (gap T) hx,mem_range.mpr (hloc hx).2.2⟩
      · intro x hx y hy he
        have hl := (hloc hx).2.1
        have hr := (hloc hy).2.1
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        apply cutRank_inj S (hu (mem_sdiff.mp hx).1) (hu (mem_sdiff.mp hy).1)
        change gap S x = gap S y
        rw [h₁] at hl h₂
        omega
    rw [card_product,card_range,Nat.mul_comm] at hb
    have hs := card_sdiff_add_card_eq_card htu
    omega

end TaggedPayload


open TaggedPayload

theorem Conjectures.SampleCompression.TaggedPayloadCubic : (by
  classical
  let works (k b : ℕ) : Prop :=
    ∀ (P : Type) [Finite P], ∃ decode : Finset P → Bool × Finset P,
      ∀ S : Finset P, S.card = b+1 → ∀ T ⊆ S, T.card ≤ k →
        ∀ i : Bool, ∃ U : Finset P, T ⊆ U ∧ U ⊆ S ∧ U.card ≤ b ∧ decode U = (i,T)
  exact ∃ C : ℕ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
    (∃ b : ℕ, b ≤ C*k^3 ∧ works k b) ∧
    (∀ b : ℕ, works k b → k^3 ≤ C*b)) := by
  refine ⟨2048, by decide, ?_⟩
  intro k hk
  constructor
  · refine ⟨k+(k+1)^3, ?_, upper k⟩
    have h₁ : k ≤ k^3 := by
      simpa using Nat.pow_le_pow_right hk (show 1 ≤ 3 by decide)
    have h₂ : (k+1)^3 ≤ (2*k)^3 :=
      Nat.pow_le_pow_left (by omega) 3
    rw [mul_pow] at h₂
    omega
  · intro b hb
    have hkb := works_imp_le hb
    obtain ⟨L,D,hd,hs,hc⟩ := build_families hkb (ramsey hb) (packing select_cuts)
    exact cubic_count hk hkb L D hd hs hc
