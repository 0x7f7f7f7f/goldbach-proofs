import Mathlib
import Conjectures.TriangleLogSaving.Rq09

/- SPDX-License-Identifier: Apache-2.0
   We use the verified RQ09 row construction and the RG02 stripe lemmas.
   The final conversion of the bit convention follows RQ01.

   Seven checked parity identities make position 157 rigid and the
   remaining seven positions interchangeable for mask existence. After
   the choice at 109 each remaining row sees at most one moving point,
   so the short-mask constraints reduce to Hall's marriage theorem. -/

namespace PrefixMatch
open Finset

def OnRows (P : (ℕ → ℕ) → Prop) (C : (ℕ → ℕ) → ℕ → Prop)
    (f : ℕ → ℕ) (S : Finset ℕ) := P f ∧ ∀ i ∈ S, C f i

def Move (L : Finset ℕ) (σ : ℕ → ℕ) : Prop :=
  (∀ x, x ∉ L → σ x = x) ∧ (∀ x ∈ L, σ x ∈ L) ∧ Set.InjOn σ (↑L : Set ℕ)

def Sw (f : ℕ → ℕ) (x y z : ℕ) : ℕ := f (Equiv.swap x y z)

end PrefixMatch

namespace PrefixMatch
open Finset
open scoped Classical

theorem localized (D A L : Finset ℕ) (row : ℕ → Finset ℕ)
    (P : (ℕ → ℕ) → Prop) (C : (ℕ → ℕ) → ℕ → Prop)
    (hsub : ∀ i ∈ A, row i ⊆ D)
    (htiny : ∀ i ∈ A, ∀ x ∈ L, x ∈ row i → ∀ y ∈ L, y ∈ row i → x = y)
    (hloc : ∀ g h : ℕ → ℕ, ∀ i ∈ A, (∀ x ∈ row i, g x = h x) → C g i → C h i)
    (f : ℕ → ℕ) (hf : P f)
    (hperm : ∀ σ, Move L σ → P (f ∘ σ)) :
    let R := A.filter fun i => row i ∩ L = ∅
    let N := fun x => L.filter fun y => OnRows P C (Sw f x y) (A.filter fun i => x ∈ row i)
    (∃ g : ℕ → ℕ, OnRows P C g A ∧ ∃ σ, Move L σ ∧ ∀ x ∈ D, g x = f (σ x)) ↔
      OnRows P C f R ∧ ∀ J ∈ L.powerset, J.card ≤ (J.biUnion N).card := by
  intro R N
  have swapMove (x y : ℕ) (hx : x ∈ L) (hy : y ∈ L) : Move L (Equiv.swap x y) := by
    refine ⟨?_,?_,(Equiv.swap x y).injective.injOn⟩
    · intro z hz
      exact Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hz).symm
        (ne_of_mem_of_not_mem hy hz).symm
    · intro z hz
      by_cases h : z = x
      · rw [h, Equiv.swap_apply_left]
        exact hy
      by_cases h' : z = y
      · rw [h', Equiv.swap_apply_right]
        exact hx
      rw [Equiv.swap_apply_of_ne_of_ne h h']
      exact hz
  have free (σ : ℕ → ℕ) (hm : Move L σ) (i : ℕ) (hi : row i ∩ L = ∅)
      (z : ℕ) (hz : z ∈ row i) : σ z = z := by
    apply hm.1 z
    intro hz'
    have h := mem_inter.mpr ⟨hz,hz'⟩
    rw [hi] at h
    exact notMem_empty _ h
  have eqSw (σ : ℕ → ℕ) (hm : Move L σ) (i : ℕ) (hi : i ∈ A)
      (x : ℕ) (hx : x ∈ L) (hxi : x ∈ row i) (z : ℕ) (hz : z ∈ row i) :
      Sw f x (σ x) z = f (σ z) := by
    unfold Sw
    by_cases h : z = x
    · rw [h,Equiv.swap_apply_left]
    have hz' : z ∉ L := fun hl => h (htiny i hi z hl hz x hx hxi)
    have hn : z ≠ σ x := (ne_of_mem_of_not_mem (hm.2.1 x hx) hz').symm
    rw [Equiv.swap_apply_of_ne_of_ne h hn,hm.1 z hz']
  constructor
  · rintro ⟨g,hg,σ,hm,hgσ⟩
    have hN (x : ℕ) (hx : x ∈ L) : σ x ∈ N x := by
      have hy := hm.2.1 x hx
      refine mem_filter.mpr ⟨hy,hperm _ (swapMove x (σ x) hx hy),?_⟩
      intro i hi
      obtain ⟨hi,hxi⟩ := mem_filter.mp hi
      refine hloc g _ i hi ?_ (hg.2 i hi)
      intro z hz
      exact (hgσ z (hsub i hi hz)).trans (eqSw σ hm i hi x hx hxi z hz).symm
    refine ⟨⟨hf,?_⟩,?_⟩
    · intro i hi
      obtain ⟨hi,hem⟩ := mem_filter.mp hi
      refine hloc g _ i hi ?_ (hg.2 i hi)
      intro z hz
      rw [hgσ z (hsub i hi hz),free σ hm i hem z hz]
    · intro J hJ
      have hJL := mem_powerset.mp hJ
      refine card_le_card_of_injOn σ ?_ (hm.2.2.mono hJL)
      intro x hx
      exact mem_biUnion.mpr ⟨x,hx,hN x (hJL hx)⟩
  · rintro ⟨hR,hall⟩
    have hh (t : Finset (↥L)) : t.card ≤ (t.biUnion fun x => N x.val).card := by
      have ht : t.image Subtype.val ⊆ L := by
        intro z hz
        obtain ⟨x,_,rfl⟩ := mem_image.mp hz
        exact x.property
      have h := hall _ (mem_powerset.mpr ht)
      rw [image_biUnion,card_image_of_injective _ Subtype.val_injective] at h
      exact h
    obtain ⟨u,hu,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective'
      (fun x : L => N x.val)).mp hh
    let σ (x : ℕ) := if hx : x ∈ L then u ⟨x,hx⟩ else x
    have hN (x : ℕ) (hx : x ∈ L) : σ x ∈ N x := by
      simpa only [σ,dite_eq_left hx] using hmem ⟨x,hx⟩
    have hm : Move L σ := by
      refine ⟨fun x hx => dite_eq_right hx,fun x hx => (mem_filter.mp (hN x hx)).1,?_⟩
      intro x hx y hy he
      have hx' : x ∈ L := hx
      have hy' : y ∈ L := hy
      simp only [σ,dite_eq_left hx',dite_eq_left hy'] at he
      exact congrArg Subtype.val (hu he)
    refine ⟨f ∘ σ,⟨hperm _ hm,?_⟩,σ,hm,fun _ _ => rfl⟩
    intro i hi
    by_cases hem : row i ∩ L = ∅
    · refine hloc f _ i hi ?_ (hR.2 i (mem_filter.mpr ⟨hi,hem⟩))
      exact fun z hz => congrArg f (free σ hm i hem z hz).symm
    · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hem
      obtain ⟨hxi,hx⟩ := mem_inter.mp hx
      have hc := (mem_filter.mp (hN x hx)).2.2 i (mem_filter.mpr ⟨hi,hxi⟩)
      exact hloc _ _ i hi (eqSw σ hm i hi x hx hxi) hc

end PrefixMatch

namespace PrefixMatch
open Finset

theorem moveSwap {L : Finset ℕ} {a j : ℕ} (ha : a ∈ L) (hj : j ∈ L) :
    Move L (Equiv.swap a j) := by
  have hfix : ∀ x, x ∉ L → Equiv.swap a j x = x := by
    intro x hx
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h.symm ▸ ha)) (fun h => hx (h.symm ▸ hj))
  refine ⟨hfix, ?_, (Equiv.swap a j).injective.injOn⟩
  intro x hx
  by_contra h
  exact h (((Equiv.swap a j).injective (hfix _ h)).symm ▸ hx)

theorem splitPerm (D L : Finset ℕ) (a : ℕ)
    (hl : L ⊆ D) (ha : a ∈ D) (ha' : a ∉ L)
    (f g : ℕ → ℕ) (h1 : D.image g = D.image f)
    (h2 : Set.InjOn f (↑D : Set ℕ)) (h3 : Set.InjOn g (↑D : Set ℕ))
    (he : ∀ x ∈ D, x ∉ insert a L → g x = f x) :
    ∃ j ∈ insert a L, ∃ σ, Move L σ ∧ ∀ x ∈ D, g x = Sw f a j (σ x) := by
  have him : ∀ x ∈ D, ∃ y ∈ D, f y = g x := by
    intro x hx
    apply mem_image.mp
    rw [← h1]
    exact mem_image_of_mem g hx
  choose! p hp heq using him
  let j := p a
  have hj : j ∈ D := hp a ha
  have hfa : f j = g a := heq a ha
  have hj' : j ∈ insert a L := by
    by_contra h
    have hja : j = a := h3 hj ha ((he j hj h).trans hfa)
    exact h (hja.symm ▸ mem_insert_self a L)
  let σ := fun x => if x ∈ D then Equiv.swap a j (p x) else x
  have hσ : ∀ x ∈ D, g x = Sw f a j (σ x) := by
    intro x hx
    simp only [σ, ite_eq_left hx, Sw, Equiv.swap_apply_self]
    exact (heq x hx).symm
  have hf : ∀ x, x ∉ L → σ x = x := by
    intro x hx
    unfold σ
    split
    next hxd =>
      by_cases hxa : x = a
      · subst x
        exact Equiv.swap_apply_right a j
      have hno : x ∉ insert a L := by
        intro h
        apply hx
        rw [← erase_insert ha']
        exact mem_erase.mpr ⟨hxa, h⟩
      have hxj : x ≠ j := by rintro rfl; exact hno hj'
      have hpx : p x = x := h2 (hp x hxd) hxd ((heq x hxd).trans (he x hxd hno))
      rw [hpx, Equiv.swap_apply_of_ne_of_ne hxa hxj]
    next => rfl
  have hi : Set.InjOn σ (↑D : Set ℕ) := by
    intro x hx y hy hxy
    apply h3 hx hy
    rw [hσ x hx, hσ y hy, hxy]
  refine ⟨j, hj', σ, ⟨hf, ?_, hi.mono (show (↑L : Set ℕ) ⊆ ↑D from hl)⟩, hσ⟩
  intro x hx
  have hxd := hl hx
  have hσd : σ x ∈ D := by
    unfold σ
    rw [ite_eq_left hxd]
    exact (moveSwap ha hj).2.1 _ (hp x hxd)
  by_contra h
  have hfix := hi hσd hxd (hf _ h)
  exact h (hfix.symm ▸ hx)

end PrefixMatch

/- The row encoding, noncollision lemma and tabulated row sets are from
   the verified JR11, JG11, RG02 and RQ09 developments. -/
namespace PrefixMatch
open Finset PhaseRows JR11Code JG11
open scoped Classical

def slots : Finset ℕ := {104, 111, 133, 158, 159, 161}
def seven := insert 109 slots
def eight := slots ∪ {109, 157}
noncomputable def target := RQ.B ∪ RQ.T
noncomputable def away := target.filter fun i => row i ∩ slots = ∅
noncomputable def initial := target.filter fun i => row i ∩ eight = ∅

lemma slotsIn : slots ⊆ D := by decide +kernel
lemma pos109 : 109 ∈ D := by decide
lemma sep109 : 109 ∉ slots := by decide
lemma pos157 : 157 ∈ D := by decide
lemma codeSeven : ∀ x ∈ seven, RGTwo.code x = 1 := by decide +kernel
lemma codeEighth : RGTwo.code 157 = 2 := by decide +kernel

lemma inTarget : target ⊆ range 175 := union_subset (filter_subset _ _) (filter_subset _ _)
lemma insideRow (i : ℕ) : row i ⊆ D := filter_subset _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma oneSlot : ∀ i ∈ target, ∀ x ∈ slots, x ∈ row i → ∀ y ∈ slots, y ∈ row i → x = y := by
  rw [target, RQ.cheap_eq, RQ.trio_eq, RQ.full]
  decide +kernel

def cheap (g : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ V ∈ (range 169).powerset, RQ.fits g i V ∧ V.card ≤ 73

lemma cheapLocal (g h : ℕ → ℕ) (i : ℕ) (_hi : i ∈ target)
    (he : ∀ x ∈ row i, g x = h x) (hgi : cheap g i) : cheap h i := by
  have hh : (row i).image g = (row i).image h := image_congr he
  simpa only [cheap, RQ.fits, hh] using hgi

def feasible (g : ℕ → ℕ) : Prop := ∃ m, RQ.valid g m

lemma rowsIff (g : ℕ → ℕ) (S : Finset ℕ) (hS : S ⊆ target) :
    RQ.short g S ↔ OnRows feasible cheap g S := by
  constructor
  · rintro ⟨m, hm, hc⟩
    exact ⟨⟨m, hm⟩, fun i hi =>
      ⟨m i, (hm.2.1 i (inTarget (hS hi))).1, (hm.2.1 i (inTarget (hS hi))).2, hc i hi⟩⟩
  · rintro ⟨⟨m, hm⟩, hc⟩
    have h : ∀ i, ∃ V, i ∈ range 175 →
        V ∈ (range 169).powerset ∧ RQ.fits g i V ∧ (i ∈ S → V.card ≤ 73) := by
      intro i
      by_cases hi : i ∈ S
      · obtain ⟨V, a,b,c⟩ := hc i hi
        exact ⟨V, fun _ => ⟨a,b,fun _ => c⟩⟩
      · exact ⟨m i, fun h' => ⟨(hm.2.1 i h').1, (hm.2.1 i h').2, fun h'' => (hi h'').elim⟩⟩
    choose r hr using h
    refine ⟨r, ⟨hm.1, fun i hi => ⟨(hr i hi).1, (hr i hi).2.1⟩, ?_⟩,
      fun i hi => (hr i (inTarget (hS hi))).2.2 hi⟩
    exact RQ.different hm.1.1 hm.1.2 (fun i hi => (hr i hi).2.1)

end PrefixMatch

namespace PrefixMatch
open Finset PhaseRows JR11Code JG11
open scoped Classical

lemma widen {A B : Finset ℕ} (hab : A ⊆ B) {σ : ℕ → ℕ} (h : Move A σ) :
    Move B σ := by
  refine ⟨fun x hx => h.1 x (fun hm => hx (hab hm)), ?_, ?_⟩
  · intro x hx
    by_cases ha : x ∈ A
    · exact hab (h.2.1 x ha)
    · rw [h.1 x ha]; exact hx
  · intro x _ y _ he
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · exact h.2.2 hx hy he
      · exact (hy (he.trans (h.1 y hy) ▸ h.2.1 x hx)).elim
    · rw [h.1 x hx] at he
      by_cases hy : y ∈ A
      · exact (hx (he.symm ▸ h.2.1 y hy)).elim
      · exact he.trans (h.1 y hy)

lemma SevenD : seven ⊆ D := insert_subset pos109 slotsIn
lemma inner : slots ⊆ seven := subset_insert _ _
lemma long : seven ⊆ eight := by
  intro x hx
  simp only [seven, mem_insert] at hx
  simp only [eight, mem_union, mem_insert, mem_singleton]
  tauto

noncomputable def offered (g : ℕ → ℕ) (x : ℕ) :=
  slots.filter fun y => RQ.short (Sw g x y) (target.filter fun i => x ∈ row i)

set_option maxHeartbeats 1100000 in
theorem resolve
    (accept : ∀ f, feasible f → ∀ σ, Move seven σ → feasible (f ∘ σ))
    (pin : ∀ f g, feasible f → feasible g → (∀ y ∈ D \ eight, g y = f y) → ∀ x ∈ seven, g 157 ≠ f x)
    (f : ℕ → ℕ) (hf : RQ.short f initial) :
    (∃ g : ℕ → ℕ, (∀ x ∈ D \ eight, g x = f x) ∧ RQ.short g target) ↔
    ∃ j ∈ seven, RQ.short (Sw f 109 j) away ∧
      ∀ J ∈ slots.powerset, J.card ≤ (J.biUnion (offered (Sw f 109 j))).card := by
  have hff : feasible f := ⟨hf.choose, hf.choose_spec.1⟩
  have hfB := hff.choose_spec.1
  have check (j : ℕ) (hj : j ∈ seven) :
      (∃ g : ℕ → ℕ, RQ.short g target ∧ ∃ σ, Move slots σ ∧ ∀ x ∈ D, g x = Sw f 109 j (σ x)) ↔
      RQ.short (Sw f 109 j) away ∧
        ∀ J ∈ slots.powerset, J.card ≤ (J.biUnion (offered (Sw f 109 j))).card := by
    have hp : feasible (Sw f 109 j) := accept f hff _ (moveSwap (mem_insert_self 109 slots) hj)
    have key := localized D target slots row feasible cheap (fun i _ => insideRow i)
      oneSlot cheapLocal (Sw f 109 j) hp (fun σ hσ => accept _ hp _ (widen inner hσ))
    have hh (x : ℕ) : offered (Sw f 109 j) x =
        slots.filter fun y => OnRows feasible cheap (Sw (Sw f 109 j) x y)
          (target.filter fun i => x ∈ row i) := by
      unfold offered
      exact filter_congr fun y _ => rowsIff _ _ (filter_subset _ _)
    have eq : offered (Sw f 109 j) = _ := funext hh
    rw [eq]
    simp_rw [fun g => rowsIff g target (Subset.refl target),
      rowsIff (Sw f 109 j) away (filter_subset _ _)]
    exact key
  constructor
  · rintro ⟨g, hgf, hg⟩
    have hgg : feasible g := ⟨hg.choose, hg.choose_spec.1⟩
    have hgB := hgg.choose_spec.1
    have he : ∀ x ∈ D, x ∉ insert 109 slots → g x = f x := by
      intro x hx hnot
      by_cases hu : x ∈ eight
      · have h157 : x = 157 := by
          simp only [eight, mem_union, mem_insert, mem_singleton] at hu
          simp only [mem_insert, not_or] at hnot
          tauto
        subst x
        have hh : g 157 ∈ D.image f := by
          rw [hfB.1, ← hgB.1]
          exact mem_image_of_mem _ pos157
        obtain ⟨y, hy, eq⟩ := mem_image.mp hh
        by_cases hm : y ∈ seven
        · exact (pin f g hff hgg hgf y hm eq.symm).elim
        have hye : y ∉ eight ∨ y = 157 := by
          simp only [eight, mem_union, mem_insert, mem_singleton, not_or, seven] at hm ⊢
          by_cases he : y = 157
          · exact Or.inr he
          · exact Or.inl ⟨hm.2,hm.1,he⟩
        rcases hye with no | rfl
        · have hgo := hgf y (mem_sdiff.mpr ⟨hy,no⟩)
          exact (no ((hgB.2 hy pos157 (hgo.trans eq)).symm ▸
            (show 157 ∈ eight by decide))).elim
        · exact eq.symm
      · exact hgf x (mem_sdiff.mpr ⟨hx,hu⟩)
    obtain ⟨j,hj,σ,hσ,hmatch⟩ :=
      splitPerm D slots 109 slotsIn pos109 sep109 f g (hgB.1.trans hfB.1.symm) hfB.2 hgB.2 he
    exact ⟨j,hj,(check j hj).mp ⟨g,hg,σ,hσ,hmatch⟩⟩
  · rintro ⟨j, hj, hj'⟩
    obtain ⟨g,hg,σ,hσ,h⟩ := (check j hj).mpr hj'
    refine ⟨g, ?_, hg⟩
    intro x hx
    obtain ⟨hD, hn⟩ := mem_sdiff.mp hx
    have hn' : x ∉ seven := fun hh => hn (long hh)
    rw [h x hD, hσ.1 x (fun hh => hn' (inner hh))]
    exact congrArg f ((moveSwap (mem_insert_self 109 slots) hj).1 x hn')

end PrefixMatch

/- This seven-column certificate combines the RQ09 rows. Its evaluation
   and double-counting argument adapt RGTwo.chain_eval and force_zero
   from the Apache-2.0 RG02 development. -/
namespace PrefixMatch
open Finset PhaseRows JR11Code JG11
open scoped Classical

def matrixCol (i : ℕ) : ℕ :=
  ([0x200000a000000000000000000000000000, 0x2c000002000000100000000000000000000000000,
    0xc000002000000000000000000000000000000000, 0x28000000000000100000000000000000000000000,
    0x4000000000000100000000000000000000000000, 0xc00000000000a100000000000000000000000000,
    0x200000a000000000000000000000000000, 0x800000200000a000000000000000000000000000,
    0x24000000000000100000000000000000000000000, 0x800000200000a000000000000000000000000000,
    0xc00000200000a100000000000000000000000000, 0x800000000000a100000000000000000000000000,
    0x4000002000008100000000000000000000000000, 0x100000000000000000000000000,
    0x2000000200000a100000000000000000000000000, 0xa100000000000000000000000000,
    0x4000002000000000000000000000000000000000, 0x400000000000a000000000000000000000000000,
    0x2000000200000a100000000000000000000000000, 0x2000000000000a100000000000000000000000000,
    0x400000200000a000000000000000000000000000, 0x800000200000a000000000000000000000000000,
    0x2100000000000000000000000000, 0x24000000000000000000000000000000000000000,
    0x2c000002000000100000000000000000000000000, 0x400000200000a100000000000000000000000000,
    0x2800000200000a000000000000000000000000000, 0xc000000000000000000000000000000000000000,
    0xc00000200000a000000000000000000000000000, 0xc000000000000000000000000000000000000000,
    0x2800000000000a000000000000000000000000000, 0xc00000200000a100000000000000000000000000,
    0x400000000000a100000000000000000000000000, 0x2000000000000a000000000000000000000000000,
    0x2c00000000000a000000000000000000000000000, 0x2c000002000000000000000000000000000000000,
    0x2c000002000000100000000000000000000000000, 0x2000000200000a100000000000000000000000000,
    0x24000002000000000000000000000000000000000, 0x20000002000000100000000000000000000000000,
    0x20000002000000100000000000000000000000000, 0x2000000200000a100000000000000000000000000,
    0x2c00000200000a100000000000000000000000000, 0x8000000000000000000000000000000000000000,
    0x24000002000000100000000000000000000000000, 0x2c00000000000a100000000000000000000000000,
    0x2c000002000000000000000000000000000000000, 0xc000002000000000000000000000000000000000,
    0x400000200000a100000000000000000000000000, 0xc000000000000000000000000000000000000000,
    0x2800000200000a100000000000000000000000000, 0x2c000002000000000000000000000000000000000,
    0x20000002000000100000000000000000000000000, 0x28000002000002000000000000000000000000000,
    0x2c00000200000a100000000000000000000000000, 0x24000000000000000000000000000000000000000,
    0x4000002000000000000000000000000000000000, 0x28000002000000100000000000000000000000000,
    0x8000000000000000000000000000000000000000, 0x2800000000000a100000000000000000000000000,
    0x800000200000a100000000000000000000000000, 0x800000200000a100000000000000000000000000,
    0x2c00000200000a100000000000000000000000000, 0x2800000000000a000000000000000000000000000,
    0x2800000000000a000000000000000000000000000, 0x400000000000a100000000000000000000000000,
    0x400000200000a100000000000000000000000000, 0x28000002000002100000000000000000000000000,
    0x800000200000a000000000000000000000000000, 0xc000002000008000000000000000000000000000,
    0x2c000002000008100000000000000000000000000, 0x2000000000000000000000000000,
    0x28000000000000000000000000000000000000000, 0x2000000100000000000000000000000000,
    0x28000000000000000000000000000000000000000, 0x2400000200000a000000000000000000000000000,
    0x2400000200000a000000000000000000000000000, 0x0,
    0x4000000000000000000000000000000000000000, 0x2000000100000000000000000000000000,
    0x2800000000000a000000000000000000000000000, 0x2000000100000000000000000000000000,
    0x28000000000000000000000000000000000000000, 0x28000002000000000000000000000000000000000,
    0x4000002000008000000000000000000000000000, 0x2c00000200000a100000000000000000000000000,
    0x2c000000000000100000000000000000000000000, 0x200000a100000000000000000000000000,
    0x20000002000000000000000000000000000000000, 0x4000000000000100000000000000000000000000,
    0x2c00000200000a000000000000000000000000000, 0x2400000000000a100000000000000000000000000,
    0x800000200000a000000000000000000000000000, 0x2400000200000a000000000000000000000000000,
    0x24000002000000100000000000000000000000000, 0x8000002000000000000000000000000000000000,
    0x2c000000000000000000000000000000000000000, 0x100000000000000000000000000,
    0xc00000000000a000000000000000000000000000, 0xa100000000000000000000000000,
    0x8000000000000000000000000000000000000000, 0x2c000000000000000000000000000000000000000,
    0x20000002000000000000000000000000000000000, 0x20000002000000000000000000000000000000000,
    0x28000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000,
    0x20000002000000100000000000000000000000000, 0x2000000000000a100000000000000000000000000,
    0x28000002000000100000000000000000000000000, 0x4000002000000000000000000000000000000000,
    0x2c000000000000100000000000000000000000000, 0x200000a100000000000000000000000000,
    0x2000000000000a100000000000000000000000000, 0xc00000000000a100000000000000000000000000,
    0x800000200000a100000000000000000000000000, 0x8000000000000000000000000000000000000000,
    0x200000a000000000000000000000000000, 0x2800000200000a000000000000000000000000000,
    0x24000002000000000000000000000000000000000, 0x2400000000000a100000000000000000000000000,
    0x2400000000000a000000000000000000000000000, 0x4000002000000100000000000000000000000000,
    0x8000002000000000000000000000000000000000, 0x28000000000000100000000000000000000000000,
    0x2c00000200000a000000000000000000000000000, 0x2400000200000a100000000000000000000000000,
    0x2c000002000000000000000000000000000000000, 0x4000000000000100000000000000000000000000,
    0x2400000200000a000000000000000000000000000, 0x2400000000000a100000000000000000000000000,
    0x8000002000000000000000000000000000000000, 0xa100000000000000000000000000,
    0x2000000100000000000000000000000000, 0x4000000000002100000000000000000000000000,
    0x24000002000008100000000000000000000000000, 0x24000002000002000000000000000000000000000,
    0x28000000000002000000000000000000000000000, 0x2400000200000a000000000000000000000000000,
    0xc00000200000a100000000000000000000000000, 0x2c000000000000000000000000000000000000000,
    0x24000002000000100000000000000000000000000, 0x8000002000000000000000000000000000000000,
    0x4000000000000100000000000000000000000000, 0x28000002000000000000000000000000000000000,
    0x2400000200000a000000000000000000000000000, 0x400000200000a100000000000000000000000000,
    0x24000002000000100000000000000000000000000, 0x2c000000000002100000000000000000000000000,
    0x2800000200000a100000000000000000000000000, 0x2800000000000a000000000000000000000000000,
    0x2c000000000000000000000000000000000000000, 0xc00000000000a000000000000000000000000000,
    0x2c00000000000a000000000000000000000000000, 0x2c000000000000000000000000000000000000000,
    0x4000002000000000000000000000000000000000, 0x28000002000000100000000000000000000000000,
    0xa100000000000000000000000000, 0x24000002000000100000000000000000000000000,
    0x800000200000a000000000000000000000000000, 0xc00000200000a100000000000000000000000000,
    0x2000000000000000000000000000, 0x4000002000002100000000000000000000000000,
    0xc000002000008100000000000000000000000000, 0x800000000000a100000000000000000000000000,
    0x100000000000000000000000000, 0x8000002000000100000000000000000000000000,
    0x0, 0x24000002000000000000000000000000000000000,
    0xc00000200000a100000000000000000000000000, 0x2800000000000a000000000000000000000000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0 ] : List ℕ).getD i 0
def accum (y : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun i a => (if (incident y).testBit i then matrixCol i else 0) ^^^ a) 0
def allSlots : ℕ := 4019129513549022031998110308716703997377854308352

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
lemma incidence : ∀ y ∈ D, accum y (List.range 175) =
    (if y ∈ seven then unit y else 0) ^^^
       ((if y = 5 then allSlots else 0) ^^^ (if y = 157 then allSlots else 0)) := by
  decide +kernel

lemma slotDigit : ∀ x ∈ seven, allSlots.testBit x = true := by decide +kernel

lemma accumEval {y : ℕ} (hy : y ∈ D) (x : ℕ) (l : List ℕ) (hl : l.Nodup) :
    dig (accum y l) x = ∑ i ∈ l.toFinset, if y ∈ row i then dig (matrixCol i) x else 0 := by
  induction l with
  | nil => simp [accum, digit_zero]
  | cons i l ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, sum_insert (by simpa using hi)]
    change dig ((if (incident y).testBit i then matrixCol i else 0) ^^^ accum y l) x = _
    rw [digit_xor, ih hnd]
    simp only [incident_iff hy]
    split <;> simp [digit_zero]

lemma trioDigit {y x : ℕ} (hy : y ∈ D) (hx : x ∈ seven) :
    (∑ i ∈ range 175, if y ∈ row i then dig (matrixCol i) x else 0) =
      (if y = x then (1:K) else 0) +
        ((if y = 5 then 1 else 0) + (if y = 157 then 1 else 0)) := by
  have hh := accumEval hy x (List.range 175) List.nodup_range
  rw [List.toFinset_range, incidence y hy] at hh
  rw [← hh, digit_xor, digit_xor]
  have ha : dig allSlots x = 1 := by simp [dig,slotDigit x hx]
  have hd : dig (if y ∈ seven then unit y else 0) x = if y = x then 1 else 0 := by
    split
    · exact digit_unit y x
    · rename_i h
      have hne : y ≠ x := by rintro rfl; exact h hx
      simp [digit_zero,hne]
  rw [hd]
  split_ifs <;> simp [digit_zero,ha]

lemma allThree (b : ℕ → K) (hb : ∀ i ∈ range 175, ∑ y ∈ row i, b y = 0)
    {x : ℕ} (hx : x ∈ seven) : b x + (b 5 + b 157) = 0 := by
  calc
    _ = ∑ y ∈ D, ((if y = x then (1:K) else 0) +
        ((if y = 5 then 1 else 0) + (if y = 157 then 1 else 0))) * b y := by
      have hd : x ∈ D := by
        rcases mem_insert.mp hx with rfl | h
        · exact pos109
        · exact slotsIn h
      have h5 : 5 ∈ D := by decide
      simp [add_mul, ite_mul, sum_add_distrib, hd, h5, pos157]
    _ = ∑ y ∈ D, ∑ i ∈ range 175, if y ∈ row i then dig (matrixCol i) x * b y else 0 := by
      refine sum_congr rfl fun y hy => ?_
      rw [← trioDigit hy hx, sum_mul]
      simp only [ite_mul, zero_mul]
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [← sum_filter, ← mul_sum]
      have he : D.filter (fun y => y ∈ row i) = row i := by
        ext y
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
      rw [he,hb i hi,mul_zero]

end PrefixMatch

namespace PrefixMatch
open Finset PhaseRows JR11Code JG11
open scoped Classical

noncomputable def tone (f : ℕ → ℕ) (k x : ℕ) : K :=
  if f x ∈ RGTwo.stripe k then 1 else 0

lemma masksOf {f : ℕ → ℕ} {m : ℕ → Finset ℕ} (h : RQ.valid f m) : RGTwo.atRow f m :=
  fun i hi => ⟨mem_powerset.mp (h.2.1 i hi).1, (h.2.1 i hi).2⟩

lemma toneSum {f : ℕ → ℕ} (hf : feasible f) (k : ℕ) (i : ℕ) (hi : i ∈ range 175) :
    ∑ y ∈ row i, tone f k y = 0 := by
  obtain ⟨m, h⟩ := hf
  have he := masksOf h i hi
  have hd := RGTwo.nullCut he.1 he.2 k
  have heq : RGTwo.stripe k ∩ (row i).image f =
      ((row i).image f).filter (· ∈ RGTwo.stripe k) := by ext; simp [and_comm]
  rw [heq, ← sum_boole, sum_image (h.1.2.mono (insideRow i))] at hd
  exact hd

lemma tonesAgree {f : ℕ → ℕ} (hf : feasible f) (k : ℕ) {x y : ℕ}
    (hx : x ∈ seven) (hy : y ∈ seven) : tone f k x = tone f k y := by
  exact add_right_cancel ((allThree _ (toneSum hf k) hx).trans (allThree _ (toneSum hf k) hy).symm)

lemma notAllZero {f : ℕ → ℕ} (hf : feasible f) : ¬ ∀ k, tone f k 5 = 0 := by
  intro hall
  obtain ⟨m,h⟩ := hf
  have h5 : 5 ∈ D := by decide
  have hp : f 5 ∈ D.image q := by rw [imageQ, ← h.1.1]; exact mem_image_of_mem _ h5
  obtain ⟨x,hx,he⟩ := mem_image.mp hp
  have hc : RGTwo.code x = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := hall i
    unfold tone at hi
    rw [← he, RQ.stripe_eq hx] at hi
    by_cases hu : (RGTwo.code x).testBit i
    · simp [dig,hu] at hi
    · simp [hu]
  have hm : f 5 ∈ RGTwo.Z.image f := by
    rw [RGTwo.zeroImages h.1.1 h.1.2 (masksOf h)]
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx,hc⟩,he⟩
  obtain ⟨y,hy,e⟩ := mem_image.mp hm
  have ey : y = 5 := h.1.2 (mem_filter.mp hy).1 h5 e
  exact (show 5 ∉ RGTwo.Z by decide +kernel) (ey ▸ hy)

lemma pin (f g : ℕ → ℕ) (hf : feasible f) (hg : feasible g)
    (he : ∀ y ∈ D \ eight, g y = f y) (x : ℕ) (hx : x ∈ seven) :
    g 157 ≠ f x := by
  intro h
  apply notAllZero hf
  intro k
  have row121 : row 121 = {72,90,152,157,169} := by rw [RQ.full]; decide +kernel
  have h157 : tone g k 157 = tone f k 157 := by
    have e := (toneSum hg k 121 (by decide)).trans (toneSum hf k 121 (by decide)).symm
    have mem : 157 ∈ row 121 := row121.symm ▸ (by decide : 157 ∈ ({72,90,152,157,169} : Finset ℕ))
    have sub : (row 121).erase 157 ⊆ D \ eight := by rw [row121]; decide +kernel
    have eq : (∑ y ∈ (row 121).erase 157, tone g k y) =
        ∑ y ∈ (row 121).erase 157, tone f k y := by
      refine sum_congr rfl fun y hy => ?_
      simp only [tone,he y (sub hy)]
    rw [← add_sum_erase _ (tone g k) mem, ← add_sum_erase _ (tone f k) mem, eq] at e
    exact add_right_cancel e
  have hsame : tone f k x = tone f k 157 := by
    rw [← h157]
    simp only [tone,h]
  have ha := allThree _ (toneSum hf k) hx
  rwa [hsame, add_left_comm, CharTwo.add_self_eq_zero, add_zero] at ha

end PrefixMatch

namespace PrefixMatch
open Finset PhaseRows JR11Code JG11
open scoped Classical

/- Pull the labels back along q, and invoke the RQ09 construction
   for a balanced labeling. -/
lemma accept (f : ℕ → ℕ) (hf : feasible f) (σ : ℕ → ℕ) (hσ : Move seven σ) :
    feasible (f ∘ σ) := by
  have hm := widen SevenD hσ
  have hperm : D.image σ = D := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr hm.2.1) ?_
    exact (card_image_of_injOn hm.2.2).ge
  have hF : D.image (f ∘ σ) = rowset := by
    rw [← image_image,hperm,hf.choose_spec.1.1]
  have hex (x : ℕ) : ∃ y, x ∈ D → y ∈ D ∧ q y = f (σ x) := by
    by_cases hx : x ∈ D
    · have he : f (σ x) ∈ D.image q := by
        rw [imageQ, ← hF]; exact mem_image_of_mem (f ∘ σ) hx
      obtain ⟨y,hy,e⟩ := mem_image.mp he
      exact ⟨y, fun _ => ⟨hy,e⟩⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose τ ht using hex
  have eq : ∀ x ∈ D, (q ∘ τ) x = (f ∘ σ) x := fun x hx => (ht x hx).2
  have hp : D.image τ = D := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx => (ht x hx).1) ?_
    have hq : (D.image q).card = D.card := card_image_of_injOn distinct
    have hh : (D.image τ).image q = D.image q := by
      rw [image_image,image_congr eq,hF,imageQ]
    rw [← hq, ← hh]
    exact card_image_le
  have bal : RQ.balanced τ := by
    intro i hi k
    refine Eq.trans ?_ (toneSum hf k i hi)
    refine sum_congr rfl fun x hx => ?_
    have hd := insideRow i hx
    rw [← RQ.stripe_eq (ht x hd).1, (ht x hd).2]
    change tone f k (σ x) = tone f k x
    by_cases ha : x ∈ seven
    · exact tonesAgree hf k (hσ.2.1 x ha) ha
    · rw [hσ.1 x ha]
  obtain ⟨m, hv,-⟩ := RQ.by_rows hp bal ∅ (by simp)
  have hi : Set.InjOn (f ∘ σ) (↑D : Set ℕ) := by
    intro x hx y hy e
    exact hm.2.2 hx hy (hf.choose_spec.1.2 (hm.2.1 x hx) (hm.2.1 y hy) e)
  refine ⟨m, ⟨hF,hi⟩, ?_, hv.2.2⟩
  intro i h
  have he : (row i).image (q ∘ τ) = (row i).image (f ∘ σ) :=
    image_congr fun x hx => eq x (insideRow i hx)
  simpa only [RQ.fits, he] using hv.2.1 i h

end PrefixMatch

theorem Conjectures.TriangleLogSaving.Rt09 : (open scoped Classical in
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 49015477768323113037693431032479005366124546488577395532876866348182464089039892595634842680280456982072754497318181909695750610079724134915354948163829532967745915050510842869726299290518533365589265300354211524454307310412393239900248180570514643611325489151810015883347030248500034381248294938729835242182588619059866131673238148097360387487502582612979532269689901445553443169542043022117901614751132132493125466845788887399511230601498184568777859750881213485856592474608501633625485228719414083440115436977579640326321494625918691237169599324710576970910273521141340719057952938950464220245381880281372963860378160127726537233278582462540746316742927158572723518895096552697698984448066712353835570223812906106062401658168667651565629802856289892297391463259252623660759903182556905994707792936486988670832773634536161387453685001641152430103220422584823323835646471361720555687579504353550339075486133416757658620240375444484998672181844816852006535340410213566680241949239509245611734664268804348213037404343543608399288780454690908191090478877558691537310894578288322389629697322243650589806613317417973143064925650735492051539679600300794962469745327021774626811428159978185390114648459989788486820435941566497625308872478569682427091985066199677960102444587830029526078755607871530787912864607162261788417906511078240990695986085596530032454461470994939990341044326548568896570608142867752363420406829903970240591044075051346174843115465880682404773750068125368960442384644740859679148278712220428463100108288505912877638696183018802098807696087702665099015325252587936763943299265989261828902417865471654713757508097605319340369557186426926340798012753801217482442877619322060201653753693832117947791150334842098355765649714171829024854305798083270641584542310395878760834410419945150637587394844646880894047082852649309727143174382492571785119220380713959502828353128239718735327009650928234998024649936136929244103171122988291859233181782788264192205528232027057343713599704862892659284270616566606125773745061690379077536847411315944883050841975432960169159053083159265780186872858672333772838893116820206622452277340912123097444027017050301849502579282981455506842345988563828517157844327641633394527283868732259092863458705405299932015267924257618168771517283272238507048051425968028986654822073627321269687984833499359813993254954245647387169886618913776851544176151971009382634108601265498827568863319676399621559986596268710162343725661022325307084552
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let bij := fun f : ℕ → ℕ => D.image f = Q ∧ Set.InjOn f (↑D : Set ℕ)
let matchRow := fun (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) =>
  cut V = (row i).image f ∨ cut V = Q \ (row i).image f
let masks := (Finset.range 169).powerset
let valid := fun (f : ℕ → ℕ) (m : ℕ → Finset ℕ) => bij f ∧
  (∀ i ∈ I, m i ∈ masks ∧ matchRow f i (m i)) ∧ (I.image m).card = 175
let E := I.filter fun i => (row i).card = 2
let U := E.biUnion row
let short := fun (f : ℕ → ℕ) (J : Finset ℕ) =>
  ∃ m, valid f m ∧ ∀ i ∈ J, (m i).card ≤ 73
let B := I.filter fun i => (row i \ U).card ≤ 2
let T := I.filter fun i => (row i \ U).card = 3
let L : Finset ℕ := {104, 111, 133, 158, 159, 161}
let A := B ∪ T
let R := A.filter fun i => row i ∩ L = ∅
let perm := fun (g : ℕ → ℕ) (x y z : ℕ) => g (Equiv.swap x y z)
let N := fun (g : ℕ → ℕ) (x : ℕ) => L.filter fun y =>
  short (perm g x y) (A.filter fun i => x ∈ row i)
let Z := L ∪ {109, 157}
let M := A.filter fun i => row i ∩ Z = ∅
∀ f : ℕ → ℕ, short f M →
  ((∃ g : ℕ → ℕ, (∀ x ∈ D \ Z, g x = f x) ∧ short g A) ↔
    ∃ j ∈ insert 109 L, short (perm f 109 j) R ∧
      ∀ J ∈ L.powerset, J.card ≤ (J.biUnion (N (perm f 109 j))).card)) := by
  classical
  intro D I tape row rows nonres bit
  have he : bit = PhaseRows.bit := by
    funext p j
    simp only [bit, nonres, PhaseRows.bit, ite_not]
  rw [he]
  exact PrefixMatch.resolve PrefixMatch.accept PrefixMatch.pin
