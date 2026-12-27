import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic

/-!
已填过的请求各占一个位置。给后面的一张表计算最坏情况下还剩多少个位置。
先前请求可有任意多种合法填法，结论对这些填法同时成立。
-/

open Finset
noncomputable section
namespace WindowDeletionTrichotomyReserveCut

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
variable (A : I → Finset V) (T : Finset V) (b : ℕ)

def filled (f : I → V) := Function.Injective f ∧ ∀ i, f i ∈ A i

def near (U : Finset V) := univ.filter fun i => (U ∩ A i).Nonempty

def bound := ∃ U ⊆ T, b + (near A U).card ≤ U.card

omit [Fintype V] in
theorem lower (h : bound A T b) {f : I → V} (hf : filled A f) :
    b ≤ (T \ univ.image f).card := by
  obtain ⟨U,hu,hk⟩ := h
  have hs : U ∩ univ.image f ⊆ (near A U).image f := by
    intro x hx
    obtain ⟨hx,hf'⟩ := mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf'
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,_,mem_inter.mpr ⟨hx,hf.2 i⟩⟩,rfl⟩
  have h1 := (card_le_card hs).trans card_image_le
  have h2 := card_sdiff_add_card_inter U (univ.image f)
  have h3 := card_le_card (sdiff_subset_sdiff hu (Subset.refl (univ.image f)))
  omega

omit [Fintype V] [DecidableEq V] in
theorem small {s : Finset V} {m : ℕ} (hm : m ≤ s.card) :
    ∃ U ⊆ s, U.card = m := by
  have h := card_pos.mp (show 0 < (s.powersetCard m).card from
    (card_powersetCard m s).symm ▸ Nat.choose_pos hm)
  obtain ⟨U,hu⟩ := h
  exact ⟨U,mem_powersetCard.mp hu⟩

/-- 若没有正的亏缺证书，重排旧位置，使目标中至多剩下指定数目。
从一份可行填法出发，空位一律可接收表外元素，只有保留的空位可接收表内元素。 -/
theorem rearrange {f : I → V} (hf : filled A f) (h : ¬bound A T (b+1)) :
    ∃ g, filled A g ∧ (T \ univ.image g).card ≤ b := by
  classical
  by_cases ha : (T \ univ.image f).card ≤ b
  · exact ⟨f,hf,ha⟩
  obtain ⟨H,hh,hc⟩ := small (le_of_not_ge ha)
  let used := univ.image f
  have hfree (x : V) (hx : x ∈ H) : x ∉ used := (mem_sdiff.mp (hh hx)).2
  let pool (x : V) := ((univ.filter fun i => x ∈ A i).image f) ∪
    (if x ∈ T then H else univ \ used)
  have hall (U : Finset V) : U.card ≤ (U.biUnion pool).card := by
    by_cases hu : U ⊆ T
    · rcases U.eq_empty_or_nonempty with rfl | ⟨u,hu'⟩
      · simp
      have hs : (near A U).image f ∪ H ⊆ U.biUnion pool := by
        intro y hy
        rcases mem_union.mp hy with hy | hy
        · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
          obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
          obtain ⟨hx,hi⟩ := mem_inter.mp hx
          exact mem_biUnion.mpr ⟨x,hx,mem_union_left _ (mem_image.mpr
            ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)⟩
        · exact mem_biUnion.mpr ⟨u,hu',mem_union_right _ (by rw [ite_eq_left (hu hu')]; exact hy)⟩
      have hd : Disjoint ((near A U).image f) H := by
        apply disjoint_left.mpr
        intro y hy hh'
        exact hfree _ hh' (image_subset_image (subset_univ _) hy)
      have hn : ¬ (b+1) + (near A U).card ≤ U.card := fun h' => h ⟨U,hu,h'⟩
      have hp := card_le_card hs
      rw [card_union_of_disjoint hd,card_image_of_injective _ hf.1,hc] at hp
      omega
    · obtain ⟨v,hv,ht⟩ := not_subset.mp hu
      apply card_le_card
      intro x hx
      by_cases hx' : x ∈ used
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
        exact mem_biUnion.mpr ⟨_,hx,mem_union_left _ (mem_image.mpr
          ⟨i,mem_filter.mpr ⟨hi,hf.2 i⟩,rfl⟩)⟩
      · exact mem_biUnion.mpr ⟨v,hv,mem_union_right _
          (by rw [ite_eq_right ht]; exact mem_sdiff.mpr ⟨mem_univ _,hx'⟩)⟩
  obtain ⟨r,hr,hr'⟩ := (all_card_le_biUnion_card_iff_existsInjective' pool).mp hall
  let e := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hr,rfl⟩)
  let g := e.symm ∘ f
  have he (x : V) : e x ∈ pool x := hr' x
  have hg (i : I) : e (g i) = f i := e.apply_symm_apply (f i)
  refine ⟨g,⟨e.symm.injective.comp hf.1,?_⟩,?_⟩
  · intro i
    have hm := he (g i)
    rw [hg] at hm
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨j,hj,hji⟩ := mem_image.mp hm
      obtain rfl := hf.1 hji
      exact (mem_filter.mp hj).2
    · have hi : f i ∈ used := mem_image_of_mem _ (mem_univ i)
      split at hm
      · exact (hfree _ hm hi).elim
      · exact ((mem_sdiff.mp hm).2 hi).elim
  · rw [← hc]
    apply card_le_card_of_injOn e _ e.injective.injOn
    intro x hx
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
    rcases mem_union.mp (he x) with hy | hy
    · obtain ⟨i,_,hi⟩ := mem_image.mp hy
      exact (hn (mem_image.mpr ⟨i,mem_univ _,e.injective ((hg i).trans hi)⟩)).elim
    · rw [ite_eq_left ht] at hy
      exact hy

theorem exact_bound (h : ∃ f, filled A f) :
    bound A T b ↔ ∀ f, filled A f → b ≤ (T \ univ.image f).card := by
  refine ⟨fun hb _ hf => lower A T b hb hf,fun hb => ?_⟩
  cases b with
  | zero => exact ⟨∅,empty_subset _,by simp [near]⟩
  | succ k =>
    by_contra hn
    obtain ⟨f,hf⟩ := h
    obtain ⟨g,hg,hg'⟩ := rearrange A T k hf hn
    exact Nat.not_succ_le_self k ((hb g hg).trans hg')

end WindowDeletionTrichotomyReserveCut
