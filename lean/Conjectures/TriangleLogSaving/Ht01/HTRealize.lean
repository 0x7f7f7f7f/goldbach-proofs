import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTLiftSpec

open Finset
open scoped Classical

/-!
# Exact outputs for a binary split

The two sorts share their holes and colours. The switch may be operated
independently of the colour. All layers have signed indices.
-/
namespace HT01.Lift

open Finset BinaryTiles
open scoped Classical

variable {n x t l : ℕ} {j : ℤ} {U R V H X Y : Words} {C : Bool → Words}

theorem merge_sections (X : Words) : merge (sectionAt X 0) (sectionAt X 1) = X :=
  merge_expand X

theorem section_level_zero (n : ℕ) (j : ℤ) :
    sectionAt (level (n+1) j) 0 = level n j := by
  ext x
  simp only [in_section (by decide : 0 < 2),level,mem_filter,mem_range,pow_succ,wt_even]
  omega

theorem section_level_one (n : ℕ) (j : ℤ) :
    sectionAt (level (n+1) j) 1 = level n (j-1) := by
  ext x
  simp only [in_section (by decide : 1 < 2),level,mem_filter,mem_range,pow_succ,wt_odd]
  omega

theorem section_ball_zero (n : ℕ) (j : ℤ) :
    sectionAt (ball (n+1) j) 0 = ball n j := by
  ext x
  rw [in_section (by decide : 0 < 2),mem_ball_even]

theorem section_ball_one (n : ℕ) (j : ℤ) :
    sectionAt (ball (n+1) j) 1 = ball n (j-1) := by
  ext x
  rw [in_section (by decide : 1 < 2),mem_ball_odd]

theorem level_merge (n : ℕ) (j : ℤ) :
    level (n+1) j = merge (level n j) (level n (j-1)) := by
  rw [← section_level_zero n j,← section_level_one n j,merge_sections]

theorem ball_merge (n : ℕ) (j : ℤ) :
    ball (n+1) j = merge (ball n j) (ball n (j-1)) := by
  rw [← section_ball_zero n j,← section_ball_one n j,merge_sections]

private theorem cases_low (x : ℕ) : ∃ y : ℕ, x = 2*y+0 ∨ x = 2*y+1 :=
  ⟨x/2,by omega⟩

theorem merge_subset {A B D E : Words} (ha : A ⊆ D) (hb : B ⊆ E) :
    merge A B ⊆ merge D E := by
  intro x hx
  obtain ⟨y,rfl | rfl⟩ := cases_low x
  · exact mem_merge_zero.mpr (ha (mem_merge_zero.mp hx))
  · exact mem_merge_one.mpr (hb (mem_merge_one.mp hx))

theorem merge_disjoint {A B D E : Words} (ha : Disjoint A D) (hb : Disjoint B E) :
    Disjoint (merge A B) (merge D E) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨y,rfl | rfl⟩ := cases_low x
  · exact disjoint_left.mp ha (mem_merge_zero.mp hx) (mem_merge_zero.mp hy)
  · exact disjoint_left.mp hb (mem_merge_one.mp hx) (mem_merge_one.mp hy)

theorem merge_union (A B D E : Words) :
    merge A B ∪ merge D E = merge (A ∪ D) (B ∪ E) := by
  ext x
  obtain ⟨y,rfl | rfl⟩ := cases_low x <;>
    simp only [mem_union,mem_merge_zero,mem_merge_one]

theorem merge_sdiff (A B D E : Words) :
    merge A B \ merge D E = merge (A \ D) (B \ E) := by
  ext x
  obtain ⟨y,rfl | rfl⟩ := cases_low x <;>
    simp only [mem_sdiff,mem_merge_zero,mem_merge_one]

theorem merge_empty : merge ∅ ∅ = ∅ := by simp [merge,expand]

theorem merge_singleton_left (x : ℕ) : merge {x} ∅ = {2*x} := by
  simp [merge,expand]

theorem merge_singleton_right (x : ℕ) : merge ∅ {x} = {2*x+1} := by
  simp [merge,expand]

theorem merge_insert_zero (x : ℕ) (X Y : Words) :
    merge (insert x X) Y = insert (2*x) (merge X Y) := by
  simpa only [merge_singleton_left,singleton_union,empty_union] using
    (merge_union {x} ∅ X Y).symm

theorem merge_insert_one (x : ℕ) (X Y : Words) :
    merge X (insert x Y) = insert (2*x+1) (merge X Y) := by
  simpa only [merge_singleton_right,singleton_union,empty_union] using
    (merge_union ∅ {x} X Y).symm

theorem sw_merge (R₀ R₁ V₀ V₁ : Words) (b : Bool) (X₀ X₁ : Words) :
    sw (merge R₀ R₁) (merge V₀ V₁) b (merge X₀ X₁) =
      merge (sw R₀ V₀ b X₀) (sw R₁ V₁ b X₁) := by
  cases b
  · rfl
  · simp only [sw,ite_true,merge_sdiff,merge_union]

theorem input_merge (n : ℕ) (j : ℤ) (R₀ R₁ V₀ V₁ H₀ H₁ : Words)
    (C₀ C₁ : Bool → Words) (c b : Bool) :
    input (n+1) j (merge R₀ R₁) (merge V₀ V₁) (merge H₀ H₁)
      (fun a => merge (C₀ a) (C₁ a)) c b =
    merge (input n j R₀ V₀ H₀ C₀ c b) (input n (j-1) R₁ V₁ H₁ C₁ c b) := by
  unfold input
  rw [ball_merge,merge_sdiff,merge_union,sw_merge]

theorem input_sections (n : ℕ) (j : ℤ) (R V H : Words) (C : Bool → Words) (c b : Bool) :
    input (n+1) j R V H C c b =
      merge (input n j (sectionAt R 0) (sectionAt V 0) (sectionAt H 0)
        (fun a => sectionAt (C a) 0) c b)
        (input n (j-1) (sectionAt R 1) (sectionAt V 1) (sectionAt H 1)
          (fun a => sectionAt (C a) 1) c b) := by
  simpa only [merge_sections] using
    input_merge n j (sectionAt R 0) (sectionAt R 1) (sectionAt V 0) (sectionAt V 1)
      (sectionAt H 0) (sectionAt H 1) (fun a => sectionAt (C a) 0)
      (fun a => sectionAt (C a) 1) c b

theorem Data.sectionBit (d : Data (n+1) j U R V H C) {a : ℕ} (ha : a < 2) :
    Data n (j-a) (sectionAt U a) (sectionAt R a) (sectionAt V a) (sectionAt H a)
      (fun c => sectionAt (C c) a) := by
  have mono {X Y : Words} (h : X ⊆ Y) : sectionAt X a ⊆ sectionAt Y a :=
    fun _ hx => (in_section ha).mpr (h ((in_section ha).mp hx))
  have dis {X Y : Words} (h : Disjoint X Y) :
      Disjoint (sectionAt X a) (sectionAt Y a) :=
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp h
      ((in_section ha).mp hx) ((in_section ha).mp hy)
  have lev (i : ℤ) : sectionAt (level (n+1) i) a = level n (i-a) := by
    interval_cases a
    · simpa using section_level_zero n i
    · simpa using section_level_one n i
  refine ⟨?_,mono d.residual,?_,?_,dis d.free,?_,dis d.separate⟩
  · rw [show j-a+1 = j+1-a by omega,← lev]
    exact mono d.upper
  · rw [← lev]
    exact mono d.protectedRank
  · rw [← lev]
    exact mono d.holes
  · ext x
    simp only [mem_union,in_section ha,mem_sdiff]
    rw [← mem_union,d.cover,mem_sdiff]

theorem Data.even (d : Data (n+1) j U R V H C) :
    Data n j (sectionAt U 0) (sectionAt R 0) (sectionAt V 0) (sectionAt H 0)
      (fun c => sectionAt (C c) 0) := by
  simpa using d.sectionBit (by decide : 0 < 2)

theorem Data.odd (d : Data (n+1) j U R V H C) :
    Data n (j-1) (sectionAt U 1) (sectionAt R 1) (sectionAt V 1) (sectionAt H 1)
      (fun c => sectionAt (C c) 1) := by
  simpa using d.sectionBit (by decide : 1 < 2)

variable {U₀ U₁ R₀ R₁ V₀ V₁ H₀ H₁ : Words} {C₀ C₁ : Bool → Words}

theorem Data.merge (d₀ : Data n j U₀ R₀ V₀ H₀ C₀)
    (d₁ : Data n (j-1) U₁ R₁ V₁ H₁ C₁) :
    Data (n+1) j (merge U₀ U₁) (merge R₀ R₁) (merge V₀ V₁) (merge H₀ H₁)
      (fun c => merge (C₀ c) (C₁ c)) := by
  refine ⟨?_,merge_subset d₀.residual d₁.residual,?_,?_,merge_disjoint d₀.free d₁.free,?_,
    merge_disjoint d₀.separate d₁.separate⟩
  · rw [level_merge,show j+1-1 = j-1+1 by omega]
    exact merge_subset d₀.upper d₁.upper
  · rw [level_merge]
    exact merge_subset d₀.protectedRank d₁.protectedRank
  · rw [level_merge]
    exact merge_subset d₀.holes d₁.holes
  · rw [merge_union,d₀.cover,d₁.cover,merge_sdiff]

theorem Realizes.merge {F G : Bool → Bool → Words}
    (h₀ : Realizes n j U₀ R₀ V₀ F)
    (h₁ : Realizes n (j-1) U₁ R₁ V₁ G) :
    Realizes (n+1) j (merge U₀ U₁) (merge R₀ R₁) (merge V₀ V₁) (forkOut F G) := by
  obtain ⟨H₀,C₀,d₀,e₀⟩ := h₀
  obtain ⟨H₁,C₁,d₁,e₁⟩ := h₁
  refine ⟨_,_,d₀.merge d₁,?_⟩
  intro c b
  rw [input_merge,sortBits_merge,e₀,e₁]
  rfl

/-- Repeated exact-output gluing chooses holes and colours simultaneously
for any fixed number of low digits, including zero. -/
theorem realizes_pack {U R V : Rows} {Z : ℕ → Bool → Bool → Words}
    (h : ∀ r < 2^l, Realizes t (j - wt l r) (U r) (R r) (V r)
      (fun c b => sortBits t (Z r c b))) :
    Realizes (t+l) j (pack l U) (pack l R) (pack l V)
      (fun c b => sortBits (t+l) (pack l (fun r => Z r c b))) := by
  induction l generalizing j U R V Z with
  | zero =>
    simpa only [pack,Nat.add_zero,wt,decode,card_empty,Nat.cast_zero,sub_zero] using
      h 0 (by decide)
  | succ l ih =>
    have he := ih (j := j) (U := fun x => U (2*x)) (R := fun x => R (2*x))
      (V := fun x => V (2*x)) (Z := fun x => Z (2*x)) (by
        intro x hx
        have e := h (2*x+0) (by rw [pow_succ]; omega)
        rw [wt_even,add_zero] at e
        exact e)
    have ho := ih (j := j-1) (U := fun x => U (2*x+1)) (R := fun x => R (2*x+1))
      (V := fun x => V (2*x+1)) (Z := fun x => Z (2*x+1)) (by
        intro x hx
        have e := h (2*x+1) (by rw [pow_succ]; omega)
        rw [wt_odd,show j-((wt l x+1 : ℕ) : ℤ) = j-1-wt l x by omega] at e
        exact e)
    simp only [Nat.add_succ,pack,sortBits_merge]
    exact he.merge ho

private theorem lower_closed (n : ℕ) (j : ℤ) : ball n (j-1) ⊆ ball n j := by
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a,by omega⟩

private theorem lower_protected (hv : V ⊆ level n j) : ball n (j-1) ⊆ ball n j \ V := by
  intro x hx
  refine mem_sdiff.mpr ⟨lower_closed _ _ hx,fun he => ?_⟩
  have hl := (mem_filter.mp hx).2
  have hh := (mem_filter.mp (hv he)).2
  omega

/-- Remove any prescribed part of the boundary when the upper layer is empty. -/
theorem Sol.empty (hv : V ⊆ level n j) : Sol n j ∅ ∅ V := by
  refine ⟨∅,fun _ => ∅,⟨empty_subset _,Subset.rfl,hv,empty_subset _,by simp,by simp,by simp⟩,?_⟩
  intro c b
  cases b
  · simp only [input,sw,Bool.false_eq_true,ite_false,sdiff_empty,union_empty]
    exact sortBits_single_layer j (lower_closed n j) Subset.rfl
  · simp only [input,sw,ite_true,sdiff_empty,union_empty]
    exact sortBits_single_layer j (lower_protected hv) sdiff_subset

theorem Sol.zero (n : ℕ) (j : ℤ) : Sol n j ∅ ∅ ∅ :=
  Sol.empty (empty_subset _)

/-- A pure residual on the next rank requires neither holes nor coloured donors. -/
theorem Sol.all_residual (h : U ⊆ level n (j+1)) : Sol n j U U ∅ := by
  refine ⟨∅,fun _ => ∅,⟨h,Subset.rfl,empty_subset _,empty_subset _,by simp,by simp,by simp⟩,?_⟩
  intro c b
  cases b
  · simp only [input,sw,Bool.false_eq_true,ite_false,sdiff_empty,union_empty]
    exact sortBits_single_layer j (lower_closed n j) Subset.rfl
  · simp only [input,sw,ite_true,sdiff_empty,union_empty]
    refine sortBits_single_layer (j+1) ?_ (union_subset ?_ ?_)
    · rw [add_sub_cancel_right]
      exact subset_union_left
    · simpa only [add_sub_cancel_right] using lower_closed n (j+1)
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp (h hx)
      exact mem_filter.mpr ⟨a,b.le⟩

/-- The additional odd residual must avoid the protected even boundary. -/
theorem Sol.merge (h₀ : Sol n j U₀ R₀ V₀) (h₁ : Sol n (j-1) U₁ R₁ V₁)
    (sep : Disjoint R₁ V₀) :
    Sol (n+1) j (merge U₀ U₁) (merge R₀ R₁) (merge V₀ V₁) := by
  have out := Realizes.merge h₀ h₁
  obtain ⟨_,_,d₀,_⟩ := h₀
  obtain ⟨_,_,d₁,_⟩ := h₁
  have sub (b : Bool) :
      sw R₁ V₁ b (ball n (j-1)) ⊆ sw R₀ V₀ b (ball n j) := by
    cases b
    · exact lower_closed n j
    · change (ball n (j-1) \ V₁) ∪ R₁ ⊆ (ball n j \ V₀) ∪ R₀
      refine union_subset (sdiff_subset.trans ((lower_protected d₀.protectedRank).trans
        subset_union_left)) ?_
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp (d₁.upper (d₁.residual hx))
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,by omega⟩,
        disjoint_left.mp sep hx⟩))
  unfold Sol
  convert out using 1
  funext c b
  rw [ball_merge,sw_merge]
  unfold forkOut
  rw [union_eq_left.mpr (sub b),inter_eq_right.mpr (sub b)]

theorem Sol.merge_plain (h₀ : Sol n j U₀ R₀ ∅) (h₁ : Sol n (j-1) U₁ R₁ ∅) :
    Sol (n+1) j (HT01.merge U₀ U₁) (HT01.merge R₀ R₁) ∅ := by
  simpa only [merge_empty] using h₀.merge h₁ (by simp)

theorem Sol.merge_none (h₀ : Sol n j U₀ ∅ ∅) (h₁ : Sol n (j-1) U₁ ∅ ∅) :
    Sol (n+1) j (HT01.merge U₀ U₁) ∅ ∅ := by
  simpa only [merge_empty] using h₀.merge_plain h₁

theorem Sol.merge_left (h₀ : Sol n j U₀ {x} ∅) (h₁ : Sol n (j-1) U₁ ∅ ∅) :
    Sol (n+1) j (HT01.merge U₀ U₁) {2*x} ∅ := by
  simpa only [merge_singleton_left] using h₀.merge_plain h₁

theorem Sol.merge_right (h₀ : Sol n j U₀ ∅ ∅) (h₁ : Sol n (j-1) U₁ {x} ∅) :
    Sol (n+1) j (HT01.merge U₀ U₁) {2*x+1} ∅ := by
  simpa only [merge_singleton_right] using h₀.merge_plain h₁


end HT01.Lift
