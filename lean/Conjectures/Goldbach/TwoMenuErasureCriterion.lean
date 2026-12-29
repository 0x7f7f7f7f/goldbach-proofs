import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}

def near (G : ι → κ → Prop) (P : Finset κ) (S : Finset ι) : Finset κ :=
  P.filter fun j => ∃ i ∈ S, G i j

omit [DecidableEq ι] [DecidableEq κ] in
theorem mem_near : j ∈ near G P S ↔ j ∈ P ∧ ∃ i ∈ S, G i j := mem_filter

omit [DecidableEq ι] [DecidableEq κ] in
theorem near_sub : near G P S ⊆ P := fun _ h => (mem_near.mp h).1

omit [DecidableEq ι] [DecidableEq κ] in
theorem near_mono (h : S ⊆ T) : near G P S ⊆ near G P T := by
  intro j hj
  obtain ⟨hp,i,hi,e⟩ := mem_near.mp hj
  exact mem_near.mpr ⟨hp,i,h hi,e⟩

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem near_empty : near G P (∅ : Finset ι) = ∅ := by
  ext
  simp [mem_near]

theorem near_union : near G P (S ∪ T) = near G P S ∪ near G P T := by
  ext j
  constructor
  · intro h
    obtain ⟨hp,i,hi,e⟩ := mem_near.mp h
    exact mem_union.mpr ((mem_union.mp hi).imp
      (fun z => mem_near.mpr ⟨hp,i,z,e⟩) (fun z => mem_near.mpr ⟨hp,i,z,e⟩))
  · exact fun h => (mem_union.mp h).elim (fun t => near_mono subset_union_left t)
      (fun t => near_mono subset_union_right t)

omit [DecidableEq ι] in
theorem near_diff : near G (P \ Q) S = near G P S \ Q := by
  ext
  simp only [mem_near,mem_sdiff]
  tauto

omit [DecidableEq ι] [DecidableEq κ] in
theorem near_inside (h : S ⊆ T) : near G (near G P T) S = near G P S := by
  ext j
  exact ⟨fun hj => mem_near.mpr ⟨near_sub (mem_near.mp hj).1,(mem_near.mp hj).2⟩,
         fun hj => mem_near.mpr ⟨near_mono h hj,(mem_near.mp hj).2⟩⟩

def gap (G : ι → κ → Prop) (P : Finset κ) (b : ι → ℕ) (c : κ → ℕ) (S : Finset ι) : ℤ :=
  ((∑ i ∈ S, b i : ℕ) : ℤ) - ((∑ j ∈ near G P S, c j : ℕ) : ℤ)

def Hall (G : ι → κ → Prop) (P : Finset κ) (b : ι → ℕ) (c : κ → ℕ) (K : Finset ι) :=
  ∀ S ⊆ K, (∑ i ∈ S, b i) ≤ ∑ j ∈ near G P S, c j

omit [DecidableEq ι] [DecidableEq κ] in
theorem gap_nonpos : gap G P b c S ≤ 0 ↔ (∑ i ∈ S, b i) ≤ ∑ j ∈ near G P S, c j := by
  unfold gap
  omega

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem gap_empty : gap G P b c (∅ : Finset ι) = 0 := by simp [gap]

theorem gap_union_le :
    gap G P b c S + gap G P b c T ≤ gap G P b c (S ∪ T) + gap G P b c (S ∩ T) := by
  have h : near G P (S ∩ T) ⊆ near G P S ∩ near G P T :=
    fun _ z => mem_inter.mpr ⟨near_mono inter_subset_left z,near_mono inter_subset_right z⟩
  have hb := sum_union_inter (f := b) (s₁ := S) (s₂ := T)
  have hc := sum_union_inter (f := c) (s₁ := near G P S) (s₂ := near G P T)
  have hl := sum_le_sum_of_subset_of_nonneg (f := c) h (fun _ _ _ => Nat.zero_le _)
  unfold gap
  rw [near_union]
  omega

theorem gap_split (h : Disjoint S T) :
    gap G P b c (S ∪ T) = gap G P b c S + gap G (P \ near G P S) b c T := by
  have hh : Disjoint (near G P S) (near G P T \ near G P S) := disjoint_sdiff
  have he := sum_union (f := c) hh
  rw [union_sdiff_self_eq_union] at he
  unfold gap
  rw [sum_union h,near_union,near_diff]
  omega

theorem gap_sep (h : Disjoint S T) (g : Disjoint (near G P S) (near G P T)) :
    gap G P b c (S ∪ T) = gap G P b c S + gap G P b c T := by
  unfold gap
  rw [sum_union h,near_union,sum_union g]
  omega

def loss (G : ι → κ → Prop) (P : Finset κ) (b : ι → ℕ) (c : κ → ℕ) (K : Finset ι) : ℤ :=
  (K.powerset.image (gap G P b c)).max'
    ⟨_,mem_image_of_mem _ (mem_powerset.mpr (empty_subset K))⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem gap_le_loss (h : S ⊆ K) : gap G P b c S ≤ loss G P b c K :=
  le_max' _ _ (mem_image_of_mem _ (mem_powerset.mpr h))

omit [DecidableEq ι] [DecidableEq κ] in
theorem exists_gap : ∃ S ⊆ K, gap G P b c S = loss G P b c K := by
  have h : loss G P b c K ∈ K.powerset.image (gap G P b c) := max'_mem _ _
  obtain ⟨S,hs,he⟩ := mem_image.mp h
  exact ⟨S,mem_powerset.mp hs,he⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem loss_nonneg : 0 ≤ loss G P b c K := by
  simpa using gap_le_loss (G := G) (P := P) (b := b) (c := c) (empty_subset K)

omit [DecidableEq ι] [DecidableEq κ] in
theorem hall_iff : Hall G P b c K ↔ loss G P b c K = 0 := by
  constructor
  · intro h
    obtain ⟨S,hs,he⟩ := exists_gap (G := G) (P := P) (b := b) (c := c) (K := K)
    exact le_antisymm (he ▸ gap_nonpos.mpr (h S hs)) loss_nonneg
  · intro h S hs
    exact gap_nonpos.mp ((gap_le_loss hs).trans_eq h)

omit [DecidableEq ι] [DecidableEq κ] in
theorem loss_mono (h : S ⊆ T) : loss G P b c S ≤ loss G P b c T := by
  obtain ⟨U,hu,he⟩ := exists_gap (G := G) (P := P) (b := b) (c := c) (K := S)
  exact he ▸ gap_le_loss (hu.trans h)

theorem loss_union :
    loss G P b c S + loss G P b c T ≤ loss G P b c (S ∪ T) + loss G P b c (S ∩ T) := by
  obtain ⟨A,ha,ea⟩ := exists_gap (G := G) (P := P) (b := b) (c := c) (K := S)
  obtain ⟨B,hb,eb⟩ := exists_gap (G := G) (P := P) (b := b) (c := c) (K := T)
  rw [← ea,← eb]
  exact gap_union_le.trans (add_le_add (gap_le_loss (union_subset_union ha hb))
      (gap_le_loss (inter_subset_inter ha hb)))

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}

def Last (G : ι → κ → Prop) (P : Finset κ) (b : ι → ℕ) (c : κ → ℕ)
    (p : ι → ℕ) (K : Finset ι) (i : ι) :=
  loss G P b c K ≤ loss G P b c (K.erase i) + p i

def Peelable (G : ι → κ → Prop) (P : Finset κ) (b : ι → ℕ) (c : κ → ℕ)
    (p : ι → ℕ) (K : Finset ι) :=
  ∀ S ⊆ K, S.Nonempty → ∃ i ∈ S, Last G P b c p S i

inductive Ordered (G : ι → κ → Prop) (P : Finset κ) (b : ι → ℕ) (c : κ → ℕ)
    (p : ι → ℕ) : Finset ι → Prop where
  | nil : Ordered G P b c p ∅
  | step {U : Finset ι} {i : ι} : i ∈ U → Last G P b c p U i → Ordered G P b c p (U.erase i) → Ordered G P b c p U

theorem Last.sub (h : Last G P b c p K i) (hs : S ⊆ K) (hi : i ∈ S) :
    Last G P b c p S i := by
  have u : S ∪ K.erase i = K := by
    ext x
    simp only [mem_union,mem_erase]
    exact ⟨fun t => t.elim (fun z => hs z) And.right,fun z =>
      if f : x = i then .inl (f.symm ▸ hi) else .inr ⟨f,z⟩⟩
  have t : S ∩ K.erase i = S.erase i := by
    ext x
    simp only [mem_inter,mem_erase]
    exact ⟨fun z => ⟨z.2.1,z.1⟩,fun z => ⟨z.2,z.1,hs z.2⟩⟩
  have z := loss_union (G := G) (P := P) (b := b) (c := c) (S := S) (T := K.erase i)
  rw [u,t] at z
  unfold Last at *
  omega

theorem Peelable.sub (h : Peelable G P b c p K) (hs : S ⊆ K) : Peelable G P b c p S :=
  fun U hu => h U (hu.trans hs)

theorem Peelable.extend (h : Peelable G P b c p (K.erase i)) (hi : Last G P b c p K i) :
    Peelable G P b c p K := by
  intro S hs he
  by_cases v : i ∈ S
  · exact ⟨i,v,hi.sub hs v⟩
  · exact h S (subset_erase.mpr ⟨hs,v⟩) he

theorem Ordered.peel (h : Ordered G P b c p K) : Peelable G P b c p K := by
  induction h with
  | nil => exact fun _ hs hn => (not_nonempty_empty (hn.mono hs)).elim
  | step _ h _ ih => exact ih.extend h

theorem Peelable.order (h : Peelable G P b c p K) : Ordered G P b c p K := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    rcases K.eq_empty_or_nonempty with e|hn
    · exact e.symm ▸ Ordered.nil
    obtain ⟨i,hi,hl⟩ := h K (Subset.rfl) hn
    exact .step hi hl (ih _ (erase_ssubset hi) (h.sub (erase_subset _ _)))

theorem order_iff : Ordered G P b c p K ↔ Peelable G P b c p K :=
  ⟨Ordered.peel,Peelable.order⟩

theorem Hall.peel (h : Hall G P b c K) : Peelable G P b c p K := by
  intro S hs he
  obtain ⟨i,hi⟩ := he
  refine ⟨i,hi,?_⟩
  have hv := (loss_mono (G := G) (P := P) (b := b) (c := c) hs).trans_eq (hall_iff.mp h)
  exact hv.trans (add_nonneg loss_nonneg (by simp))

variable [DecidableEq κ]

def Linked (G : ι → κ → Prop) (P : Finset κ) (S : Finset ι) :=
  ∀ X Y : Finset ι, X ∪ Y = S → Disjoint X Y → X.Nonempty → Y.Nonempty →
    ¬Disjoint (near G P X) (near G P Y)

def LocalCuts (G : ι → κ → Prop) (P : Finset κ) (b : ι → ℕ) (c : κ → ℕ)
    (p : ι → ℕ) (K : Finset ι) :=
  ∀ S ⊆ K, S.Nonempty → Linked G P S → ∃ i ∈ S, gap G P b c S ≤ (p i : ℤ)

omit [DecidableEq κ] in
theorem gap_missing (h : i ∉ S) (hs : S ⊆ K) :
    gap G P b c S ≤ loss G P b c (K.erase i) + (p i : ℤ) :=
  (gap_le_loss (subset_erase.mpr ⟨hs,h⟩)).trans (le_add_of_nonneg_right (by simp))

theorem split_bound (h : Disjoint S T) (g : Disjoint (near G P S) (near G P T))
    (hi : i ∈ S) (u : gap G P b c S ≤ loss G P b c (S.erase i) + (p i : ℤ)) :
    gap G P b c (S ∪ T) ≤ loss G P b c ((S ∪ T).erase i) + (p i : ℤ) := by
  obtain ⟨A,ha,ea⟩ := exists_gap (G := G) (P := P) (b := b) (c := c) (K := S.erase i)
  have hh := ha.trans (erase_subset _ _)
  have sub : A ∪ T ⊆ (S ∪ T).erase i := by
    refine subset_erase.mpr ⟨union_subset_union hh (Subset.rfl),?_⟩
    exact fun he => (mem_union.mp he).elim (fun z => notMem_erase i S (ha z))
      (fun z => disjoint_left.mp h hi z)
  have v := gap_le_loss (G := G) (P := P) (b := b) (c := c) sub
  rw [gap_sep (h.mono_left hh) (g.mono_left (near_mono hh)),ea] at v
  rw [gap_sep h g]
  omega

theorem LocalCuts.bound (h : LocalCuts G P b c p K) (hs : S ⊆ K) (hi : i ∈ S)
    (mx : ∀ x ∈ S, p x ≤ p i) :
    gap G P b c S ≤ loss G P b c (S.erase i) + (p i : ℤ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases link : Linked G P S
    · obtain ⟨j,hj,w⟩ := h S hs ⟨i,hi⟩ link
      exact w.trans ((Int.ofNat_le.mpr (mx j hj)).trans (le_add_of_nonneg_left loss_nonneg))
    unfold Linked at link
    push Not at link
    obtain ⟨X,Y,hxy,hd,hx,hy,hg⟩ := link
    subst S
    rcases mem_union.mp hi with u|u
    · have hh : X ⊂ X ∪ Y := by
        obtain ⟨y,hy⟩ := hy
        exact ⟨subset_union_left,fun t => disjoint_left.mp hd (t (mem_union_right _ hy)) hy⟩
      exact split_bound hd hg u
        (ih X hh (hh.1.trans hs) u (fun x hx => mx x (hh.1 hx)))
    · have hh : Y ⊂ X ∪ Y := by
        obtain ⟨x,hx⟩ := hx
        exact ⟨subset_union_right,fun t => disjoint_left.mp hd hx (t (mem_union_left _ hx))⟩
      rw [union_comm]
      exact split_bound hd.symm hg.symm u
        (ih Y hh (hh.1.trans hs) u (fun x hx => mx x (hh.1 hx)))

theorem LocalCuts.last (h : LocalCuts G P b c p K)
    (mx : ∀ x ∈ K, p x ≤ p i) : Last G P b c p K i := by
  obtain ⟨S,hs,he⟩ := exists_gap (G := G) (P := P) (b := b) (c := c) (K := K)
  unfold Last
  rw [← he]
  by_cases v : i ∈ S
  · exact (h.bound hs v (fun x hx => mx x (hs hx))).trans
      (add_le_add_left (loss_mono (erase_subset_erase i hs)) _)
  · exact gap_missing v hs

theorem LocalCuts.peel (h : LocalCuts G P b c p K) : Peelable G P b c p K := by
  intro S hs hn
  obtain ⟨i,hi,hm⟩ := exists_max_image S p hn
  have t : LocalCuts G P b c p S := fun U hu => h U (hu.trans hs)
  exact ⟨i,hi,t.last hm⟩

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}

theorem loss_contract (m : gap G P b c S = loss G P b c S) (h : S ⊆ K) :
    loss G P b c K = gap G P b c S + loss G (P \ near G P S) b c (K \ S) := by
  apply le_antisymm
  · obtain ⟨X,hx,ex⟩ := exists_gap (G := G) (P := P) (b := b) (c := c) (K := K)
    have t := gap_union_le (G := G) (P := P) (b := b) (c := c) (S := S) (T := X)
    have u := gap_le_loss (G := G) (P := P) (b := b) (c := c) (inter_subset_left (s₁ := S) (s₂ := X))
    have d : Disjoint S (X \ S) := disjoint_sdiff
    have e := gap_split (G := G) (P := P) (b := b) (c := c) d
    rw [union_sdiff_self_eq_union] at e
    have v := gap_le_loss (G := G) (P := P \ near G P S) (b := b) (c := c)
      (show X \ S ⊆ K \ S from fun _ z =>
        mem_sdiff.mpr ⟨hx (mem_sdiff.mp z).1,(mem_sdiff.mp z).2⟩)
    omega
  · obtain ⟨X,hx,ex⟩ := exists_gap (G := G) (P := P \ near G P S)
      (b := b) (c := c) (K := K \ S)
    have d : Disjoint S X := disjoint_sdiff.mono_right hx
    rw [← ex,← gap_split d]
    exact gap_le_loss (union_subset h (hx.trans sdiff_subset))

omit [DecidableEq ι] [DecidableEq κ] in
theorem local_peak (h : S ⊆ K) (m : gap G P b c S = loss G P b c K) :
    gap G P b c S = loss G P b c S :=
  le_antisymm (gap_le_loss (Subset.rfl)) ((loss_mono h).trans_eq m.symm)

theorem Last.contract (h : Last G P b c p K i) (s : S ⊆ K.erase i)
    (m : gap G P b c S = loss G P b c S) :
    Last G (P \ near G P S) b c p (K \ S) i := by
  have he : K.erase i \ S = (K \ S).erase i := by
    ext x
    simp only [mem_sdiff,mem_erase,and_assoc]
  unfold Last at *
  rw [loss_contract m (s.trans (erase_subset _ _)),loss_contract m s,he] at h
  omega

def Block (G : ι → κ → Prop) (P : Finset κ) (b : ι → ℕ) (c : κ → ℕ)
    (p : ι → ℕ) (S : Finset ι) (i : ι) :=
  i ∈ S ∧ gap G P b c S = loss G P b c S ∧
    ∀ X ⊆ S, gap G P b c X ≤ if i ∈ X then (p i : ℤ) else 0

theorem Ordered.block (h : Ordered G P b c p K) (nh : ¬ Hall G P b c K) :
    ∃ S ⊆ K, (∃ i, Block G P b c p S i) ∧ Peelable G (P \ near G P S) b c p (K \ S) := by
  induction h with
  | nil =>
    exact (nh (fun S hs => by rw [subset_empty.mp hs]; simp)).elim
  | @step K i hi hl _ ih =>
    by_cases prior : Hall G P b c (K.erase i)
    · obtain ⟨S,hs,m⟩ := exists_gap (G := G) (P := P) (b := b) (c := c) (K := K)
      have hx : i ∈ S := by
        by_contra hn
        have u := gap_nonpos.mpr (prior S (subset_erase.mpr ⟨hs,hn⟩))
        exact nh (hall_iff.mpr (le_antisymm (m ▸ u) loss_nonneg))
      have e := loss_contract (local_peak hs m) hs
      have h0 : Hall G (P \ near G P S) b c (K \ S) := hall_iff.mpr (by omega)
      refine ⟨S,hs,⟨i,hx,local_peak hs m,?_⟩,h0.peel⟩
      intro X x
      by_cases w : i ∈ X
      · rw [ite_eq_left w]
        unfold Last at hl
        rw [hall_iff.mp prior,zero_add] at hl
        exact (gap_le_loss (x.trans hs)).trans hl
      · rw [ite_eq_right w]
        exact gap_nonpos.mpr (prior _ (subset_erase.mpr ⟨x.trans hs,w⟩))
    · obtain ⟨S,hs,⟨r,hr⟩,hp⟩ := ih prior
      have he : K.erase i \ S = (K \ S).erase i := by
        ext x
        simp only [mem_sdiff,mem_erase,and_assoc]
      rw [he] at hp
      exact ⟨S,hs.trans (erase_subset _ _),⟨r,hr⟩,hp.extend (hl.contract hs hr.2.1)⟩

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}

def debit {α : Type*} [DecidableEq α] (d : α → ℕ) (x : α) (t : ℕ) (y : α) : ℕ :=
  if y = x then d x - t else d y

theorem debit_point {α : Type*} [DecidableEq α] {d : α → ℕ} {x : α} {t : ℕ}
    (h : t ≤ d x) (y : α) : debit d x t y + (if y = x then t else 0) = d y := by
  by_cases he : y = x
  · subst y
    simp [debit,Nat.sub_add_cancel h]
  · simp [debit,he]

theorem debit_sum {α : Type*} [DecidableEq α] {d : α → ℕ} {x : α} {t : ℕ}
    (h : t ≤ d x) (X : Finset α) :
    (∑ y ∈ X, debit d x t y) + (if x ∈ X then t else 0) = ∑ y ∈ X, d y := by
  rw [← sum_ite_eq' X x (fun _ => t),← sum_add_distrib]
  exact sum_congr rfl fun y _ => debit_point h y

def Spare (G : ι → κ → Prop) (P : Finset κ) (b : ι → ℕ) (c : κ → ℕ)
    (K : Finset ι) (i : ι) (j : κ) (t : ℕ) :=
  ∀ X ⊆ K.erase i, (∑ x ∈ X, b x) + t ≤ ∑ y ∈ insert j (near G P X), c y

variable {t : ℕ}

theorem Spare.limit (h : Spare G P b c K i j t) : t ≤ c j := by
  simpa using h ∅ (empty_subset _)

theorem Spare.right (h : Spare G P b c K i j t) (ht : T ⊆ K.erase i)
    (hq : Q ⊆ P) (n : near G P T ⊆ Q) (g : Hall G P b c K) :
    Hall G Q b (debit c j t) T := by
  intro X hx
  have eq : near G Q X = near G P X := by
    ext y
    exact ⟨fun v => mem_near.mpr ⟨hq (near_sub v),(mem_near.mp v).2⟩,
           fun v => mem_near.mpr ⟨n (near_mono hx v),(mem_near.mp v).2⟩⟩
  rw [eq]
  have d := debit_sum h.limit (near G P X)
  by_cases w : j ∈ near G P X
  · have he := h X (hx.trans ht)
    rw [insert_eq_of_mem w] at he
    rw [ite_eq_left w] at d
    omega
  · rw [ite_eq_right w,add_zero] at d
    rw [d]
    exact g X ((hx.trans ht).trans (erase_subset _ _))

theorem Spare.left (h : Spare G P b c K i j t) (ht : T ⊆ K.erase i)
    (e : Q = insert j (near G P T)) (eq : (∑ x ∈ T, b x) + t = ∑ y ∈ Q, c y)
    (hb : t ≤ b i) (g : Hall G P b c K) :
    Hall G (P \ Q) (debit b i t) c (K \ T) := by
  intro X hx
  have d : Disjoint T X := disjoint_sdiff.mono_right hx
  have sub := union_subset (ht.trans (erase_subset _ _)) (hx.trans sdiff_subset)
  have eb := debit_sum hb X
  have ec := sum_union (f := c) (show Disjoint Q (near G P X \ Q) from disjoint_sdiff)
  rw [union_sdiff_self_eq_union] at ec
  have ue : insert j (near G P (T ∪ X)) = Q ∪ near G P X := by
    rw [e,near_union,insert_union]
  rw [near_diff]
  by_cases z : i ∈ X
  · have v := (g _ sub).trans (sum_le_sum_of_subset
        (show near G P (T ∪ X) ⊆ insert j (near G P (T ∪ X)) from subset_insert _ _))
    rw [sum_union d,ue] at v
    rw [ite_eq_left z] at eb
    omega
  · have a : i ∉ T ∪ X := fun w => (mem_union.mp w).elim (subset_erase.mp ht).2 z
    have v := h _ (subset_erase.mpr ⟨sub,a⟩)
    rw [sum_union d,ue] at v
    rw [ite_eq_right z] at eb
    omega

theorem Hall.split (g : Hall G P b c K) (i : ι) (hj : j ∈ P) :
    ∃ T ⊆ K.erase i, ∃ Q ⊆ P, j ∈ Q ∧ ∃ t ≤ b i, t ≤ c j ∧
      Hall G (P \ Q) (debit b i t) c (K \ T) ∧ Hall G Q b (debit c j t) T := by
  let slack := fun X => (∑ y ∈ insert j (near G P X), c y) - (∑ x ∈ X, b x)
  obtain ⟨T,ht,hm⟩ := exists_min_image (K.erase i).powerset slack
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have hs := mem_powerset.mp ht
  have h : Spare G P b c K i j (min (b i) (slack T)) := by
    intro X hx
    have le := (g _ (hx.trans (erase_subset _ _))).trans
      (sum_le_sum_of_subset (subset_insert j (near G P X)))
    have lt := hm X (mem_powerset.mpr hx)
    unfold slack at *
    omega
  by_cases r : b i ≤ slack T
  · rw [min_eq_left r] at h
    refine ⟨K.erase i,Subset.rfl,P,Subset.rfl,hj,b i,le_rfl,h.limit,?_,
      h.right Subset.rfl Subset.rfl near_sub g⟩
    intro X hx
    have hz : (∑ x ∈ X, debit b i (b i) x) = 0 := by
      apply sum_eq_zero
      intro x vx
      obtain ⟨hk,hu⟩ := mem_sdiff.mp (hx vx)
      have w : x = i := Classical.byContradiction fun v => hu (mem_erase.mpr ⟨v,hk⟩)
      simp [debit,w]
    rw [hz]
    exact Nat.zero_le _
  · rw [min_eq_right (le_of_not_ge r)] at h
    have sub : insert j (near G P T) ⊆ P := insert_subset hj near_sub
    have e : (∑ x ∈ T, b x) + slack T = ∑ y ∈ insert j (near G P T), c y :=
      Nat.add_sub_of_le ((g _ (hs.trans (erase_subset _ _))).trans
        (sum_le_sum_of_subset (subset_insert _ _)))
    refine ⟨T,hs,_,sub,mem_insert_self _ _,slack T,le_of_not_ge r,h.limit,?_,
      h.right hs sub (subset_insert _ _) g⟩
    exact h.left hs rfl e (le_of_not_ge r) g

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}

variable {x y : ι → κ → ℕ} {t : ℕ}

def Inside (K : Finset ι) (P : Finset κ) (x : ι → κ → ℕ) :=
  ∀ i j, x i j ≠ 0 → i ∈ K ∧ j ∈ P

structure Transport (G : ι → κ → Prop) (P : Finset κ) (b : ι → ℕ) (c : κ → ℕ)
    (K : Finset ι) (x : ι → κ → ℕ) : Prop where
  inside : Inside K P x
  allowed : ∀ i j, x i j ≠ 0 → G i j
  rows : ∀ i ∈ K, (∑ j ∈ P, x i j) = b i
  cols : ∀ j ∈ P, (∑ i ∈ K, x i j) ≤ c j

def bridge (x y : ι → κ → ℕ) (i : ι) (j : κ) (t : ℕ) (r : ι) (s : κ) :=
  x r s + y r s + if r = i then (if s = j then t else 0) else 0

omit [DecidableEq ι] [DecidableEq κ] in
theorem Inside.row (h : Inside K P x) (r : ι) (hp : P ⊆ Q) :
    (∑ j ∈ Q, x r j) = ∑ j ∈ P, x r j := by
  exact (sum_subset hp fun j _ v => Classical.byContradiction fun w => v (h r j w).2).symm

omit [DecidableEq ι] [DecidableEq κ] in
theorem Inside.col (h : Inside K P x) (s : κ) (hk : K ⊆ T) :
    (∑ i ∈ T, x i s) = ∑ i ∈ K, x i s := by
  exact (sum_subset hk fun i _ v => Classical.byContradiction fun w => v (h i s w).1).symm

omit [DecidableEq ι] [DecidableEq κ] in
theorem Inside.no_row (h : Inside K P x) (hi : i ∉ K) (Q : Finset κ) :
    (∑ j ∈ Q, x i j) = 0 :=
  sum_eq_zero fun j _ => Classical.byContradiction fun w => hi (h i j w).1

omit [DecidableEq ι] [DecidableEq κ] in
theorem Inside.no_col (h : Inside K P x) (hj : j ∉ P) (T : Finset ι) :
    (∑ i ∈ T, x i j) = 0 :=
  sum_eq_zero fun i _ => Classical.byContradiction fun w => hj (h i j w).2

theorem bridge_pos {r : ι} {s : κ} (h : bridge x y i j t r s ≠ 0) :
    x r s ≠ 0 ∨ y r s ≠ 0 ∨ (r = i ∧ s = j) := by
  by_contra! z
  obtain ⟨u,v,w⟩ := z
  by_cases a : r = i
  · exact h (by rw [bridge,u,v,ite_eq_left a,ite_eq_right (w a)])
  · exact h (by simp [bridge,u,v,a])

theorem bridge_row (x y : ι → κ → ℕ) (i : ι) (hj : j ∈ P) (t : ℕ) (r : ι) :
    (∑ s ∈ P, bridge x y i j t r s) =
      (∑ s ∈ P, x r s) + (∑ s ∈ P, y r s) + (if r = i then t else 0) := by
  by_cases a : r = i
  · simp [bridge,sum_add_distrib,a,hj]
  · simp [bridge,sum_add_distrib,a]

theorem bridge_col (x y : ι → κ → ℕ) (hi : i ∈ K) (j : κ) (t : ℕ) (s : κ) :
    (∑ r ∈ K, bridge x y i j t r s) =
      (∑ r ∈ K, x r s) + (∑ r ∈ K, y r s) + (if s = j then t else 0) := by
  simp [bridge,sum_add_distrib,hi]

theorem Transport.merge (ht : T ⊆ K.erase i) (hq : Q ⊆ P) (hi : i ∈ K) (hj : j ∈ Q)
    (e : G i j) (hb : t ≤ b i) (hc : t ≤ c j)
    (f : Transport G (P \ Q) (debit b i t) c (K \ T) x)
    (g : Transport G Q b (debit c j t) T y) :
    Transport G P b c K (bridge x y i j t) := by
  have hk := (subset_erase.mp ht).1
  have hn := (subset_erase.mp ht).2
  constructor
  · intro r s v
    rcases bridge_pos v with w|w|⟨rfl,rfl⟩
    · exact ⟨sdiff_subset (f.inside r s w).1,sdiff_subset (f.inside r s w).2⟩
    · exact ⟨hk (g.inside r s w).1,hq (g.inside r s w).2⟩
    · exact ⟨hi,hq hj⟩
  · intro r s v
    rcases bridge_pos v with w|w|⟨rfl,rfl⟩
    · exact f.allowed r s w
    · exact g.allowed r s w
    · exact e
  · intro r hr
    rw [bridge_row x y i (hq hj)]
    by_cases z : r ∈ T
    · have a : r ∉ K \ T := fun hz => (mem_sdiff.mp hz).2 z
      have u : r ≠ i := fun eq => hn (eq ▸ z)
      rw [f.inside.no_row a P,g.inside.row r hq,g.rows r z,ite_eq_right u,zero_add,add_zero]
    · rw [g.inside.no_row z P,add_zero,f.inside.row r sdiff_subset,
        f.rows r (mem_sdiff.mpr ⟨hr,z⟩)]
      exact debit_point hb r
  · intro s hs
    rw [bridge_col x y hi]
    by_cases z : s ∈ Q
    · have a : s ∉ P \ Q := fun hz => (mem_sdiff.mp hz).2 z
      rw [f.inside.no_col a K,zero_add,g.inside.col s hk]
      exact (Nat.add_le_add_right (g.cols s z) _).trans_eq (debit_point hc s)
    · have u : s ≠ j := fun eq => z (eq.symm ▸ hj)
      rw [g.inside.no_col z K,add_zero,ite_eq_right u,add_zero,f.inside.col s sdiff_subset]
      exact f.cols s (mem_sdiff.mpr ⟨hs,z⟩)

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}

variable {x y : ι → κ → ℕ} {t : ℕ}

abbrev Place (ι κ : Type*) := ι ⊕ κ

def zone (K : Finset ι) (P : Finset κ) : Place ι κ → Prop
  | .inl u => u ∈ K
  | .inr v => v ∈ P

structure Mark (x : ι → κ → ℕ) (o : Place ι κ) (f : ι → κ → Place ι κ) : Prop where
  side : ∀ r s, x r s ≠ 0 → f r s = .inl r ∨ f r s = .inr s
  avoid : ∀ r s, x r s ≠ 0 → f r s ≠ o
  unique : ∀ r s u v, x r s ≠ 0 → x u v ≠ 0 → f r s = f u v → r = u ∧ s = v

def Forest (x : ι → κ → ℕ) := ∀ o : Place ι κ, ∃ f, Mark x o f

variable {o z : Place ι κ} {f g : ι → κ → Place ι κ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem Mark.inside (a : Mark x o f) (h : Inside K P x) (v : x i j ≠ 0) :
    zone K P (f i j) := by
  rcases a.side i j v with e|e <;> rw [e]
  · exact (h i j v).1
  · exact (h i j v).2

omit [DecidableEq ι] [DecidableEq κ] in
theorem far_apart (h : Disjoint S T) (w : Disjoint P Q) (l : zone S P z) (r : zone T Q z) :
    False := by
  cases z with
  | inl _ => exact disjoint_left.mp h l r
  | inr _ => exact disjoint_left.mp w l r

omit [DecidableEq ι] [DecidableEq κ] in
theorem Mark.join_unique (a : Mark x o f) (d : Mark y z g) (u : Inside S P x)
    (v : Inside T Q y) (h : Disjoint S T) (w : Disjoint P Q) {r u' : ι} {s v' : κ}
    (hx : x r s ≠ 0) (hy : y u' v' ≠ 0) : f r s ≠ g u' v' := by
  intro eq
  exact far_apart h w (eq ▸ a.inside u hx) (d.inside v hy)

def attach (x y : ι → κ → ℕ) (f g : ι → κ → Place ι κ) (z : Place ι κ)
    (r : ι) (s : κ) :=
  if x r s ≠ 0 then f r s else if y r s ≠ 0 then g r s else z

omit [DecidableEq ι] [DecidableEq κ] in
theorem attach_view {r : ι} {s : κ} {j : κ} {i : ι} (a : x r s ≠ 0 ∨ y r s ≠ 0 ∨ (r = i ∧ s = j)) :
    (x r s ≠ 0 ∧ attach x y f g z r s = f r s) ∨
    (y r s ≠ 0 ∧ attach x y f g z r s = g r s) ∨
    (r = i ∧ s = j ∧ attach x y f g z r s = z) := by
  by_cases t : x r s ≠ 0
  · exact .inl ⟨t,ite_eq_left t⟩
  rw [attach,ite_eq_right t]
  by_cases w : y r s ≠ 0
  · exact .inr (.inl ⟨w,ite_eq_left w⟩)
  obtain ⟨e,b⟩ := (a.resolve_left t).resolve_left w
  exact .inr (.inr ⟨e,b,ite_eq_right w⟩)

variable {o₁ o₂ : Place ι κ}

theorem Mark.attach_edge (a : Mark x o₁ f) (d : Mark y o₂ g)
    (u : Inside S P x) (v : Inside T Q y) (h : Disjoint S T) (w : Disjoint P Q)
    (e : z = .inl i ∨ z = .inr j) (r : z ≠ o)
    (lf : ∀ i j, x i j ≠ 0 → f i j ≠ o ∧ f i j ≠ z)
    (rg : ∀ i j, y i j ≠ 0 → g i j ≠ o ∧ g i j ≠ z) :
    Mark (bridge x y i j t) o (attach x y f g z) := by
  have view := fun r s => @attach_view ι κ x y z f g r s j i
  constructor
  · intro k l vk
    rcases view _ _ (bridge_pos vk) with ⟨p,q⟩|⟨p,q⟩|⟨rfl,rfl,q⟩
    · rw [q]
      exact a.side k l p
    · rw [q]
      exact d.side k l p
    · rw [q]
      exact e
  · intro k l vk
    rcases view _ _ (bridge_pos vk) with ⟨p,q⟩|⟨p,q⟩|⟨_,_,q⟩
    · rw [q]
      exact (lf k l p).1
    · rw [q]
      exact (rg k l p).1
    · rw [q]
      exact r
  · intro k l m n vk vm eq
    rcases view _ _ (bridge_pos vk) with ⟨p,q⟩|⟨p,q⟩|⟨pi,pj,q⟩ <;>
      rcases view _ _ (bridge_pos vm) with ⟨b,c⟩|⟨b,c⟩|⟨bi,bj,c⟩ <;> rw [q,c] at eq
    · exact a.unique k l m n p b eq
    · exact (a.join_unique d u v h w p b eq).elim
    · exact ((lf k l p).2 eq).elim
    · exact (a.join_unique d u v h w b p eq.symm).elim
    · exact d.unique k l m n p b eq
    · exact ((rg k l p).2 eq).elim
    · exact ((lf m n b).2 eq.symm).elim
    · exact ((rg m n b).2 eq.symm).elim
    · exact ⟨pi.trans bi.symm,pj.trans bj.symm⟩

theorem Forest.merge (a : Forest x) (d : Forest y) (u : Inside S P x) (v : Inside T Q y)
    (h : Disjoint S T) (w : Disjoint P Q) (hi : i ∈ S) (hj : j ∈ Q) (t : ℕ) :
    Forest (bridge x y i j t) := by
  intro o
  have zl : zone S P (.inl i) := hi
  have zr : zone T Q (.inr j) := hj
  by_cases left : zone S P o
  · obtain ⟨f,m⟩ := a o
    obtain ⟨g,n⟩ := d (.inr j)
    have ne : (Sum.inr j : Place ι κ) ≠ o := fun e => far_apart h w left (e ▸ zr)
    refine ⟨_,m.attach_edge n u v h w (.inr rfl) ne ?_ ?_⟩
    · intro r s p
      exact ⟨m.avoid _ _ p,fun e => far_apart h w (e ▸ m.inside u p) zr⟩
    · intro r s p
      exact ⟨fun e => far_apart h w left (e ▸ n.inside v p),n.avoid _ _ p⟩
  · obtain ⟨f,m⟩ := a (.inl i)
    obtain ⟨g,n⟩ := d o
    have ne : (Sum.inl i : Place ι κ) ≠ o := fun e => left (e ▸ zl)
    refine ⟨_,m.attach_edge n u v h w (.inl rfl) ne ?_ ?_⟩
    · intro r s p
      exact ⟨fun e => left (e ▸ m.inside u p),m.avoid _ _ p⟩
    · intro r s p
      exact ⟨n.avoid _ _ p,fun e => far_apart h w zl (e ▸ n.inside v p)⟩

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}

variable {x y : ι → κ → ℕ} {t : ℕ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem no_edges (h : Hall G P b c K) (e : ¬∃ i ∈ K, ∃ j ∈ P, G i j) :
    Transport G P b c K (fun _ _ => 0) := by
  refine ⟨fun _ _ u => (u rfl).elim,fun _ _ u => (u rfl).elim,?_,fun _ _ => by simp⟩
  intro i hi
  have hz : near G P {i} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨p,r,w,t⟩ := mem_near.mp hj
    exact e ⟨i,hi,j,p,mem_singleton.mp w ▸ t⟩
  have v := h _ (singleton_subset_iff.mpr hi)
  rw [hz,sum_singleton,sum_empty] at v
  simp [Nat.eq_zero_of_le_zero v]

omit [DecidableEq ι] [DecidableEq κ] in
theorem forest_zero : Forest (fun (_ : ι) (_ : κ) => 0) :=
  fun o => ⟨fun _ _ => o,fun _ _ v => (v rfl).elim,fun _ _ v => (v rfl).elim,
    fun _ _ _ _ v => (v rfl).elim⟩

theorem Hall.forest (h : Hall G P b c K) : ∃ x, Transport G P b c K x ∧ Forest x := by
  suffices aux : ∀ n, ∀ (K : Finset ι) (P : Finset κ) (b : ι → ℕ) (c : κ → ℕ),
      K.card + P.card = n → Hall G P b c K → ∃ x, Transport G P b c K x ∧ Forest x from
    aux _ K P b c rfl h
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro K P b c nn hall
    by_cases ex : ∃ i ∈ K, ∃ j ∈ P, G i j
    · obtain ⟨i,hi,j,hj,e⟩ := ex
      obtain ⟨T,ht,Q,hq,u,t,hb,hc,r,s⟩ := hall.split i hj
      have a := (subset_erase.mp ht).1
      have w := (subset_erase.mp ht).2
      have xl := card_sdiff_add_card_eq_card a
      have xr := card_sdiff_add_card_eq_card hq
      have l := card_pos.mpr (show Q.Nonempty from ⟨_,u⟩)
      have z := card_pos.mpr (show (K \ T).Nonempty from ⟨_,mem_sdiff.mpr ⟨hi,w⟩⟩)
      obtain ⟨x,tx,fx⟩ := ih ((K \ T).card + (P \ Q).card) (by omega) _ _ _ _ rfl r
      obtain ⟨y,ty,fy⟩ := ih (T.card + Q.card) (by omega) _ _ _ _ rfl s
      exact ⟨_,Transport.merge ht hq hi u e hb hc tx ty,fx.merge fy tx.inside ty.inside
        disjoint_sdiff.symm disjoint_sdiff.symm (mem_sdiff.mpr ⟨hi,w⟩) u t⟩
    · exact ⟨_,no_edges hall ex,forest_zero⟩

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}

variable {x y : ι → κ → ℕ} {t : ℕ}

def bill (p : ι → ℕ) (H : Finset ι) (v : ι → ℕ) (r : ι) :=
  v r + if v r = 0 ∨ r ∈ H then 0 else p r

def Budget (p : ι → ℕ) (K : Finset ι) (v : ι → ℕ) (d : ℕ) :=
  ∃ H : Finset ι, H.card ≤ 1 ∧ (∑ r ∈ K, bill p H v r) ≤ d

structure Plan (G : ι → κ → Prop) (P : Finset κ) (a : ι → ℕ)
    (c : κ → ℕ) (p : ι → ℕ) (K : Finset ι) (x : ι → κ → ℕ) : Prop where
  inside : Inside K P x
  allowed : ∀ i j, x i j ≠ 0 → G i j
  rows : ∀ i ∈ K, a i ≤ ∑ j ∈ P, x i j
  cols : ∀ j ∈ P, Budget p K (fun i => x i j) (c j)

def Solved (G : ι → κ → Prop) (P : Finset κ) (a : ι → ℕ) (c : κ → ℕ)
    (p : ι → ℕ) (K : Finset ι) :=
  ∃ x, Plan G P a c p K x ∧ ∀ i ∈ K, (∑ j ∈ P, x i j) = a i

variable {v w : ι → ℕ} {d : ℕ}

theorem Budget.mono (h : Budget p K v d) (u : ∀ i, w i ≤ v i) : Budget p K w d := by
  obtain ⟨H,s,f⟩ := h
  refine ⟨H,s,(sum_le_sum ?_).trans f⟩
  intro r _
  have t := u r
  by_cases e : w r = 0
  · simp [bill,e]
  have hv : v r ≠ 0 := by omega
  simp only [bill,e,hv,false_or]
  exact Nat.add_le_add_right t _

theorem Budget.extend (h : Budget p S v d) (s : S ⊆ K)
    (hw : ∀ i, w i = v i) (u : ∀ i, v i ≠ 0 → i ∈ S) : Budget p K w d := by
  obtain ⟨H,t,g⟩ := h
  refine ⟨H,t,?_⟩
  rw [funext hw,← sum_subset s]
  · exact g
  intro i _ hi
  have e : v i = 0 := Classical.byContradiction fun v => hi (u i v)
  simp [bill,e]

theorem Plan.down (h : Plan G P a c p K x)
    (v : ∀ i j, y i j ≤ x i j) (rows : ∀ i ∈ K, a i ≤ ∑ j ∈ P, y i j) :
    Plan G P a c p K y := by
  have pos : ∀ i j, y i j ≠ 0 → x i j ≠ 0 :=
    fun i j hy => ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hy) (v i j))
  exact ⟨fun i j z => h.inside i j (pos i j z),fun i j z => h.allowed i j (pos i j z),
    rows,fun j hj => (h.cols j hj).mono fun i => v i j⟩

omit [DecidableEq ι] in
theorem cut_to (v : ι → ℕ) (s : d ≤ ∑ i ∈ K, v i) :
    ∃ w : ι → ℕ, (∀ i, w i ≤ v i) ∧ (∑ i ∈ K, w i) = d := by
  classical
  induction K using Finset.induction_on generalizing d with
  | empty => exact ⟨fun _ => 0,fun _ => Nat.zero_le _,le_antisymm (by simp) (by simpa using s)⟩
  | @insert i K hi ih =>
    rw [sum_insert hi] at s
    obtain ⟨w,le,eq⟩ := ih (d := d - v i) (by omega)
    refine ⟨fun j => if j = i then min d (v i) else w j,?_,?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        simp
      · simpa only [ite_eq_right h] using le j
    · rw [sum_insert hi,ite_eq_left rfl]
      have t : (∑ j ∈ K, if j = i then min d (v i) else w j) = ∑ j ∈ K, w j :=
        sum_congr rfl fun j hj => ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))
      rw [t,eq]
      omega

theorem Plan.trim (h : Plan G P a c p K x) : Solved G P a c p K := by
  let y := fun i => if v : i ∈ K then (cut_to (x i) (h.rows i v)).choose else x i
  have row : ∀ i ∈ K, (∑ j ∈ P, y i j) = a i := by
    intro i hi
    unfold y
    simp only [dite_eq_left hi]
    exact (cut_to (x i) (h.rows i hi)).choose_spec.2
  refine ⟨y,h.down ?_ (fun i hi => le_of_eq (row i hi).symm),row⟩
  intro i j
  unfold y
  by_cases v : i ∈ K
  · rw [dite_eq_left v]
    exact (cut_to (x i) (h.rows i v)).choose_spec.1 j
  · rw [dite_eq_right v]

omit [DecidableEq ι] in
theorem Inside.off_col (h : Inside K P x) (r : ι) (hj : j ∉ P) : x r j = 0 :=
  Classical.byContradiction fun v => hj (h r j v).2

variable [DecidableEq κ]

theorem Plan.merge (s : S ⊆ K) (q : Q ⊆ P) (h : Plan G Q a c p S x)
    (g : Plan G (P \ Q) a c p (K \ S) y) :
    Plan G P a c p K (fun i j => x i j + y i j) := by
  constructor
  · intro i j hij
    change x i j + y i j ≠ 0 at hij
    by_cases e : x i j = 0
    · rw [e,zero_add] at hij
      exact ⟨sdiff_subset (g.inside _ _ hij).1,sdiff_subset (g.inside _ _ hij).2⟩
    · exact ⟨s (h.inside _ _ e).1,q (h.inside _ _ e).2⟩
  · intro i j hij
    change x i j + y i j ≠ 0 at hij
    by_cases e : x i j = 0
    · rw [e,zero_add] at hij
      exact g.allowed _ _ hij
    · exact h.allowed _ _ e
  · intro i hi
    rw [sum_add_distrib]
    by_cases v : i ∈ S
    · rw [h.inside.row i q]
      exact (h.rows i v).trans (Nat.le_add_right _ _)
    · rw [g.inside.row i sdiff_subset]
      exact (g.rows i (mem_sdiff.mpr ⟨hi,v⟩)).trans (Nat.le_add_left _ _)
  · intro j hj
    by_cases e : j ∈ Q
    · refine (h.cols j e).extend s ?_ (fun i z => (h.inside i j z).1)
      intro i
      rw [g.inside.off_col i (show j ∉ P \ Q from fun v => (mem_sdiff.mp v).2 e),add_zero]
    · refine (g.cols j (mem_sdiff.mpr ⟨hj,e⟩)).extend sdiff_subset ?_
        (fun i z => (g.inside i j z).1)
      intro i
      rw [h.inside.off_col i e,zero_add]

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}

variable {x y : ι → κ → ℕ} {t : ℕ}

variable {o : Place ι κ} {f : ι → κ → Place ι κ}

def net (p : ι → ℕ) (x : ι → κ → ℕ) (f : ι → κ → Place ι κ) (i : ι) (j : κ) :=
  if f i j = .inl i then x i j - p i else x i j

theorem net_le : net p x f i j ≤ x i j := by
  unfold net
  split
  · exact Nat.sub_le _ _
  · exact le_rfl

theorem net_pos (h : net p x f i j ≠ 0) : x i j ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero h) net_le)

theorem Mark.free (h : Mark x (.inl i) f) (j : κ) : net p x f i j = x i j := by
  by_cases v : x i j = 0
  · exact Nat.eq_zero_of_le_zero (net_le.trans_eq v) |>.trans v.symm
  · exact ite_eq_right (h.avoid _ _ v)

theorem Mark.pay (h : Mark x o f) (P : Finset κ) (p : ι → ℕ) (i : ι) :
    (∑ j ∈ P, x i j) ≤ (∑ j ∈ P, net p x f i j) + p i := by
  let H := P.filter fun j => x i j ≠ 0 ∧ f i j = .inl i
  have hc : H.card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨u,v⟩ := (mem_filter.mp hj).2
    obtain ⟨r,s⟩ := (mem_filter.mp hk).2
    exact (h.unique i j i k u r (v.trans s.symm)).2
  have eq : (∑ j ∈ P, x i j) ≤
      ∑ j ∈ P, (net p x f i j + (if j ∈ H then p i else 0)) := by
    apply sum_le_sum
    intro j hj
    by_cases v : x i j = 0
    · rw [v]
      exact Nat.zero_le _
    by_cases z : f i j = .inl i
    · have a : j ∈ H := mem_filter.mpr ⟨hj,v,z⟩
      rw [ite_eq_left a,net,ite_eq_left z]
      omega
    · rw [net,ite_eq_right z]
      exact Nat.le_add_right _ _
  have t : P.filter (fun j => j ∈ H) = H := by
    ext j
    exact ⟨fun w => (mem_filter.mp w).2,fun w => mem_filter.mpr ⟨(mem_filter.mp w).1,w⟩⟩
  rw [sum_add_distrib,← sum_filter,t,sum_const,nsmul_eq_mul,Nat.cast_id] at eq
  exact eq.trans (Nat.add_le_add_left ((Nat.mul_le_mul_right _ hc).trans_eq (one_mul _)) _)

theorem Mark.budget (h : Mark x o f) (p : ι → ℕ) (bound : (∑ i ∈ K, x i j) ≤ c j) :
    Budget p K (fun i => net p x f i j) (c j) := by
  let H := K.filter fun i => x i j ≠ 0 ∧ f i j = .inr j
  have hc : H.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    obtain ⟨u,v⟩ := (mem_filter.mp hi).2
    obtain ⟨r,s⟩ := (mem_filter.mp hk).2
    exact (h.unique i j k j u r (v.trans s.symm)).1
  refine ⟨H,hc,(sum_le_sum ?_).trans bound⟩
  intro i hi
  unfold bill
  simp only
  by_cases w : net p x f i j = 0 ∨ i ∈ H
  · rw [ite_eq_left w,add_zero]
    exact net_le
  have z := net_pos (not_or.mp w).1
  have e := (h.side _ _ z).resolve_right fun t => w (.inr (mem_filter.mpr ⟨hi,z,t⟩))
  rw [ite_eq_right w,net,ite_eq_left e]
  have hv := (not_or.mp w).1
  rw [net,ite_eq_left e] at hv
  omega

theorem rooted (i : ι)
    (h : Hall G P (debit (fun r => a r + p r) i (p i)) c K) :
    ∃ x, Plan G P a c p K x := by
  obtain ⟨x,t,f⟩ := h.forest
  obtain ⟨m,v⟩ := f (.inl i)
  refine ⟨net p x m,fun r s w => t.inside r s (net_pos w),
    fun r s w => t.allowed r s (net_pos w),?_,fun j hj => v.budget p (t.cols j hj)⟩
  intro r hr
  have row := t.rows r hr
  by_cases e : r = i
  · subst r
    have he : (∑ j ∈ P, net p x m i j) = ∑ j ∈ P, x i j :=
      sum_congr rfl fun j _ => v.free j
    rw [he,row]
    simp [debit]
  · rw [debit,ite_eq_right e] at row
    have z := v.pay P p r
    rw [row] at z
    omega

theorem Hall.surplus (h : Hall G P (fun r => a r + p r) c K) : ∃ x, Plan G P a c p K x := by
  rcases K.eq_empty_or_nonempty with e|u
  · subst K
    refine ⟨fun _ _ => 0,fun _ _ v => (v rfl).elim,fun _ _ v => (v rfl).elim,
      fun i hi => (notMem_empty i hi).elim,fun _ _ => ⟨∅,by simp,by simp⟩⟩
  obtain ⟨i,_⟩ := u
  apply rooted i
  intro X hx
  refine (sum_le_sum ?_).trans (h _ hx)
  intro r _
  unfold debit
  split
  · next he => subst r; exact Nat.sub_le _ _
  · exact le_rfl

theorem Block.rooted (h : Block G P (fun r => a r + p r) c p S i) :
    ∃ x, Plan G (near G P S) a c p S x := by
  apply SharedPools.rooted i
  intro X hx
  rw [near_inside hx]
  have v := h.2.2 X hx
  have eq := debit_sum (d := fun r => a r + p r) (x := i) (t := p i)
    (Nat.le_add_left (p i) (a i)) X
  unfold gap at v
  simp only at v
  by_cases t : i ∈ X
  · rw [ite_eq_left t] at eq v
    omega
  · rw [ite_eq_right t] at eq v
    omega

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}

theorem Peelable.plan (h : Peelable G P (fun i => a i + p i) c p K) :
    ∃ x, Plan G P a c p K x := by
  induction K using Finset.strongInductionOn generalizing P with
  | _ K ih =>
    by_cases g : Hall G P (fun i => a i + p i) c K
    · exact g.surplus
    obtain ⟨S,hs,⟨r,u⟩,hp⟩ := h.order.block g
    have lt : K \ S ⊂ K :=
      ⟨sdiff_subset,fun w => (mem_sdiff.mp (w (hs u.1))).2 u.1⟩
    obtain ⟨x,hx⟩ := u.rooted
    obtain ⟨y,hy⟩ := ih _ lt hp
    exact ⟨_,Plan.merge hs near_sub hx hy⟩

theorem Peelable.solved (h : Peelable G P (fun i => a i + p i) c p K) :
    Solved G P a c p K := by
  obtain ⟨x,v⟩ := h.plan
  exact v.trim

theorem Ordered.solved (h : Ordered G P (fun i => a i + p i) c p K) :
    Solved G P a c p K := h.peel.solved

theorem connected_supply
    (h : ∀ S ⊆ K, S.Nonempty → Linked G P S → ∃ i ∈ S,
      (∑ r ∈ S, a r) + (∑ r ∈ S, p r) ≤ (∑ s ∈ near G P S, c s) + p i) :
    Solved G P a c p K := by
  have z : LocalCuts G P (fun i => a i + p i) c p K := by
    intro S hs he l
    obtain ⟨i,hi,w⟩ := h S hs he l
    refine ⟨i,hi,?_⟩
    unfold gap
    simp only [sum_add_distrib]
    omega
  exact z.peel.solved

theorem common_supply (t : ℕ)
    (h : ∀ S ⊆ K, S.Nonempty → Linked G P S →
      (∑ r ∈ S, a r) + (S.card - 1)*t ≤ ∑ s ∈ near G P S, c s) :
    Solved G P a c (fun _ => t) K := by
  apply connected_supply
  intro S hs he l
  obtain ⟨i,hi⟩ := he
  refine ⟨i,hi,?_⟩
  have v := h S hs ⟨i,hi⟩ l
  have hc := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have eq : (S.card - 1) * t + t = S.card * t := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hc]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
  omega

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}

def exclusive (G : ι → κ → Prop) (P : Finset κ) (U X : Finset ι) :=
  near G P U \ near G P (U \ X)

def Barrier (G : ι → κ → Prop) (P : Finset κ) (a : ι → ℕ) (c : κ → ℕ)
    (p : ι → ℕ) (U : Finset ι) :=
  U.Nonempty ∧ ∀ X ⊆ U, ∀ i ∈ X,
    (∑ j ∈ exclusive G P U X, c j) + p i < ∑ r ∈ X, (a r + p r)

theorem gap_drop (h : S ⊆ U) (i : ι) :
    (∑ j ∈ exclusive G P U S, c j) + p i < (∑ r ∈ S, b r) ↔
      gap G P b c (U \ S) + (p i : ℤ) < gap G P b c U := by
  have s := sum_sdiff (f := b) h
  have t := sum_sdiff (f := c) (near_mono (G := G) (P := P)
    (show U \ S ⊆ U from sdiff_subset))
  unfold exclusive gap
  omega

theorem Barrier.maximal (h : Barrier G P a c p U) (hi : i ∈ U) :
    loss G P (fun r => a r + p r) c (U.erase i) + (p i : ℤ) <
      gap G P (fun r => a r + p r) c U := by
  obtain ⟨S,hs,e⟩ := exists_gap (G := G) (P := P) (b := fun r => a r + p r) (c := c)
    (K := U.erase i)
  have v := (subset_erase.mp hs).1
  have w := h.2 (U \ S) sdiff_subset i (mem_sdiff.mpr ⟨hi,(subset_erase.mp hs).2⟩)
  have t := (gap_drop (G := G) (P := P) (b := fun r => a r + p r) (c := c) (p := p)
    (show U \ S ⊆ U from sdiff_subset) i).mp w
  have u : U \ (U \ S) = S := by
    ext r
    simp only [mem_sdiff]
    exact ⟨fun z => Classical.byContradiction fun k => z.2 ⟨z.1,k⟩,
      fun z => ⟨v z,fun k => k.2 z⟩⟩
  rw [u,e] at t
  exact t

theorem Barrier.no_order (h : Barrier G P a c p U) (s : U ⊆ K) :
    ¬Ordered G P (fun r => a r + p r) c p K := by
  intro q
  obtain ⟨i,hi,hz⟩ := q.peel U s h.1
  exact (not_le.mpr (h.maximal hi)) ((gap_le_loss (Subset.rfl)).trans hz)

theorem barrier_of_stuck (e : U.Nonempty)
    (stuck : ∀ i ∈ U, ¬Last G P (fun r => a r + p r) c p U i) :
    Barrier G P a c p U := by
  let b := fun r => a r + p r
  obtain ⟨T,ht,m⟩ := exists_gap (G := G) (P := P) (b := b) (c := c) (K := U)
  have eq : T = U := by
    refine Subset.antisymm ht ?_
    intro i hi
    by_contra h
    exact stuck i hi (m.symm.trans_le (gap_missing h ht))
  subst T
  refine ⟨e,?_⟩
  intro S hs i hi
  apply (gap_drop (b := b) hs i).mpr
  rw [m]
  have sub : U \ S ⊆ U.erase i :=
    subset_erase.mpr ⟨sdiff_subset,fun w => (mem_sdiff.mp w).2 hi⟩
  exact lt_of_le_of_lt (add_le_add_left (gap_le_loss sub) _) (lt_of_not_ge (stuck i (hs hi)))

theorem no_order_iff :
    ¬Ordered G P (fun r => a r + p r) c p K ↔ ∃ U ⊆ K, Barrier G P a c p U := by
  constructor
  · rw [order_iff]
    unfold Peelable
    intro h
    push Not at h
    obtain ⟨U,hs,e,q⟩ := h
    exact ⟨U,hs,barrier_of_stuck e q⟩
  · rintro ⟨_,s,h⟩
    exact h.no_order s

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}

def takeback (G : ι → κ → Prop) (U : Finset ι) (V : Finset κ) :=
  near (fun j i => G i j) U V

theorem exclusive_in : exclusive G P U S ⊆ near G P U := sdiff_subset

theorem takeback_sub : takeback G U (exclusive G P U S) ⊆ S := by
  intro r e
  obtain ⟨u,j,t,v⟩ := mem_near.mp e
  obtain ⟨w,h⟩ := mem_sdiff.mp t
  exact Classical.byContradiction fun n =>
    h (mem_near.mpr ⟨near_sub w,r,mem_sdiff.mpr ⟨u,n⟩,v⟩)

theorem takeback_in (h : Q ⊆ near G P U) : Q ⊆ exclusive G P U (takeback G U Q) := by
  intro j t
  refine mem_sdiff.mpr ⟨h t,?_⟩
  intro n
  obtain ⟨_,i,e,v⟩ := mem_near.mp n
  exact (mem_sdiff.mp e).2 (mem_near.mpr ⟨(mem_sdiff.mp e).1,j,t,v⟩)

omit [DecidableEq ι] [DecidableEq κ] in
theorem takeback_live (h : Q ⊆ near G P U) (q : Q.Nonempty) : (takeback G U Q).Nonempty := by
  obtain ⟨j,t⟩ := q
  obtain ⟨_,i,v,e⟩ := mem_near.mp (h t)
  exact ⟨i,mem_near.mpr ⟨v,j,t,e⟩⟩

theorem reverse_hall :
    Hall (fun j i => G i j) U c b (near G P U) ↔
      ∀ S ⊆ U, (∑ j ∈ exclusive G P U S, c j) ≤ ∑ i ∈ S, b i := by
  constructor
  · intro h S _
    exact (h _ exclusive_in).trans (sum_le_sum_of_subset takeback_sub)
  · intro h Q hq
    exact (sum_le_sum_of_subset (takeback_in hq)).trans (h _ near_sub)

def Refuse (G : ι → κ → Prop) (P : Finset κ) (a : ι → ℕ) (c : κ → ℕ) (p : ι → ℕ)
    (U : Finset ι) :=
  U.Nonempty ∧ ∀ i ∈ U, Hall (fun j r => G r j) U c
    (debit (fun r => a r + p r) i (p i + 1)) (near G P U)

theorem barrier_iff_reverse (pos : ∀ i ∈ U, 0 < a i) :
    Barrier G P a c p U ↔ Refuse G P a c p U := by
  let b := fun r => a r + p r
  have ht : ∀ i ∈ U, p i + 1 ≤ b i := by
    intro i hi
    unfold b
    have := pos i hi
    omega
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u,?_⟩
    intro i hi
    apply reverse_hall.mpr
    intro S hs
    have e := debit_sum (ht i hi) S
    rcases S.eq_empty_or_nonempty with he|hn
    · subst S
      simp [exclusive]
    obtain ⟨k,hk⟩ := hn
    by_cases t : i ∈ S
    · have v := h S hs i t
      rw [ite_eq_left t] at e
      change (∑ j ∈ exclusive G P U S, c j) ≤ ∑ r ∈ S, debit b i (p i + 1) r
      change (∑ j ∈ exclusive G P U S, c j) + p i < ∑ r ∈ S, b r at v
      omega
    · have v := h S hs k hk
      rw [ite_eq_right t,add_zero] at e
      rw [show (∑ r ∈ S, debit (fun r => a r + p r) i (p i + 1) r) = _ from e]
      exact (Nat.le_add_right _ _).trans v.le
  · rintro ⟨u,h⟩
    refine ⟨u,?_⟩
    intro S hs i hi
    have v := reverse_hall.mp (h i (hs hi)) S hs
    have e := debit_sum (ht i (hs hi)) S
    rw [ite_eq_left hi] at e
    change (∑ j ∈ exclusive G P U S, c j) ≤ ∑ r ∈ S, debit b i (p i + 1) r at v
    change (∑ j ∈ exclusive G P U S, c j) + p i < ∑ r ∈ S, b r
    omega

omit [DecidableEq ι] [DecidableEq κ] in
theorem Transport.hall {x : ι → κ → ℕ} (t : Transport G P b c K x) : Hall G P b c K := by
  intro S hs
  calc
    (∑ i ∈ S, b i) = ∑ i ∈ S, ∑ j ∈ near G P S, x i j := by
      apply sum_congr rfl
      intro i hi
      rw [← t.rows i (hs hi)]
      exact (sum_subset near_sub fun j hj u => Classical.byContradiction fun w =>
        u (mem_near.mpr ⟨hj,i,hi,t.allowed i j w⟩)).symm
    _ = ∑ j ∈ near G P S, ∑ i ∈ S, x i j := sum_comm
    _ ≤ _ := sum_le_sum fun j hj => (sum_le_sum_of_subset hs).trans (t.cols j (near_sub hj))

theorem no_order_certificate (pos : ∀ i ∈ K, 0 < a i) :
    ¬Ordered G P (fun r => a r + p r) c p K ↔
      ∃ U ⊆ K, U.Nonempty ∧ ∀ i ∈ U, ∃ x, Transport (fun j r => G r j) U c
        (debit (fun r => a r + p r) i (p i + 1)) (near G P U) x := by
  rw [no_order_iff]
  constructor
  · rintro ⟨U,hu,h⟩
    have e := (barrier_iff_reverse (fun i hi => pos i (hu hi))).mp h
    refine ⟨U,hu,e.1,?_⟩
    intro i hi
    obtain ⟨x,t,_⟩ := (e.2 i hi).forest
    exact ⟨x,t⟩
  · rintro ⟨U,hu,u,h⟩
    refine ⟨U,hu,(barrier_iff_reverse (fun i hi => pos i (hu hi))).mpr ⟨u,?_⟩⟩
    intro i hi
    obtain ⟨x,t⟩ := h i hi
    exact t.hall

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ β : Type*}

structure Menu (ι κ β : Type*) where
  slots : Finset κ
  accepts : ι → κ → Prop
  uses : ι → κ → Finset β
  separate : ∀ i j, j ∈ slots → accepts i j →
    ∀ k l, l ∈ slots → accepts k l → ∀ r ∈ uses i j, r ∈ uses k l → j = l

namespace Menu

variable {M : Menu ι κ β} {K S : Finset ι} {a : ι → ℕ} {B : Finset β}

def survives (M : Menu ι κ β) (B : Finset β) (i : ι) (j : κ) :=
  M.accepts i j ∧ Disjoint (M.uses i j) B

def supply (M : Menu ι κ β) (S : Finset ι) := near M.accepts M.slots S

def live (M : Menu ι κ β) (B : Finset β) (S : Finset ι) :=
  near (M.survives B) M.slots S

theorem sub_live (M : Menu ι κ β) : M.live B S ⊆ M.supply S := by
  intro j t
  obtain ⟨p,i,u,h⟩ := mem_near.mp t
  exact mem_near.mpr ⟨p,i,u,h.1⟩

def Selected (M : Menu ι κ β) (B : Finset β) (a : ι → ℕ) (K : Finset ι) :=
  ∃ X : ι → Finset κ, (∀ i ∈ K, X i ⊆ M.slots ∧ (X i).card = a i ∧
    ∀ j ∈ X i, M.survives B i j) ∧
    (∀ i ∈ K, ∀ k ∈ K, i ≠ k → Disjoint (X i) (X k)) ∧
    ∀ i ∈ K, ∀ j ∈ X i, ∀ k ∈ K, ∀ l ∈ X k, ∀ r ∈ M.uses i j,
      r ∈ M.uses k l → i = k ∧ j = l

variable [DecidableEq ι] [DecidableEq κ]

theorem select (h : ∀ S ⊆ K, (∑ i ∈ S, a i) ≤ (M.live B S).card) :
    M.Selected B a K := by
  have q : Hall (M.survives B) M.slots a (fun _ => 1) K := by
    intro S hs
    simpa [live] using h S hs
  obtain ⟨x,t,_⟩ := q.forest
  let X := fun i => M.slots.filter fun j => x i j ≠ 0
  have gu : ∀ i ∈ K, ∀ j ∈ X i, x i j = 1 := by
    intro i hi j hj
    obtain ⟨s,w⟩ := mem_filter.mp hj
    have p := (single_le_sum (f := fun i => x i j) (fun _ _ => Nat.zero_le _) hi).trans
      (t.cols j s)
    omega
  have gd : ∀ i ∈ K, ∀ k ∈ K, i ≠ k → Disjoint (X i) (X k) := by
    intro i hi k hk ne
    apply disjoint_left.mpr
    intro j u v
    have sub : ({i,k} : Finset ι) ⊆ K := insert_subset hi (singleton_subset_iff.mpr hk)
    have l := (sum_le_sum_of_subset (f := fun i => x i j) sub).trans (t.cols j (mem_filter.mp u).1)
    rw [sum_insert (notMem_singleton.mpr ne),sum_singleton,gu i hi j u,gu k hk j v] at l
    omega
  refine ⟨X,?_,gd,?_⟩
  · intro i hi
    refine ⟨filter_subset _ _,?_,fun j hj => t.allowed i j (mem_filter.mp hj).2⟩
    rw [← t.rows _ hi,card_eq_sum_ones]
    calc
      _ = ∑ j ∈ X i, x i j := sum_congr rfl fun j hj => (gu i hi j hj).symm
      _ = _ := sum_subset (filter_subset _ _) fun j hj w =>
        Classical.byContradiction fun v => w (mem_filter.mpr ⟨hj,v⟩)
  · intro i hi j u k hk l v r hr hs
    obtain ⟨p,e⟩ := mem_filter.mp u
    obtain ⟨s,f⟩ := mem_filter.mp v
    have eq := M.separate i j p (t.allowed i j e).1 k l s (t.allowed k l f).1 r hr hs
    subst l
    exact ⟨Classical.byContradiction fun n => disjoint_left.mp (gd i hi k hk n) u v,rfl⟩

end Menu

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ β : Type*}

namespace Menu

variable {ρ : Type*} {M : Menu ι κ β} {N : Menu ι ρ β}
variable {K S T : Finset ι} {a : ι → ℕ} {B D : Finset β}

def touches (M : Menu ι κ β) (S : Finset ι) (j : κ) (r : β) :=
  j ∈ M.slots ∧ ∃ i ∈ S, M.accepts i j ∧ r ∈ M.uses i j

def sees (M : Menu ι κ β) (S : Finset ι) (r : β) := ∃ j, M.touches S j r

theorem touched_few {A : Finset κ}
    (h : ∀ j ∈ A, ∃ r ∈ D, M.touches S j r) : A.card ≤ D.card := by
  classical
  let f := fun j => if v : j ∈ A then some ((h j v).choose) else none
  have m : ∀ j ∈ A, ∃ r ∈ D, f j = some r ∧ M.touches S j r := by
    intro j v
    have t := (h j v).choose_spec
    exact ⟨_,t.1,dite_eq_left v,t.2⟩
  have g : Set.MapsTo f ↑A ↑(D.image some) := by
    intro j hj
    obtain ⟨r,w,e,_⟩ := m j hj
    exact mem_image.mpr ⟨r,w,e.symm⟩
  have u : Set.InjOn f ↑A := by
    intro j hj l hl eq
    obtain ⟨r,_,e,v,i,s,p,ir⟩ := m j hj
    obtain ⟨t,_,z,w,k,_,q,kt⟩ := m l hl
    have same := Option.some.inj (e.symm.trans (eq.trans z))
    subst t
    exact M.separate i j v p k l w q r ir kt
  exact (card_le_card_of_injOn f g u).trans card_image_le

variable [DecidableEq κ]

def dead (M : Menu ι κ β) (B : Finset β) (S : Finset ι) := M.supply S \ M.live B S

theorem sum_slots (M : Menu ι κ β) (B : Finset β) (S : Finset ι) :
    (M.dead B S).card + (M.live B S).card = (M.supply S).card :=
  card_sdiff_add_card_eq_card M.sub_live

theorem hit_dead {j : κ} (h : j ∈ M.dead B S) : ∃ r ∈ B, M.touches S j r := by
  obtain ⟨m,q⟩ := mem_sdiff.mp h
  obtain ⟨v,i,s,p⟩ := mem_near.mp m
  have w : ¬Disjoint (M.uses i j) B := fun u => q (mem_near.mpr ⟨v,i,s,p,u⟩)
  obtain ⟨r,e,t⟩ := not_disjoint_iff.mp w
  exact ⟨r,t,v,i,s,p,e⟩

theorem dead_bound (M : Menu ι κ β) (B : Finset β) (S : Finset ι) :
    (M.dead B S).card ≤ B.card :=
  touched_few fun _ h => hit_dead h

def overlaps (M : Menu ι κ β) (N : Menu ι ρ β) (S T : Finset ι) :=
  (M.supply S).filter fun j => ∃ r, M.touches S j r ∧ N.sees T r

variable [DecidableEq ρ]

theorem combined_bound (M : Menu ι κ β) (N : Menu ι ρ β) (B : Finset β) (S T : Finset ι) :
    (M.dead B S).card + (N.dead B T).card ≤ B.card + (M.overlaps N S T).card := by
  have n : (N.dead B T).card ≤ (B.filter (N.sees T)).card := by
    apply touched_few (M := N) (S := T)
    intro j v
    obtain ⟨r,u,t⟩ := hit_dead v
    exact ⟨r,mem_filter.mpr ⟨u,j,t⟩,t⟩
  have m : (M.dead B S \ M.overlaps N S T).card ≤ (B.filter fun r => ¬N.sees T r).card := by
    apply touched_few (M := M) (S := S)
    intro j v
    obtain ⟨w,q⟩ := mem_sdiff.mp v
    obtain ⟨r,u,t⟩ := hit_dead w
    exact ⟨r,mem_filter.mpr ⟨u,fun y => q (mem_filter.mpr ⟨sdiff_subset w,r,t,y⟩)⟩,t⟩
  have c := card_filter_add_card_filter_not (s := B) (N.sees T)
  have a := card_le_card_sdiff_add_card (s := M.dead B S) (t := M.overlaps N S T)
  omega

end Menu

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ β : Type*}

namespace Menu

variable {ρ : Type*} {M : Menu ι κ β} {N : Menu ι ρ β}
variable {K S T : Finset ι} {a : ι → ℕ} {B D : Finset β}

variable [DecidableEq ι] [DecidableEq κ] {d : ℕ}

def slack (M : Menu ι κ β) (a : ι → ℕ) (S : Finset ι) :=
  (M.supply S).card + 1 - (∑ i ∈ S, a i)

theorem shortage (h : ¬M.Selected B a K) :
    ∃ S ⊆ K, S.Nonempty ∧ M.slack a S ≤ (M.dead B S).card := by
  have n : ¬∀ S ⊆ K, (∑ i ∈ S, a i) ≤ (M.live B S).card := fun e => h (select e)
  push Not at n
  obtain ⟨S,s,q⟩ := n
  have e : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with v|v
    · simp [v] at q
    · exact v
  refine ⟨S,s,e,?_⟩
  have y := M.sum_slots B S
  unfold slack
  omega

theorem one (h : ∀ S ⊆ K, S.Nonempty → d < M.slack a S)
    (b : B.card ≤ d) : M.Selected B a K := by
  by_contra n
  obtain ⟨S,s,e,t⟩ := shortage n
  exact (h S s e).not_ge (t.trans ((M.dead_bound B S).trans b))

variable [DecidableEq ρ]

theorem two (h : ∀ S ⊆ K, S.Nonempty → M.slack a S ≤ d →
    ∀ T ⊆ K, T.Nonempty → N.slack a T ≤ d →
      d + (M.overlaps N S T).card < M.slack a S + N.slack a T)
    (b : B.card ≤ d) : M.Selected B a K ∨ N.Selected B a K := by
  by_contra! q
  obtain ⟨S,s,u,r⟩ := shortage q.1
  obtain ⟨T,t,v,w⟩ := shortage q.2
  have l := h S s u (r.trans ((M.dead_bound B S).trans b))
    T t v (w.trans ((N.dead_bound B T).trans b))
  have z := M.combined_bound N B S T
  omega

end Menu

end

end SharedPools
end

section
open Finset SharedPools
open scoped Classical

namespace QuotaRelay

noncomputable section

variable {ι κ β γ : Type*}
variable {K S T : Finset ι} {a : ι → ℕ} {B : Finset β}
variable {M N : Menu ι κ β} {d : ℕ}

def need (a : ι → ℕ) (S : Finset ι) : ℕ := ∑ i ∈ S, a i

def short (M : Menu ι κ β) (B : Finset β) (a : ι → ℕ) (S : Finset ι) :=
  (M.live B S).card < need a S

theorem witness (h : ¬M.Selected B a K) :
    ∃ S ⊆ K, S.Nonempty ∧ short M B a S := by
  by_contra! h'
  refine h (Menu.select fun S s => ?_)
  rcases S.eq_empty_or_nonempty with rfl|q
  · simp
  · exact le_of_not_gt (h' S s q)

theorem short.weak (h : short M B a S) (b : B.card ≤ d) :
    (M.supply S).card < need a S + d := by
  have q := M.sum_slots B S
  have w := (M.dead_bound B S).trans b
  unfold short at h
  omega

def hit (R : Finset β) (r : β) (w : ℕ) := if r ∈ R then w else 0

theorem erased {R : Finset β} (n : ¬Disjoint R B) (w : ℕ) :
    w ≤ ∑ r ∈ B, hit R r w := by
  obtain ⟨r,a,b⟩ := not_disjoint_iff.mp n
  have h := single_le_sum (f := fun r => hit R r w) (fun _ _ => Nat.zero_le _) b
  rwa [hit,ite_eq_left a] at h

def slotLoad (M : Menu ι κ β) (S : Finset ι) (w : κ → ι → ℕ) (j : κ) (r : β) :=
  ∑ i ∈ S, hit (M.uses i j) r (w j i)

def load (M : Menu ι κ β) (S : Finset ι) (w : κ → ι → ℕ) (r : β) :=
  ∑ j ∈ M.slots, slotLoad M S w j r

def total (M : Menu ι κ β) (S : Finset ι) (w : κ → ι → ℕ) :=
  ∑ j ∈ M.slots, ∑ i ∈ S, w j i

def Weights (M : Menu ι κ β) (S : Finset ι) (w : κ → ι → ℕ) (p : ℕ) :=
  ∀ j ∈ M.slots, (∑ i ∈ S, w j i) ≤ p ∧ ∀ i ∈ S, w j i ≠ 0 → M.accepts i j

variable {w : κ → ι → ℕ} {j : κ} {p : ℕ}

theorem Weights.at_slot (e : Weights M S w p) (u : j ∈ M.slots) (B : Finset β) :
    (∑ i ∈ S, w j i) ≤ (if j ∈ M.live B S then p else 0) +
      ∑ r ∈ B, slotLoad M S w j r := by
  split
  · exact (e _ u).1.trans (Nat.le_add_right _ _)
  next n =>
    rw [zero_add]
    simp only [slotLoad]
    rw [sum_comm]
    apply sum_le_sum
    intro i q
    by_cases v : w j i = 0
    · rw [v]
      exact Nat.zero_le _
    · apply erased
      intro t
      exact n (mem_near.mpr ⟨u,i,q,(e _ u).2 i q v,t⟩)

theorem Weights.left (e : Weights M S w p) (B : Finset β) :
    total M S w ≤ (M.live B S).card * p + ∑ r ∈ B, load M S w r := by
  have h := sum_le_sum (s := M.slots) fun j hj => e.at_slot hj B
  rw [sum_add_distrib,← sum_filter, sum_const, nsmul_eq_mul, sum_comm (s := M.slots) (t := B)] at h
  have eq : M.slots.filter (fun j => j ∈ M.live B S) = M.live B S := by
    ext j
    exact mem_filter.trans ⟨And.right,fun g => ⟨near_sub g,g⟩⟩
  rwa [eq] at h

theorem Weights.at_short (e : Weights M S w p) (h : short M B a S) :
    total M S w ≤ (need a S - 1) * p + ∑ r ∈ B, load M S w r :=
  (e.left B).trans (Nat.add_le_add_right (Nat.mul_le_mul_right p
    (by unfold short at h; omega)) _)

end

end QuotaRelay
end

section
open Finset SharedPools
open scoped Classical

namespace QuotaRelay

noncomputable section

variable {ι κ β γ : Type*}
variable {K S T : Finset ι} {a : ι → ℕ} {B : Finset β}
variable {M N : Menu ι κ β} {d : ℕ}

variable {A D : Finset κ}

def Cover (M : Menu ι κ β) (S : Finset ι) (N : Menu ι κ β) (T : Finset ι)
    (A D : Finset κ) :=
  ∀ j k r, M.touches S j r → N.touches T k r → j ∈ A ∨ k ∈ D

theorem Cover.bound (u : Cover M S N T A D) (B : Finset β) :
    (M.dead B S).card + (N.dead B T).card ≤ B.card + A.card + D.card := by
  let test := fun r => ∃ j, j ∉ A ∧ M.touches S j r
  have l : (M.dead B S \ A).card ≤ (B.filter test).card := by
    apply Menu.touched_few (M := M) (S := S)
    intro j v
    obtain ⟨h,p⟩ := mem_sdiff.mp v
    obtain ⟨r,t,q⟩ := Menu.hit_dead h
    exact ⟨r,mem_filter.mpr ⟨t,j,p,q⟩,q⟩
  have r : (N.dead B T \ D).card ≤ (B.filter fun r => ¬test r).card := by
    apply Menu.touched_few (M := N) (S := T)
    intro k v
    obtain ⟨h,p⟩ := mem_sdiff.mp v
    obtain ⟨r,t,q⟩ := Menu.hit_dead h
    refine ⟨r,mem_filter.mpr ⟨t,?_⟩,q⟩
    rintro ⟨j,n,w⟩
    exact p ((u j k r w q).resolve_left n)
  have e := card_filter_add_card_filter_not (s := B) test
  have x := card_le_card_sdiff_add_card (s := M.dead B S) (t := A)
  have y := card_le_card_sdiff_add_card (s := N.dead B T) (t := D)
  omega

def Separate (M : Menu ι κ β) (S : Finset ι) (N : Menu ι κ β) (T : Finset ι)
    (a : ι → ℕ) (d : ℕ) :=
  ∀ B : Finset β, B.card ≤ d → short M B a S → ¬short N B a T

theorem Cover.separate (u : Cover M S N T A D)
    (s : d + A.card + D.card < M.slack a S + N.slack a T) :
    Separate M S N T a d := by
  intro B b h q
  have e := u.bound B
  have x := M.sum_slots B S
  have y := N.sum_slots B T
  unfold short need at h q
  unfold Menu.slack at s
  omega

theorem Cover.rank (u : Cover M S N T A D)
    (h : need a S + need a T + d + A.card + D.card ≤
      (M.supply S).card + (N.supply T).card + 1) :
    Separate M S N T a d := by
  apply u.separate
  unfold Menu.slack
  unfold need at h
  omega

theorem direct (M N : Menu ι κ β) (S T : Finset ι) :
    Cover M S N T (M.overlaps N S T) ∅ := by
  intro j k r h q
  left
  obtain ⟨p,i,t,m,e⟩ := h
  exact mem_filter.mpr ⟨mem_near.mpr ⟨p,i,t,m⟩,r,⟨p,i,t,m,e⟩,k,q⟩

theorem Separate.symm (u : Separate M S N T a d) : Separate N T M S a d :=
  fun B b h q => u B b q h

end

end QuotaRelay
end

section
open Finset SharedPools
open scoped Classical

namespace QuotaRelay

noncomputable section

variable {ι κ β γ : Type*}
variable {K S T : Finset ι} {a : ι → ℕ} {B : Finset β}
variable {M N : Menu ι κ β} {d : ℕ}

theorem short.denies (h : short M B a S) (s : S ⊆ K) : ¬M.Selected B a K := by
  rintro ⟨X,x,e,_⟩
  have pair : (↑S : Set ι).PairwiseDisjoint X := fun i u j v n => e i (s u) j (s v) n
  have sub : S.biUnion X ⊆ M.live B S := by
    apply biUnion_subset.mpr
    intro i t j v
    have g := x i (s t)
    exact mem_near.mpr ⟨g.1 v,i,t,g.2.2 _ v⟩
  apply h.not_ge
  calc
    need a S = ∑ i ∈ S, (X i).card := sum_congr rfl fun i t => (x i (s t)).2.1.symm
    _ = (S.biUnion X).card := (card_biUnion pair).symm
    _ ≤ _ := card_le_card sub

theorem short.increase {D : Finset β} (h : short M B a S) (p : B ⊆ D) : short M D a S := by
  refine lt_of_le_of_lt (card_le_card ?_) h
  intro j u
  obtain ⟨t,i,z,e,q⟩ := mem_near.mp u
  exact mem_near.mpr ⟨t,i,z,e,q.mono_right p⟩

theorem short.hits (h : short M B a S) :
    M.slack a S ≤ (M.dead B S).card := by
  have e := M.sum_slots B S
  unfold Menu.slack
  unfold short need at h
  omega

theorem short.iff (M : Menu ι κ β) (B : Finset β) (a : ι → ℕ) (S : Finset ι) :
    short M B a S ↔ M.slack a S ≤ (M.dead B S).card := by
  refine ⟨short.hits,?_⟩
  intro h
  have e := M.sum_slots B S
  unfold Menu.slack at h
  unfold short need
  omega

theorem pick_many {X : Finset γ} {P : γ → β → Prop}
    (e : ∀ j ∈ X, ∃ r, P j r) :
    ∃ Y : Finset β, Y.card ≤ X.card ∧ ∀ j ∈ X, ∃ r ∈ Y, P j r := by
  choose f h using (fun j : ↥X => e j j.property)
  refine ⟨X.attach.image f,card_image_le.trans card_attach.le,?_⟩
  intro j v
  exact ⟨f ⟨j,v⟩,mem_image_of_mem f (mem_attach _ _),h ⟨j,v⟩⟩

variable {i : ι} {j : κ}

def Exposed (M : Menu ι κ β) (i : ι) :=
  ∀ j ∈ M.supply {i}, (M.uses i j).Nonempty

theorem touched {r : β} (h : M.touches {i} j r) (p : r ∈ B) :
    j ∈ M.dead B {i} := by
  obtain ⟨u,k,t,q,v⟩ := h
  obtain rfl := mem_singleton.mp t
  refine mem_sdiff.mpr ⟨mem_near.mpr ⟨u,k,mem_singleton_self _,q⟩,?_⟩
  intro w
  obtain ⟨_,l,s,_,a⟩ := mem_near.mp w
  obtain rfl := mem_singleton.mp s
  exact disjoint_left.mp a v p

theorem Exposed.extend (e : Exposed M i) (h : 0 < a i)
    {X : Finset κ} (s : X ⊆ M.dead B {i}) (n : X.card ≤ M.slack a {i}) :
    ∃ D : Finset β, D.card + X.card ≤ M.slack a {i} ∧ short M (B ∪ D) a {i} := by
  have sub : X ⊆ M.supply {i} := s.trans sdiff_subset
  have b : M.slack a {i} ≤ (M.supply {i}).card := by
    simp only [Menu.slack,sum_singleton]
    omega
  obtain ⟨Y,u,p,t⟩ := exists_subsuperset_card_eq sub n b
  obtain ⟨D,q,v⟩ := pick_many (X := Y \ X) (P := fun j r => r ∈ M.uses i j)
    (fun j w => e j (p (sdiff_subset w)))
  refine ⟨D,?_,(short.iff _ _ _ _).mpr (t.ge.trans (card_le_card ?_))⟩
  · have y := card_sdiff_add_card_eq_card u
    omega
  · intro j w
    by_cases m : j ∈ X
    · obtain ⟨r,z,g⟩ := Menu.hit_dead (s m)
      exact touched g (mem_union_left _ z)
    · obtain ⟨r,z,g⟩ := v j (mem_sdiff.mpr ⟨w,m⟩)
      obtain ⟨l,k,f,c⟩ := mem_near.mp (p w)
      rw [mem_singleton.mp f] at c
      exact touched ⟨l,i,mem_singleton_self _,c,g⟩ (mem_union_right _ z)

end

end QuotaRelay
end

section
open Finset SharedPools
open scoped Classical

namespace QuotaRelay

noncomputable section

variable {ι κ β γ : Type*}
variable {K S T : Finset ι} {a : ι → ℕ} {B : Finset β}
variable {M N : Menu ι κ β} {d : ℕ}
variable {L : Finset ι} {R : Finset κ} {G : ι → κ → Prop} {F : Finset (ι × κ)}

structure Matching (L : Finset ι) (R : Finset κ) (G : ι → κ → Prop)
    (F : Finset (ι × κ)) : Prop where
  edges : ∀ p ∈ F, p.1 ∈ L ∧ p.2 ∈ R ∧ G p.1 p.2
  left : Set.InjOn Prod.fst (↑F : Set (ι × κ))
  right : Set.InjOn Prod.snd (↑F : Set (ι × κ))

def dummy (R : Finset κ) : Finset (Option κ) := insert none (R.image some)

theorem sum_dummy (R : Finset κ) (w : Option κ → ℕ) :
    ∑ j ∈ dummy R, w j = w none + ∑ j ∈ R, w (some j) := by
  rw [dummy, sum_insert (by simp), sum_image]
  exact fun _ _ _ _ e => Option.some.inj e

def link (G : ι → κ → Prop) (i : ι) (j : Option κ) : Prop :=
  match j with
  | none => True
  | some u => G i u

def allowanceCol (d : ℕ) (j : Option κ) : ℕ :=
  match j with
  | none => d
  | some _ => 1

theorem see_dummy (G : ι → κ → Prop) (R : Finset κ) (q : S.Nonempty) :
    near (link G) (dummy R) S = dummy (near G R S) := by
  ext j
  rcases j with _ | j
  · simp [dummy,mem_near,link,q.exists_mem]
  · simp [dummy,mem_near,link]

theorem padded (e : ∀ X ⊆ L, X.card ≤ d + (near G R X).card) :
    Hall (link G) (dummy R) (fun _ => 1) (allowanceCol d) L := by
  intro X t
  rcases X.eq_empty_or_nonempty with rfl|u
  · simp
  · rw [see_dummy G R u, sum_dummy]
    simpa [allowanceCol] using e X t

theorem one_in_row {X : Finset γ} {f : γ → ℕ} {u v : γ}
    (q : (∑ j ∈ X, f j) ≤ 1) (s : u ∈ X) (t : v ∈ X)
    (e : f u ≠ 0) (w : f v ≠ 0) : u = v := by
  by_contra ne
  have sub : ({u,v} : Finset γ) ⊆ X := insert_subset s (singleton_subset_iff.mpr t)
  have r := (sum_le_sum_of_subset (f := f) sub).trans q
  rw [sum_pair ne] at r
  omega

theorem match_from_pad {x : ι → Option κ → ℕ}
    (u : Transport (link G) (dummy R) (fun _ => 1) (allowanceCol d) L x) :
    ∃ F, Matching L R G F ∧ L.card ≤ d + F.card := by
  let F := (L ×ˢ R).filter fun p => x p.1 (some p.2) ≠ 0
  have info : ∀ p ∈ F, p.1 ∈ L ∧ p.2 ∈ R ∧ x p.1 (some p.2) ≠ 0 := by
    intro p h
    obtain ⟨e,v⟩ := mem_filter.mp h
    exact ⟨(mem_product.mp e).1,(mem_product.mp e).2,v⟩
  have row : ∀ i ∈ L, x i none + (∑ j ∈ R, x i (some j)) = 1 :=
    fun i h => (sum_dummy R (x i)).symm.trans (u.rows i h)
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · intro p h
    obtain ⟨s,t,e⟩ := info p h
    exact ⟨s,t,u.allowed _ _ e⟩
  · intro p hp q hq eq
    obtain ⟨s,t,e⟩ := info p hp
    obtain ⟨_,v,w⟩ := info q hq
    change p.1 = q.1 at eq
    rw [← eq] at w
    exact Prod.ext eq (one_in_row (f := fun j => x p.1 (some j)) (by have := row _ s; omega) t v e w)
  · intro p hp q hq eq
    obtain ⟨s,t,e⟩ := info p hp
    obtain ⟨a,_,w⟩ := info q hq
    change p.2 = q.2 at eq
    rw [← eq] at w
    have c := u.cols (some p.2) (mem_insert_of_mem (mem_image_of_mem some t))
    exact Prod.ext (one_in_row c s a e w) eq
  · have c : (∑ i ∈ L, x i none) ≤ d := u.cols none (mem_insert_self _ _)
    have H := sum_congr (s₁ := L) rfl row
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at H
    have cnt : (∑ i ∈ L, ∑ j ∈ R, x i (some j)) ≤ F.card := by
      unfold F
      rw [card_filter, sum_product]
      refine sum_le_sum fun i r => sum_le_sum fun j v => ?_
      have y := (single_le_sum (f := fun j => x i (some j)) (fun _ _ => Nat.zero_le _) v)
      have z := row i r
      by_cases q : x i (some j) = 0
      · simp [q]
      · simp only [ite_eq_left (show x (i,j).1 (some (i,j).2) ≠ 0 from q)]
        omega
    omega

theorem matching_cover (L : Finset ι) (R : Finset κ) (G : ι → κ → Prop) :
    ∃ F A D, Matching L R G F ∧
      (∀ i ∈ L, ∀ j ∈ R, G i j → i ∈ A ∨ j ∈ D) ∧
      (A : Finset ι).card + (D : Finset κ).card ≤ F.card := by
  obtain ⟨X,t,q⟩ := exists_gap (K := L) (P := R) (G := G)
    (b := fun _ => 1) (c := fun _ => 1)
  let d := X.card - (near G R X).card
  have e : ∀ Y ⊆ L, Y.card ≤ d + (near G R Y).card := by
    intro Y u
    have h := gap_le_loss (G := G) (P := R) (b := fun _ => 1) (c := fun _ => 1) u
    rw [← q] at h
    simp [gap] at h
    unfold d
    omega
  obtain ⟨x,u,_⟩ := (padded e).forest
  obtain ⟨F,v,k⟩ := match_from_pad u
  refine ⟨F,L \ X,near G R X,v,?_,?_⟩
  · intro i s j z a
    by_cases w : i ∈ X
    · exact Or.inr (mem_near.mpr ⟨z,i,w,a⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨s,w⟩)
  · have non : 0 ≤ gap G R (fun _ => 1) (fun _ => 1) X := q.ge.trans' loss_nonneg
    simp [gap] at non
    have m := card_sdiff_add_card_eq_card t
    unfold d at k
    omega

end

end QuotaRelay
end

section
open Finset SharedPools
open scoped Classical

namespace QuotaRelay

noncomputable section

variable {ι κ β γ : Type*}
variable {K S T : Finset ι} {a : ι → ℕ} {B : Finset β}
variable {M N : Menu ι κ β} {d : ℕ}

def Weak (M : Menu ι κ β) (K : Finset ι) (a : ι → ℕ) (d : ℕ) (S : Finset ι) :=
  S ⊆ K ∧ S.Nonempty ∧ (M.supply S).card < need a S + d ∧
    Linked M.accepts M.slots S

theorem local_short (q : short M B a S) (s : S ⊆ K) (v : S.Nonempty) (b : B.card ≤ d) :
    ∃ T, Weak M K a d T ∧ short M B a T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases link : Linked M.accepts M.slots S
    · exact ⟨S,⟨s,v,q.weak b,link⟩,q⟩
    unfold Linked at link
    push Not at link
    obtain ⟨X,Y,rfl,e,x,y,m⟩ := link
    have g : Disjoint (M.live B X) (M.live B Y) := m.mono M.sub_live M.sub_live
    have u : (M.live B (X ∪ Y)).card = (M.live B X).card + (M.live B Y).card := by
      unfold Menu.live
      rw [near_union]
      exact card_union_of_disjoint g
    have p : need a (X ∪ Y) = need a X + need a Y := sum_union e
    by_cases w : short M B a X
    · obtain ⟨j,t⟩ := y
      have t' : X ⊂ X ∪ Y :=
        ⟨subset_union_left,fun z => disjoint_left.mp e (z (mem_union_right _ t)) t⟩
      exact ih X t' w (t'.1.trans s) x
    · have f : short M B a Y := by unfold short at w q ⊢; omega
      obtain ⟨j,t⟩ := x
      have t' : Y ⊂ X ∪ Y :=
        ⟨subset_union_right,fun z => disjoint_left.mp e t (z (mem_union_left _ t))⟩
      exact ih Y t' f (t'.1.trans s) y

theorem obstruction (h : ¬M.Selected B a K) (b : B.card ≤ d) :
    ∃ S, Weak M K a d S ∧ short M B a S := by
  obtain ⟨S,s,q,u⟩ := witness h
  exact local_short u s q b

variable {U : ℕ → Menu ι κ β} {n : ℕ} {R : ℕ → Finset ι → Prop}

structure Path (U : ℕ → Menu ι κ β) (K : Finset ι) (a : ι → ℕ) (d n : ℕ)
    (R : ℕ → Finset ι → Prop) : Prop where
  start : ∀ S, Weak (U 0) K a d S → R 0 S
  finish : ∀ S, Weak (U n) K a d S → ¬R n S
  step : ∀ j < n, ∀ S, Weak (U j) K a d S → R j S →
    ∀ T, Weak (U (j+1)) K a d T → ¬R (j+1) T →
      Separate (U j) S (U (j+1)) T a d

theorem Path.cross (h : Path U K a d n R) (b : B.card ≤ d) :
    ∃ j ≤ n, (U j).Selected B a K := by
  by_contra! no
  have move : ∀ j ≤ n, ∃ S, Weak (U j) K a d S ∧ R j S ∧ short (U j) B a S := by
    intro j
    induction j with
    | zero =>
      intro t
      obtain ⟨S,s,q⟩ := obstruction (no _ t) b
      exact ⟨S,s,h.start _ s,q⟩
    | succ j ih =>
      intro t
      obtain ⟨S,s,l,u⟩ := ih (Nat.le_of_succ_le t)
      obtain ⟨T,v,m⟩ := obstruction (no _ t) b
      exact ⟨T,v,Classical.byContradiction fun g => h.step j t S s l T v g B b u m,m⟩
  obtain ⟨S,s,q,_⟩ := move n le_rfl
  exact h.finish S s q

theorem two_sides (all : ∀ j ≤ n, ∀ Z, Weak (U j) K a d Z → Z = S ∨ Z = T)
    (start : need a S + d ≤ ((U 0).supply S).card)
    (finish : need a T + d ≤ ((U n).supply T).card)
    (step : ∀ j < n, Separate (U j) T (U (j+1)) S a d)
    (b : B.card ≤ d) : ∃ j ≤ n, (U j).Selected B a K := by
  refine Path.cross (R := fun _ Z => Z = T) ?_ b
  constructor
  · intro Z u
    exact (all 0 (Nat.zero_le _) Z u).resolve_left fun q =>
      (show Weak (U 0) K a d S from q ▸ u).2.2.1.not_ge start
  · intro Z u q
    exact (show Weak (U n) K a d T from q ▸ u).2.2.1.not_ge finish
  · intro j v X _ w Y y e
    have f := (all _ v Y y).resolve_right e
    subst X
    subst Y
    exact step j v

theorem ranked_path (all : ∀ j ≤ n, ∀ Z ⊆ K, Z.Nonempty → Z ≠ S → Z ≠ T →
      need a Z + d ≤ ((U j).supply Z).card)
    (start : need a S + d ≤ ((U 0).supply S).card)
    (finish : need a T + d ≤ ((U n).supply T).card)
    (edge : ∀ j < n, ∃ A D, Cover (U j) T (U (j+1)) S A D ∧
      need a T + need a S + d + A.card + D.card ≤
      ((U j).supply T).card + ((U (j+1)).supply S).card + 1)
    (b : B.card ≤ d) : ∃ j ≤ n, (U j).Selected B a K := by
  refine two_sides ?_ start finish ?_ b
  · intro j h Z q
    by_contra! g
    exact q.2.2.1.not_ge (all j h Z q.1 q.2.1 g.1 g.2)
  · intro j h
    obtain ⟨A,D,p,w⟩ := edge j h
    exact p.rank w

end

end QuotaRelay
end

section
open Finset SharedPools
open scoped Classical

namespace QuotaRelay

noncomputable section

variable {ι κ β γ : Type*}
variable {K S T : Finset ι} {a : ι → ℕ} {B : Finset β}
variable {M N : Menu ι κ β} {d : ℕ}

def meet (M : Menu ι κ β) (S : Finset ι) (N : Menu ι κ β) (T : Finset ι) (j k : κ) :=
  ∃ r, M.touches S j r ∧ N.touches T k r

variable {i u : ι} {F : Finset (κ × κ)} {A D : Finset κ}

def overlapMatch (M : Menu ι κ β) (S : Finset ι) (N : Menu ι κ β) (T : Finset ι)
    (F : Finset (κ × κ)) :=
  Matching (M.supply S) (N.supply T) (meet M S N T) F

theorem touch_sup {j : κ} {r : β} (e : M.touches S j r) : j ∈ M.supply S := by
  obtain ⟨v,k,w,q,_⟩ := e
  exact mem_near.mpr ⟨v,k,w,q⟩

theorem overlap_dual (M N : Menu ι κ β) (S T : Finset ι) :
    ∃ F A D, overlapMatch M S N T F ∧ Cover M S N T A D ∧ A.card + D.card ≤ F.card := by
  obtain ⟨F,A,D,q,p,u⟩ := matching_cover (M.supply S) (N.supply T) (meet M S N T)
  exact ⟨F,A,D,q,fun j k r s t => p j (touch_sup s) k (touch_sup t) ⟨r,s,t⟩,u⟩

theorem matched_hits (p : overlapMatch M {i} N {u} F) :
    ∃ B : Finset β, B.card ≤ F.card ∧
      F.image Prod.fst ⊆ M.dead B {i} ∧ F.image Prod.snd ⊆ N.dead B {u} := by
  obtain ⟨B,c,h⟩ := pick_many (X := F) (P := fun j r =>
    M.touches {i} j.1 r ∧ N.touches {u} j.2 r) (fun j v => (p.edges j v).2.2)
  refine ⟨B,c,?_,?_⟩
  · intro j e
    obtain ⟨q,t,rfl⟩ := mem_image.mp e
    obtain ⟨r,w,g,_⟩ := h q t
    exact touched g w
  · intro j e
    obtain ⟨q,t,rfl⟩ := mem_image.mp e
    obtain ⟨r,w,_,g⟩ := h q t
    exact touched g w

theorem actual_pair (p : overlapMatch M {i} N {u} F)
    (e : Exposed M i) (v : Exposed N u) (m : 0 < a i) (n : 0 < a u)
    (x : M.slack a {i} ≤ d) (y : N.slack a {u} ≤ d)
    (z : M.slack a {i} + N.slack a {u} ≤ d + F.card) :
    ∃ B : Finset β, B.card ≤ d ∧ short M B a {i} ∧ short N B a {u} := by
  let k := M.slack a {i} + N.slack a {u} - d
  have s : k ≤ F.card := by unfold k; omega
  obtain ⟨E,_,sub,t⟩ := exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le k) s
  have g : overlapMatch M {i} N {u} E := ⟨fun j w => p.edges _ (sub w),
    p.left.mono sub, p.right.mono sub⟩
  obtain ⟨B,w,c,h⟩ := matched_hits g
  have l := card_image_of_injOn g.left
  have r := card_image_of_injOn g.right
  unfold k at t
  obtain ⟨L,f,b⟩ := e.extend m c (by omega)
  obtain ⟨R,j,q⟩ := v.extend n h (by omega)
  refine ⟨(B ∪ L) ∪ R,?_,b.increase subset_union_left,q.increase ?_⟩
  · have o := card_union_le B L
    have o' := card_union_le (B ∪ L) R
    omega
  · exact union_subset (subset_union_left.trans subset_union_left) subset_union_right

theorem exact_pair (e : Exposed M i) (v : Exposed N u) (m : 0 < a i) (n : 0 < a u) :
    Separate M {i} N {u} a d ↔
    d < M.slack a {i} ∨ d < N.slack a {u} ∨
    ∃ A D, Cover M {i} N {u} A D ∧ d + A.card + D.card < M.slack a {i} + N.slack a {u} := by
  constructor
  · intro h
    obtain ⟨F,A,D,q,p,c⟩ := overlap_dual M N {i} {u}
    by_contra! no
    have b := no.2.2 A D p
    obtain ⟨B,f,w,r⟩ := actual_pair q e v m n no.1 no.2.1 (by omega)
    exact h B f w r
  · rintro (x|x|⟨A,D,q,c⟩)
    · exact fun B b p _ => x.not_ge (p.hits.trans ((M.dead_bound B {i}).trans b))
    · exact fun B b _ p => x.not_ge (p.hits.trans ((N.dead_bound B {u}).trans b))
    · exact q.separate c

def PairSafe (M N : Menu ι κ β) (K : Finset ι) (a : ι → ℕ) (d : ℕ) :=
  ∀ B : Finset β, B.card ≤ d → M.Selected B a K ∨ N.Selected B a K

def SingleCuts (M : Menu ι κ β) (K : Finset ι) (a : ι → ℕ) (d : ℕ) :=
  ∀ S, Weak M K a d S → ∃ i, S = {i} ∧ Exposed M i ∧ 0 < a i

theorem pair_iff (m : SingleCuts M K a d) (n : SingleCuts N K a d) :
    PairSafe M N K a d ↔ ∀ S, Weak M K a d S → ∀ T, Weak N K a d T →
    ∃ A D, Cover M S N T A D ∧ d + A.card + D.card < M.slack a S + N.slack a T := by
  constructor
  · intro h S s T t
    obtain ⟨i,rfl,e,x⟩ := m _ s
    obtain ⟨u,rfl,v,y⟩ := n _ t
    have w : Separate M {i} N {u} a d := by
      intro B b l r
      exact (h B b).elim (l.denies s.1) (r.denies t.1)
    have l := s.2.2.1
    have r := t.2.2.1
    unfold need at l r
    rcases (exact_pair e v x y).mp w with g|g|g
    · unfold Menu.slack at g
      omega
    · unfold Menu.slack at g
      omega
    · exact g
  · intro h B b
    by_contra! g
    obtain ⟨S,s,x⟩ := obstruction g.1 b
    obtain ⟨T,t,y⟩ := obstruction g.2 b
    obtain ⟨A,D,p,c⟩ := h _ s _ t
    exact p.separate c B b x y

end

end QuotaRelay
end

theorem Conjectures.Goldbach.TwoMenuErasureCriterion :
  (by
  classical
  exact ∀ (ι κ β : Type) (K : Finset ι) (a : ι → ℕ) (d : ℕ)
    (P : Bool → Finset κ) (G : Bool → ι → κ → Prop) (U : Bool → ι → κ → Finset β),
    let near := fun b (S : Finset ι) => (P b).filter fun j => ∃ i ∈ S, G b i j
    let weak := fun b (S : Finset ι) => S ⊆ K ∧ S.Nonempty ∧
      (near b S).card < (∑ i ∈ S, a i) + d ∧
      ∀ X Y : Finset ι, X ∪ Y = S → Disjoint X Y → X.Nonempty → Y.Nonempty →
        ¬Disjoint (near b X) (near b Y)
    let slack := fun b (S : Finset ι) => (near b S).card + 1 - ∑ i ∈ S, a i
    let touch := fun b (S : Finset ι) j r => j ∈ P b ∧ ∃ i ∈ S, G b i j ∧ r ∈ U b i j
    let ok := fun b (B : Finset β) => ∃ X : ι → Finset κ,
      (∀ i ∈ K, X i ⊆ P b ∧ (X i).card = a i ∧ ∀ j ∈ X i, G b i j ∧ Disjoint (U b i j) B) ∧
      (∀ i ∈ K, ∀ k ∈ K, i ≠ k → Disjoint (X i) (X k)) ∧
      ∀ i ∈ K, ∀ j ∈ X i, ∀ k ∈ K, ∀ l ∈ X k, ∀ r ∈ U b i j, r ∈ U b k l → i = k ∧ j = l
    (∀ b i j, j ∈ P b → G b i j → ∀ k l, l ∈ P b → G b k l →
      ∀ r ∈ U b i j, r ∈ U b k l → j = l) →
    (∀ b S, weak b S → ∃ i, S = {i} ∧ (∀ j ∈ near b {i}, (U b i j).Nonempty) ∧ 0 < a i) →
    ((∀ B : Finset β, B.card ≤ d → ok false B ∨ ok true B) ↔
      ∀ S, weak false S → ∀ T, weak true T → ∃ A D : Finset κ,
        (∀ j k r, touch false S j r → touch true T k r → j ∈ A ∨ k ∈ D) ∧
        d + A.card + D.card < slack false S + slack true T)) := by
  classical
  intro ι κ β K a d P G U near weak slack touch ok disj single
  let M : Bool → SharedPools.Menu ι κ β := fun b => ⟨P b,G b,U b,disj b⟩
  exact QuotaRelay.pair_iff (M:=M false) (N:=M true) (K:=K) (a:=a) (d:=d)
    (single false) (single true)
