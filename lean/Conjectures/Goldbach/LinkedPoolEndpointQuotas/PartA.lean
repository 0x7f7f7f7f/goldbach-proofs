import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Prod.Lex.Basic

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

namespace ManyTables

noncomputable section

structure Rule (α : Type*) where
  hit : α → α → Prop
  same : ∀ x, hit x x
  rev : ∀ {x y}, hit x y → hit y x
  claw : ∀ {v x y z}, hit v x → hit v y → hit v z → hit x y ∨ hit x z ∨ hit y z

namespace Rule

variable {α : Type*} {R : Rule α} {A B C D : Finset α} {x y z : α}

def Pack (R : Rule α) (A : Finset α) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → R.hit x y → x = y

def adj (R : Rule α) (A : Finset α) (x : α) : Finset α := A.filter (R.hit x)

theorem mem_adj : y ∈ R.adj A x ↔ y ∈ A ∧ R.hit x y := mem_filter

theorem Pack.sub (ha : R.Pack A) (hb : B ⊆ A) : R.Pack B :=
  fun _ hx _ hy => ha (hb hx) (hb hy)

theorem Pack.few (ha : R.Pack A) (h : ∀ y ∈ A, R.hit x y) : A.card ≤ 2 := by
  by_contra! hl
  obtain ⟨a,h₁,b,h₂,c,h₃,ab,ac,bc⟩ := two_lt_card.mp hl
  rcases R.claw (h a h₁) (h b h₂) (h c h₃) with t|t|t
  · exact ab (ha h₁ h₂ t)
  · exact ac (ha h₁ h₃ t)
  · exact bc (ha h₂ h₃ t)

theorem Pack.adj_le (ha : R.Pack A) (x : α) : (R.adj A x).card ≤ 2 :=
  (ha.sub (filter_subset _ _)).few (x := x) fun _ h => (mem_adj.mp h).2

theorem Pack.merge [DecidableEq α] (ha : R.Pack A) (hb : R.Pack B)
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬ R.hit a b) : R.Pack (A ∪ B) := by
  intro a ha' b hb' e
  rcases mem_union.mp ha' with a'|a' <;> rcases mem_union.mp hb' with b'|b'
  · exact ha a' b' e
  · exact (h a a' b b' e).elim
  · exact (h b b' a a' (R.rev e)).elim
  · exact hb a' b' e

theorem Pack.add [DecidableEq α] (ha : R.Pack A) (h : ∀ a ∈ A, ¬ R.hit x a) :
    R.Pack (insert x A) := by
  intro a ha' b hb' e
  rcases mem_insert.mp ha' with rfl|a' <;> rcases mem_insert.mp hb' with rfl|b'
  · rfl
  · exact (h _ b' e).elim
  · exact (h _ a' (R.rev e)).elim
  · exact ha a' b' e

theorem Pack.few_with (ha : R.Pack A) (h : ∀ a ∈ A, R.hit x a)
    (hy : R.hit x y) (sep : ∀ a ∈ A, ¬ R.hit y a) : A.card + 1 ≤ 2 := by
  classical
  have e : y ∉ A := fun hh => sep y hh (R.same y)
  rw [← card_insert_of_notMem e]
  exact (ha.add sep).few (x := x) fun a hh =>
    (mem_insert.mp hh).elim (fun t => t.symm ▸ hy) (h a)

section Ordered

variable [LinearOrder α]

def live (R : Rule α) (C : Finset α) : Finset α :=
  C.filter fun x => ∀ z ∈ C, R.hit x z → z ≤ x

theorem mem_live : x ∈ R.live C ↔ x ∈ C ∧ ∀ z ∈ C, R.hit x z → z ≤ x := mem_filter

theorem live_sub (R : Rule α) (C : Finset α) : R.live C ⊆ C := filter_subset _ _

theorem live_pack (R : Rule α) (C : Finset α) : R.Pack (R.live C) := by
  intro a ha b hb h
  obtain ⟨xa,pa⟩ := mem_live.mp ha
  obtain ⟨xb,pb⟩ := mem_live.mp hb
  exact le_antisymm (pb a xa (R.rev h)) (pa b xb h)

theorem stays (hs : A ⊆ C) (hx : x ∈ R.live C) (ha : x ∈ A) : x ∈ R.live A :=
  mem_live.mpr ⟨ha,fun b hb => (mem_live.mp hx).2 b (hs hb)⟩

theorem live_inter (hs : A ⊆ C) : R.live C ∩ A ⊆ R.live A := fun _ hx =>
  stays hs (mem_inter.mp hx).1 (mem_inter.mp hx).2

def parent (R : Rule α) (C : Finset α) (x : α) : α :=
  if h : (R.adj C x).Nonempty then (R.adj C x).max' h else x

theorem parent_top (hy : y ∈ C) (he : R.hit x y) : y ≤ R.parent C x := by
  have h := mem_adj.mpr ⟨hy,he⟩
  rw [parent,dite_eq_left (show (R.adj C x).Nonempty from ⟨y,h⟩)]
  exact le_max' _ _ h

theorem parent_spec (R : Rule α) (hx : x ∈ C) :
    R.parent C x ∈ C ∧ R.hit x (R.parent C x) := by
  have h : (R.adj C x).Nonempty := ⟨x,mem_adj.mpr ⟨hx,R.same _⟩⟩
  rw [parent,dite_eq_left h]
  exact mem_adj.mp (max'_mem _ h)

theorem parent_gt (hx : x ∈ C) (h : x ∉ R.live C) : x < R.parent C x := by
  by_contra! hl
  exact h (mem_live.mpr ⟨hx, fun _ hy he => (parent_top hy he).trans hl⟩)

theorem parent_avoids (hx : x ∈ C) (h : x ∉ R.live C) (hp : R.parent C y = x) :
    ¬ R.hit (R.parent C x) y := by
  intro e
  have h₁ := parent_top (R.parent_spec hx).1 (R.rev e)
  rw [hp] at h₁
  exact (parent_gt hx h).not_ge h₁

end Ordered

end Rule

end

end ManyTables
end

section
open Finset
open scoped Classical

namespace ManyTables

noncomputable section

open Rule

structure Board {α : Type*} [LinearOrder α] (R : Rule α) where
  A : Finset α
  D : Finset α
  C : Finset α
  B : Finset α
  Y : Finset α
  W : α → Finset α
  base : A ⊆ C
  span : C ⊆ A ∪ D
  sep : Disjoint A D
  old : B ⊆ R.live A
  probes : R.Pack Y
  pairs : ∀ y ∈ Y, R.Pack (W y)
  targets : ∀ y ∈ Y, ∀ x ∈ W y, R.hit y x
  source : ∀ y ∈ Y, W y ⊆ B ∪ D
  active : ∀ y ∈ Y, ∀ x ∈ W y, ∀ a ∈ A, R.hit x a → a ≤ x

namespace Board

variable {α : Type*} [LinearOrder α] {R : Rule α}
variable {s : Board R} {z x r y : α}

def Q (s : Board R) := s.C \ s.A
def lost (s : Board R) := s.B \ R.live s.C
def group (s : Board R) (z : α) := s.lost.filter fun r => R.parent s.C r = z
def send (s : Board R) (x y : α) :=
  x ∈ s.Q ∧ x ∉ R.live s.C ∧ x ∈ s.W y ∧ ∃ r ∈ s.group x, ¬ R.hit y r
def movers (s : Board R) (y : α) := s.Q.filter fun x => s.send x y
def incoming (s : Board R) (z y : α) :=
  (s.movers y).filter fun x => R.parent s.C x = z
def spare (s : Board R) (z y : α) :=
  (s.group z).filter fun r => R.hit y r ∧ r ∉ s.W y

theorem qd (s : Board R) : s.Q ⊆ s.D := by
  intro x hx
  obtain ⟨hc,ha⟩ := mem_sdiff.mp hx
  exact (mem_union.mp (s.span hc)).resolve_left ha

theorem qc (s : Board R) : s.Q ⊆ s.C := sdiff_subset

theorem ba (s : Board R) : s.B ⊆ s.A := s.old.trans (R.live_sub _)

theorem packed (s : Board R) : R.Pack s.B := (R.live_pack _).sub s.old

theorem mem_group : r ∈ s.group z ↔ r ∈ s.lost ∧ R.parent s.C r = z := mem_filter

theorem mem_movers : x ∈ s.movers y ↔ s.send x y := by
  rw [movers,mem_filter]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

theorem mem_incoming : x ∈ s.incoming z y ↔ s.send x y ∧ R.parent s.C x = z := by
  rw [incoming,mem_filter,mem_movers]

theorem mem_spare : r ∈ s.spare z y ↔ r ∈ s.group z ∧ R.hit y r ∧ r ∉ s.W y := mem_filter

theorem group_in (s : Board R) (z : α) : s.group z ⊆ s.B :=
  (filter_subset _ _).trans sdiff_subset

theorem group_pack (s : Board R) (z : α) : R.Pack (s.group z) :=
  s.packed.sub (s.group_in z)

theorem group_hit (hr : r ∈ s.group z) : R.hit z r := by
  have h := R.rev (R.parent_spec (s.base (s.ba (s.group_in z hr)))).2
  rwa [(mem_group.mp hr).2] at h

theorem group_ne (hr : r ∈ s.group z) : r ≠ z := by
  have he := parent_gt (s.base (s.ba (s.group_in z hr)))
    (mem_sdiff.mp (mem_group.mp hr).1).2
  rw [(mem_group.mp hr).2] at he
  exact he.ne

theorem group_upper (hz : z ∈ s.Q) (hn : z ∉ R.live s.C) (hr : r ∈ s.group z) :
    ¬ R.hit (R.parent s.C z) r :=
  parent_avoids (s.qc hz) hn (mem_group.mp hr).2

theorem group_target (hr : r ∈ s.lost) : R.parent s.C r ∈ s.Q := by
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hr
  have hc := s.base (s.ba hb)
  have h := R.parent_spec hc
  exact mem_sdiff.mpr ⟨h.1,fun ha =>
    (parent_gt hc hn).not_ge ((mem_live.mp (s.old hb)).2 _ ha h.2)⟩

theorem group_small (hz : z ∈ s.Q) :
    (s.group z).card ≤ 1 + if z ∈ R.live s.C then 1 else 0 := by
  split
  · exact (s.group_pack z).few (x := z) fun _ => group_hit
  · next hn =>
    have h := (s.group_pack z).few_with (x := z) (fun _ => group_hit)
      (R.parent_spec (s.qc hz)).2 (fun _ => group_upper hz hn)
    omega

theorem send_target (hy : y ∈ s.Y) (hx : s.send x y) : R.parent s.C x ∈ s.Q := by
  have hc := s.qc hx.1
  have h := R.parent_spec hc
  exact mem_sdiff.mpr ⟨h.1,fun ha =>
    (parent_gt hc hx.2.1).not_ge (s.active y hy x hx.2.2.1 _ ha h.2)⟩

theorem send_hit (hy : y ∈ s.Y) (hx : s.send x y) : R.hit (R.parent s.C x) y := by
  obtain ⟨r,hr,hyr⟩ := hx.2.2.2
  have h := R.claw (R.parent_spec (s.qc hx.1)).2 (R.rev (s.targets _ hy _ hx.2.2.1))
    (group_hit hr)
  exact (h.resolve_right (not_or.mpr ⟨group_upper hx.1 hx.2.1 hr,hyr⟩))

theorem incoming_hit (hx : x ∈ s.incoming z y) : R.hit z x := by
  obtain ⟨h,e⟩ := mem_incoming.mp hx
  rw [← e]
  exact R.rev (R.parent_spec (s.qc h.1)).2

theorem incoming_probe (hy : y ∈ s.Y) (hx : x ∈ s.incoming z y) : R.hit z y := by
  obtain ⟨h,e⟩ := mem_incoming.mp hx
  rw [← e]
  exact send_hit hy h

theorem incoming_pairs (s : Board R) (z y : α) : s.incoming z y ⊆ s.W y :=
  fun _ hx => (mem_incoming.mp hx).1.2.2.1

theorem incoming_empty (hy : y ∈ s.Y) (hz : z ∈ s.W y) : s.incoming z y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨h,e⟩ := mem_incoming.mp hx
  have hne := parent_gt (s.qc h.1) h.2.1
  rw [e] at hne
  exact hne.ne' (s.pairs y hy hz h.2.2.1 (incoming_hit hx))

theorem incoming_avoids (hy : y ∈ s.Y) (hx : x ∈ s.incoming z y)
    (hr : r ∈ s.group z \ s.spare z y) : ¬ R.hit x r := by
  intro h
  obtain ⟨ha,he⟩ := mem_incoming.mp hx
  obtain ⟨hg,hn⟩ := mem_sdiff.mp hr
  obtain ⟨b,hb,hyb⟩ := ha.2.2.2
  have hbr : ¬ R.hit b r := by
    intro t
    have eq := s.packed (s.group_in x hb) (s.group_in z hg) t
    subst b
    have e : x = z := (mem_group.mp hb).2.symm.trans (mem_group.mp hg).2
    exact (parent_gt (s.qc ha.1) ha.2.1).ne (e.trans he.symm)
  have hyr := R.claw (R.rev (s.targets _ hy _ ha.2.2.1)) (group_hit hb) h
  have he' : R.hit y r := (hyr.resolve_left hyb).resolve_right hbr
  apply hn
  apply mem_spare.mpr
  refine ⟨hg,he',?_⟩
  intro hwr
  have ex := s.pairs _ hy ha.2.2.1 hwr h
  exact (mem_sdiff.mp ha.1).2 (ex.symm ▸ s.ba (s.group_in z hg))

end Board

end

end ManyTables
end

section
open Finset
open scoped Classical

namespace ManyTables

noncomputable section

open Rule

namespace Board

variable {α : Type*} [LinearOrder α] {R : Rule α}
variable {s : Board R} {z x r y : α}

theorem away (hy : y ∈ s.Y) (hz : z ∈ s.W y)
    (hr : r ∈ s.group z \ s.spare z y) : ¬ R.hit y r := by
  obtain ⟨hg,hn⟩ := mem_sdiff.mp hr
  exact fun e => hn (mem_spare.mpr ⟨hg,e,fun hw =>
    group_ne hg (s.pairs y hy hw hz (R.rev (group_hit hg)))⟩)

theorem spare_sub (s : Board R) (z y : α) : s.spare z y ⊆ s.group z := filter_subset _ _

theorem disjoint_groups (s : Board R) (z y : α) :
    Disjoint (s.incoming z y) (s.group z \ s.spare z y) := by
  apply disjoint_left.mpr
  intro x hx hr
  exact (mem_sdiff.mp (mem_incoming.mp hx).1.1).2 (s.ba (s.group_in z (mem_sdiff.mp hr).1))

theorem receive_bound (hz : z ∈ s.Q) (hy : y ∈ s.Y) :
    (s.incoming z y).card + (s.group z \ s.spare z y).card ≤
      1 + if z ∈ R.live s.C then 1 else 0 := by
  let U := s.incoming z y ∪ (s.group z \ s.spare z y)
  have pack : R.Pack U := ((s.pairs y hy).sub (s.incoming_pairs z y)).merge
    ((s.group_pack z).sub sdiff_subset) (fun _ hx _ hr => incoming_avoids hy hx hr)
  have adj : ∀ a ∈ U, R.hit z a := by
    intro a ha
    rcases mem_union.mp ha with t|t
    · exact incoming_hit t
    · exact group_hit (mem_sdiff.mp t).1
  have eq : U.card = _ := card_union_of_disjoint (s.disjoint_groups z y)
  rw [← eq]
  split
  · exact pack.few adj
  · next hn =>
    have sep : ∀ a ∈ U, ¬ R.hit (R.parent s.C z) a := by
      intro a ha
      apply parent_avoids (s.qc hz) hn
      rcases mem_union.mp ha with t|t
      · exact (mem_incoming.mp t).2
      · exact (mem_group.mp (mem_sdiff.mp t).1).2
    have h := pack.few_with adj (R.parent_spec (s.qc hz)).2 sep
    omega

def takes (s : Board R) (x y : α) : ℕ := if x ∈ s.W y then 1 else 0
def leaves (s : Board R) (x y : α) : ℕ := if s.send x y then 1 else 0
def cap (s : Board R) (z : α) : ℕ :=
  (1 + if z ∈ R.live s.C then 1 else 0) - (s.group z).card

theorem point (hz : z ∈ s.Q) (hy : y ∈ R.adj s.Y z) :
    (s.incoming z y).card + s.takes z y ≤ s.cap z + (s.spare z y).card + s.leaves z y := by
  obtain ⟨hy,hzy⟩ := mem_adj.mp hy
  have eq := card_sdiff_add_card_eq_card (s.spare_sub z y)
  unfold cap takes leaves
  have small := group_small hz
  by_cases hw : z ∈ s.W y
  · rw [ite_eq_left hw, incoming_empty hy hw, card_empty]
    by_cases h : z ∈ R.live s.C
    · have he := ((s.group_pack z).sub sdiff_subset).few_with
        (fun _ hr => group_hit (mem_sdiff.mp hr).1) hzy (fun _ hr => away hy hw hr)
      rw [ite_eq_left h] at small ⊢
      omega
    · rw [ite_eq_right h] at small ⊢
      by_cases hm : s.send z y
      · rw [ite_eq_left hm]
        omega
      · have emp : s.group z \ s.spare z y = ∅ := by
          apply eq_empty_of_forall_notMem
          intro r hr
          exact hm ⟨hz,h,hw,r,(mem_sdiff.mp hr).1,away hy hw hr⟩
        rw [emp,card_empty] at eq
        omega
  · have h := receive_bound hz hy
    rw [ite_eq_right hw]
    omega

theorem null (hy : y ∈ s.Y) (he : ¬R.hit z y) :
    (s.incoming z y).card + s.takes z y = 0 := by
  have emp : s.incoming z y = ∅ :=
    eq_empty_of_forall_notMem fun _ hx => he (incoming_probe hy hx)
  have hn : z ∉ s.W y := fun h => he (R.rev (s.targets y hy z h))
  simp [emp,takes,hn]

def weight (s : Board R) (x : α) := ∑ y ∈ s.Y, s.takes x y
def gain (s : Board R) (z : α) := ∑ y ∈ s.Y, (s.incoming z y).card
def give (s : Board R) (z : α) := ∑ y ∈ s.Y, s.leaves z y

theorem weight_cap (s : Board R) (x : α) : s.weight x ≤ 2 := by
  have h : s.Y.filter (fun y => x ∈ s.W y) ⊆ R.adj s.Y x := by
    intro y hy
    obtain ⟨hm,hw⟩ := mem_filter.mp hy
    exact mem_adj.mpr ⟨hm,R.rev (s.targets y hm x hw)⟩
  have he := (card_le_card h).trans (s.probes.adj_le x)
  rwa [card_filter] at he

theorem one_old (s : Board R) (r : α) :
    (∑ y ∈ s.Y, if R.hit y r ∧ r ∉ s.W y then 1 else 0) + s.weight r ≤ 2 := by
  unfold weight
  rw [← sum_add_distrib]
  have eq : (∑ y ∈ s.Y, ((if R.hit y r ∧ r ∉ s.W y then 1 else 0) + s.takes r y)) =
      (R.adj s.Y r).card := by
    rw [adj, card_filter]
    apply sum_congr rfl
    intro y hy
    by_cases h : r ∈ s.W y
    · simp [takes,h,R.rev (s.targets y hy r h)]
    · have he : R.hit y r ↔ R.hit r y := ⟨fun t => R.rev t,fun t => R.rev t⟩
      simp [takes,h,he]
  rw [eq]
  exact s.probes.adj_le _

theorem all_old (s : Board R) (z : α) :
    (∑ y ∈ s.Y, (s.spare z y).card) + (∑ r ∈ s.group z, s.weight r)
      ≤ (s.group z).card * 2 := by
  simp only [spare, card_filter]
  rw [sum_comm, ← sum_add_distrib]
  have h := sum_le_sum (s := s.group z) fun r _ => s.one_old r
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using h

theorem group_balance (hz : z ∈ s.Q) :
    s.gain z + s.weight z + (∑ r ∈ s.group z, s.weight r)
      ≤ 2 + 2 * (if z ∈ R.live s.C then 1 else 0) + s.give z := by
  let N := R.adj s.Y z
  have ny : N ⊆ s.Y := filter_subset _ _
  have eq : s.gain z + s.weight z =
      ∑ y ∈ N, ((s.incoming z y).card + s.takes z y) := by
    rw [gain, weight, ← sum_add_distrib]
    exact (sum_subset ny (fun y hy hn => null hy (fun e => hn (mem_adj.mpr ⟨hy,e⟩)))).symm
  have h := sum_le_sum (s := N) fun _ hy => point hz hy
  rw [← eq, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  have h₁ := Nat.mul_le_mul_right (s.cap z) (s.probes.adj_le z)
  have h₂ := sum_le_sum_of_subset_of_nonneg (f := fun y => (s.spare z y).card)
    ny (by intros; omega)
  have h₃ : (∑ y ∈ N, s.leaves z y) ≤ s.give z :=
    sum_le_sum_of_subset_of_nonneg ny (by intros; omega)
  have h₄ := s.all_old z
  have h₅ := group_small hz
  change _ ≤ N.card * _ + _ + _ at h
  change N.card * s.cap z ≤ _ at h₁
  unfold cap at h h₁
  omega

end Board

end

end ManyTables
end

section
open Finset
open scoped Classical

namespace ManyTables

noncomputable section

open Rule

namespace Board

variable {α : Type*} [LinearOrder α] {R : Rule α}
variable (s : Board R)

theorem transfer : (∑ z ∈ s.Q, s.gain z) = ∑ z ∈ s.Q, s.give z := by
  unfold gain give
  rw [sum_comm, sum_comm (s := s.Q) (t := s.Y)]
  apply sum_congr rfl
  intro y hy
  have h : ∀ x ∈ s.movers y, R.parent s.C x ∈ s.Q :=
    fun _ hx => send_target hy (mem_movers.mp hx)
  rw [show (∑ z ∈ s.Q, (s.incoming z y).card) =
      ((s.movers y).filter fun x => R.parent s.C x ∈ s.Q).card from
    sum_card_fiberwise_eq_card_filter _ _ _]
  rw [filter_eq_self.mpr h, movers, card_filter]
  rfl

theorem group_sum : (∑ z ∈ s.Q, ∑ r ∈ s.group z, s.weight r) =
    ∑ r ∈ s.lost, s.weight r :=
  sum_fiberwise_of_maps_to (g := R.parent s.C) (fun _ => group_target) _

theorem assigned :
    (∑ z ∈ s.Q, s.weight z) + (∑ r ∈ s.lost, s.weight r) ≤
    s.Q.card * 2 + 2 * (s.Q ∩ R.live s.C).card := by
  have h := sum_le_sum (s := s.Q) fun _ hz => group_balance hz
  rw [sum_add_distrib, sum_add_distrib, s.transfer, s.group_sum, sum_add_distrib,
    sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum, ← card_filter] at h
  have e : s.Q.filter (fun x => x ∈ R.live s.C) = s.Q ∩ R.live s.C := by
    ext x
    simp
  rw [e] at h
  omega

theorem low_bound (S : Finset α) : (∑ x ∈ S, s.weight x) ≤ S.card * 2 := by
  have h := sum_le_sum (s := S) (fun x _ => s.weight_cap x)
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using h

theorem weight_sum :
    (∑ x ∈ s.B ∪ s.D, s.weight x) = ∑ y ∈ s.Y, (s.W y).card := by
  unfold weight takes
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [← card_filter]
  congr 1
  ext x
  rw [mem_filter]
  exact ⟨And.right,fun t => ⟨s.source y hy t,t⟩⟩

theorem from_pairs (h : ∀ y ∈ s.Y, (s.W y).card = 2) :
    s.Y.card * 2 ≤ s.D.card * 2 +
      2 * ((s.Q ∩ R.live s.C).card + (s.B ∩ R.live s.C).card) := by
  have e := s.weight_sum
  rw [sum_union (Disjoint.mono_left s.ba s.sep), sum_congr rfl h,
    sum_const,nsmul_eq_mul,Nat.cast_id] at e
  have eb : (∑ r ∈ s.lost, s.weight r) + (∑ x ∈ s.B ∩ R.live s.C, s.weight x) =
      ∑ x ∈ s.B, s.weight x := by
    rw [add_comm]
    exact sum_inter_add_sum_sdiff _ _ _
  have ed := sum_sdiff (f := s.weight) s.qd
  have cd := card_sdiff_add_card_eq_card s.qd
  have h₁ := s.assigned
  have h₂ := s.low_bound (s.B ∩ R.live s.C)
  have h₃ := s.low_bound (s.D \ s.Q)
  omega

theorem count (h : ∀ y ∈ s.Y, (s.W y).card = 2)
    (P : Finset α) (hp : P ⊆ s.A) (hl : P ⊆ R.live s.C) (hb : Disjoint s.B P) :
    s.Y.card + P.card ≤ (R.live s.C).card + s.D.card := by
  have h₁ := s.from_pairs h
  have hq : Disjoint s.Q s.A := by
    exact disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2
  have hd : Disjoint (s.Q ∩ R.live s.C) (s.B ∩ R.live s.C ∪ P) :=
    hq.mono inter_subset_left (union_subset (inter_subset_left.trans s.ba) hp)
  have ht : (s.Q ∩ R.live s.C) ∪ (s.B ∩ R.live s.C ∪ P) ⊆ R.live s.C :=
    union_subset inter_subset_right (union_subset inter_subset_right hl)
  have h₂ := card_le_card ht
  rw [card_union_of_disjoint hd, card_union_of_disjoint (hb.mono_left inter_subset_left)] at h₂
  omega

end Board

end

end ManyTables
end

section
open Finset

namespace ManyTables

noncomputable section

abbrev Bit := ZMod 2
abbrev Chain (α : Type*) := (α → Bit) →+ Bit

variable {α β ι : Type*}

theorem self_bit (b : Bit) : b + b = 0 := CharTwo.add_self_eq_zero b

theorem self_chain (z : Chain α) : z + z = 0 := by
  ext f
  exact self_bit _

def atom (x : α) : Chain α where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem atom_eval (x : α) (f : α → Bit) : atom x f = f x := rfl

def act (u : α → Chain β) : Chain α →+ Chain β where
  toFun z := {
    toFun := fun f => z fun x => u x f
    map_zero' := by simp; exact map_zero z
    map_add' := by
      intro f g
      change z (fun x => u x (f+g)) = z (fun x => u x f) + z (fun x => u x g)
      rw [← map_add]
      exact congrArg z (funext fun x => map_add (u x) f g) }
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

@[simp] theorem act_eval (u : α → Chain β) (z : Chain α) (f : β → Bit) :
    act u z f = z (fun x => u x f) := rfl

@[simp] theorem act_atom (u : α → Chain β) (x : α) : act u (atom x) = u x := by
  ext
  rfl

theorem sum_eval (s : Finset ι) (u : ι → Chain α) (f : α → Bit) :
    (∑ i ∈ s, u i) f = ∑ i ∈ s, u i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, AddMonoidHom.add_apply, ih]

def On (z : Chain α) (P : α → Prop) : Prop :=
  ∀ f : α → Bit, (∀ x, P x → f x = 0) → z f = 0

variable {z w : Chain α} {P Q : α → Prop}

theorem On.mono (h : On z P) (imp : ∀ x, P x → Q x) : On z Q :=
  fun f hf => h f fun x hx => hf x (imp x hx)

theorem On.congr (h : On z P) {f g : α → Bit} (e : ∀ x, P x → f x = g x) :
    z f = z g := by
  have hz := h (f-g) (fun x hx => sub_eq_zero.mpr (e x hx))
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

theorem On.add (hz : On z P) (hw : On w P) : On (z+w) P := by
  intro f hf
  rw [AddMonoidHom.add_apply, hz f hf, hw f hf, add_zero]

theorem On.atom {x : α} (hx : P x) : On (ManyTables.atom x) P :=
  fun _ hf => hf x hx

theorem On.zero : On (0 : Chain α) P := fun _ _ => rfl

theorem On.sum (s : Finset ι) (u : ι → Chain α) (hu : ∀ i ∈ s, On (u i) P) :
    On (∑ i ∈ s, u i) P := by
  intro f hf
  rw [sum_eval]
  exact sum_eq_zero fun i hi => hu i hi f hf

theorem On.act (h : On z P) (u : α → Chain β) {R : β → Prop}
    (hu : ∀ x, P x → On (u x) R) : On (ManyTables.act u z) R :=
  fun f hf => h _ fun x hx => hu x hx f hf

theorem On.witness (h : On z P) {f : α → Bit} (hf : z f ≠ 0) :
    ∃ x, P x ∧ f x ≠ 0 := by
  by_contra! ha
  exact hf (h f ha)

theorem On.zero_of_singleton (h : On z P) (a : α) (ha : ∀ x, P x → x = a)
    (even : ∀ b : Bit, z (fun _ => b) = 0) : z = 0 := by
  ext f
  rw [h.congr (g := fun _ => f a) (fun x hx => congrArg f (ha x hx))]
  exact even _

theorem offdiag_zero {G : Type*} [AddCommMonoid G] [DecidableEq ι]
    (s : Finset ι) (f : ι → ι → G)
    (e : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j + f j i = 0) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, erase_insert ha]
    have inner : (∑ i ∈ s, ∑ j ∈ (insert a s).erase i, f i j) =
        ∑ i ∈ s, (f i a + ∑ j ∈ s.erase i, f i j) := by
      refine sum_congr rfl ?_
      intro i hi
      have ai : a ≠ i := fun h => ha (h ▸ hi)
      rw [erase_insert_of_ne ai, sum_insert (fun h => ha (mem_of_mem_erase h))]
    have rs := ih fun i hi j hj => e i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    rw [inner, sum_add_distrib, rs, add_zero, ← sum_add_distrib]
    exact sum_eq_zero fun i hi => e a (mem_insert_self _ _) i (mem_insert_of_mem hi)
      (fun h => ha (h ▸ hi))

end

end ManyTables
end

section
open Finset

namespace ManyTables

noncomputable section

structure Cell (α : Type*) where
  a : Finset α
  d : Finset α

abbrev Boxes (α : Type*) := Chain (Cell α)

variable {α : Type*} [DecidableEq α]

namespace Cell

def low (c : Cell α) (x : α) : Cell α := ⟨c.a, c.d.erase x⟩
def high (c : Cell α) (x : α) : Cell α := ⟨insert x c.a, c.d.erase x⟩
def raiseAt (c : Cell α) (x : α) : Cell α := ⟨c.a, insert x c.d⟩
def top (c : Cell α) : Finset α := c.a ∪ c.d
def Has (c : Cell α) (A : Finset α) : Prop := c.a ⊆ A ∧ A ⊆ c.top

def Fits (c : Cell α) (L : Finset α) (ok : Finset α → Prop) : Prop :=
  Disjoint c.a c.d ∧ c.top ⊆ L ∧ ∀ A, c.Has A → ok A

def InDim (L : Finset α) (ok : Finset α → Prop) (p : ℕ) (c : Cell α) : Prop :=
  c.Fits L ok ∧ c.d.card = p

variable {c : Cell α} {x : α} {L L' : Finset α} {ok : Finset α → Prop} {p : ℕ}

theorem has_top (c : Cell α) : c.Has c.top := ⟨subset_union_left, Subset.rfl⟩

theorem has_base (c : Cell α) : c.Has c.a := ⟨Subset.rfl, subset_union_left⟩

theorem Fits.base (hc : c.Fits L ok) : c.a ⊆ L :=
  (show c.a ⊆ c.top from subset_union_left).trans hc.2.1

theorem Fits.dir (hc : c.Fits L ok) : c.d ⊆ L :=
  (show c.d ⊆ c.top from subset_union_right).trans hc.2.1

theorem Fits.mono (hc : c.Fits L ok) (h : L ⊆ L') : c.Fits L' ok :=
  ⟨hc.1, hc.2.1.trans h, hc.2.2⟩

theorem Fits.off (hc : c.Fits L ok) (hx : x ∈ c.d) : x ∉ c.a :=
  fun ha => disjoint_left.mp hc.1 ha hx

theorem low_top (c : Cell α) (x : α) : (c.low x).top ⊆ c.top :=
  union_subset_union Subset.rfl (erase_subset _ _)

theorem high_top (hx : x ∈ c.d) : (c.high x).top = c.top := by
  ext z
  simp only [high, top, mem_union, mem_insert, mem_erase]
  by_cases e : z = x
  · simp [e, hx]
  · simp [e]

theorem Fits.low (hc : c.Fits L ok) (x : α) : (c.low x).Fits L ok := by
  refine ⟨hc.1.mono_right (erase_subset _ _), (low_top c x).trans hc.2.1, ?_⟩
  intro A h
  exact hc.2.2 A ⟨h.1,h.2.trans (low_top c x)⟩

theorem Fits.high (hc : c.Fits L ok) (hx : x ∈ c.d) : (c.high x).Fits L ok := by
  refine ⟨?_, (high_top hx) ▸ hc.2.1, ?_⟩
  · apply disjoint_left.mpr
    intro z hz he
    obtain ⟨h₁,h₂⟩ := mem_erase.mp he
    exact (mem_insert.mp hz).elim h₁ (hc.off h₂)
  · intro A h
    exact hc.2.2 A ⟨(subset_insert _ _).trans h.1,h.2.trans (high_top hx).le⟩

theorem InDim.low (hc : InDim L ok (p+1) c) (hx : x ∈ c.d) :
    InDim L ok p (c.low x) :=
  ⟨hc.1.low x, by simp [Cell.low, card_erase_of_mem hx, hc.2]⟩

theorem InDim.high (hc : InDim L ok (p+1) c) (hx : x ∈ c.d) :
    InDim L ok p (c.high x) :=
  ⟨hc.1.high hx, by simp [Cell.high, card_erase_of_mem hx, hc.2]⟩

def bd (c : Cell α) : Boxes α :=
  ∑ x ∈ c.d, (atom (c.low x) + atom (c.high x))

theorem bd_eval (c : Cell α) (f : Cell α → Bit) :
    c.bd f = ∑ x ∈ c.d, (f (c.low x) + f (c.high x)) := by
  simp only [bd, sum_eval, AddMonoidHom.add_apply, atom_eval]

theorem bd_even (c : Cell α) (b : Bit) : c.bd (fun _ => b) = 0 := by
  simp [bd_eval, self_bit]

theorem bd_on {P : Cell α → Prop} (hl : ∀ x ∈ c.d, P (c.low x))
    (hh : ∀ x ∈ c.d, P (c.high x)) : On c.bd P :=
  On.sum _ _ fun x hx => (On.atom (hl x hx)).add (On.atom (hh x hx))

theorem InDim.bd (hc : InDim L ok (p+1) c) : On c.bd (InDim L ok p) :=
  bd_on (fun _ => hc.low) (fun _ => hc.high)

theorem bd_twice (c : Cell α) : act bd c.bd = 0 := by
  let g := fun x y : α =>
    (atom ((c.low x).low y) + atom ((c.low x).high y)) +
    (atom ((c.high x).low y) + atom ((c.high x).high y))
  have he : act bd c.bd = ∑ x ∈ c.d, ∑ y ∈ c.d.erase x, g x y := by
    rw [bd, map_sum]
    apply sum_congr rfl
    intro x _
    rw [map_add, act_atom, act_atom, bd, bd]
    exact (sum_add_distrib ..).symm
  rw [he]
  refine offdiag_zero _ _ ?_
  intro x _ y _ _
  have e : (c.d.erase x).erase y = (c.d.erase y).erase x := by
    ext z
    simp only [mem_erase]
    tauto
  have hg : g x y = g y x := by
    simp only [g, low, high, e, insert_comm y x]
    ac_rfl
  rw [hg, self_chain]

end Cell

open Cell

def boundary : Boxes α →+ Boxes α := act bd

theorem boundary_eval (z : Boxes α) (f : Cell α → Bit) :
    boundary z f = z (fun c => c.bd f) := rfl

theorem boundary_twice (z : Boxes α) : boundary (boundary z) = 0 := by
  ext f
  rw [boundary_eval, boundary_eval]
  have eq : (fun c : Cell α => c.bd (fun t => t.bd f)) = 0 := by
    funext c
    change act bd c.bd f = 0
    rw [bd_twice, AddMonoidHom.zero_apply]
  rw [eq, map_zero]
  rfl

theorem boundary_even (z : Boxes α) (b : Bit) : boundary z (fun _ => b) = 0 := by
  rw [boundary_eval]
  simp only [bd_even]
  exact map_zero z

end

end ManyTables
end

section
open Finset
open scoped Classical

namespace ManyTables

noncomputable section

open Rule

variable {α : Type*} [LinearOrder α] {R : Rule α}
variable {L T A C D B Y P : Finset α} {x y : α} {p m : ℕ}

open Cell

theorem probe_bound (hd : Disjoint A D) (hc : (Cell.mk A D).Has C)
    (hp : P ⊆ A) (hl : P ⊆ R.live C) (hy : R.Pack Y)
    (sep : ∀ y ∈ Y, ∀ x ∈ P, ¬R.hit y x)
    (bad : ∀ y ∈ Y, ∃ B, (Cell.mk A D).Has B ∧ 1 < (R.adj (R.live B) y).card) :
    Y.card + P.card ≤ (R.live C).card + D.card := by
  let w := fun y => if e : y ∈ Y then (R.adj (R.live (bad y e).choose) y) else ∅
  have eq : ∀ y (e : y ∈ Y), w y = R.adj (R.live (bad y e).choose) y :=
    fun _ e => dite_eq_left e
  have pack : ∀ y ∈ Y, R.Pack (w y) := by
    intro y h
    rw [eq y h]
    exact (R.live_pack _).sub (filter_subset _ _)
  have targets : ∀ y ∈ Y, ∀ x ∈ w y, R.hit y x := by
    intro y h x hx
    rw [eq y h] at hx
    exact (mem_adj.mp hx).2
  have source : ∀ y ∈ Y, w y ⊆ R.live A \ P ∪ D := by
    intro y h x hx
    rw [eq y h] at hx
    obtain ⟨h₁,h₂⟩ := mem_adj.mp hx
    have hb := (bad y h).choose_spec.1
    rcases mem_union.mp (hb.2 (R.live_sub _ h₁)) with ha|ha
    · exact mem_union_left _ (mem_sdiff.mpr ⟨stays hb.1 h₁ ha,fun e => sep _ h _ e h₂⟩)
    · exact mem_union_right _ ha
  have active : ∀ y ∈ Y, ∀ x ∈ w y, ∀ a ∈ A, R.hit x a → a ≤ x := by
    intro y h x hx a ha
    rw [eq y h] at hx
    exact (mem_live.mp (mem_adj.mp hx).1).2 a ((bad y h).choose_spec.1.1 ha)
  let s : Board R := ⟨A,D,C,R.live A \ P,Y,w,hc.1,hc.2,hd,sdiff_subset,
    hy,pack,targets,source,active⟩
  have sz : ∀ y ∈ Y, (w y).card = 2 := by
    intro y h
    rw [eq y h]
    exact le_antisymm ((R.live_pack _).adj_le _) (bad y h).choose_spec.2
  exact s.count sz P hp hl (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)

structure Peak (R : Rule α) (L T : Finset α) : Prop where
  sub : T ⊆ L
  pack : R.Pack T
  high : ∀ y ∈ T, ∀ x ∈ L, R.hit y x → x ≤ y

namespace Peak

theorem kept (t : Peak R L T) (hc : C ⊆ L) (hy : y ∈ T) (h : y ∈ C) :
    y ∈ R.live C := mem_live.mpr ⟨h,fun x hx => t.high y hy x (hc hx)⟩

theorem live_top (t : Peak R L T) : R.live T = T :=
  Subset.antisymm (R.live_sub _) (fun _ hx => t.kept t.sub hx hx)

theorem raise_one (t : Peak R L T) (hc : C ⊆ L) (hy : y ∈ T) :
    (R.live C).card + 1 ≤ (R.live (insert y C)).card + (R.adj (R.live C) y).card := by
  let Z := R.adj (R.live C) y
  have sub : Z ⊆ R.live C := filter_subset _ _
  have le : insert y (R.live C \ Z) ⊆ R.live (insert y C) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact t.kept (insert_subset (t.sub hy) hc) hy (mem_insert_self _ _)
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    apply mem_live.mpr
    refine ⟨mem_insert_of_mem (R.live_sub _ hm),?_⟩
    intro a ha e
    rcases mem_insert.mp ha with rfl|h'
    · exact (hn (mem_adj.mpr ⟨hm,R.rev e⟩)).elim
    · exact (mem_live.mp hm).2 _ h' e
  have no : y ∉ R.live C \ Z := fun h =>
    (mem_sdiff.mp h).2 (mem_adj.mpr ⟨(mem_sdiff.mp h).1,R.same _⟩)
  have h := card_le_card le
  rw [card_insert_of_notMem no] at h
  have e := card_sdiff_add_card_eq_card sub
  change _ ≤ _ + Z.card
  omega

theorem raise_many (t : Peak R L T) (hc : C ⊆ L) (hu : D ⊆ T) :
    (R.live C).card ≤ (R.live (C ∪ D)).card + D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert y D hy ih =>
    obtain ⟨ht,hd⟩ := insert_subset_iff.mp hu
    have h₁ := ih hd
    have h₂ := t.raise_one (union_subset hc (hd.trans t.sub)) ht
    have h₃ := (R.live_pack (C ∪ D)).adj_le y
    rw [card_insert_of_notMem hy, union_insert]
    omega

theorem blocked (t : Peak R L T) (hd : Disjoint A D) (hl : A ∪ D ⊆ L)
    (hc : (Cell.mk A D).Has C)
    (bad : ∀ y ∈ T \ A, ∃ B, (Cell.mk A D).Has B ∧ 1 < (R.adj (R.live B) y).card) :
    T.card ≤ (R.live C).card + D.card := by
  have hp : T ∩ A ⊆ R.live C := by
    intro y hy
    exact t.kept (hc.2.trans hl) (mem_inter.mp hy).1 (hc.1 (mem_inter.mp hy).2)
  rw [← card_sdiff_add_card_inter T A]
  apply probe_bound hd hc inter_subset_right hp (t.pack.sub sdiff_subset) _ bad
  intro y hy x hx he
  have e := t.pack (mem_sdiff.mp hy).1 (mem_inter.mp hx).1 he
  exact (mem_sdiff.mp hy).2 (e.symm ▸ (mem_inter.mp hx).2)

end Peak

end

end ManyTables
end

section
open Finset
open scoped Classical

namespace ManyTables

noncomputable section

open Rule

variable {α : Type*} [LinearOrder α] {R : Rule α}
variable {L T A C D B Y P : Finset α} {x y : α} {p m : ℕ}

open Cell

def Enough (R : Rule α) (m : ℕ) (C : Finset α) := m ≤ (R.live C).card

namespace Peak

variable {c : Cell α}

theorem extend (hc : c.Fits L (Enough R m)) (h : y ∈ L) (hy : y ∉ c.a)
    (step : ∀ C, c.Has C → y ∉ C → m ≤ (R.live (insert y C)).card) :
    (c.raiseAt y).Fits L (Enough R m) := by
  refine ⟨?_,union_subset hc.base (insert_subset h hc.dir),?_⟩
  · apply disjoint_left.mpr
    intro x ha hd
    exact (mem_insert.mp hd).elim (fun e => hy (e ▸ ha)) (fun e => hc.off e ha)
  intro B hb
  have sub : B ⊆ insert y c.top := by
    intro x hx
    rcases mem_union.mp (hb.2 hx) with ha|hd
    · exact mem_insert_of_mem (mem_union_left _ ha)
    exact (mem_insert.mp hd).elim (fun e => mem_insert.mpr (.inl e))
      (fun h' => mem_insert_of_mem (mem_union_right _ h'))
  by_cases he : y ∈ B
  · have hass : c.Has (B.erase y) := by
      constructor
      · intro x hx
        exact mem_erase.mpr ⟨fun e => hy (e ▸ hx), hb.1 hx⟩
      · intro x hx
        obtain ⟨hne,hm⟩ := mem_erase.mp hx
        exact (mem_insert.mp (sub hm)).resolve_left hne
    simpa only [Enough,insert_erase he] using step _ hass (notMem_erase _ _)
  · exact hc.2.2 B ⟨hb.1,fun x hx => (mem_insert.mp (sub hx)).resolve_left
      (fun e => he (e ▸ hx))⟩

theorem split_old (T : Finset α) (h : c.Has C) :
    ∃ B, (Cell.mk c.a (c.d \ T)).Has B ∧ B ⊆ C ∧ C \ B ⊆ c.d ∩ T := by
  let B := c.a ∪ (C \ T)
  refine ⟨B,⟨subset_union_left,?_⟩,union_subset h.1 sdiff_subset,?_⟩
  · intro x hx
    rcases mem_union.mp hx with ha|hu
    · exact mem_union_left _ ha
    obtain ⟨hc,ht⟩ := mem_sdiff.mp hu
    rcases mem_union.mp (h.2 hc) with ha|hd
    · exact mem_union_left _ ha
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hd,ht⟩)
  · intro x hx
    obtain ⟨hc,hb⟩ := mem_sdiff.mp hx
    have hi := not_or.mp (mt mem_union.mpr hb)
    exact mem_inter.mpr ⟨(mem_union.mp (h.2 hc)).resolve_left hi.1,
      by_contra fun hn => hi.2 (mem_sdiff.mpr ⟨hc,hn⟩)⟩

def Gentle (R : Rule α) (A F : Finset α) (y : α) : Prop :=
  ∀ B, (Cell.mk A F).Has B → (R.adj (R.live B) y).card ≤ 1

theorem gentle (t : Peak R L T) (hc : c.Fits L (Enough R m)) (hy : y ∈ T \ c.a)
    (h : Gentle R c.a (c.d \ T) y) : (c.raiseAt y).Fits L (Enough R m) := by
  obtain ⟨ht,ha⟩ := mem_sdiff.mp hy
  apply extend hc (t.sub ht) ha
  intro C hs he
  obtain ⟨B,hb,hbc,hr⟩ := split_old T hs
  have sub : R.adj (R.live C) y ⊆ R.adj (R.live B) y := by
    intro x hx
    obtain ⟨hm,hyx⟩ := mem_adj.mp hx
    have hb' : x ∈ B := by
      by_contra hn
      have h' := hr (mem_sdiff.mpr ⟨R.live_sub _ hm,hn⟩)
      exact he ((t.pack ht (mem_inter.mp h').2 hyx).symm ▸ R.live_sub _ hm)
    exact mem_adj.mpr ⟨stays hbc hm hb',hyx⟩
  have h₁ := (card_le_card sub).trans (h _ hb)
  have h₂ := t.raise_one (hs.2.trans hc.2.1) ht
  have h₃ : m ≤ (R.live C).card := hc.2.2 C hs
  omega

theorem crowded (t : Peak R L T) (hc : c.Fits L (Enough R m)) (hy : y ∈ T \ c.a)
    (hm : m+c.d.card+1 ≤ T.card)
    (bad : ¬∃ x ∈ T \ c.a, Gentle R c.a (c.d \ T) x) :
    (c.raiseAt y).Fits L (Enough R m) := by
  obtain ⟨ht,ha⟩ := mem_sdiff.mp hy
  apply extend hc (t.sub ht) ha
  intro C hs _
  obtain ⟨B,hb,hbc,hr⟩ := split_old T hs
  have h₀ : ∀ x ∈ T \ c.a, ∃ V, (Cell.mk c.a (c.d \ T)).Has V ∧
      1 < (R.adj (R.live V) x).card := by
    intro x hx
    by_contra! h
    exact bad ⟨x,hx,h⟩
  have hlow : c.a ∪ (c.d \ T) ⊆ L := union_subset hc.base (sdiff_subset.trans hc.dir)
  have h₁ := t.blocked (hc.1.mono_right sdiff_subset) hlow hb h₀
  have h₂ := t.raise_many (hbc.trans (hs.2.trans hc.2.1)) (hr.trans inter_subset_right)
  rw [union_sdiff_of_subset hbc] at h₂
  have h₃ := t.raise_one (hs.2.trans hc.2.1) ht
  have h₄ := (R.live_pack C).adj_le y
  have h₅ := card_le_card hr
  have h₆ := card_sdiff_add_card_inter c.d T
  omega

theorem fixed (t : Peak R L T) (hc : c.Fits L (Enough R m)) (h : T ⊆ c.a)
    (hy : y ∈ L \ c.a) (hm : m ≤ T.card) : (c.raiseAt y).Fits L (Enough R m) := by
  obtain ⟨hl,ha⟩ := mem_sdiff.mp hy
  apply extend hc hl ha
  intro C hs _
  apply hm.trans
  apply card_le_card
  intro x hx
  exact t.kept (insert_subset hl (hs.2.trans hc.2.1)) hx (mem_insert_of_mem (hs.1 (h hx)))

end Peak

end

end ManyTables
end

section
open Finset

namespace ManyTables

noncomputable section

open Cell

variable {α : Type*} [DecidableEq α] {L : Finset α} {ok : Finset α → Prop} {p : ℕ}

theorem On.inter {β : Type*} {z : Chain β} {P Q : β → Prop} (hp : On z P) (hq : On z Q) :
    On z (fun x => P x ∧ Q x) := by
  classical
  intro f hf
  let g := fun x => if P x then f x else 0
  rw [hp.congr (g := g) (fun x hx => (ite_eq_left hx).symm)]
  exact hq g fun x hx => by
    by_cases h : P x
    · exact (ite_eq_left h).trans (hf x ⟨h,hx⟩)
    · exact ite_eq_right h

structure Guide (L : Finset α) (ok : Finset α → Prop) (p : ℕ) where
  dirs : Finset α → Finset α
  next : Finset α → Finset α → α
  inside : ∀ c : Cell α, c.Fits L ok → c.d.card ≤ p → c.a ≠ L →
    next c.a (c.d \ dirs c.a) ∈ dirs c.a
  allow : ∀ c : Cell α, c.Fits L ok → c.d.card = p → c.a ≠ L →
    (c.raiseAt (next c.a (c.d \ dirs c.a))).Fits L ok

namespace Guide

variable (g : Guide L ok p)

def outside (c : Cell α) : Finset α := c.d \ g.dirs c.a

def dir (c : Cell α) : α := g.next c.a (g.outside c)

def rank (c : Cell α) : ℕ := (L.card - c.a.card) * (p+1) + (g.outside c).card

def up (c : Cell α) : Boxes α :=
  if c.a = L ∨ g.dir c ∈ c.d then 0 else atom (c.raiseAt (g.dir c))

variable {c : Cell α} {x : α}

theorem outside_le (c : Cell α) : (g.outside c).card ≤ c.d.card :=
  card_le_card sdiff_subset

theorem rank_bound (hc : InDim L ok p c) :
    g.rank c ≤ L.card * (p+1) + p := by
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) ((g.outside_le c).trans hc.2.le)

theorem top_dir (hc : c.Fits L ok) (e : c.a = L) : c.d = ∅ := by
  exact eq_empty_of_forall_notMem fun x hx => hc.off hx (e.symm ▸ hc.dir hx)

theorem zero_rank (hc : c.Fits L ok) (e : c.a = L) : g.rank c = 0 := by
  simp [rank, outside, e, top_dir hc e]

theorem rank_pos (hc : c.Fits L ok) (e : c.a ≠ L) : 0 < g.rank c := by
  have hlt : c.a.card < L.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hc.base,e⟩)
  have hp : 0 < (L.card - c.a.card) * (p+1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hlt) (Nat.succ_pos _)
  exact hp.trans_le (Nat.le_add_right _ _)

theorem up_dim (hc : InDim L ok p c) : On (g.up c) (InDim L ok (p+1)) := by
  unfold up
  split
  · exact On.zero
  · next h =>
    obtain ⟨hne,hn⟩ := not_or.mp h
    exact On.atom ⟨g.allow c hc.1 hc.2 hne, by simp [raiseAt, card_insert_of_notMem hn, hc.2]⟩

theorem high_rank {b : Cell α}
    (he : c.a.card < b.a.card) (hl : b.a ⊆ L) (hb : b.d.card ≤ p) :
    g.rank b < g.rank c := by
  have h₁ := card_le_card hl
  have h₂ : L.card - b.a.card + 1 ≤ L.card - c.a.card := by omega
  have h₃ := Nat.mul_le_mul_right (p+1) h₂
  rw [Nat.add_mul, one_mul] at h₃
  have h₄ := (g.outside_le b).trans hb
  unfold rank
  omega

theorem high_up_rank (hc : InDim L ok p c) (hx : x ∈ c.d) :
    On (g.up (c.high x)) (fun b => g.rank b < g.rank c) := by
  unfold up
  split
  · exact On.zero
  · next h =>
    apply On.atom
    apply g.high_rank
    · simp [high, raiseAt, card_insert_of_notMem (hc.1.off hx)]
    · exact (hc.1.high hx).base
    · have hpos := card_pos.mpr ⟨x,hx⟩
      change (insert (g.dir (c.high x)) (c.high x).d).card ≤ p
      rw [card_insert_of_notMem (not_or.mp h).2]
      change (c.d.erase x).card + 1 ≤ p
      rw [card_erase_of_mem hx]
      have := hc.2
      omega

theorem outer_low (hx : x ∈ c.d) (ho : x ∉ g.dirs c.a) :
    (g.outside (c.low x)).card < (g.outside c).card := by
  have eq : g.outside (c.low x) = (g.outside c).erase x := by
    ext v
    simp only [outside, low, mem_sdiff, mem_erase]
    tauto
  rw [eq]
  exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hx,ho⟩)

theorem same_dir (hi : x ∈ g.dirs c.a) : g.dir (c.low x) = g.dir c := by
  have eq : g.outside (c.low x) = g.outside c := by
    ext v
    simp only [outside, low, mem_sdiff, mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨fun e => h.2 (e ▸ hi),h.1⟩,h.2⟩⟩
  rw [dir, eq]
  rfl

theorem ignore_dir {y : α} (hi : y ∈ g.dirs c.a) :
    g.outside (c.raiseAt y) = g.outside c := by
  ext v
  simp only [outside, raiseAt, mem_sdiff, mem_insert]
  exact ⟨fun h => ⟨h.1.resolve_left (fun e => h.2 (e ▸ hi)),h.2⟩,
    fun h => ⟨.inr h.1,h.2⟩⟩

theorem outer_up_rank (hc : InDim L ok p c) (hx : x ∈ c.d) (ho : x ∉ g.dirs c.a) :
    On (g.up (c.low x)) (fun b => g.rank b < g.rank c) := by
  unfold up
  split
  · exact On.zero
  · next h =>
    apply On.atom
    have hle : (c.low x).d.card ≤ p :=
      (card_le_card (erase_subset _ _)).trans hc.2.le
    have hi : g.dir (c.low x) ∈ g.dirs (c.low x).a :=
      g.inside _ (hc.1.low _) hle (not_or.mp h).1
    unfold rank
    rw [g.ignore_dir hi]
    exact Nat.add_lt_add_left (g.outer_low hx ho) _

end Guide

end

end ManyTables
end

section
open Finset

namespace ManyTables

noncomputable section

open Cell

variable {α : Type*} [DecidableEq α] {L : Finset α} {ok : Finset α → Prop} {p : ℕ}

namespace Guide

variable (g : Guide L ok p) {c : Cell α}

theorem local_eq (hc : InDim L ok p c) (hne : c.a ≠ L)
    (f : Cell α → Bit) (hf : ∀ b, g.rank b < g.rank c → f b = 0) :
    f c + boundary (g.up c) f = c.bd (fun b => g.up b f) := by
  have hi : g.dir c ∈ g.dirs c.a := g.inside _ hc.1 hc.2.le hne
  have sum : c.bd (fun b => g.up b f) = ∑ x ∈ c.d, g.up (c.low x) f := by
    rw [bd_eval]
    refine sum_congr rfl fun x hx => ?_
    rw [g.high_up_rank hc hx f hf, add_zero]
  rw [sum]
  by_cases hd : g.dir c ∈ c.d
  · have eu : g.up c = 0 := ite_eq_left (.inr hd)
    rw [eu, map_zero, AddMonoidHom.zero_apply, add_zero, sum_eq_single_of_mem _ hd]
    · have el : (c.low (g.dir c)).raiseAt (g.dir c) = c := by
        simp [raiseAt, low, insert_erase hd]
      rw [up, g.same_dir hi, ite_eq_right, atom_eval, el]
      exact not_or.mpr ⟨hne,notMem_erase _ _⟩
    · intro x hx h
      by_cases h' : x ∈ g.dirs c.a
      · rw [up, g.same_dir h', ite_eq_left (.inr (mem_erase.mpr ⟨Ne.symm h, hd⟩))]
        rfl
      · exact g.outer_up_rank hc hx h' f hf
  · let t := c.raiseAt (g.dir c)
    have fit : t.Fits L ok := g.allow _ hc.1 hc.2 hne
    have he : t.d.card = p+1 := by simp [t, raiseAt, card_insert_of_notMem hd, hc.2]
    have eq : g.up c = atom t := ite_eq_right (not_or.mpr ⟨hne,hd⟩)
    have hh : ∀ x ∈ t.d, f (t.high x) = 0 := by
      intro x hx
      apply hf
      apply g.high_rank
      · change c.a.card < (insert x t.a).card
        rw [card_insert_of_notMem (fit.off hx)]
        exact Nat.lt_succ_self _
      · exact (fit.high hx).base
      · change (t.d.erase x).card ≤ p
        rw [card_erase_of_mem hx,he]
        omega
    have hs : boundary (atom t) f = ∑ x ∈ t.d, f (t.low x) := by
      rw [boundary_eval, atom_eval, bd_eval]
      exact sum_congr rfl fun x hx => by rw [hh x hx, add_zero]
    have et : t.d = insert (g.dir c) c.d := rfl
    have el : t.low (g.dir c) = c := by simp [t, raiseAt, low, erase_insert hd]
    rw [eq, hs, et, sum_insert hd, el, ← add_assoc, self_bit, zero_add]
    apply sum_congr rfl
    intro x hx
    have hxy : g.dir c ≠ x := fun e => hd (e ▸ hx)
    have lx : t.low x = (c.low x).raiseAt (g.dir c) := by
      simp only [t, low, raiseAt, erase_insert_of_ne hxy]
    rw [lx]
    by_cases h' : x ∈ g.dirs c.a
    · rw [up, g.same_dir h', ite_eq_right, atom_eval]
      exact not_or.mpr ⟨hne,fun h => hd (mem_of_mem_erase h)⟩
    · rw [g.outer_up_rank hc hx h' f hf]
      apply hf
      unfold rank
      rw [g.ignore_dir (c := c.low x) hi]
      exact Nat.add_lt_add_left (g.outer_low hx h') _

theorem step {z : Boxes α} {n : ℕ} (hz : On z (InDim L ok p))
    (hr : On z (fun c => g.rank c ≤ n+1)) (cycle : boundary z = 0) :
    On (z + boundary (act g.up z)) (fun c => g.rank c ≤ n) := by
  intro f hf
  let u := fun b => g.up b f
  have eq : (z + boundary (act g.up z)) f = boundary z u := by
    rw [AddMonoidHom.add_apply, boundary_eval, act_eval, ← map_add, boundary_eval]
    apply (hz.inter hr).congr
    intro c h
    obtain ⟨hc,hrc⟩ := h
    change f c + boundary (g.up c) f = c.bd u
    by_cases e : c.a = L
    · have hf₀ := hf c (by change g.rank c ≤ n; rw [g.zero_rank hc.1 e]; omega)
      have he : g.up c = 0 := ite_eq_left (.inl e)
      simp [hf₀, he, bd_eval, top_dir hc.1 e]
    · exact g.local_eq hc e f fun b hb => hf b (by omega)
  rw [eq, cycle, AddMonoidHom.zero_apply]

theorem fill_bounded (n : ℕ) {z : Boxes α} (hz : On z (InDim L ok p))
    (hr : On z (fun c => g.rank c ≤ n)) (cycle : boundary z = 0)
    (even : p = 0 → ∀ b : Bit, z (fun _ => b) = 0) :
    ∃ w : Boxes α, On w (InDim L ok (p+1)) ∧ boundary w = z := by
  induction n generalizing z with
  | zero =>
    have he : z = 0 := by
      have hall : ∀ c : Cell α, InDim L ok p c ∧ g.rank c ≤ 0 → c = ⟨L,∅⟩ ∧ p = 0 := by
        intro c h
        have e : c.a = L := by
          by_contra hn
          exact (g.rank_pos h.1.1 hn).not_ge h.2
        have hd := top_dir h.1.1 e
        exact ⟨by cases c; simp_all only, h.1.2.symm.trans (card_eq_zero.mpr hd)⟩
      by_cases hp : p = 0
      · exact (hz.inter hr).zero_of_singleton ⟨L,∅⟩ (fun c h => (hall c h).1) (even hp)
      · ext f
        exact (hz.inter hr) f fun c h => (hp (hall c h).2).elim
    exact ⟨0,On.zero,(map_zero boundary).trans he.symm⟩
  | succ n ih =>
    let v := act g.up z
    have hv : On v (InDim L ok (p+1)) := hz.act _ fun _ => g.up_dim
    have hb : On (boundary v) (InDim L ok p) := hv.act _ fun _ => InDim.bd
    have hc : boundary (z + boundary v) = 0 := by
      rw [map_add, boundary_twice, cycle, add_zero]
    have ha : p = 0 → ∀ b : Bit, (z + boundary v) (fun _ => b) = 0 := by
      intro hp b
      rw [AddMonoidHom.add_apply, even hp, boundary_even, zero_add]
    obtain ⟨w,hw,ew⟩ := ih (hz.add hb) (g.step hz hr cycle) hc ha
    refine ⟨w+v,hw.add hv,?_⟩
    rw [map_add, ew, add_assoc, self_chain, add_zero]

include g in
theorem fill {z : Boxes α} (hz : On z (InDim L ok p))
    (cycle : boundary z = 0) (even : p = 0 → ∀ b : Bit, z (fun _ => b) = 0) :
    ∃ w : Boxes α, On w (InDim L ok (p+1)) ∧ boundary w = z :=
  g.fill_bounded _ hz (hz.mono fun _ => g.rank_bound) cycle even

end Guide

end

end ManyTables
end

section
open Finset

namespace ManyTables

noncomputable section

open Cell

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {L : Finset ι → Finset α} {ok : Finset α → Prop} {K : Finset ι}

structure Deck (K : Finset ι) (L : Finset ι → Finset α) (ok : Finset α → Prop) : Prop where
  mono : ∀ S ⊆ K, ∀ R ⊆ S, L R ⊆ L S
  start : ∀ S ⊆ K, S.card = 1 → ∃ A ⊆ L S, ok A
  guide : ∀ S ⊆ K, ∀ p, S.card = p+2 → Nonempty (Guide (L S) ok p)

def Sides (w : Finset ι → Boxes α) (S : Finset ι) : Boxes α :=
  ∑ i ∈ S, w (S.erase i)

structure Ready (L : Finset ι → Finset α) (ok : Finset α → Prop)
    (S : Finset ι) (z b : Boxes α) : Prop where
  place : On z (InDim (L S) ok (S.card-1))
  bdry : boundary z = b
  mass : S.card = 1 → ∀ t : Bit, z (fun _ => t) = t

def Frame (K : Finset ι) (L : Finset ι → Finset α) (ok : Finset α → Prop)
    (n : ℕ) (w : Finset ι → Boxes α) : Prop :=
  w ∅ = 0 ∧ ∀ S ⊆ K, S.card ≤ n → Ready L ok S (w S) (Sides w S)

variable {n p : ℕ} {w : Finset ι → Boxes α} {S : Finset ι}

theorem erase_erase (S : Finset ι) (i j : ι) :
    (S.erase i).erase j = (S.erase j).erase i := by
  ext k
  simp only [mem_erase]
  tauto

theorem Frame.cycle (hw : Frame K L ok n w) (hs : S ⊆ K) (hn : S.card ≤ n+1) :
    boundary (Sides w S) = 0 := by
  rw [Sides, map_sum]
  have eq : (∑ i ∈ S, boundary (w (S.erase i))) =
      ∑ i ∈ S, ∑ j ∈ S.erase i, w ((S.erase i).erase j) := by
    refine sum_congr rfl fun i hi => ?_
    exact (hw.2 _ ((erase_subset _ _).trans hs) (by rw [card_erase_of_mem hi]; omega)).bdry
  rw [eq]
  apply offdiag_zero
  intro i _ j _ _
  rw [erase_erase S i j, self_chain]

theorem Frame.even (hw : Frame K L ok n w) (hs : S ⊆ K) (hn : S.card ≤ n+1)
    (hp : S.card = p+2) (hz : p = 0) (t : Bit) : Sides w S (fun _ => t) = 0 := by
  rw [Sides, sum_eval]
  have eq : (∑ i ∈ S, w (S.erase i) (fun _ => t)) =
      ∑ _i ∈ S, t := by
    apply sum_congr rfl
    intro i hi
    have e : (S.erase i).card = p+1 := by rw [card_erase_of_mem hi]; omega
    exact (hw.2 _ ((erase_subset _ _).trans hs) (by omega)).mass (by omega) t
  rw [eq, sum_const, hp, hz]
  exact (two_nsmul t).trans (self_bit t)

theorem Deck.extend_one (d : Deck K L ok) (hw : Frame K L ok n w)
    (hs : S ⊆ K) (hn : S.card ≤ n+1) : ∃ z, Ready L ok S z (Sides w S) := by
  by_cases prev : S.card ≤ n
  · exact ⟨_,hw.2 _ hs prev⟩
  by_cases single : S.card = 1
  · obtain ⟨A,ha,ho⟩ := d.start S hs single
    let c : Cell α := ⟨A,∅⟩
    have hc : InDim (L S) ok (S.card-1) c := by
      refine ⟨⟨by simp [c], by simpa [c, top] using ha, ?_⟩, by simp [c,single]⟩
      intro B hb
      have e : B = A := Subset.antisymm (by simpa [c,top] using hb.2) hb.1
      exact e.symm ▸ ho
    refine ⟨atom c, On.atom hc, ?_, fun _ _ => rfl⟩
    have ez : Sides w S = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [card_eq_zero.mp (show (S.erase i).card = 0 by rw [card_erase_of_mem hi, single]), hw.1]
    simp [ez,boundary,bd,c]
  · obtain ⟨r,hr⟩ : ∃ r : ℕ, S.card = r+2 := ⟨S.card-2,by omega⟩
    obtain ⟨g⟩ := d.guide S hs r hr
    have place : On (Sides w S) (InDim (L S) ok r) := by
      apply On.sum
      intro i hi
      have ce : (S.erase i).card = r+1 := by rw [card_erase_of_mem hi]; omega
      have h := hw.2 (S.erase i) ((erase_subset _ _).trans hs) (by omega)
      refine h.place.mono ?_
      intro c hc
      exact ⟨hc.1.mono (d.mono S hs _ (erase_subset _ _)), by simpa [ce] using hc.2⟩
    obtain ⟨v,hv,ev⟩ := g.fill place (hw.cycle hs hn) (hw.even hs hn hr)
    exact ⟨v,by simpa [hr] using hv,ev,fun h => (single h).elim⟩

theorem Deck.frame (d : Deck K L ok) (n : ℕ) :
    ∃ w, Frame K L ok n w := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 0, rfl, ?_⟩
    intro S _ h
    exact ⟨On.zero,by simp [Sides], fun e => by omega⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    let good := fun S => S ⊆ K ∧ S.card ≤ n+1
    have get : ∀ S, good S → ∃ z, Ready L ok S z (Sides v S) :=
      fun _ h => d.extend_one hv h.1 h.2
    let w := fun S => if h : good S ∧ n < S.card then
        Classical.choose (get S h.1) else v S
    have prev : ∀ S : Finset ι, S.card ≤ n → w S = v S := by
      intro S h
      exact dite_eq_right (fun h' => h.not_gt h'.2)
    refine ⟨w,(prev ∅ (by simp)).trans hv.1,?_⟩
    intro S hs h
    have es : Sides w S = Sides v S := by
      apply sum_congr rfl
      intro i hi
      apply prev
      rw [card_erase_of_mem hi]
      omega
    rw [es]
    by_cases h' : S.card ≤ n
    · rw [prev _ h']
      exact hv.2 S hs h'
    · have hh : good S ∧ n < S.card := ⟨⟨hs,h⟩,Nat.lt_of_not_ge h'⟩
      unfold w
      rw [dite_eq_left hh]
      exact Classical.choose_spec (get S hh.1)

end

end ManyTables
end

section
open Finset

namespace ManyTables

noncomputable section

open Cell

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {L : Finset ι → Finset α} {ok : Finset α → Prop} {K : Finset ι}

def Uniform (win : Finset α → ι → Prop) (S : Finset ι) (c : Cell α) : Prop :=
  ∃ i ∈ S, ∀ A, c.Has A → win A i

structure Targets (K : Finset ι) (L : Finset ι → Finset α)
    (ok : Finset α → Prop) (win : Finset α → ι → Prop) : Prop where
  cover : ∀ S ⊆ K, S.Nonempty → ∀ c, InDim (L S) ok (S.card-1) c → Uniform win S c
  localize : ∀ S ⊆ K, ∀ A ⊆ L S, ok A → ∀ i ∈ K, win A i → i ∈ S

structure Detector (win : Finset α → ι → Prop) (S : Finset ι) (z : Boxes α)
    (g : Cell α → Bit) : Prop where
  odd : z g = 1
  closed : ∀ c, Uniform win S c → c.bd g = 0
  found : ∀ c, g c ≠ 0 → ∃ A, c.Has A ∧ ∀ i ∈ S, win A i

variable {win : Finset α → ι → Prop} {S : Finset ι}
variable {w : Finset ι → Boxes α} {i : ι} {g : Cell α → Bit}

def Cell.Under (b c : Cell α) : Prop := ∀ A, b.Has A → c.Has A

theorem Cell.bd_under (c : Cell α) : On c.bd (fun b => b.Under c) := by
  apply bd_on
  · intro x _ A ha
    exact ⟨ha.1,ha.2.trans (low_top _ _)⟩
  · intro x hx A ha
    exact ⟨(subset_insert x _).trans ha.1,ha.2.trans (high_top hx).le⟩

omit [DecidableEq ι] in
theorem Uniform.under {c b : Cell α} (h : Uniform win S c) (hb : b.Under c) :
    Uniform win S b := by
  obtain ⟨j,hj,h⟩ := h
  exact ⟨j,hj,fun A ha => h A (hb A ha)⟩

theorem Targets.single (t : Targets K L ok win) (hw : Frame K L ok K.card w) (hi : i ∈ K) :
    ∃ g, Detector win {i} (w {i}) g := by
  classical
  have sub : ({i} : Finset ι) ⊆ K := singleton_subset_iff.mpr hi
  have h := hw.2 _ sub (card_le_card sub)
  let f := fun c => if Uniform win {i} c then (1 : Bit) else 0
  refine ⟨f,?_,?_,?_⟩
  · rw [h.place.congr (g := fun _ => 1)
      (fun c hc => ite_eq_left (t.cover _ sub (singleton_nonempty _) c hc))]
    exact h.mass (card_singleton _) _
  · intro c hc
    rw [c.bd_under.congr (g := fun _ => 1) (fun _ hb => ite_eq_left (hc.under hb))]
    exact bd_even _ _
  · intro c hf
    have hu : Uniform win {i} c := by
      by_contra hn
      exact hf (ite_eq_right hn)
    obtain ⟨j,hj,hj'⟩ := hu
    obtain rfl := mem_singleton.mp hj
    exact ⟨_,c.has_top,fun k hk => (mem_singleton.mp hk).symm ▸ hj' _ c.has_top⟩

theorem Targets.missing (t : Targets K L ok win) (hw : Frame K L ok K.card w)
    (hs : S ⊆ K) (hd : Detector win S (w S) g)
    {R : Finset ι} (hr : R ⊆ K) (miss : ¬ S ⊆ R) : w R g = 0 := by
  apply (hw.2 _ hr (card_le_card hr)).place
  intro c hc
  by_contra hn
  obtain ⟨A,ha,all⟩ := hd.found c hn
  exact miss fun j hj => t.localize R hr A (ha.2.trans hc.1.2.1) (hc.1.2.2 A ha)
    j (hs hj) (all j hj)

theorem Targets.grow (t : Targets K L ok win) (hw : Frame K L ok K.card w)
    (hi : i ∉ S) (hs : insert i S ⊆ K) (hd : Detector win S (w S) g) :
    ∃ f, Detector win (insert i S) (w (insert i S)) f := by
  classical
  let f := fun c : Cell α => if Uniform win (insert i S) c then c.bd g else 0
  have h := hw.2 _ hs (card_le_card hs)
  refine ⟨f,?_,?_,?_⟩
  · have e : w (insert i S) f = boundary (w (insert i S)) g :=
      h.place.congr fun c hc => ite_eq_left (t.cover _ hs (insert_nonempty _ _) c hc)
    rw [e, h.bdry, Sides, sum_eval, sum_eq_single_of_mem _ (mem_insert_self i S)]
    · rw [erase_insert hi, hd.odd]
    · intro j hj hji
      apply t.missing hw ((subset_insert i _).trans hs) hd ((erase_subset _ _).trans hs)
      exact fun hab => notMem_erase _ _ (hab (mem_insert.mp hj |>.resolve_left hji))
  · intro c hc
    rw [c.bd_under.congr (g := fun b => b.bd g) (fun _ hb => ite_eq_left (hc.under hb))]
    change act bd c.bd g = 0
    rw [bd_twice, AddMonoidHom.zero_apply]
  · intro c hn
    have hu : Uniform win (insert i S) c := by
      by_contra hh
      exact hn (ite_eq_right hh)
    have ne : c.bd g ≠ 0 := by
      rw [show c.bd g = f c from (ite_eq_left hu).symm]
      exact hn
    obtain ⟨j,hj,hj'⟩ := hu
    have eq : j = i := (mem_insert.mp hj).resolve_right fun e =>
      ne (hd.closed c ⟨j,e,hj'⟩)
    obtain ⟨b,hb,nb⟩ := c.bd_under.witness ne
    obtain ⟨A,ha,all⟩ := hd.found b nb
    refine ⟨A,hb A ha,?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | h
    · exact eq ▸ hj' A (hb A ha)
    · exact all k h

theorem Targets.detect (t : Targets K L ok win) (hw : Frame K L ok K.card w)
    (hs : S ⊆ K) (hne : S.Nonempty) : ∃ g, Detector win S (w S) g := by
  induction S using Finset.induction_on with
  | empty => exact (not_nonempty_empty hne).elim
  | @insert i S hi ih =>
    rcases S.eq_empty_or_nonempty with e|h
    · subst S
      exact t.single hw (hs (mem_insert_self i _))
    obtain ⟨f,hf⟩ := ih ((subset_insert _ _).trans hs) h
    exact t.grow hw hi hs hf

theorem Deck.realize (d : Deck K L ok) (t : Targets K L ok win) (hne : K.Nonempty) :
    ∃ A ⊆ L K, ok A ∧ ∀ i ∈ K, win A i := by
  obtain ⟨w,hw⟩ := d.frame K.card
  obtain ⟨f,hf⟩ := t.detect hw Subset.rfl hne
  obtain ⟨c,hc,hz⟩ := (hw.2 K Subset.rfl le_rfl).place.witness
    (show w K f ≠ 0 from hf.odd.symm ▸ one_ne_zero)
  obtain ⟨A,ha,all⟩ := hf.found c hz
  exact ⟨A,ha.2.trans hc.1.2.1,hc.1.2.2 A ha,all⟩

end

end ManyTables
end

section
open Finset
open scoped Classical

namespace ManyTables

noncomputable section

open Rule

variable {α : Type*} [LinearOrder α] {R : Rule α}
variable {L T A C D B Y P : Finset α} {x y : α} {p m : ℕ}

open Cell

namespace Peak

def layer (L T A : Finset α) : Finset α := if T ⊆ A then L else T

theorem common (t : Peak R L T) (size : m+p+1 ≤ T.card) (A F : Finset α) :
    ∃ y, ∀ c : Cell α, c.a = A → c.d \ layer L T A = F →
      c.Fits L (Enough R m) → c.d.card ≤ p → c.a ≠ L →
      y ∈ layer L T A ∧ (c.raiseAt y).Fits L (Enough R m) := by
  have pos : T.Nonempty := card_pos.mp (by omega)
  by_cases full : T ⊆ A
  · rw [layer,ite_eq_left full]
    by_cases left : (L \ A).Nonempty
    · obtain ⟨y,hy⟩ := left
      refine ⟨y,?_⟩
      intro c he _ hc _ _
      subst A
      exact ⟨(mem_sdiff.mp hy).1,t.fixed hc full hy (by omega)⟩
    · obtain ⟨y,_⟩ := pos
      refine ⟨y,?_⟩
      intro c he _ hc _ hn
      subst A
      exact (hn (Subset.antisymm hc.base fun x hx =>
        by_contra fun e => left ⟨x,mem_sdiff.mpr ⟨hx,e⟩⟩)).elim
  · rw [layer,ite_eq_right full]
    by_cases ex : ∃ x ∈ T \ A, Gentle R A F x
    · obtain ⟨y,hy,hg⟩ := ex
      refine ⟨y,?_⟩
      intro c he hf hc _ _
      subst A F
      exact ⟨(mem_sdiff.mp hy).1,t.gentle hc hy hg⟩
    · obtain ⟨y,ht,ha⟩ := not_subset.mp full
      refine ⟨y,?_⟩
      intro c he hf hc hp _
      subst A F
      exact ⟨ht,t.crowded hc (mem_sdiff.mpr ⟨ht,ha⟩) (by omega) ex⟩

theorem guide (t : Peak R L T) (size : m+p+1 ≤ T.card) :
    Nonempty (Guide L (Enough R m) p) := by
  let f := fun A F => (t.common size A F).choose
  refine ⟨⟨layer L T, f, ?_, ?_⟩⟩
  · intro c hc hp hn
    exact ((t.common size c.a (c.d \ layer L T c.a)).choose_spec c rfl rfl hc hp hn).1
  · intro c hc hp hn
    exact ((t.common size c.a (c.d \ layer L T c.a)).choose_spec c rfl rfl hc hp.le hn).2

end Peak

variable {ι : Type*} {K : Finset ι}

structure Layers (R : Rule α) (K : Finset ι) (U : Finset ι → Finset α) (m : ℕ) : Prop where
  mono : ∀ S ⊆ K, ∀ V ⊆ S, U V ⊆ U S
  top : ∀ S ⊆ K, S.Nonempty → ∃ T, Peak R (U S) T ∧ m+S.card ≤ T.card+1

theorem Layers.deck {U : Finset ι → Finset α} (h : Layers R K U m) :
    Deck K U (Enough R m) := by
  refine ⟨h.mono,?_,?_⟩
  · intro S hs he
    obtain ⟨T,ht,sz⟩ := h.top S hs (card_pos.mp (by omega))
    refine ⟨T,ht.sub,?_⟩
    rw [Enough,ht.live_top]
    omega
  · intro S hs n he
    obtain ⟨T,ht,sz⟩ := h.top S hs (card_pos.mp (by omega))
    exact ht.guide (by omega)

end

end ManyTables
end
