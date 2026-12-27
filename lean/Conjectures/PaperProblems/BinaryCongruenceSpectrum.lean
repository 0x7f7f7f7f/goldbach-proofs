import Mathlib

/-!
# Quantitative reconstruction from separating binary tests

The defect of a collection of simultaneous congruences in a finite
abelian group is the index of the image in the product of the quotients.
For each binary test, intersect the subgroups on either side and record
the index of the sum of the two intersections. We bound the full defect
in the divisibility order using only these test indices.

This inverse problem grew out of L-oeis-a004290-problem and the use
of mixed additive bases. For the group interpretation of entropy see
T. H. Chan and R. W. Yeung (2002), Theorem 3.1. The inequality of
Guangqian Zhao, Exact entropy dissipation under arbitrary random partitions,
Zenodo 24961989 (2026), Theorem 1, also implies the upper divisibility
bound after a separate choice of weights at each prime. Here we work
directly with indices and require exact integer data at fixed group order.
The realizations and the cyclic obstruction are part of the conclusion.
-/

namespace CutDefect
open Finset

variable {G ι Ω : Type*} [AddCommGroup G] [Finite G]

omit [Finite G] in
theorem index_product (A B : AddSubgroup G) :
    (A ⊓ B).index * (A ⊔ B).index = A.index * B.index := by
  have x := AddSubgroup.relIndex_mul_index (show A ⊓ B ≤ B from inf_le_right)
  have y := AddSubgroup.relIndex_mul_index (show A ≤ A ⊔ B from le_sup_left)
  rw [AddSubgroup.inf_relIndex_right] at x
  rw [AddSubgroup.relIndex_sup_left] at y
  rw [← x, ← y, mul_right_comm]

def meet (P : Ω → AddSubgroup G) (S : Finset Ω) : AddSubgroup G := S.inf P

noncomputable def loss (P : Ω → AddSubgroup G) (S : Finset Ω) : ℕ :=
  (∏ w ∈ S, (P w).index) / (meet P S).index

def branch (tag : Ω → ι → Bool) (S : Finset Ω) (i : ι) (v : Bool) : Finset Ω :=
  S.filter fun w => tag w i = v

noncomputable def test (P : Ω → AddSubgroup G) (tag : Ω → ι → Bool) (S : Finset Ω) (i : ι) : ℕ :=
  (meet P (branch tag S i false) ⊔ meet P (branch tag S i true)).index

variable (P : Ω → AddSubgroup G) (tag : Ω → ι → Bool)

omit [Finite G] in
theorem meet_dvd (S : Finset Ω) : (meet P S).index ∣ ∏ w ∈ S, (P w).index := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [meet]
  | @insert w S hw ih =>
    rw [meet, inf_insert, prod_insert hw]
    apply dvd_trans _ (Nat.mul_dvd_mul (dvd_refl (P w).index) ih)
    exact dvd_of_mul_right_eq _ (index_product (P w) (meet P S))

omit [Finite G] in
theorem restore (S : Finset Ω) :
    loss P S * (meet P S).index = ∏ w ∈ S, (P w).index :=
  Nat.div_mul_cancel (meet_dvd P S)

@[simp] theorem loss_ne (S : Finset Ω) : loss P S ≠ 0 := by
  have h : loss P S * (meet P S).index ≠ 0 := by
    rw [restore]
    exact prod_ne_zero_iff.mpr fun _ _ => AddSubgroup.index_ne_zero
  exact left_ne_zero_of_mul h

omit [Finite G] in
theorem meet_anti {S T : Finset Ω} (h : S ⊆ T) : meet P T ≤ meet P S :=
  Finset.le_inf fun _w hw => Finset.inf_le (h hw)

omit [Finite G] in
theorem test_dvd {S T : Finset Ω} (h : S ⊆ T) (i : ι) :
    test P tag S i ∣ test P tag T i :=
  AddSubgroup.index_dvd_of_le
    (sup_le_sup (meet_anti P (filter_subset_filter _ h))
      (meet_anti P (filter_subset_filter _ h)))

@[simp] theorem test_ne (S : Finset Ω) (i : ι) : test P tag S i ≠ 0 :=
  AddSubgroup.index_ne_zero

omit [Finite G] in
theorem meet_branch (S : Finset Ω) (i : ι) :
    meet P (branch tag S i false) ⊓ meet P (branch tag S i true) = meet P S := by
  classical
  have h : branch tag S i false ∪ branch tag S i true = S := by
    ext w
    simp [branch]
    cases tag w i <;> simp
  rw [meet,meet,← inf_union,h]
  rfl

theorem split (S : Finset Ω) (i : ι) :
    loss P S =
      loss P (branch tag S i false) * loss P (branch tag S i true) * test P tag S i := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (meet P S).index from AddSubgroup.index_pos)
  rw [restore,mul_assoc _ (test ..),mul_comm (test ..)]
  have h := index_product (meet P (branch tag S i false)) (meet P (branch tag S i true))
  rw [meet_branch] at h
  rw [test,h,mul_mul_mul_comm,restore,restore]
  simpa [branch] using
    (prod_filter_mul_prod_filter_not S (fun w => tag w i = false)
      (fun w => (P w).index)).symm

/-- Include a neutral contribution for the empty set. -/
def weight (d : ι → ℕ) (S : Finset ι) : ℕ := if S.Nonempty then S.gcd d else 1

def capacity (d : ι → ℕ) (I : Finset ι) : ℕ :=
  ∏ S ∈ I.powerset, weight d S

variable {d : ι → ℕ}

theorem weight_ne (hd : ∀ i, d i ≠ 0) (S : Finset ι) : weight d S ≠ 0 := by
  unfold weight
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    exact gcd_ne_zero_iff.mpr ⟨i,hi,hd i⟩
  · exact one_ne_zero

theorem capacity_ne (hd : ∀ i, d i ≠ 0) (I : Finset ι) : capacity d I ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => weight_ne hd _

theorem mono_val {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) (p : ℕ) :
    a.factorization p ≤ b.factorization p :=
  (Nat.factorization_le_iff_dvd ha hb).mpr h p

theorem wt_insert [DecidableEq ι] (hd : ∀ i, d i ≠ 0) (a : ι) (p : ℕ)
    {S : Finset ι} (hm : ∀ i ∈ S, (d i).factorization p ≤ (d a).factorization p) :
    (weight d (insert a S)).factorization p =
      (weight d S).factorization p + if S = ∅ then (d a).factorization p else 0 := by
  by_cases h : S = ∅
  · subst S
    simp [weight]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  have hn : S.gcd d ≠ 0 := gcd_ne_zero_iff.mpr ⟨i,hi,hd i⟩
  have hl := (mono_val hn (hd i) (gcd_dvd hi) p).trans (hm i hi)
  rw [weight,ite_eq_left (insert_nonempty ..),weight,ite_eq_left (nonempty_iff_ne_empty.mpr h),
    ite_eq_right h,add_zero,gcd_insert]
  change (Nat.gcd _ _).factorization p = _
  rw [Nat.factorization_gcd (hd a) hn]
  exact min_eq_right hl

theorem cap_insert [DecidableEq ι] (hd : ∀ i, d i ≠ 0) (a : ι) (p : ℕ)
    {I : Finset ι} (ha : a ∉ I)
    (hm : ∀ i ∈ I, (d i).factorization p ≤ (d a).factorization p) :
    (capacity d (insert a I)).factorization p =
      (capacity d I).factorization p + (capacity d I).factorization p + (d a).factorization p := by
  have e (S : Finset ι) : (capacity d S).factorization p =
      ∑ U ∈ S.powerset, (weight d U).factorization p := by
    simp [capacity,Nat.factorization_prod (g := weight d) (S := S.powerset)
      (fun j _ => weight_ne hd j)]
  rw [e,e,sum_powerset_insert ha,add_assoc]
  congr 1
  calc
    _ = ∑ S ∈ I.powerset, ((weight d S).factorization p +
          if S = ∅ then (d a).factorization p else 0) :=
        sum_congr rfl fun _ h => wt_insert hd a p fun i hi => hm i (mem_powerset.mp h hi)
    _ = _ := by rw [sum_add_distrib]; simp

def separates (S : Finset Ω) (I : Finset ι) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ I, tag x i = tag y i) → x = y

theorem loss_one {S : Finset Ω} (h : separates tag S ∅) : loss P S = 1 := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨x,hx⟩ := he
    have hs : S = {x} := by
      ext y
      exact ⟨fun hy => mem_singleton.mpr (h y hy x hx (by simp)),fun hy => by
        rw [mem_singleton.mp hy]; exact hx⟩
    rw [hs]
    simp [loss,meet,Nat.div_self (show 0 < (P x).index from AddSubgroup.index_pos)]
  · simp [not_nonempty_iff_eq_empty.mp he,loss,meet]

theorem sep_branch [DecidableEq ι] {S : Finset Ω} {I : Finset ι} {a : ι}
    (h : separates tag S (insert a I)) (v : Bool) :
    separates tag (branch tag S a v) I := by
  intro x hx y hy he
  obtain ⟨xs,h1⟩ := mem_filter.mp hx
  obtain ⟨ys,h2⟩ := mem_filter.mp hy
  apply h x xs y ys
  intro i hi
  rcases mem_insert.mp hi with rfl|h'
  · exact h1.trans h2.symm
  · exact he i h'

theorem valuation_bound (hd : ∀ i, d i ≠ 0) (p : ℕ) (I : Finset ι)
    (S : Finset Ω) (sep : separates tag S I) (dom : ∀ i ∈ I, test P tag S i ∣ d i) :
    (loss P S).factorization p ≤ (capacity d I).factorization p := by
  classical
  induction I using Finset.strongInductionOn generalizing S with
  | _ I ih =>
    by_cases hI : I.Nonempty
    · obtain ⟨a,ha,hm⟩ := I.exists_max_image (fun i => (d i).factorization p) hI
      let J := I.erase a
      have hj : J ⊂ I := erase_ssubset ha
      have he : insert a J = I := insert_erase ha
      have hb : separates tag S (insert a J) := he.symm ▸ sep
      have aux (v : Bool) :
          (loss P (branch tag S a v)).factorization p ≤ (capacity d J).factorization p := by
        apply ih J hj _ (sep_branch tag hb v)
        exact fun i hi => dvd_trans (test_dvd P tag (filter_subset _ S) i) (dom i (hj.1 hi))
      have test_le := mono_val (test_ne P tag S a) (hd a) (dom a ha) p
      have cv := cap_insert hd a p (I := J) (notMem_erase _ _) (fun i hi => hm i (hj.1 hi))
      rw [he] at cv
      rw [cv,split P tag S a, Nat.factorization_mul (mul_ne_zero (loss_ne P _) (loss_ne P _))
          (test_ne P tag _ _), Nat.factorization_mul (loss_ne P _) (loss_ne P _),
        Finsupp.add_apply, Finsupp.add_apply]
      exact Nat.add_le_add (Nat.add_le_add (aux false) (aux true)) test_le
    · rw [not_nonempty_iff_eq_empty.mp hI] at sep
      simp [loss_one P tag sep]

theorem upper (hd : ∀ i, d i ≠ 0) {I : Finset ι} {S : Finset Ω}
    (sep : separates tag S I) (dom : ∀ i ∈ I, test P tag S i ∣ d i) :
    loss P S ∣ capacity d I :=
  (Nat.factorization_le_iff_dvd (loss_ne P S) (capacity_ne hd I)).mp
    fun p => valuation_bound P tag hd p I S sep dom

theorem bounds {I : Finset ι} {S : Finset Ω} (sep : separates tag S I) :
    I.lcm (test P tag S) ∣ loss P S ∧ loss P S ∣ capacity (test P tag S) I := by
  refine ⟨lcm_dvd fun i _ => ?_, upper P tag (test_ne P tag S) sep (fun _ _ => dvd_refl _)⟩
  rw [split P tag S i]
  exact dvd_mul_left _ _

section Realization
variable [DecidableEq ι] [Fintype ι]
variable {K : Type*} [AddCommGroup K]

def bits (s : Finset ι) (i : ι) : Bool := decide (i ∈ s)

omit [Finite G] in
theorem distinguished (P : Finset ι → AddSubgroup G) (h : P ∅ = ⊥) (i : ι) :
    test P bits univ i = (meet P (branch bits univ i true)).index := by
  have h0 : meet P (branch bits univ i false) = ⊥ :=
    bot_unique ((Finset.inf_le (show ∅ ∈ branch bits univ i false by
      simp [branch,bits]) : meet P _ ≤ P ∅).trans h.le)
  rw [test,h0,bot_sup_eq]

theorem distinguished_loss (P : Finset ι → AddSubgroup G) (h : P ∅ = ⊥) :
    loss P univ = ∏ s ∈ univ.erase ∅, (P s).index := by
  have h0 : meet P univ = ⊥ :=
    bot_unique ((Finset.inf_le (mem_univ ∅) : meet P univ ≤ P ∅).trans h.le)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (meet P univ).index from AddSubgroup.index_pos)
  rw [restore,h0,← h,prod_erase_mul _ _ (mem_univ ∅)]

omit [Finite G] in
theorem meet_prod (A : Ω → AddSubgroup G) (B : Ω → AddSubgroup K) (S : Finset Ω) :
    meet (fun x => (A x).prod (B x)) S = (meet A S).prod (meet B S) := by
  ext x
  simp [meet,Finset.inf_eq_iInf,AddSubgroup.mem_prod,forall_and]

/-- A realization of the required order with a trivial distinguished kernel. -/
def Model (d : ι → ℕ) (l n : ℕ) : Prop :=
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Finite U) (A : Finset ι → AddSubgroup U),
    Nat.card U = n ∧ A ∅ = ⊥ ∧ (∀ i, test A bits univ i = d i) ∧ loss A univ = l

variable {n n' l l' : ℕ} {e : ι → ℕ}

theorem Model.prod (h : Model d l n) (h' : Model e l' n') :
    Model (fun i => d i * e i) (l*l') (n*n') := by
  obtain ⟨U,g,_,A,rfl,ha,hd,rfl⟩ := h
  obtain ⟨V,f,_,B,rfl,hb,he,rfl⟩ := h'
  let C : Finset ι → AddSubgroup (U × V) := fun x => (A x).prod (B x)
  have hc : C ∅ = ⊥ := by
    ext x
    simp [C,ha,hb,Prod.ext_iff]
  refine ⟨U × V,inferInstance,inferInstance,C,Nat.card_prod ..,hc,?_,?_⟩
  · intro i
    change test C bits univ i = d i * e i
    rw [← hd i,← he i,distinguished C hc,distinguished A ha,distinguished B hb]
    exact (congrArg AddSubgroup.index (meet_prod A B _)).trans (AddSubgroup.index_prod ..)
  · rw [distinguished_loss C hc,distinguished_loss A ha,distinguished_loss B hb]
    simp [C,AddSubgroup.index_prod,prod_mul_distrib]

theorem coordinate (U : Finset (Finset ι)) (hU : ∅ ∉ U) {p : ℕ} (hp : p ≠ 0) :
    Model (fun i => if ∃ s ∈ U, i ∈ s then p else 1) (p^U.card) p := by
  have : NeZero p := ⟨hp⟩
  let A : Finset ι → AddSubgroup (ZMod p) :=
    fun s => if s = ∅ ∨ s ∈ U then ⊥ else ⊤
  have hz : A ∅ = ⊥ := by simp [A]
  refine ⟨ZMod p,inferInstance,inferInstance,A,Nat.card_zmod _,hz,?_,?_⟩
  · intro i
    rw [distinguished A hz i]
    by_cases h : ∃ s ∈ U, i ∈ s
    · obtain ⟨s,hs,hi⟩ := h
      have hbot : meet A (branch bits univ i true) = ⊥ := by
        apply bot_unique
        have hx : s ∈ branch bits univ i true := by simp [branch,bits,hi]
        exact (Finset.inf_le hx : meet A _ ≤ A s).trans (by simp [A,hs])
      rw [hbot,AddSubgroup.index_bot,Nat.card_zmod]
      exact (ite_eq_left (c := ∃ s ∈ U, i ∈ s) ⟨s,hs,hi⟩).symm
    · have htop : meet A (branch bits univ i true) = ⊤ := by
        apply top_unique
        refine Finset.le_inf fun s hs => ?_
        have hi : i ∈ s := by simpa [branch,bits] using hs
        have hn : s ≠ ∅ := nonempty_iff_ne_empty.mp ⟨_,hi⟩
        have ht : s ∉ U := fun hu => h ⟨s,hu,hi⟩
        simp [A,hn,ht]
      rw [htop,AddSubgroup.index_top]
      exact (ite_eq_right h).symm
  · rw [distinguished_loss A hz]
    have hsub : U ⊆ univ.erase (∅ : Finset ι) := by
      intro s hs
      exact mem_erase.mpr ⟨fun e => hU (e ▸ hs),mem_univ _⟩
    calc
      _ = ∏ s ∈ univ.erase ∅, if s ∈ U then p else 1 := by
        refine prod_congr rfl fun s hs => ?_
        have hn := (mem_erase.mp hs).1
        by_cases h : s ∈ U <;> simp [A, hn, h]
      _ = p^U.card := by
        rw [prod_ite_mem _ U (fun _ => p), inter_eq_right.mpr hsub]
        simp

theorem padding (ι : Type*) [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : n ≠ 0) :
    Model (fun _ : ι => 1) 1 n := by
  simpa using coordinate (∅ : Finset (Finset ι)) (by simp) hn

theorem layer (A : Finset ι) (ha : A.Nonempty) {p k : ℕ} (hp : p ≠ 0)
    (h1 : 1 ≤ k) (h2 : k ≤ 2^A.card-1) :
    Model (fun i => if i ∈ A then p else 1) (p^k) p := by
  have hs : {A} ⊆ A.powerset.erase ∅ := by simp [ha.ne_empty]
  obtain ⟨U,hA,hU,rfl⟩ := exists_subsuperset_card_eq hs
    (show ({A} : Finset _).card ≤ k by simpa)
    (by rwa [card_erase_of_mem (by simp),card_powerset])
  have e (i : ι) : (∃ s ∈ U, i ∈ s) ↔ i ∈ A := by
    constructor
    · rintro ⟨s,hs,hi⟩
      exact mem_powerset.mp (mem_erase.mp (hU hs)).2 hi
    · exact fun h => ⟨A,singleton_subset_iff.mp hA,h⟩
  have h := coordinate U (fun h => (mem_erase.mp (hU h)).1 rfl) hp
  simpa only [e] using h

variable {p : ℕ} {A : Finset ι}

def peel (p : ℕ) (d : ι → ℕ) (i : ι) : ℕ :=
  if p ∣ d i then d i / p else d i

section
omit [DecidableEq ι] [Fintype ι]

theorem peel_mul (p : ℕ) (d : ι → ℕ) (i : ι) :
    (if p ∣ d i then p else 1) * peel p d i = d i := by
  by_cases h : p ∣ d i
  · simp [peel,h,Nat.mul_div_cancel' h]
  · simp [peel,h]

theorem peel_ne (p : ℕ) (hd : ∀ i, d i ≠ 0) (i : ι) : peel p d i ≠ 0 := by
  intro h
  exact hd i (by simpa [h] using (peel_mul p d i).symm)

theorem peel_dvd (p : ℕ) (d : ι → ℕ) (i : ι) : peel p d i ∣ d i :=
  dvd_of_mul_left_eq _ (peel_mul p d i)

theorem dvd_scaled (p : ℕ) (d : ι → ℕ) (i : ι) : d i ∣ p * peel p d i := by
  by_cases h : p ∣ d i
  · exact dvd_of_eq (by simpa [h] using (peel_mul p d i).symm)
  · simp [peel,h]

end

omit [DecidableEq ι] in
theorem peel_lcm (hp : p.Prime) (h : ∃ i, p ∣ d i) :
    univ.lcm d = p * univ.lcm (peel p d) := by
  obtain ⟨a,ha⟩ := h
  have hr : p ∣ univ.lcm d := ha.trans (dvd_lcm (mem_univ a))
  apply Nat.dvd_antisymm
  · exact lcm_dvd fun i hi => (dvd_scaled p d i).trans
      (Nat.mul_dvd_mul_left _ (dvd_lcm hi))
  rw [← Nat.dvd_div_iff_mul_dvd hr]
  apply Finset.lcm_dvd
  intro i hi
  have hd : d i ∣ univ.lcm d := dvd_lcm hi
  by_cases hc : p ∣ d i
  · rw [Nat.dvd_div_iff_mul_dvd hr]
    simpa only [hc,ite_true] using
      (show (if p ∣ d i then p else 1) * peel p d i ∣ univ.lcm d from
        by rw [peel_mul]; exact hd)
  · rw [peel,ite_eq_right hc]
    apply (hp.coprime_iff_not_dvd.mpr hc).symm.dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' hr]

omit [Fintype ι] in
theorem peel_weight (hp : p.Prime) (ha : ∀ i, i ∈ A ↔ p ∣ d i) (S : Finset ι) :
    weight d S =
      (if S ∈ A.powerset.erase ∅ then p else 1) * weight (peel p d) S := by
  by_cases hs : S.Nonempty
  · simp only [weight,hs,ite_true,mem_erase,mem_powerset]
    split
    · rename_i hin
      have h : S.gcd d = S.gcd (fun i => p * peel p d i) := by
        refine gcd_congr rfl fun i hi => ?_
        simpa [(ha i).mp (hin.2 hi)] using (peel_mul p d i).symm
      rw [h,Finset.gcd_mul_left]
      simp
    · rename_i hn
      rw [one_mul]
      have h : ¬ p ∣ S.gcd d := fun hp' => hn
        ⟨hs.ne_empty,fun i hi => (ha i).mpr (hp'.trans (gcd_dvd hi))⟩
      apply Nat.dvd_antisymm
      · exact dvd_gcd fun i hi => (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left
          ((gcd_dvd hi).trans (dvd_scaled p d i))
      · exact dvd_gcd fun i hi => (gcd_dvd hi).trans (peel_dvd p d i)
  · simp [not_nonempty_iff_eq_empty.mp hs,weight]

omit [DecidableEq ι] in
theorem lower_dvd_capacity (d : ι → ℕ) : univ.lcm d ∣ capacity d univ := by
  refine Finset.lcm_dvd fun i _ => ?_
  have h := Finset.dvd_prod_of_mem (weight d)
    (show ({i} : Finset ι) ∈ (univ : Finset ι).powerset by simp)
  simpa [weight,capacity] using h

theorem peel_capacity (hp : p.Prime) (ha : ∀ i, i ∈ A ↔ p ∣ d i) :
    capacity d univ = p^(2^A.card-1) * capacity (peel p d) univ := by
  have h : A.powerset.erase ∅ ⊆ (univ : Finset ι).powerset :=
    fun u _ => mem_powerset.mpr (subset_univ u)
  unfold capacity
  simp_rw [peel_weight hp ha]
  rw [prod_mul_distrib,prod_ite_mem _ _ (fun _ => p),
    inter_eq_right.mpr h,prod_const,card_erase_of_mem (by simp),card_powerset]

end Realization

theorem divide_layer {p l c k v : ℕ} (hp : p.Prime) (hl : 0 < l) (hlc : l ∣ c)
    (hk : 1 ≤ k) (ha : p*l ∣ v) (hb : v ∣ p^k*c) :
    ∃ j w, 1 ≤ j ∧ j ≤ k ∧ l ∣ w ∧ w ∣ c ∧ p^j*w = v := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hlc
  have h : x ∣ p^(k-1)*y := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hp.pos hl)
    rwa [← mul_assoc _ (p^(k-1)),mul_right_comm p l (p^(k-1)),← pow_succ',
      Nat.sub_add_cancel hk,mul_assoc (p^k)]
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp h
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
  exact ⟨j+1,l*v,by omega,by omega,dvd_mul_right ..,Nat.mul_dvd_mul_left _ hv,
    by rw [pow_succ]; ac_rfl⟩

section Spectrum
variable [Fintype ι] [DecidableEq ι] {l n : ℕ}

/-- Every allowed value occurs already in a group of minimum order. -/
theorem realize (hd : ∀ i, d i ≠ 0) (ha : univ.lcm d ∣ l)
    (hb : l ∣ capacity d univ) : Model d l (univ.lcm d) := by
  suffices ∀ N, ∀ e : ι → ℕ, univ.lcm e = N → (∀ i, e i ≠ 0) →
      ∀ u, N ∣ u → u ∣ capacity e univ → Model e u N from
    this _ d rfl hd l ha hb
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro e he hn u hl hu
    by_cases h1 : ∀ i, e i = 1
    · have hN : N = 1 := Nat.eq_one_of_dvd_one
        (he ▸ Finset.lcm_dvd fun i _ => by rw [h1])
      have hw (S : Finset ι) : weight e S = 1 := by
        by_cases h : S.Nonempty
        · obtain ⟨i,hi⟩ := h
          rw [weight,ite_eq_left (show S.Nonempty from ⟨i,hi⟩)]
          exact Nat.eq_one_of_dvd_one ((h1 i) ▸ (Finset.gcd_dvd hi : S.gcd e ∣ e i))
        · simp [weight,h]
      have hc : capacity e univ = 1 := by simp [capacity,hw]
      have he1 : e = fun _ => 1 := funext h1
      have hu1 : u = 1 := Nat.eq_one_of_dvd_one (hc ▸ hu)
      rw [he1,hN,hu1]
      exact padding _ one_ne_zero
    push Not at h1
    obtain ⟨a,hne⟩ := h1
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd hne
    let A := univ.filter fun i => p ∣ e i
    have hA : ∀ i, i ∈ A ↔ p ∣ e i := by simp [A]
    have hpos : A.Nonempty := ⟨a,(hA a).mpr hpa⟩
    have hk : 1 ≤ 2^A.card-1 := by
      have h := Nat.pow_le_pow_right (show 0 < 2 by decide)
        (show 1 ≤ A.card from card_pos.mpr hpos)
      omega
    have hm : 0 < univ.lcm (peel p e) :=
      Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => peel_ne p hn i)
    have eq : N = p * univ.lcm (peel p e) := he.symm.trans (peel_lcm hp ⟨a,hpa⟩)
    rw [eq] at hl
    rw [peel_capacity hp hA] at hu
    obtain ⟨j,w,hj,hk',hw,hdw,heq⟩ := divide_layer hp hm (lower_dvd_capacity _) hk hl hu
    have hlt : univ.lcm (peel p e) < N := by
      rw [eq]
      exact lt_mul_of_one_lt_left hm hp.one_lt
    have h := ih _ hlt _ rfl (peel_ne p hn) _ hw hdw
    have b := (layer A hpos hp.ne_zero hj hk').prod h
    have he' : (fun i => (if i ∈ A then p else 1) * peel p e i) = e := by
      funext i
      simp only [hA,peel_mul]
    rwa [he',heq,← eq] at b

/-- All binary profiles have a complete divisibility interval of defects.
No restriction is imposed on the isomorphism type of the ambient group. -/
theorem spectrum (hd : ∀ i, d i ≠ 0) (hn : n ≠ 0) :
    (∃ (U : Type) (_ : AddCommGroup U) (_ : Finite U) (A : Finset ι → AddSubgroup U),
      Nat.card U = n ∧ (∀ i, test A bits univ i = d i) ∧ loss A univ = l) ↔
    univ.lcm d ∣ n ∧ univ.lcm d ∣ l ∧ l ∣ capacity d univ := by
  constructor
  · rintro ⟨U,_,_,A,rfl,hd',rfl⟩
    have hs : separates (bits (ι := ι)) univ univ := by
      intro x _ y _ h
      ext i
      simpa [bits] using h i (mem_univ _)
    rw [← funext hd']
    exact ⟨Finset.lcm_dvd fun i _ =>
      dvd_of_mul_right_eq _ (AddSubgroup.index_mul_card _),bounds A bits hs⟩
  · rintro ⟨⟨m,rfl⟩,ha,hb⟩
    have h := (realize hd ha hb).prod (padding ι (right_ne_zero_of_mul hn))
    simp only [mul_one] at h
    obtain ⟨U,g,f,A,hU,_,he,hl⟩ := h
    exact ⟨U,g,f,A,hU,he,hl⟩

end Spectrum
end CutDefect

namespace CutDefect

open Finset
variable {G ι Ω : Type*} [AddCommGroup G] [Finite G] [IsAddCyclic G]
variable {d : ι → ℕ}

omit [Finite G] in
theorem subgroup_of_index {n : ℕ} (h : n ∣ Nat.card G) :
    ∃ P : AddSubgroup G, P.index = n := by
  obtain ⟨g,hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp
    (inferInstance : IsAddCyclic G)
  refine ⟨_,(AddSubgroup.index_zmultiples_zsmul hg n).trans ?_⟩
  rw [addOrderOf_eq_card_of_zmultiples_eq_top hg,Int.gcd_natCast_natCast,Nat.gcd_eq_left h]

omit [Finite G] in
theorem meet_index (A : Ω → AddSubgroup G) (S : Finset Ω) :
    (meet A S).index = S.lcm (fun s => (A s).index) := by
  have hl : S.lcm (fun s => (A s).index) ∣ (meet A S).index :=
    Finset.lcm_dvd fun _ hs => AddSubgroup.index_dvd_of_le (Finset.inf_le hs)
  obtain ⟨B,hb⟩ := subgroup_of_index (hl.trans (meet A S).index_dvd_card)
  apply Nat.dvd_antisymm _ hl
  rw [← hb, ← IsAddCyclic.addSubgroup_le_iff_index_dvd]
  exact Finset.le_inf fun s hs => IsAddCyclic.addSubgroup_le_iff_index_dvd.mpr
    (hb.symm ▸ (Finset.dvd_lcm (f := fun s => (A s).index) hs))

omit [Finite G] in
theorem join_index (A B : AddSubgroup G) :
    (A ⊔ B).index = Nat.gcd A.index B.index := by
  have hl := Nat.dvd_gcd (AddSubgroup.index_dvd_of_le (le_sup_left : A ≤ A ⊔ B))
    (AddSubgroup.index_dvd_of_le (le_sup_right : B ≤ A ⊔ B))
  obtain ⟨C,hc⟩ := subgroup_of_index ((Nat.gcd_dvd_left A.index B.index).trans A.index_dvd_card)
  apply Nat.dvd_antisymm hl
  rw [← hc,← IsAddCyclic.addSubgroup_le_iff_index_dvd,sup_le_iff]
  simp only [IsAddCyclic.addSubgroup_le_iff_index_dvd,hc]
  exact ⟨Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..⟩

/-- Package bounded prime exponents as a divisor. -/
theorem bounded_exponents {a : ℕ} (ha : a ≠ 0) (v : ℕ → ℕ)
    (hv : ∀ p, v p ≤ a.factorization p) :
    ∃ k : ℕ, k ∣ a ∧ k ≠ 0 ∧ ∀ p, k.factorization p = v p := by
  have hs (p : ℕ) (hp : v p ≠ 0) : p ∈ a.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    exact ne_zero_of_le_of_ne_zero (hv p) hp
  let f := Finsupp.onFinset a.primeFactors v hs
  have hf (p : ℕ) (hp : p ∈ f.support) : p.Prime :=
    (Nat.mem_primeFactors.mp (hs p (Finsupp.mem_support_iff.mp hp))).1
  let k := f.prod fun p i => p^i
  have hn : k ≠ 0 := prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hf p hp).ne_zero
  have he : k.factorization = f := Nat.factorization_prod_pow_eq_self hf
  exact ⟨k,(Nat.factorization_le_iff_dvd hn ha).mp (he.symm ▸ (show f ≤ a.factorization from hv)),
    hn,fun p => by rw [he]; rfl⟩

theorem val_prod {f : Ω → ℕ} {S : Finset Ω} (hf : ∀ s ∈ S, f s ≠ 0) (p : ℕ) :
    (∏ s ∈ S, f s).factorization p = ∑ s ∈ S, (f s).factorization p := by
  simp [Nat.factorization_prod hf]

theorem max_lcm (d : ι → ℕ) (hd : ∀ i, d i ≠ 0) (p : ℕ) (S : Finset ι)
    (h : S.Nonempty) : ∃ i ∈ S, (S.lcm d).factorization p = (d i).factorization p := by
  obtain ⟨a,ha,hm⟩ := S.exists_max_image (fun i => (d i).factorization p) h
  have hn : S.lcm d ≠ 0 := lcm_ne_zero_iff.mpr fun i _ => hd i
  refine ⟨a,ha,Nat.le_antisymm ?_ (mono_val (hd a) hn (dvd_lcm ha) p)⟩
  classical
  have aux (T : Finset ι) (ht : T ⊆ S) :
      (T.lcm d).factorization p ≤ (d a).factorization p := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T _ ih =>
      rw [lcm_insert]
      change (Nat.lcm _ _).factorization p ≤ _
      rw [Nat.factorization_lcm (hd i) (lcm_ne_zero_iff.mpr fun i _ => hd i)]
      exact max_le (hm i (ht (mem_insert_self ..))) (ih ((subset_insert ..).trans ht))
  exact aux S Subset.rfl

variable [Fintype ι] [DecidableEq ι]

def floorVal (d : ι → ℕ) (p : ℕ) : ℕ :=
  ∑ v ∈ univ.image (fun i => (d i).factorization p), v

theorem opposite_val (P : Finset ι → AddSubgroup G) (p : ℕ)
    (a : Finset ι) (ha : (meet P univ).index.factorization p = (P a).index.factorization p)
    (i : ι) :
    ∃ s ∈ univ.erase a, (test P bits univ i).factorization p = (P s).index.factorization p := by
  let F (b : Bool) := branch bits (univ : Finset (Finset ι)) i b
  let b := bits a i
  have small (c : Bool) : (meet P (F c)).index.factorization p ≤
      (meet P univ).index.factorization p :=
    mono_val AddSubgroup.index_ne_zero AddSubgroup.index_ne_zero
      (AddSubgroup.index_dvd_of_le (meet_anti P (subset_univ _))) p
  have big : (meet P univ).index.factorization p ≤ (meet P (F b)).index.factorization p := by
    rw [ha]
    exact mono_val AddSubgroup.index_ne_zero AddSubgroup.index_ne_zero
      (AddSubgroup.index_dvd_of_le (Finset.inf_le
        (show a ∈ F b from mem_filter.mpr ⟨mem_univ _,rfl⟩))) p
  have hf (c : Bool) : (F c).Nonempty := by
    cases c
    · exact ⟨∅,by simp [F,branch,bits]⟩
    · exact ⟨{i},by simp [F,branch,bits]⟩
  obtain ⟨s,hs,he⟩ := max_lcm (fun s => (P s).index)
    (fun _ => AddSubgroup.index_ne_zero) p _ (hf (!b))
  have hne : s ≠ a := by
    intro h
    have e : bits s i = !b := (mem_filter.mp hs).2
    rw [h] at e
    exact (by cases b <;> decide : b ≠ !b) e
  refine ⟨s,mem_erase.mpr ⟨hne,mem_univ _⟩,?_⟩
  have le := (small (!b)).trans big
  rw [← he,← meet_index, test,join_index,
    Nat.factorization_gcd AddSubgroup.index_ne_zero AddSubgroup.index_ne_zero]
  change min ((meet P (F false)).index.factorization p)
    ((meet P (F true)).index.factorization p) = _
  generalize b = c at le ⊢
  cases c
  · exact min_eq_right le
  · exact min_eq_left le

theorem lower (P : Finset ι → AddSubgroup G) (p : ℕ) :
    floorVal (test P bits univ) p ≤ (loss P univ).factorization p := by
  obtain ⟨a,ha,hm⟩ := max_lcm (fun s => (P s).index) (fun _ => AddSubgroup.index_ne_zero)
    p _ (univ_nonempty : (univ : Finset (Finset ι)).Nonempty)
  rw [← meet_index] at hm
  let f (s : Finset ι) := (P s).index.factorization p
  have hs : univ.image (fun i => (test P bits univ i).factorization p) ⊆
      (univ.erase a).image f := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨s,hs,he⟩ := opposite_val P p a hm i
    exact mem_image.mpr ⟨s,hs,he.symm⟩
  have h : loss P univ * (meet P univ).index =
      (∏ s ∈ univ.erase a, (P s).index) * (P a).index :=
    (restore P univ).trans (prod_erase_mul _ _ ha).symm
  have v := congrArg (fun n : ℕ => n.factorization p) h
  have hn : (∏ s ∈ univ.erase a, (P s).index) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => AddSubgroup.index_ne_zero
  rw [Nat.factorization_mul (loss_ne P _) AddSubgroup.index_ne_zero,
    Nat.factorization_mul hn AddSubgroup.index_ne_zero,Finsupp.add_apply,Finsupp.add_apply,hm,
    val_prod (fun _ _ => AddSubgroup.index_ne_zero)] at v
  have h' : (loss P univ).factorization p = ∑ s ∈ univ.erase a, f s := Nat.add_right_cancel v
  rw [h',floorVal]
  exact (sum_le_sum_of_subset hs).trans (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)

theorem choose_integers (S : Finset Ω) (a b : Ω → ℕ) (h : ∀ i, a i ≤ b i)
    (l : ℕ) (hl : ∑ i ∈ S, a i ≤ l) (hu : l ≤ ∑ i ∈ S, b i) :
    ∃ f : Ω → ℕ, (∀ i, a i ≤ f i ∧ f i ≤ b i) ∧ ∑ i ∈ S, f i = l := by
  classical
  induction S using Finset.induction_on generalizing l with
  | empty =>
    simp only [sum_empty,nonpos_iff_eq_zero] at hu
    exact ⟨a,fun i => ⟨le_rfl,h i⟩, by simp [hu]⟩
  | @insert i S hi ih =>
    rw [sum_insert hi] at hl hu
    let m := max (a i) (l - ∑ j ∈ S, b j)
    have hsum := sum_le_sum (s := S) (fun j _ => h j)
    have hm : a i ≤ m ∧ m ≤ b i := ⟨le_max_left ..,max_le (h i) (by omega)⟩
    have hlo : (∑ j ∈ S, a j) ≤ l - m := by unfold m; omega
    have hhi : l - m ≤ ∑ j ∈ S, b j := by unfold m; omega
    obtain ⟨f,hf,he⟩ := ih (l-m) hlo hhi
    refine ⟨Function.update f i m,?_,?_⟩
    · intro j
      by_cases e : j = i
      · simpa [e] using hm
      · simpa [e] using hf j
    · rw [sum_insert hi,Function.update_self]
      have hrest : ∑ j ∈ S, Function.update f i m j = ∑ j ∈ S, f j :=
        sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
      rw [hrest,he]
      unfold m
      omega

def level (d : ι → ℕ) (p v : ℕ) : Finset ι :=
  univ.filter fun i => v ≤ (d i).factorization p

omit [DecidableEq ι] in
theorem at_level (hd : ∀ i, d i ≠ 0) (p : ℕ) (i : ι) :
    (weight d (level d p ((d i).factorization p))).factorization p =
      (d i).factorization p := by
  let S := level d p ((d i).factorization p)
  have hi : i ∈ S := by simp [S,level]
  have hn := weight_ne hd S
  change (weight d S).factorization p = _
  have h : S.Nonempty := ⟨i,hi⟩
  rw [weight,ite_eq_left h] at hn ⊢
  apply Nat.le_antisymm (mono_val hn (hd i) (gcd_dvd hi) p)
  by_cases hp : p.Prime
  · rw [← hp.pow_dvd_iff_le_factorization hn]
    exact Finset.dvd_gcd fun j hj =>
      (hp.pow_dvd_iff_le_factorization (hd j)).mpr (mem_filter.mp hj).2
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

variable {l : ℕ}

theorem allocate (hd : ∀ i, d i ≠ 0) (hl : l ≠ 0) (hu : l ∣ capacity d univ)
    (p : ℕ) (hm : floorVal d p ≤ l.factorization p) :
    ∃ f : Finset ι → ℕ, (∀ s, f s ≤ (weight d s).factorization p) ∧
      (∀ i, f (level d p ((d i).factorization p)) = (d i).factorization p) ∧
      ∑ s, f s = l.factorization p := by
  let V := univ.image fun i => (d i).factorization p
  let T := V.image (level d p)
  let b := fun s => (weight d s).factorization p
  let a := fun s => if s ∈ T then b s else 0
  have hlev (v : ℕ) (hv : v ∈ V) : b (level d p v) = v := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact at_level hd p i
  have ht : Set.InjOn (level d p) V := fun x hx y hy he =>
    (hlev x hx).symm.trans ((congrArg b he).trans (hlev y hy))
  have ha : (∑ s, a s) = floorVal d p := by
    change (∑ s, if s ∈ T then b s else 0) = _
    rw [sum_ite_mem _ T b,univ_inter]
    exact (sum_image ht).trans (sum_congr rfl hlev)
  have hb : (capacity d univ).factorization p = ∑ s, b s := by
    rw [capacity,val_prod (fun i _ => weight_ne hd i)]
    simp [b]
  have h : ∀ s, a s ≤ b s := fun s => by unfold a; split <;> simp
  obtain ⟨f,hf,he⟩ := choose_integers univ a b h _ (ha.le.trans hm)
    ((mono_val hl (capacity_ne hd _) hu p).trans hb.le)
  refine ⟨f,fun s => (hf s).2,?_,he⟩
  intro i
  have hs : level d p ((d i).factorization p) ∈ T := mem_image_of_mem _
    (mem_image_of_mem (fun i => (d i).factorization p) (mem_univ i))
  have ha' := hf (level d p ((d i).factorization p))
  rw [show a (level d p ((d i).factorization p)) = b _ from ite_eq_left hs] at ha'
  exact (le_antisymm ha'.2 ha'.1).trans (at_level hd p i)

theorem cyclic_numbers (hd : ∀ i, d i ≠ 0) (hu : l ∣ capacity d univ)
    (hm : ∀ p, floorVal d p ≤ l.factorization p) :
    ∃ m : Finset ι → ℕ, (∀ s, m s ∣ weight d s) ∧
      (∀ i, (branch bits univ i true).lcm m = d i) ∧ ∏ s, m s = l := by
  have hl : l ≠ 0 := ne_zero_of_dvd_ne_zero (capacity_ne hd _) hu
  choose f hf he hsum using fun p => allocate hd hl hu p (hm p)
  choose m hmd hn hv using fun s =>
    bounded_exponents (weight_ne hd s) (fun p => f p s) (fun p => hf p s)
  refine ⟨m,hmd,?_,?_⟩
  · intro i
    have h (s : Finset ι) (hs : s ∈ branch bits univ i true) : m s ∣ d i := by
      have hi : i ∈ s := by simpa [branch,bits] using hs
      refine (hmd s).trans ?_
      rw [weight,ite_eq_left (show s.Nonempty from ⟨_,hi⟩)]
      exact gcd_dvd hi
    apply Nat.dvd_antisymm (Finset.lcm_dvd h)
    have hz : (branch bits univ i true).lcm m ≠ 0 :=
      lcm_ne_zero_iff.mpr fun s _ => hn s
    apply (Nat.factorization_le_iff_dvd (hd i) hz).mp
    intro p
    let T := level d p ((d i).factorization p)
    have ht : T ∈ branch bits univ i true := by simp [branch,bits,T,level]
    have e := mono_val (hn T) hz (Finset.dvd_lcm ht) p
    rw [hv,show f p T = (d i).factorization p from he p i] at e
    exact e
  · apply Nat.factorization_inj (prod_ne_zero_iff.mpr fun x _ => hn x) hl
    ext p
    rw [val_prod (fun s _ => hn s)]
    simpa only [hv] using hsum p

/-- Exact defect spectrum for a fixed finite cyclic group.
The lower restriction counts distinct valuations only once. -/
theorem cyclic_spectrum (hd : ∀ i, d i ≠ 0) :
    (∃ A : Finset ι → AddSubgroup G, (∀ i, test A bits univ i = d i) ∧ loss A univ = l) ↔
    univ.lcm d ∣ Nat.card G ∧ l ∣ capacity d univ ∧
      ∀ p, floorVal d p ≤ l.factorization p := by
  constructor
  · rintro ⟨A,he,rfl⟩
    have hs : separates (bits (ι := ι)) univ univ := by
      intro x _ y _ h
      ext i
      simpa [bits] using h i (mem_univ _)
    rw [← funext he]
    exact ⟨Finset.lcm_dvd fun i _ => AddSubgroup.index_dvd_card _,
      (bounds A bits hs).2,lower A⟩
  · rintro ⟨hn,hu,hm⟩
    obtain ⟨m,hmd,he,hl⟩ := cyclic_numbers hd hu hm
    have hdv (s : Finset ι) : m s ∣ Nat.card G := by
      apply (hmd s).trans
      by_cases hs : s.Nonempty
      · obtain ⟨i,hi⟩ := hs
        rw [weight,ite_eq_left (show s.Nonempty from ⟨_,hi⟩)]
        exact (gcd_dvd hi).trans ((dvd_lcm (mem_univ i)).trans hn)
      · simp [weight,hs]
    choose B hB using fun s => subgroup_of_index (hdv s)
    let A := fun s => if s = ∅ then (⊥ : AddSubgroup G) else B s
    have ha : A ∅ = ⊥ := ite_eq_left rfl
    refine ⟨A,?_,?_⟩
    · intro i
      rw [distinguished A ha,meet_index,← he]
      refine Finset.lcm_congr rfl fun s hs => ?_
      have hi : i ∈ s := by simpa [branch,bits] using hs
      have hne : s ≠ ∅ := nonempty_iff_ne_empty.mp ⟨_,hi⟩
      simpa [A,hne] using hB s
    · have hm0 : m ∅ = 1 := Nat.eq_one_of_dvd_one (by simpa [weight] using hmd ∅)
      rw [distinguished_loss A ha,← hl,← prod_erase_mul univ m (mem_univ ∅),hm0,mul_one]
      refine prod_congr rfl fun s hs => ?_
      simpa [A,(mem_erase.mp hs).1] using hB s

end CutDefect

theorem Conjectures.PaperProblems.BinaryCongruenceSpectrum : (by
  classical
  exact ∀ (I : Type) [Fintype I] [DecidableEq I] (d : I → ℕ) (n l : ℕ),
    (∀ i, d i ≠ 0) → n ≠ 0 → l ≠ 0 →
    let L := Finset.univ.lcm d
    let U := ∏ S ∈ (Finset.univ : Finset I).powerset, if S.Nonempty then S.gcd d else 1
    let occurs (G : Type) [AddCommGroup G] :=
      ∃ P : Finset I → AddSubgroup G,
        let W := (Finset.univ : Finset (Finset I))
        let H (i : I) (b : Bool) := (W.filter fun w => decide (i ∈ w) = b).inf P
        (∀ i, (H i false ⊔ H i true).index = d i) ∧
          (∏ w ∈ W, (P w).index) / (W.inf P).index = l
    ((∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G), Nat.card G = n ∧ occurs G) ↔
      L ∣ n ∧ L ∣ l ∧ l ∣ U) ∧
    (∀ (G : Type) [AddCommGroup G] [Finite G] [IsAddCyclic G], Nat.card G = n →
      (occurs G ↔ L ∣ n ∧ l ∣ U ∧
        ∀ p, (∑ a ∈ Finset.univ.image (fun i => (d i).factorization p), a) ≤ l.factorization p))) := by
  intro I _ _ d n l hd hn _
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨G, g, f, hc, P, tests, loss⟩
      exact (CutDefect.spectrum (l := l) hd hn).mp ⟨G, g, f, P, hc, tests, loss⟩
    · intro bounds
      obtain ⟨G, g, f, P, hc, tests, loss⟩ :=
        (CutDefect.spectrum (l := l) hd hn).mpr bounds
      exact ⟨G, g, f, hc, P, tests, loss⟩
  · intro G _ _ _ h
    subst n
    exact CutDefect.cyclic_spectrum (G := G) (l := l) hd
