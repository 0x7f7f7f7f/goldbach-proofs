import Conjectures.Cuts.Refutea5fbcd18baef3e2fd05cc4ff.Block02

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Obinna Okechukwu, Universality of double-critical graphs,
   https://github.com/obinnaokechukwu/math-results
   25bef282fb194241d77b24c1fa26aa758fcf7e1e,
   results/double-critical-conjecture, Apache-2.0.
   Changes include regrouping, library compatibility, proof adjustments
   and the bridge to the chromatic splitting statement. -/

-- DoubleCritical.CycleBoundary
section
open scoped BigOperators

namespace DoubleCritical.CycleBoundary

def Enter {d : ℕ} (b : Fin d → Bool) (i : Fin d) : Prop :=
  b i = false ∧ b (finRotate d i) = true

def Leave {d : ℕ} (b : Fin d → Bool) (i : Fin d) : Prop :=
  b i = true ∧ b (finRotate d i) = false

instance {d : ℕ} (b : Fin d → Bool) (i : Fin d) : Decidable (Enter b i) :=
  inferInstanceAs (Decidable (b i = false ∧ b (finRotate d i) = true))
instance {d : ℕ} (b : Fin d → Bool) (i : Fin d) : Decidable (Leave b i) :=
  inferInstanceAs (Decidable (b i = true ∧ b (finRotate d i) = false))

theorem constant_of_shift {d : ℕ} [NeZero d] (b : Fin d → Bool)
    (h : ∀ i, b (finRotate d i) = b i) : ∀ i, b i = b 0 := by
  intro i
  have he : ∀ k : ℕ, b ((finRotate d)^[k] 0) = b 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', h, ih]
  have hi : (finRotate d)^[i.val] 0 = i := by
    rw [← finCycle_eq_finRotate_iterate (k := i)]
    simp [finCycle]
  simpa [hi] using he i.val

theorem exists_enter_or_leave {d : ℕ} [NeZero d] (b : Fin d → Bool)
    (h0 : ∃ i, b i = false) (h1 : ∃ i, b i = true) :
    ∃ i, Enter b i ∨ Leave b i := by
  by_contra hn
  have h : ∀ i, b (finRotate d i) = b i := by
    intro i
    by_cases he : b i = false
    · have hb : b (finRotate d i) = false := by
        cases hi : b (finRotate d i)
        · rfl
        · exact (hn ⟨i, Or.inl ⟨he, hi⟩⟩).elim
      exact hb.trans he.symm
    · have ht : b i = true := by cases hi : b i <;> simp_all
      have hb : b (finRotate d i) = true := by
        cases hi : b (finRotate d i)
        · exact (hn ⟨i, Or.inr ⟨ht, hi⟩⟩).elim
        · rfl
      exact hb.trans ht.symm
  obtain ⟨i, hi⟩ := h0
  obtain ⟨j, hj⟩ := h1
  have he := (constant_of_shift b h i).trans (constant_of_shift b h j).symm
  rw [hi,hj] at he
  contradiction

theorem enter_card_eq_leave_card {d : ℕ} (b : Fin d → Bool) :
    (Finset.univ.filter (Enter b)).card = (Finset.univ.filter (Leave b)).card := by
  classical
  let f : Fin d → ℤ := fun i => if b i = true then 1 else 0
  have hd (i : Fin d) : f (finRotate d i) - f i =
      (if Enter b i then 1 else 0) - (if Leave b i then 1 else 0) := by
    cases h1 : b i <;> cases h2 : b (finRotate d i) <;>
      simp only [f, Enter, Leave, h1, h2] <;> decide
  have hs := congrArg (fun g : Fin d → ℤ => ∑ i, g i) (funext hd)
  simp only [Finset.sum_sub_distrib] at hs
  have hp : (∑ i, f (finRotate d i)) = ∑ i, f i := Equiv.sum_comp (finRotate d) f
  rw [hp, sub_self, Finset.sum_boole, Finset.sum_boole] at hs
  exact_mod_cast (sub_eq_zero.mp hs.symm)

theorem exists_two_boundary_edges {d : ℕ} [NeZero d] (b : Fin d → Bool)
    (h0 : ∃ i, b i = false) (h1 : ∃ i, b i = true) :
    ∃ i j, i ≠ j ∧ Enter b i ∧ Leave b j := by
  classical
  obtain ⟨i, hi | hi⟩ := exists_enter_or_leave b h0 h1
  · have hu : (Finset.univ.filter (Enter b)).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hv : (Finset.univ.filter (Leave b)).Nonempty := by
      rw [← Finset.card_pos, ← enter_card_eq_leave_card b]
      exact Finset.card_pos.mpr hu
    obtain ⟨j, hj⟩ := hv
    have hj' := (Finset.mem_filter.mp hj).2
    refine ⟨i,j,?_,hi,hj'⟩
    rintro rfl
    exact Bool.false_ne_true (hi.1.symm.trans hj'.1)
  · have hv : (Finset.univ.filter (Leave b)).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hu : (Finset.univ.filter (Enter b)).Nonempty := by
      rw [← Finset.card_pos, enter_card_eq_leave_card b]
      exact Finset.card_pos.mpr hv
    obtain ⟨j, hj⟩ := hu
    have hj' := (Finset.mem_filter.mp hj).2
    refine ⟨j,i,?_,hj',hi⟩
    rintro rfl
    exact Bool.false_ne_true (hj'.1.symm.trans hi.1)

end DoubleCritical.CycleBoundary
end

-- DoubleCritical.SpecialForms
section
namespace DoubleCritical.SpecialForms

universe u
variable {E : Type u} [Field E]
abbrev Form (d : ℕ) := Fin d ⊕ (Fin d ⊕ Unit)

def support {d : ℕ} : Form d → Finset (Fin d)
  | Sum.inl i => {i}
  | Sum.inr (Sum.inl i) => {i,finRotate d i}
  | Sum.inr (Sum.inr _) => Finset.univ

def coefficient {d : ℕ} (f : Form d) : Fin d → E :=
  fun i => if i∈support f then 1 else 0

def value {d : ℕ} (f : Form d) (x : LinearLevels.Word d E) : E :=
  LinearLevels.eval (coefficient f) x

omit [Field E] in
theorem form_count (d : ℕ) : Fintype.card (Form d)=2*d+1 := by
  simp [Form,Fintype.card_sum,two_mul,add_assoc]

omit [Field E] in
theorem rotate_ne_self {d : ℕ} (hd : 2≤d) (i : Fin d) : finRotate d i≠i := by
  let _ : NeZero d := ⟨by omega⟩
  intro he
  rw [finRotate_apply] at he
  have h : i+1=i+0 := by simpa using he
  have hz : (1:Fin d)=0 := add_left_cancel h
  have hv := congrArg Fin.val hz
  have h1 : (1:Fin d).val=1 := by
    rw [Fin.val_one' d,Nat.mod_eq_of_lt (show 1<d by omega)]
  exact Nat.one_ne_zero (h1.symm.trans (hv.trans (Fin.val_zero d)))

omit [Field E] in
theorem rotate_twice_ne_self {d : ℕ} (hd : 3≤d) (i : Fin d) :
    finRotate d (finRotate d i)≠i := by
  let _ : NeZero d := ⟨by omega⟩
  intro he
  simp only [finRotate_apply,add_assoc] at he
  have h : i+(1+1)=i+0 := by simpa using he
  have hz : ((1:Fin d)+1)=0 := add_left_cancel h
  have hv := congrArg Fin.val hz
  have h1 : (1:Fin d).val=1 := by
    rw [Fin.val_one' d,Nat.mod_eq_of_lt (show 1<d by omega)]
  have h2 : ((1:Fin d)+1).val=2 := by
    simp only [Fin.val_add,h1,Nat.mod_eq_of_lt (show 1+1<d by omega)]
  have he2 : 2=0 := h2.symm.trans (hv.trans (Fin.val_zero d))
  omega

omit [Field E] in
theorem adjacent_pair_injective {d : ℕ} (hd : 4≤d) :
    Function.Injective (fun i : Fin d => ({i,finRotate d i}:Finset (Fin d))) := by
  intro i j he
  change ({i,finRotate d i}:Finset (Fin d)) = {j,finRotate d j} at he
  by_contra hne
  have hi : i ∈ ({j,finRotate d j}:Finset (Fin d)) := by rw [← he]; simp
  have hj : j ∈ ({i,finRotate d i}:Finset (Fin d)) := by rw [he]; simp
  have hij : i=finRotate d j := Finset.mem_singleton.mp ((Finset.mem_insert.mp hi).resolve_left hne)
  have hji : j=finRotate d i := Finset.mem_singleton.mp ((Finset.mem_insert.mp hj).resolve_left (fun h => hne h.symm))
  exact rotate_twice_ne_self (by omega) i (by rw [← hji,← hij])

omit [Field E] in
theorem support_nonempty {d : ℕ} (hd : 4≤d) (f : Form d) : (support f).Nonempty := by
  cases f with
  | inl i => exact ⟨i,by simp [support]⟩
  | inr f =>
    cases f with
    | inl i => exact ⟨i,by simp [support]⟩
    | inr _ => exact ⟨⟨0,by omega⟩,Finset.mem_univ _⟩

omit [Field E] in
theorem support_injective {d : ℕ} (hd : 4≤d) :
    Function.Injective (support (d:=d)) := by
  intro f g he
  rcases f with i | f <;> rcases g with j | g
  · exact congrArg Sum.inl (Finset.singleton_inj.mp he)
  · cases g with
    | inl j =>
      have hc := congrArg Finset.card he
      change ({i}:Finset (Fin d)).card = ({j,finRotate d j}:Finset (Fin d)).card at hc
      have hp : ({j,finRotate d j}:Finset (Fin d)).card = 2 :=
        Finset.card_pair (fun h => rotate_ne_self (by omega) j h.symm)
      have hc' : 1=2 := (Finset.card_singleton i).symm.trans (hc.trans hp)
      omega
    | inr _ =>
      have hc := congrArg Finset.card he
      have hc' : 1=d := by simpa [support] using hc
      omega
  · cases f with
    | inl i =>
      have hc := congrArg Finset.card he
      change ({i,finRotate d i}:Finset (Fin d)).card = ({j}:Finset (Fin d)).card at hc
      have hp : ({i,finRotate d i}:Finset (Fin d)).card = 2 :=
        Finset.card_pair (fun h => rotate_ne_self (by omega) i h.symm)
      have hc' : 2=1 := hp.symm.trans (hc.trans (Finset.card_singleton j))
      omega
    | inr _ =>
      have hc := congrArg Finset.card he
      have hc' : d=1 := by simpa [support] using hc
      omega
  · rcases f with i | i <;> rcases g with j | j
    · exact congrArg Sum.inr (congrArg Sum.inl (adjacent_pair_injective hd he))
    · have hc := congrArg Finset.card he
      change ({i,finRotate d i}:Finset (Fin d)).card = (Finset.univ : Finset (Fin d)).card at hc
      have hp : ({i,finRotate d i}:Finset (Fin d)).card = 2 :=
        Finset.card_pair (fun h => rotate_ne_self (by omega) i h.symm)
      have hu : (Finset.univ : Finset (Fin d)).card=d := by rw [Finset.card_univ,Fintype.card_fin]
      have hc' : 2=d := hp.symm.trans (hc.trans hu)
      omega
    · have hc := congrArg Finset.card he
      change (Finset.univ : Finset (Fin d)).card = ({j,finRotate d j}:Finset (Fin d)).card at hc
      have hp : ({j,finRotate d j}:Finset (Fin d)).card = 2 :=
        Finset.card_pair (fun h => rotate_ne_self (by omega) j h.symm)
      have hu : (Finset.univ : Finset (Fin d)).card=d := by rw [Finset.card_univ,Fintype.card_fin]
      have hc' : d=2 := hu.symm.trans (hc.trans hp)
      omega
    · cases i; cases j; rfl

theorem exists_unit_pivot {d : ℕ} (hd : 4≤d) (f : Form d) :
    ∃ i, coefficient (E:=E) f i=1 := by
  obtain ⟨i,hi⟩ := support_nonempty hd f
  exact ⟨i,by simp [coefficient,hi]⟩

theorem exists_triangular_pivots {d : ℕ} (hd : 4≤d) {f g : Form d} (hfg : f≠g) :
    (∃ i j, i≠j ∧ coefficient (E:=E) f i=1 ∧ coefficient (E:=E) g i=0 ∧ coefficient (E:=E) g j=1) ∨
    (∃ i j, i≠j ∧ coefficient (E:=E) g i=1 ∧ coefficient (E:=E) f i=0 ∧ coefficient (E:=E) f j=1) := by
  classical
  have hne : support f≠support g := fun he => hfg (support_injective hd he)
  by_cases hsub : support f⊆support g
  · right
    have hns : ¬support g⊆support f := fun he => hne (Finset.Subset.antisymm hsub he)
    obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp hns
    obtain ⟨j,hj⟩ := support_nonempty hd f
    exact ⟨i,j,fun he => hni (he.symm ▸ hj),by simp [coefficient,hi],by simp [coefficient,hni],by simp [coefficient,hj]⟩
  · left
    obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp hsub
    obtain ⟨j,hj⟩ := support_nonempty hd g
    exact ⟨i,j,fun he => hni (he.symm ▸ hj),by simp [coefficient,hi],by simp [coefficient,hni],by simp [coefficient,hj]⟩

theorem level_size {d : ℕ} [Fintype E] [DecidableEq E] (hd : 4≤d) (f : Form d) (a : E) :
    Fintype.card {x : LinearLevels.Word d E // value f x=a}=Fintype.card E^(d-1) := by
  obtain ⟨i,hi⟩ := exists_unit_pivot (E:=E) hd f
  exact LinearLevels.level_card (coefficient f) i hi a

theorem level_intersection_le {d : ℕ} [Fintype E] [DecidableEq E] (hd : 4≤d)
    {f g : Form d} (hfg : f≠g) (a b : E) :
    Fintype.card {x : LinearLevels.Word d E // value f x=a ∧ value g x=b}≤Fintype.card E^(d-2) := by
  rcases exists_triangular_pivots (E:=E) hd hfg with h | h
  · obtain ⟨i,j,hij,hfi,hgi,hgj⟩ := h
    exact LinearLevels.two_level_card_le (coefficient f) (coefficient g) hij hfi hgi hgj a b
  · obtain ⟨i,j,hij,hgi,hfi,hfj⟩ := h
    let e : {x : LinearLevels.Word d E // value f x=a ∧ value g x=b} ≃
        {x : LinearLevels.Word d E // value g x=b ∧ value f x=a} := {
      toFun := fun x => ⟨x.val,x.property.symm⟩
      invFun := fun x => ⟨x.val,x.property.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    exact LinearLevels.two_level_card_le (coefficient g) (coefficient f) hij hgi hfi hfj b a

end DoubleCritical.SpecialForms
end

-- DoubleCritical.FourFormSeparation
section
open scoped BigOperators
namespace DoubleCritical.SpecialForms

universe u
variable {E : Type u} [Field E] [DecidableEq E]

omit [DecidableEq E] in
theorem value_support_sum {d : ℕ} (f : Form d) (x : LinearLevels.Word d E) :
    value f x = ∑ i∈support f, x i := by
  unfold value LinearLevels.eval coefficient
  calc
    _ = ∑ i, if i∈support f then x i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈support f <;> simp [hi]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp

omit [DecidableEq E] in
theorem value_coordinate {d : ℕ} (i : Fin d) (x : LinearLevels.Word d E) :
    value (Sum.inl i) x=x i := by
  rw [value_support_sum];simp [support]

omit [DecidableEq E] in
theorem value_adjacent {d : ℕ} (hd : 4≤d) (i : Fin d) (x : LinearLevels.Word d E) :
    value (Sum.inr (Sum.inl i)) x=x i+x (finRotate d i) := by
  rw [value_support_sum]
  change (∑ j∈({i,finRotate d i}:Finset (Fin d)), x j)=x i+x (finRotate d i)
  exact Finset.sum_pair (f:=x) (fun h => rotate_ne_self (by omega) i h.symm)

omit [DecidableEq E] in
theorem value_total {d : ℕ} (x : LinearLevels.Word d E) :
    value (Sum.inr (Sum.inr ())) x=∑ i,x i := by
  exact value_support_sum (Sum.inr (Sum.inr ())) x

def differenceSupport {d : ℕ} (x y : LinearLevels.Word d E) : Finset (Fin d) :=
  Finset.univ.filter (fun i => x i≠y i)

noncomputable def distinguishingForms {d : ℕ} (x y : LinearLevels.Word d E) : Finset (Form d) :=
  Finset.univ.filter (fun f => value f x≠value f y)

theorem coordinate_image_subset {d : ℕ} (x y : LinearLevels.Word d E) :
    (differenceSupport x y).image Sum.inl ⊆ distinguishingForms x y := by
  intro f hf
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [value_coordinate] using (Finset.mem_filter.mp hi).2⟩

omit [DecidableEq E] in
theorem boundary_different {d : ℕ} (hd : 4≤d) (x y : LinearLevels.Word d E) (i : Fin d)
    (h : (x i=y i ∧ x (finRotate d i)≠y (finRotate d i)) ∨
      (x i≠y i ∧ x (finRotate d i)=y (finRotate d i))) :
    value (Sum.inr (Sum.inl i)) x≠value (Sum.inr (Sum.inl i)) y := by
  rw [value_adjacent hd,value_adjacent hd]
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · intro he
    rw [h1] at he
    exact h2 (add_left_cancel he)
  · intro he
    rw [h2] at he
    exact h1 (add_right_cancel he)

theorem total_different_singleton {d : ℕ} (x y : LinearLevels.Word d E) (i : Fin d)
    (h : differenceSupport x y={i}) : value (Sum.inr (Sum.inr ())) x≠value (Sum.inr (Sum.inr ())) y := by
  have hmem : i∈differenceSupport x y := by
    rw [h]
    exact Finset.mem_singleton_self i
  have hi : x i≠y i := (Finset.mem_filter.mp hmem).2
  intro he
  rw [value_total,value_total] at he
  have hz : (∑ j, (x j-y j))=0 := by rw [Finset.sum_sub_distrib,he,sub_self]
  have hsingle : (∑ j, (x j-y j))=x i-y i := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      have hnot : j∉differenceSupport x y := by
        rw [h]
        intro hj
        exact hji (Finset.mem_singleton.mp hj)
      have hEq : x j=y j := by
        by_contra hn
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      rw [hEq,sub_self]
    · simp
  exact hi (sub_eq_zero.mp (hsingle.symm.trans hz))

theorem four_forms {d : ℕ} (hd : 4≤d) (x y : LinearLevels.Word d E) (hne : x≠y) :
    4≤(distinguishingForms x y).card := by
  classical
  let _ : NeZero d := ⟨by omega⟩
  let S := differenceSupport x y
  let F := distinguishingForms x y
  let C : Finset (Form d) := S.image Sum.inl
  have hC : C.card = S.card := Finset.card_image_of_injective _ (fun _ _ he => Sum.inl.inj he)
  have hCF : C⊆F := coordinate_image_subset x y
  have hs : S.Nonempty := by
    by_contra hn
    apply hne
    funext i
    by_contra hi
    exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  by_cases hlarge : 4≤S.card
  · exact hlarge.trans (hC ▸ Finset.card_le_card hCF)
  · have hproper : S.card<d := by omega
    have h0 : ∃ i, x i=y i := by
      by_contra hn
      have hU : S=Finset.univ := by
        ext i
        constructor
        · intro _
          exact Finset.mem_univ i
        · intro hi
          exact Finset.mem_filter.mpr ⟨hi,fun he => hn ⟨i,he⟩⟩
      rw [hU,Finset.card_univ,Fintype.card_fin] at hproper
      omega
    obtain ⟨i,hi⟩ := hs
    have h1 : ∃ i, x i≠y i := ⟨i,(Finset.mem_filter.mp hi).2⟩
    let b : Fin d → Bool := fun i => decide (x i≠y i)
    have hb0 : ∃ i, b i=false := by obtain ⟨i,hi⟩ := h0; exact ⟨i,by simp [b,hi]⟩
    have hb1 : ∃ i, b i=true := by obtain ⟨i,hi⟩ := h1; exact ⟨i,by simp [b,hi]⟩
    obtain ⟨a,c,hac,ha,hc⟩ := CycleBoundary.exists_two_boundary_edges b hb0 hb1
    have ha' : value (Sum.inr (Sum.inl a)) x≠value (Sum.inr (Sum.inl a)) y :=
      boundary_different hd x y a (Or.inl ⟨by simpa [b] using ha.1,by simpa [b] using ha.2⟩)
    have hc' : value (Sum.inr (Sum.inl c)) x≠value (Sum.inr (Sum.inl c)) y :=
      boundary_different hd x y c (Or.inr ⟨by simpa [b] using hc.1,by simpa [b] using hc.2⟩)
    let A : Finset (Form d) := {Sum.inr (Sum.inl a),Sum.inr (Sum.inl c)}
    have hA : A.card=2 := Finset.card_pair (fun he => hac (Sum.inl.inj (Sum.inr.inj he)))
    have hAF : A⊆F := by
      intro f hf
      rcases Finset.mem_insert.mp hf with he | he
      · subst f
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha'⟩
      · have he' := Finset.mem_singleton.mp he
        subst f
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc'⟩
    have hdisj : Disjoint C A := by
      apply Finset.disjoint_left.mpr
      intro f hf hfa
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
      simp [A] at hfa
    have hsub : C∪A⊆F := Finset.union_subset hCF hAF
    have hcU : (C∪A).card=S.card+2 := by rw [Finset.card_union_of_disjoint hdisj,hC,hA]
    by_cases hs2 : 2≤S.card
    · change 4≤F.card
      calc
        4≤S.card+2 := by omega
        _ = (C∪A).card := hcU.symm
        _ ≤ F.card := Finset.card_le_card hsub
    · have hs1 : S.card=1 := by
        have hp : 0<S.card := Finset.card_pos.mpr ⟨i,hi⟩
        omega
      obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hs1
      let t : Form d := Sum.inr (Sum.inr ())
      have ht : t∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,total_different_singleton x y j hj⟩
      have hn : t∉C∪A := by
        intro he
        rcases Finset.mem_union.mp he with he | he
        · obtain ⟨l,_,hl⟩ := Finset.mem_image.mp he
          change (Sum.inl l : Form d) = Sum.inr (Sum.inr ()) at hl
          cases hl
        · simp [A,t] at he
      have hi : insert t (C∪A)⊆F := Finset.insert_subset_iff.mpr ⟨ht,hsub⟩
      have hcard := Finset.card_le_card hi
      rw [Finset.card_insert_of_notMem hn,hcU,hs1] at hcard
      exact hcard

end DoubleCritical.SpecialForms
end

-- DoubleCritical.TraceReservation
section
namespace DoubleCritical.SpecialForms

universe u v w
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {K : Type v} [Fintype K] [DecidableEq K]
variable {E : Type w} [Fintype E] [DecidableEq E]
variable {d : ℕ}

abbrev Level (d : ℕ) (E : Type w) := Form d × E
abbrev Reservations (M : Finset V) (K : Type v) (d : ℕ) :=
  ((M × Fin 2) ⊕ K) ↪ Form d

omit [Fintype V] [DecidableEq V] [DecidableEq K] [Fintype E] [DecidableEq E] in
theorem reservation_exists (M : Finset V)
    (hroom : 2*M.card+Fintype.card K≤2*d+1) :
    Nonempty (Reservations M K d) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,form_count]
  omega

variable {M : Finset V} (r : Reservations M K d) (face : K → Finset V) (a₀ : E)

noncomputable def reservationTrace (L : Level d E) : Finset V := by
  classical
  exact Finset.univ.filter (fun z =>
    (∃ (x : M) (i : Fin 2), x.val=z ∧ r (Sum.inl (x,i))=L.1) ∨
    (∃ k : K, r (Sum.inr k)=L.1 ∧ L.2=a₀ ∧ z∈face k))

omit [DecidableEq K] [Fintype E] in
theorem mem_reservationTrace (L : Level d E) (z : V) :
    z∈reservationTrace r face a₀ L ↔
      (∃ (x : M) (i : Fin 2), x.val=z ∧ r (Sum.inl (x,i))=L.1) ∨
      (∃ k : K, r (Sum.inr k)=L.1 ∧ L.2=a₀ ∧ z∈face k) := by
  classical
  simp [reservationTrace]

omit [DecidableEq K] [Fintype E] in
theorem reservation_mark (x : M) (i : Fin 2) (a : E) :
    reservationTrace r face a₀ (r (Sum.inl (x,i)),a)={x.val} := by
  ext z
  rw [mem_reservationTrace,Finset.mem_singleton]
  constructor
  · rintro (⟨y,j,hy,he⟩ | ⟨k,he,_,_⟩)
    · have h := Sum.inl.inj (r.injective he)
      exact hy.symm.trans (congrArg (fun t : M × Fin 2 => t.1.val) h)
    · cases r.injective he
  · intro hz
    exact Or.inl ⟨x,i,hz.symm,rfl⟩

omit [DecidableEq K] [Fintype E] in
theorem reservation_face (k : K) :
    reservationTrace r face a₀ (r (Sum.inr k),a₀)=face k := by
  ext z
  rw [mem_reservationTrace]
  constructor
  · rintro (⟨x,i,_,he⟩ | ⟨j,he,_,hz⟩)
    · cases r.injective he
    · have hj := Sum.inr.inj (r.injective he)
      exact hj ▸ hz
  · intro hz; exact Or.inr ⟨k,rfl,rfl,hz⟩

omit [DecidableEq K] [Fintype E] in
theorem reservation_trace_subset (hface : ∀ k,face k⊆M) (L : Level d E) :
    reservationTrace r face a₀ L⊆M := by
  intro z hz
  rcases (mem_reservationTrace r face a₀ L z).mp hz with ⟨x,i,he,_⟩ | ⟨k,_,_,hk⟩
  · exact he ▸ x.property
  · exact hface k hk

omit [DecidableEq K] [Fintype E] in
theorem reservation_trace_classification (L : Level d E) :
    reservationTrace r face a₀ L=∅ ∨
      (∃ x : M,reservationTrace r face a₀ L={x.val}) ∨
      ∃ k : K,reservationTrace r face a₀ L=face k := by
  classical
  by_cases h : ∃ (x : M) (i : Fin 2),r (Sum.inl (x,i))=L.1
  · obtain ⟨x,i,he⟩ := h
    right; left
    have hL : (r (Sum.inl (x,i)),L.2)=L := Prod.ext he rfl
    exact ⟨x,hL ▸ reservation_mark r face a₀ x i L.2⟩
  · by_cases hk : ∃ k : K,r (Sum.inr k)=L.1 ∧ L.2=a₀
    · obtain ⟨k,he,ha⟩ := hk
      right; right
      have hL : (r (Sum.inr k),a₀)=L := Prod.ext he ha.symm
      exact ⟨k,hL ▸ reservation_face r face a₀ k⟩
    · left
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      rcases (mem_reservationTrace r face a₀ L z).mp hz with ⟨x,i,_,he⟩ | ⟨k,he,ha,_⟩
      · exact h ⟨x,i,he⟩
      · exact hk ⟨k,he,ha⟩

noncomputable def markLevels (x : M) : Finset (Level d E) := by
  classical
  exact Finset.univ.image (fun z : Fin 2 × E => (r (Sum.inl (x,z.1)),z.2))

omit [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] in
theorem markLevels_card (x : M) :
    (markLevels (E:=E) r x).card=2*Fintype.card E := by
  classical
  unfold markLevels
  rw [Finset.card_image_of_injective _ (fun z t he => by
    apply Prod.ext
    · exact congrArg Prod.snd (Sum.inl.inj (r.injective (congrArg Prod.fst he)))
    · exact congrArg (fun p : Level d E => p.2) he),Finset.card_univ,Fintype.card_prod,Fintype.card_fin]

omit [DecidableEq K] in
theorem markLevels_trace (x : M) {L : Level d E} (hL : L∈markLevels (E:=E) r x) :
    reservationTrace r face a₀ L={x.val} := by
  obtain ⟨⟨i,a⟩,_,rfl⟩ := Finset.mem_image.mp hL
  exact reservation_mark r face a₀ x i a

omit [DecidableEq K] in
theorem mark_trace_count (x : M) :
    (Finset.univ.filter (fun L : Level d E => x.val∈reservationTrace r face a₀ L)).card
      ≤2*Fintype.card E+Fintype.card K := by
  classical
  let U := markLevels (E:=E) r x
  let W : Finset (Level d E) := Finset.univ.image (fun k : K => (r (Sum.inr k),a₀))
  have hs : Finset.univ.filter (fun L : Level d E => x.val∈reservationTrace r face a₀ L) ⊆ U∪W := by
    intro L hL
    rcases (mem_reservationTrace r face a₀ L x.val).mp (Finset.mem_filter.mp hL).2 with ⟨y,i,hy,he⟩ | ⟨k,he,ha,_⟩
    · have hxy : y=x := Subtype.ext hy
      subst y
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,L.2),Finset.mem_univ _,Prod.ext he rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,Prod.ext he ha.symm⟩)
  have hu : U.card=2*Fintype.card E := markLevels_card r x
  have hw : W.card≤Fintype.card K := by
    simpa only [W,Finset.card_univ] using (Finset.card_image_le (s:=Finset.univ) (f:=fun k : K => (r (Sum.inr k),a₀)))
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le U W).trans (by omega))

end DoubleCritical.SpecialForms
end

-- DoubleCritical.MarkedLevelAdjustment
section
namespace DoubleCritical.MarkedAdjustment

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

structure Adjusted (S M T U : Finset V) (p h : ℕ) where
  level : Finset V
  changed : Finset V
  size : level.card=p
  trace : level ∩ M=T
  changedBound : changed.card≤h
  changedUnmarked : Disjoint changed M
  fresh : Disjoint changed U
  untouched : ∀ x, x∉M → x∉changed → (x∈level ↔ x∈S)

theorem restore_one (S M T U : Finset V) (p h : ℕ)
    (hS : S.card=p) (hT : T⊆M) (hM : M.card≤h)
    (hfresh : U.card+2*h≤p) (hroom : 2*p≤Fintype.card V) :
    Nonempty (Adjusted S M T U p h) := by
  classical
  let base := (S \ M) ∪ T
  have hd : Disjoint (S \ M) T := Finset.disjoint_left.mpr
    (fun _ hx ht => (Finset.mem_sdiff.mp hx).2 (hT ht))
  have hbase : base.card=(S \ M).card+T.card := Finset.card_union_of_disjoint hd
  have hcount := Finset.card_le_card_sdiff_add_card (s:=S) (t:=M)
  have hSm : (S \ M).card≤S.card := Finset.card_le_card Finset.sdiff_subset
  have hTm : T.card≤M.card := Finset.card_le_card hT
  have htrace (x : V) (hx : x∈M) : x∈base ↔ x∈T := by
    constructor
    · intro hb
      rcases Finset.mem_union.mp hb with h | h
      · exact ((Finset.mem_sdiff.mp h).2 hx).elim
      · exact h
    · exact Finset.mem_union_right _
  have hbaseOrd (x : V) (hx : x∉M) : x∈base ↔ x∈S := by
    constructor
    · intro hb
      rcases Finset.mem_union.mp hb with h | h
      · exact (Finset.mem_sdiff.mp h).1
      · exact (hx (hT h)).elim
    · intro h
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,hx⟩)
  by_cases hlarge : p≤base.card
  · let A := (S \ M) \ U
    have hA := Finset.card_le_card_sdiff_add_card (s:=S \ M) (t:=U)
    have hk : base.card-p≤A.card := by
      change base.card-p≤((S \ M) \ U).card
      omega
    obtain ⟨R,hRA,hR⟩ := Finset.exists_subset_card_eq hk
    have hRB : R⊆base := fun x hx => Finset.mem_union_left _ (Finset.mem_sdiff.mp (hRA hx)).1
    refine ⟨{
      level := base \ R,
      changed := R,
      size := ?_,
      trace := ?_,
      changedBound := ?_,
      changedUnmarked := ?_,
      fresh := ?_,
      untouched := ?_ }⟩
    · rw [Finset.card_sdiff_of_subset hRB,hR]
      omega
    · ext x
      constructor
      · intro hx
        exact (htrace x (Finset.mem_inter.mp hx).2).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1
      · intro ht
        have hm := hT ht
        refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨(htrace x hm).mpr ht,?_⟩,hm⟩
        intro hr
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRA hr)).1).2 hm
    · omega
    · exact Finset.disjoint_left.mpr (fun _ hr hm =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRA hr)).1).2 hm)
    · exact Finset.disjoint_left.mpr (fun _ hr hu => (Finset.mem_sdiff.mp (hRA hr)).2 hu)
    · intro x hx hR'
      simpa [Finset.mem_sdiff,hR'] using hbaseOrd x hx
  · let A := ((Finset.univ \ S) \ M) \ U
    have h₁ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at h₁
    have h₂ := Finset.card_le_card_sdiff_add_card (s:=Finset.univ \ S) (t:=M)
    have h₃ := Finset.card_le_card_sdiff_add_card (s:=(Finset.univ \ S) \ M) (t:=U)
    have hk : p-base.card≤A.card := by
      change p-base.card≤(((Finset.univ \ S) \ M) \ U).card
      omega
    obtain ⟨R,hRA,hR⟩ := Finset.exists_subset_card_eq hk
    have hRbase : Disjoint base R := by
      apply Finset.disjoint_left.mpr
      intro x hb hr
      have ha := hRA hr
      have hm := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).2
      have hs := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1).2
      exact hs ((hbaseOrd x hm).mp hb)
    refine ⟨{
      level := base ∪ R,
      changed := R,
      size := ?_,
      trace := ?_,
      changedBound := ?_,
      changedUnmarked := ?_,
      fresh := ?_,
      untouched := ?_ }⟩
    · rw [Finset.card_union_of_disjoint hRbase,hR]
      omega
    · ext x
      constructor
      · intro hx
        obtain ⟨hv,hm⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp hv with hv | hr
        · exact (htrace x hm).mp hv
        · exact ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRA hr)).1).2 hm).elim
      · intro ht
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((htrace x (hT ht)).mpr ht),hT ht⟩
    · omega
    · exact Finset.disjoint_left.mpr (fun _ hr hm =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRA hr)).1).2 hm)
    · exact Finset.disjoint_left.mpr (fun _ hr hu => (Finset.mem_sdiff.mp (hRA hr)).2 hu)
    · intro x hx hr
      simpa [Finset.mem_union,hr] using hbaseOrd x hx

end DoubleCritical.MarkedAdjustment
end

-- DoubleCritical.AdjustmentStability
section
namespace DoubleCritical.MarkedAdjustment

universe u v
variable {V : Type u} {P : Type v} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

structure FamilyData (M : Finset V) (p h : ℕ) where
  original : P → Finset V
  trace : P → Finset V
  adjusted : P → Finset V
  changed : P → Finset V
  size : ∀ i, (adjusted i).card=p
  markedTrace : ∀ i, adjusted i ∩ M=trace i
  changedBound : ∀ i, (changed i).card≤h
  untouched : ∀ i x, x∉M → x∉changed i → (x∈adjusted i ↔ x∈original i)
  pairwiseFresh : ∀ i j, i≠j → Disjoint (changed i) (changed j)

namespace FamilyData

variable {M : Finset V} {p h : ℕ} (F : FamilyData (P:=P) M p h)

omit [Fintype V] in
theorem changedIndices_card_le_one (x : V) :
    (Finset.univ.filter (fun i => x∈F.changed i)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hne
  exact Finset.disjoint_left.mp (F.pairwiseFresh i j hne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

noncomputable def separatingOriginal (x y : V) : Finset P := by
  classical
  exact Finset.univ.filter (fun i => x∈F.original i ∧ y∉F.original i)

noncomputable def separatingAdjusted (x y : V) : Finset P := by
  classical
  exact Finset.univ.filter (fun i => x∈F.adjusted i ∧ y∉F.adjusted i)

omit [Fintype V] in

theorem two_separators_after_adjustment {x y : V} (hx : x∉M) (hy : y∉M)
    (hfour : 4≤(F.separatingOriginal x y).card) :
    2≤(F.separatingAdjusted x y).card := by
  classical
  let U := Finset.univ.filter (fun i => x∈F.changed i)
  let W := Finset.univ.filter (fun i => y∈F.changed i)
  have hU : U.card≤1 := F.changedIndices_card_le_one x
  have hW : W.card≤1 := F.changedIndices_card_le_one y
  have hbad : (U∪W).card≤2 := (Finset.card_union_le U W).trans (by omega)
  have hsub : F.separatingOriginal x y \ (U∪W) ⊆ F.separatingAdjusted x y := by
    intro i hi
    have ho := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    have hn := (Finset.mem_sdiff.mp hi).2
    have hxi : x∉F.changed i := fun he =>
      hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    have hyi : y∉F.changed i := fun he =>
      hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (F.untouched i x hx hxi).mpr ho.1, fun he => ho.2 ((F.untouched i y hy hyi).mp he)⟩
  have hc := Finset.card_le_card_sdiff_add_card (s:=F.separatingOriginal x y) (t:=U∪W)
  have hs := Finset.card_le_card hsub
  omega

omit [Fintype V] [Fintype P] [DecidableEq P] in
theorem adjusted_intersection_subset (i j : P) :
    F.adjusted i ∩ F.adjusted j ⊆ ((F.original i ∩ F.original j) ∪ M) ∪ F.changed i ∪ F.changed j := by
  classical
  intro x hx
  by_cases hm : x∈M
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
  · by_cases hi : x∈F.changed i
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
    · by_cases hj : x∈F.changed j
      · exact Finset.mem_union_right _ hj
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨(F.untouched i x hm hi).mp (Finset.mem_inter.mp hx).1,
            (F.untouched j x hm hj).mp (Finset.mem_inter.mp hx).2⟩)))

omit [Fintype V] [Fintype P] [DecidableEq P] in
theorem adjusted_intersection_card_le (hM : M.card≤h) (i j : P) :
    (F.adjusted i ∩ F.adjusted j).card≤(F.original i ∩ F.original j).card+3*h := by
  have hsub := Finset.card_le_card (F.adjusted_intersection_subset i j)
  have h₁ := Finset.card_union_le (F.original i ∩ F.original j) M
  have h₂ := Finset.card_union_le ((F.original i ∩ F.original j)∪M) (F.changed i)
  have h₃ := Finset.card_union_le (((F.original i ∩ F.original j)∪M)∪F.changed i) (F.changed j)
  have hi := F.changedBound i
  have hj := F.changedBound j
  omega

end FamilyData

end DoubleCritical.MarkedAdjustment
end

-- DoubleCritical.MarkedSeparation
section
namespace DoubleCritical.MarkedAdjustment

universe u v
variable {V : Type u} {P : Type v} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
namespace FamilyData

variable {M : Finset V} {p h : ℕ} (F : FamilyData (P:=P) M p h)

omit [Fintype V] [Fintype P] [DecidableEq P] in
theorem mark_mem_adjusted_iff {x : V} (hx : x∈M) (i : P) :
    x∈F.adjusted i ↔ x∈F.trace i := by
  rw [← F.markedTrace i]
  simp [hx]

omit [Fintype V] in
theorem marked_to_unmarked_separators {x y : V} (hx : x∈M) (hy : y∉M)
    (R : Finset P) (hR : 4≤R.card)
    (hmark : ∀ i∈R,x∈F.trace i)
    (homit : ∀ i∈R,y∉F.original i) :
    3≤(F.separatingAdjusted x y).card := by
  classical
  let U := Finset.univ.filter (fun i => y∈F.changed i)
  have hc : U.card≤1 := F.changedIndices_card_le_one y
  have hsub : R \ U ⊆ F.separatingAdjusted x y := by
    intro i hi
    have hr := (Finset.mem_sdiff.mp hi).1
    have hu : y∉F.changed i := fun he =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(F.mark_mem_adjusted_iff hx i).mpr (hmark i hr),
      fun he => homit i hr ((F.untouched i y hy hu).mp he)⟩
  have hcard := Finset.card_le_card_sdiff_add_card (s:=R) (t:=U)
  have hs := Finset.card_le_card hsub
  omega

omit [Fintype V] in
theorem unmarked_to_marked_separators {x y : V} (hx : x∉M) (hy : y∈M)
    (a b : ℕ) (hlevels : a≤(Finset.univ.filter (fun i => x∈F.original i)).card)
    (htrace : (Finset.univ.filter (fun i => y∈F.trace i)).card≤b)
    (hgap : b+3≤a) :
    2≤(F.separatingAdjusted x y).card := by
  classical
  let R := Finset.univ.filter (fun i => x∈F.original i)
  let U := Finset.univ.filter (fun i => x∈F.changed i)
  let W := Finset.univ.filter (fun i => y∈F.trace i)
  have hu : U.card≤1 := F.changedIndices_card_le_one x
  have huv : (U∪W).card≤1+b := (Finset.card_union_le U W).trans
    (Nat.add_le_add hu (show W.card ≤ b from htrace))
  have hsub : R \ (U∪W) ⊆ F.separatingAdjusted x y := by
    intro i hi
    have hr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    have hn := (Finset.mem_sdiff.mp hi).2
    have hxi : x∉F.changed i := fun he => hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    have hyi : y∉F.trace i := fun he => hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(F.untouched i x hx hxi).mpr hr,
      fun he => hyi ((F.mark_mem_adjusted_iff hy i).mp he)⟩
  have hcard := Finset.card_le_card_sdiff_add_card (s:=R) (t:=U∪W)
  have hs := Finset.card_le_card hsub
  have ha : a≤R.card := hlevels
  omega

omit [Fintype V] [DecidableEq P] in
theorem distinct_marks_separators {x y : V} (hx : x∈M) (hy : y∈M) (hne : x≠y)
    (R : Finset P) (hR : 2≤R.card) (htrace : ∀ i∈R,F.trace i={x}) :
    2≤(F.separatingAdjusted x y).card := by
  classical
  have hsub : R ⊆ F.separatingAdjusted x y := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(F.mark_mem_adjusted_iff hx i).mpr (by rw [htrace i hi]; simp),
      fun he => hne.symm (by have hm := (F.mark_mem_adjusted_iff hy i).mp he; simpa [htrace i hi] using hm)⟩
  exact hR.trans (Finset.card_le_card hsub)

end FamilyData

end DoubleCritical.MarkedAdjustment
end

-- DoubleCritical.AdjustmentFamily
section
namespace DoubleCritical.MarkedAdjustment

universe u v
variable {V : Type u} {P : Type v} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (old trace : P → Finset V) (M : Finset V) (p h : ℕ)

structure PartialFamily (S : Finset P) (U : Finset V) where
  level : P → Finset V
  changed : P → Finset V
  size : ∀ i∈S,(level i).card=p
  markedTrace : ∀ i∈S, level i∩M=trace i
  changedBound : ∀ i∈S,(changed i).card≤h
  changedUnmarked : ∀ i∈S, Disjoint (changed i) M
  fresh : ∀ i∈S, Disjoint (changed i) U
  untouched : ∀ i∈S,∀ x, x∉M → x∉changed i → (x∈level i↔x∈old i)
  pairwiseFresh : ∀ i∈S,∀ j∈S, i≠j → Disjoint (changed i) (changed j)

omit [Fintype P] in
theorem partialFamily_exists (hOld : ∀ i,(old i).card=p) (hTrace : ∀ i,trace i⊆M)
    (hM : M.card≤h) (hroom : 2*p≤Fintype.card V)
    (S : Finset P) (U : Finset V) (hbudget : U.card+(S.card+1)*h≤p) :
    Nonempty (PartialFamily old trace M p h S U) := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
    refine ⟨{
      level := fun _=>∅
      changed := fun _=>∅
      size := ?_
      markedTrace := ?_
      changedBound := ?_
      changedUnmarked := ?_
      fresh := ?_
      untouched := ?_
      pairwiseFresh := ?_ }⟩ <;> simp
  | @insert i S hi ih =>
    have hb0 : U.card+S.card*h+h+h≤p := by
      rw [Finset.card_insert_of_notMem hi] at hbudget
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using hbudget
    have hb : U.card+2*h≤p := by omega
    obtain ⟨a⟩ := restore_one (old i) M (trace i) U p h (hOld i) (hTrace i) hM hb hroom
    have hu : (U∪a.changed).card≤U.card+h :=
      (Finset.card_union_le U a.changed).trans (by have hh:=a.changedBound; omega)
    have hnext : (U∪a.changed).card+(S.card+1)*h≤p := by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    obtain ⟨b⟩ := ih (U∪a.changed) hnext
    let level : P→Finset V := fun j => if j=i then a.level else b.level j
    let changed : P→Finset V := fun j => if j=i then a.changed else b.changed j
    refine ⟨{
      level := level
      changed := changed
      size := ?_
      markedTrace := ?_
      changedBound := ?_
      changedUnmarked := ?_
      fresh := ?_
      untouched := ?_
      pairwiseFresh := ?_ }⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; simp [level,a.size]
      · have hn : j≠i := fun he => hi (he ▸ hj)
        simpa [level,hn] using b.size j hj
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; simp [level,a.trace]
      · have hn : j≠i := fun he => hi (he ▸ hj)
        simpa [level,hn] using b.markedTrace j hj
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; simp [changed,a.changedBound]
      · have hn : j≠i := fun he => hi (he ▸ hj)
        simpa [changed,hn] using b.changedBound j hj
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; simpa [changed] using a.changedUnmarked
      · have hn : j≠i := fun he => hi (he ▸ hj)
        simpa [changed,hn] using b.changedUnmarked j hj
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; simpa [changed] using a.fresh
      · have hn : j≠i := fun he => hi (he ▸ hj)
        simp only [changed,ite_eq_right hn]
        exact (b.fresh j hj).mono_right Finset.subset_union_left
    · intro j hj x hx hc
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; simpa [level,changed] using a.untouched x hx (by simpa [changed] using hc)
      · have hn : j≠i := fun he => hi (he ▸ hj)
        simpa [level,changed,hn] using b.untouched j hj x hx (by simpa [changed,hn] using hc)
    · intro j hj l hl hne
      rcases Finset.mem_insert.mp hj with he | hj <;> rcases Finset.mem_insert.mp hl with hf | hl
      · subst j; subst l; exact (hne rfl).elim
      · subst j
        simp only [changed,ite_eq_left rfl,ite_eq_right hne.symm]
        exact ((b.fresh l hl).mono_right Finset.subset_union_right).symm
      · subst l
        simp only [changed,ite_eq_right hne,ite_eq_left rfl]
        exact (b.fresh j hj).mono_right Finset.subset_union_right
      · have hji : j≠i := fun he => hi (he ▸ hj)
        have hli : l≠i := fun he => hi (he ▸ hl)
        simpa [changed,hji,hli] using b.pairwiseFresh j hj l hl hne

theorem adjusted_family_exists (hOld : ∀ i,(old i).card=p) (hTrace : ∀ i,trace i⊆M)
    (hM : M.card≤h) (hroom : 2*p≤Fintype.card V)
    (hbudget : (Fintype.card P+1)*h≤p) :
    Nonempty (FamilyData (P:=P) M p h) := by
  obtain ⟨a⟩ := partialFamily_exists old trace M p h hOld hTrace hM hroom Finset.univ ∅ (by simpa using hbudget)
  exact ⟨{
    original := old
    trace := trace
    adjusted := a.level
    changed := a.changed
    size := fun i=>a.size i (Finset.mem_univ _)
    markedTrace := fun i=>a.markedTrace i (Finset.mem_univ _)
    changedBound := fun i=>a.changedBound i (Finset.mem_univ _)
    untouched := fun i x hx hc=>a.untouched i (Finset.mem_univ _) x hx hc
    pairwiseFresh := fun i j hne=>a.pairwiseFresh i (Finset.mem_univ _) j (Finset.mem_univ _) hne }⟩

end DoubleCritical.MarkedAdjustment
end

-- DoubleCritical.SpecialLevelCounts
section
namespace DoubleCritical.SpecialForms

universe u v
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {d : ℕ}

noncomputable def levelFinset (L : Level d E) : Finset (LinearLevels.Word d E) := by
  classical
  exact Finset.univ.filter (fun x => value L.1 x=L.2)

theorem mem_levelFinset (L : Level d E) (x : LinearLevels.Word d E) :
    x∈levelFinset L ↔ value L.1 x=L.2 := by
  classical
  simp [levelFinset]

theorem levelFinset_card (hd : 4≤d) (L : Level d E) :
    (levelFinset L).card=Fintype.card E^(d-1) := by
  classical
  rw [← Fintype.card_coe]
  let e : (levelFinset L) ≃ {x : LinearLevels.Word d E // value L.1 x=L.2} := {
    toFun := fun x => ⟨x.val,(mem_levelFinset L x.val).mp x.property⟩
    invFun := fun x => ⟨x.val,(mem_levelFinset L x.val).mpr x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (level_size hd L.1 L.2)

theorem levelFinset_inter_card_le (hd : 4≤d) {L J : Level d E} (hne : L≠J) :
    (levelFinset L∩levelFinset J).card≤Fintype.card E^(d-2) := by
  classical
  by_cases h : L.1=J.1
  · have hn : L.2≠J.2 := fun he => hne (Prod.ext h he)
    have hem : levelFinset L∩levelFinset J=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hL := (mem_levelFinset L x).mp (Finset.mem_inter.mp hx).1
      have hJ := (mem_levelFinset J x).mp (Finset.mem_inter.mp hx).2
      exact hn (hL.symm.trans (by simpa only [h] using hJ))
    simp [hem]
  · rw [← Fintype.card_coe]
    let e : {x : LinearLevels.Word d E // x ∈ levelFinset L ∩ levelFinset J} ≃
        {x : LinearLevels.Word d E // value L.1 x=L.2 ∧ value J.1 x=J.2} := {
      toFun := fun x => ⟨x.val,(fun ⟨a,b⟩ => ⟨(mem_levelFinset L _).mp a,(mem_levelFinset J _).mp b⟩)
        (Finset.mem_inter.mp x.property)⟩
      invFun := fun x => ⟨x.val,Finset.mem_inter.mpr ⟨(mem_levelFinset L _).mpr x.property.1,(mem_levelFinset J _).mpr x.property.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    exact level_intersection_le hd h L.2 J.2

omit [Field E] [DecidableEq E] in
theorem level_count :
    Fintype.card (Level d E)=(2*d+1)*Fintype.card E := by
  rw [Fintype.card_prod,form_count]

theorem word_membership_count (x : LinearLevels.Word d E) :
    (Finset.univ.filter (fun L : Level d E => x∈levelFinset L)).card=2*d+1 := by
  classical
  let f : Form d → Level d E := fun i => (i,value i x)
  have he : Finset.univ.filter (fun L : Level d E => x∈levelFinset L)=Finset.univ.image f := by
    ext L
    rw [Finset.mem_filter,Finset.mem_image]
    simp only [Finset.mem_univ,true_and,mem_levelFinset]
    constructor
    · intro h; exact ⟨L.1,Prod.ext rfl h⟩
    · rintro ⟨i,hi⟩
      have hiF : i=L.1 := congrArg Prod.fst hi
      have hiV : value i x=L.2 := congrArg Prod.snd hi
      simpa only [hiF] using hiV
  rw [he,Finset.card_image_of_injective _ (fun i j hi => congrArg Prod.fst hi),Finset.card_univ,form_count]

theorem ordered_word_separation (hd : 4≤d) {x y : LinearLevels.Word d E} (hne : x≠y) :
    4≤(Finset.univ.filter (fun L : Level d E => x∈levelFinset L ∧ y∉levelFinset L)).card := by
  classical
  let S := distinguishingForms x y
  let f : Form d → Level d E := fun i => (i,value i x)
  have hs := four_forms hd x y hne
  have hsub : S.image f⊆Finset.univ.filter (fun L : Level d E => x∈levelFinset L ∧ y∉levelFinset L) := by
    intro L hL
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hL
    have hdiff := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_levelFinset _ _).mpr rfl,
      fun he => hdiff ((mem_levelFinset _ _).mp he).symm⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun i j hi => congrArg Prod.fst hi)] at hcard
  exact hs.trans hcard

variable {K : Type v} [Fintype K] [DecidableEq K]
variable {M : Finset (LinearLevels.Word d E)} (r : Reservations M K d)

omit [Fintype K] [DecidableEq K] in
theorem mark_omitting_levels (x : M) (y : LinearLevels.Word d E) :
    2*(Fintype.card E-1)≤((markLevels (E:=E) r x).filter
      (fun L => y∉levelFinset L)).card := by
  classical
  let U := markLevels (E:=E) r x
  let W : Finset (Level d E) := Finset.univ.image (fun i : Fin 2 =>
    (r (Sum.inl (x,i)),value (r (Sum.inl (x,i))) y))
  have hw : W.card≤2 := by
    simpa only [W,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_image_le (s:=Finset.univ) (f:=fun i : Fin 2 => (r (Sum.inl (x,i)),value (r (Sum.inl (x,i))) y)))
  have hu : U.card=2*Fintype.card E := markLevels_card r x
  have hsub : U \ W ⊆ U.filter (fun L => y∉levelFinset L) := by
    intro L hL
    have hU := (Finset.mem_sdiff.mp hL).1
    have hn := (Finset.mem_sdiff.mp hL).2
    apply Finset.mem_filter.mpr
    refine ⟨hU,fun hy => hn ?_⟩
    obtain ⟨⟨i,a⟩,_,rfl⟩ := Finset.mem_image.mp hU
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext rfl ((mem_levelFinset _ _).mp hy)⟩
  have hcard := Finset.card_le_card_sdiff_add_card (s:=U) (t:=W)
  have hs := Finset.card_le_card hsub
  rw [hu] at hcard
  have hbound : 2*(Fintype.card E-1) ≤ (U \ W).card := by omega
  exact hbound.trans hs

end DoubleCritical.SpecialForms
end

-- DoubleCritical.MarkedBlock
section
namespace DoubleCritical.SpecialForms

universe u v
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {K : Type v} [Fintype K] [DecidableEq K]
variable {d : ℕ}
variable {M : Finset (LinearLevels.Word d E)} (face : K → Finset (LinearLevels.Word d E))

structure MarkedBlockData {d : ℕ} (M : Finset (LinearLevels.Word d E)) (face : K → Finset (LinearLevels.Word d E))
    (p h : ℕ) where
  reservation : Reservations M K d
  a₀ : E
  family : MarkedAdjustment.FamilyData (P:=Level d E) M p h
  original_exact : family.original=levelFinset
  trace_exact : family.trace=reservationTrace reservation face a₀
  ordered_pair : ∀ x y, x≠y → 2≤(family.separatingAdjusted x y).card
  sparse_intersection : ∀ i j,i≠j → (family.adjusted i∩family.adjusted j).card<p-h

omit [DecidableEq K] in
theorem marked_block_exists (hE : Fintype.card E=3) (hd : 4≤d)
    (p h : ℕ) (hp : p=3^(d-1))
    (hM : M.card≤h) (hface : ∀ k,face k⊆M)
    (hreserve : 2*M.card+Fintype.card K≤2*d+1)
    (hbudget : (6*d+4)*h≤p)
    (hgap : 6+Fintype.card K+3≤2*d+1)
    (hsparse : 3^(d-2)+3*h<p-h) :
    Nonempty (MarkedBlockData (d:=d) M face p h) := by
  classical
  obtain ⟨r⟩ := reservation_exists (K:=K) (d:=d) M hreserve
  let a₀ : E := 0
  let old : Level d E → Finset (LinearLevels.Word d E) := levelFinset
  let trace := reservationTrace r face a₀
  have hold : ∀ i,(old i).card=p := fun i => by rw [show old i=levelFinset i from rfl,levelFinset_card hd,hE,← hp]
  have htrace : ∀ i,trace i⊆M := reservation_trace_subset r face a₀ hface
  have hroom : 2*p≤Fintype.card (LinearLevels.Word d E) := by
    rw [Fintype.card_fun,Fintype.card_fin,hE,show d=d-1+1 by omega,pow_succ]
    have hp' : p=3^(d-1) := hp
    omega
  have hfull : (Fintype.card (Level d E)+1)*h≤p := by
    rw [level_count,hE]
    have he : ((2*d+1)*3+1)*h=(6*d+4)*h := by ring
    rw [he]
    exact hbudget
  obtain ⟨a⟩ := MarkedAdjustment.partialFamily_exists old trace M p h hold htrace hM hroom
    Finset.univ ∅ (by simpa using hfull)
  let F : MarkedAdjustment.FamilyData (P:=Level d E) M p h := {
    original := old
    trace := trace
    adjusted := a.level
    changed := a.changed
    size := fun i => a.size i (Finset.mem_univ _)
    markedTrace := fun i => a.markedTrace i (Finset.mem_univ _)
    changedBound := fun i => a.changedBound i (Finset.mem_univ _)
    untouched := fun i x hx hc => a.untouched i (Finset.mem_univ _) x hx hc
    pairwiseFresh := fun i j hne => a.pairwiseFresh i (Finset.mem_univ _) j (Finset.mem_univ _) hne }
  refine ⟨{
    reservation := r
    a₀ := a₀
    family := F
    original_exact := rfl
    trace_exact := rfl
    ordered_pair := ?_
    sparse_intersection := ?_ }⟩
  · intro x y hxy
    by_cases hx : x∈M <;> by_cases hy : y∈M
    · let R := markLevels (E:=E) r ⟨x,hx⟩
      have hc : R.card=6 := by dsimp [R]; rw [markLevels_card,hE]
      exact F.distinct_marks_separators hx hy hxy R (by omega)
        (fun i hi=>markLevels_trace r face a₀ ⟨x,hx⟩ hi)
    · let R := (markLevels (E:=E) r ⟨x,hx⟩).filter (fun L => y∉levelFinset L)
      have hc := mark_omitting_levels r ⟨x,hx⟩ y
      rw [hE] at hc
      have hR : 4≤R.card := hc
      have hsep := F.marked_to_unmarked_separators hx hy R hR
        (fun i hi => by
          change x∈reservationTrace r face a₀ i
          rw [markLevels_trace r face a₀ ⟨x,hx⟩ (Finset.mem_filter.mp hi).1]
          simp)
        (fun i hi => (Finset.mem_filter.mp hi).2)
      omega
    · apply F.unmarked_to_marked_separators hx hy (2*d+1) (6+Fintype.card K)
      · change 2*d+1≤(Finset.univ.filter (fun i => x∈levelFinset i)).card
        rw [word_membership_count]
      · change (Finset.univ.filter (fun i => y∈reservationTrace r face a₀ i)).card≤6+Fintype.card K
        have hc := mark_trace_count r face a₀ ⟨y,hy⟩
        rw [hE] at hc
        exact hc
      · exact hgap
    · apply F.two_separators_after_adjustment hx hy
      change 4≤(Finset.univ.filter (fun L : Level d E => x∈levelFinset L ∧ y∉levelFinset L)).card
      exact ordered_word_separation hd hxy
  · intro i j hij
    have hcount := F.adjusted_intersection_card_le hM i j
    have hOld : (F.original i∩F.original j).card≤3^(d-2) := by
      change (levelFinset i∩levelFinset j).card≤3^(d-2)
      have hc := levelFinset_inter_card_le hd hij
      rw [hE] at hc
      exact hc
    omega

end DoubleCritical.SpecialForms
end

-- DoubleCritical.SpecialParameters
section
namespace DoubleCritical.SpecialForms

theorem square_le_three_pow (n : ℕ) : (n+4)^2≤3^(n+3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : (n+1+4)^2≤3*(n+4)^2 := by
      have he : 3*(n+4)^2=(n+1+4)^2+(2*n^2+14*n+23) := by ring
      rw [he]
      exact Nat.le_add_right _ _
    calc
      (n+1+4)^2≤3*(n+4)^2 := hstep
      _≤3*3^(n+3) := Nat.mul_le_mul_left _ ih
      _=3^(n+3)*3 := Nat.mul_comm _ _
      _=3^(n+3+1) := (pow_succ 3 (n+3)).symm
      _=3^(n+1+3) := congrArg (fun e : ℕ => 3^e) (by omega)
theorem linear_le_three_pow (n : ℕ) : n+4≤3^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,pow_succ]
    omega

theorem special_parameter_conditions (h k d : ℕ) (hh : 3≤h) (hd : 10*h+k+10≤d) :
    4≤d ∧ 2*h+k≤2*d+1 ∧ (6*d+4)*h≤3^(d-1) ∧
      6+k+3≤2*d+1 ∧ 3^(d-2)+3*h<3^(d-1)-h := by
  have hd4 : 4≤d := by omega
  have hsq := square_le_three_pow (d-4)
  have hlin := linear_le_three_pow (d-4)
  rw [show d-4+4=d by omega,show d-4+3=d-1 by omega] at hsq
  rw [show d-4+4=d by omega,show d-4+2=d-2 by omega] at hlin
  have hmul : (6*d+4)*h≤d^2 := calc
    (6*d+4)*h≤(10*d)*h := Nat.mul_le_mul_right _ (by omega)
    _=d*(10*h) := by ring
    _≤d*d := Nat.mul_le_mul_left _ (by omega)
    _=d^2 := by ring
  have hp : 3^(d-1)=3^(d-2)*3 := by rw [show d-1=d-2+1 by omega,pow_succ]
  exact ⟨hd4,by omega,hmul.trans hsq,by omega,by omega⟩

end DoubleCritical.SpecialForms
end

-- DoubleCritical.GlobalSpecialSets
section
namespace DoubleCritical.SpecialForms

universe u v w
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {W : Type v} [Fintype W] [DecidableEq W] [Nontrivial W]
variable {L : Type w} [Fintype L] [DecidableEq L]
variable (S : B → L → Finset W)

def tag (b : B) : W ↪ B×W := ⟨fun x=>(b,x),fun _x _y he=>congrArg Prod.snd he⟩
def globalSpecial (π : B×L) : Finset (B×W) := (S π.1 π.2).map (tag π.1)

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] [Nontrivial W] [Fintype L] [DecidableEq L] in
theorem global_membership (π : B×L) (x : B×W) :
    x∈globalSpecial S π ↔ x.1=π.1 ∧ x.2∈S π.1 π.2 := by
  rcases π with ⟨b,l⟩
  rcases x with ⟨c,y⟩
  simp only [globalSpecial,Finset.mem_map]
  constructor
  · rintro ⟨z,hz,he⟩
    have hbc := congrArg Prod.fst he
    have hzy : z=y := congrArg Prod.snd he
    refine ⟨hbc.symm,?_⟩
    rw [← hzy]
    exact hz
  · rintro ⟨rfl,hy⟩
    exact ⟨y,hy,rfl⟩

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] [Nontrivial W] [Fintype L] [DecidableEq L] in
theorem global_special_size (p : ℕ) (hsize : ∀ b l,(S b l).card=p) (π : B×L) :
    (globalSpecial S π).card=p := by rw [globalSpecial,Finset.card_map,hsize]

omit [Fintype W] [DecidableEq L] in
theorem global_ordered_pair (hsep : ∀ b x y,x≠y →
    2≤(Finset.univ.filter (fun l : L => x∈S b l ∧ y∉S b l)).card)
    {x y : B×W} (hne : x≠y) :
    2≤(Finset.univ.filter (fun π : B×L => x∈globalSpecial S π ∧ y∉globalSpecial S π)).card := by
  classical
  let e : L ↪ B×L := tag x.1
  by_cases hb : x.1=y.1
  · have hw : x.2≠y.2 := fun he => hne (Prod.ext hb he)
    let U := Finset.univ.filter (fun l : L => x.2∈S x.1 l ∧ y.2∉S x.1 l)
    have hsub : U.map e⊆Finset.univ.filter (fun π : B×L => x∈globalSpecial S π ∧ y∉globalSpecial S π) := by
      intro π hπ
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hπ
      have hu := (Finset.mem_filter.mp hl).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(global_membership _ _ _).mpr ⟨rfl,hu.1⟩,
        fun he => hu.2 ((global_membership _ _ _).mp he).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map] at hc
    exact (hsep x.1 x.2 y.2 hw).trans hc
  · obtain ⟨z,hz⟩ := exists_ne x.2
    let U := Finset.univ.filter (fun l : L => x.2∈S x.1 l ∧ z∉S x.1 l)
    have hsub : U.map e⊆Finset.univ.filter (fun π : B×L => x∈globalSpecial S π ∧ y∉globalSpecial S π) := by
      intro π hπ
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hπ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(global_membership _ _ _).mpr ⟨rfl,(Finset.mem_filter.mp hl).2.1⟩,
        fun he => hb ((global_membership _ _ _).mp he).1.symm⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map] at hc
    exact (hsep x.1 x.2 z hz.symm).trans hc

omit [Fintype B] [Fintype W] [Nontrivial W] [Fintype L] [DecidableEq L] in
theorem global_sparse_intersection (p h : ℕ) (hpos : h<p)
    (hsparse : ∀ b i j,i≠j → (S b i∩S b j).card<p-h)
    {π ρ : B×L} (hne : π≠ρ) :
    (globalSpecial S π∩globalSpecial S ρ).card<p-h := by
  classical
  rcases π with ⟨b,i⟩
  rcases ρ with ⟨c,j⟩
  by_cases hb : b=c
  · subst c
    have hij : i≠j := fun he => hne (Prod.ext rfl he)
    rw [globalSpecial,globalSpecial,← Finset.map_inter,Finset.card_map]
    exact hsparse b i j hij
  · have hem : globalSpecial S (b,i)∩globalSpecial S (c,j)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hb (((global_membership _ _ _).mp (Finset.mem_inter.mp hx).1).1.symm.trans
        ((global_membership _ _ _).mp (Finset.mem_inter.mp hx).2).1)
    simp [hem,Nat.sub_pos_of_lt hpos]

end DoubleCritical.SpecialForms
end

-- DoubleCritical.TraceLoss
section
namespace DoubleCritical.SpecialForms

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {I : Type v} [Fintype I] [DecidableEq I]

def maximalFace (C : Finset (Finset V)) (A : Finset V) : Prop :=
    A∈C ∧ ∀ B∈C,A⊆B → B=A

omit [Fintype V] in
theorem face_has_maximal (C : Finset (Finset V)) {A : Finset V} (hA : A∈C) :
    ∃ B, maximalFace C B ∧ A⊆B := by
  classical
  let U := C.filter (fun B => A⊆B)
  have hn : U.Nonempty := ⟨A,Finset.mem_filter.mpr ⟨hA,Finset.Subset.refl A⟩⟩
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image U Finset.card hn
  have hB' := Finset.mem_filter.mp hB
  refine ⟨B,⟨hB'.1,?_⟩,hB'.2⟩
  intro D hD hBD
  have hDU : D∈U := Finset.mem_filter.mpr ⟨hD,hB'.2.trans hBD⟩
  exact (Finset.eq_of_subset_of_card_le hBD (hmax D hDU)).symm

noncomputable def faceLoss (C : Finset (Finset V)) (X : Finset V) : ℕ :=
    (C.filter (fun A => A⊆X)).sup Finset.card

noncomputable def traceLoss (T : I → Finset V) (X : Finset V) : ℕ :=
    Finset.univ.sup (fun i => (X∩T i).card)

omit [Fintype V] [DecidableEq I] in
theorem trace_loss_eq (C : Finset (Finset V)) (T : I → Finset V)
    (hhered : ∀ A∈C,∀ B, B⊆A → B∈C)
    (htrace : ∀ i,T i∈C)
    (hmax : ∀ A,maximalFace C A → ∃ i,T i=A)
    (X : Finset V) :
    traceLoss T X=faceLoss C X := by
  classical
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro i _
    have hA : X∩T i∈C := hhered (T i) (htrace i) _ Finset.inter_subset_right
    exact Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨hA,Finset.inter_subset_left⟩)
  · apply Finset.sup_le_iff.mpr
    intro A hA
    have ha := Finset.mem_filter.mp hA
    obtain ⟨B,hB,hAB⟩ := face_has_maximal C ha.1
    obtain ⟨i,hi⟩ := hmax B hB
    have hsub : A⊆X∩T i := fun x hx => Finset.mem_inter.mpr ⟨ha.2 hx,by rw [hi]; exact hAB hx⟩
    exact (Finset.card_le_card hsub).trans (Finset.le_sup (f:=fun j => (X∩T j).card) (Finset.mem_univ i))

omit [Fintype V] [DecidableEq I] in

theorem full_special_trace_loss (M : Finset V) (S T : I → Finset V)
    (htrace : ∀ i,S i∩M=T i) (X : Finset V) (hX : X⊆M) :
    traceLoss S X=traceLoss T X := by
  classical
  unfold traceLoss
  congr 1
  funext i
  congr 1
  ext x
  rw [← htrace i]
  simp only [Finset.mem_inter]
  exact ⟨fun he=>⟨he.1,he.2,hX he.1⟩,fun he=>⟨he.1,he.2.1⟩⟩

end DoubleCritical.SpecialForms
end

-- DoubleCritical.TernaryFieldFoundation
section
namespace DoubleCritical.SpecialForms

noncomputable abbrev ternary_field : Field (ZMod 3) := inferInstance

theorem ternary_card : Fintype.card (ZMod 3)=3 := ZMod.card 3

end DoubleCritical.SpecialForms
end

-- DoubleCritical.ThreeFieldSpecialSets
section
namespace DoubleCritical.SpecialForms

abbrev TernaryWord (d : ℕ) := LinearLevels.Word d (ZMod 3)
abbrev TernaryLevel (d : ℕ) := Level d (ZMod 3)

theorem unmarked_special_size (d : ℕ) (hd : 4≤d) (L : TernaryLevel d) :
    (levelFinset L).card=3^(d-1) := by rw [levelFinset_card hd,ternary_card]

theorem unmarked_special_intersection (d h : ℕ) (hd : 4≤d)
    (hbound : 3^(d-2)+3*h<3^(d-1)-h) {L J : TernaryLevel d} (hne : L≠J) :
    (levelFinset L∩levelFinset J).card<3^(d-1)-h := by
  have hc := levelFinset_inter_card_le hd hne
  rw [ternary_card] at hc
  omega

theorem ternary_marked_block {d h : ℕ} (hh : 3≤h)
    {K : Type*} [Fintype K] [DecidableEq K]
    (M : Finset (TernaryWord d)) (face : K → Finset (TernaryWord d))
    (hM : M.card≤h) (hface : ∀ k,face k⊆M)
    (hd : 10*h+Fintype.card K+10≤d) :
    Nonempty (MarkedBlockData (d:=d) M face (3^(d-1)) h) := by
  obtain ⟨hd₄,hreserve,hbudget,hgap,hsparse⟩ :=
    special_parameter_conditions h (Fintype.card K) d hh hd
  exact marked_block_exists face ternary_card hd₄ _ _ rfl hM hface (by omega) hbudget hgap hsparse

end DoubleCritical.SpecialForms
end

-- DoubleCritical.SpecialSetConstruction
section
namespace DoubleCritical.SpecialForms

universe u
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {d : ℕ}

structure SpecialSetCertificate (b₀ : B) (M : Finset (TernaryWord d))
    (C : Finset (Finset (TernaryWord d))) (h : ℕ) where
  localSet : B → TernaryLevel d → Finset (TernaryWord d)
  localSize : ∀ b i,(localSet b i).card=3^(d-1)
  rootTraceFace : ∀ i,localSet b₀ i∩M∈C
  maximalOccurs : ∀ A,maximalFace C A → ∃ i,localSet b₀ i∩M=A
  rootSeparation : ∀ b x y,x≠y → 2≤(Finset.univ.filter (fun i : TernaryLevel d =>
    x∈localSet b i ∧ y∉localSet b i)).card
  rootSparse : ∀ b i j,i≠j → (localSet b i∩localSet b j).card<3^(d-1)-h

omit [Fintype B] [DecidableEq B] in
theorem special_sets_exist (b₀ : B) (M : Finset (TernaryWord d))
    (C : Finset (Finset (TernaryWord d))) (h : ℕ) (hh : 3≤h) (hM : M.card≤h)
    (hfaces : ∀ A∈C,A⊆M) (hempty : ∅∈C)
    (hsingle : ∀ x∈M,({x}:Finset (TernaryWord d))∈C)
    (hd : 10*h+C.card+10≤d) :
    Nonempty (SpecialSetCertificate b₀ M C h) := by
  classical
  let K := {A : C // maximalFace C A.val}
  let _ : Fintype K := Fintype.ofFinite K
  let face : K→Finset (TernaryWord d) := fun k=>k.val.val
  have hK : Fintype.card K≤C.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun k : K=>k.val) Subtype.val_injective
  have hf : ∀ k,face k⊆M := fun k=>hfaces k.val.val k.val.property
  have hdK : 10*h+Fintype.card K+10≤d := by omega
  obtain ⟨F⟩ := ternary_marked_block hh M face hM hf hdK
  obtain ⟨hd₄,_,_,_,hsparse⟩ := special_parameter_conditions h C.card d hh hd
  let S : B→TernaryLevel d→Finset (TernaryWord d) := fun b i =>
    if b=b₀ then F.family.adjusted i else levelFinset i
  refine ⟨⟨S, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro b i
    by_cases hb:b=b₀
    · simpa [S,hb] using F.family.size i
    · simp [S,hb,unmarked_special_size d hd₄]
  · intro i
    simp only [S,ite_eq_left rfl,F.family.markedTrace,F.trace_exact]
    rcases reservation_trace_classification F.reservation face F.a₀ i with he | ⟨x,he⟩ | ⟨k,he⟩
    · rw [he]; exact hempty
    · rw [he]; exact hsingle x.val x.property
    · rw [he]; exact k.val.property
  · intro A hA
    let k : K := ⟨⟨A,hA.1⟩,hA⟩
    let i := (F.reservation (Sum.inr k),F.a₀)
    refine ⟨i,?_⟩
    simp only [S,ite_eq_left rfl,F.family.markedTrace,F.trace_exact]
    exact reservation_face F.reservation face F.a₀ k
  · intro b x y hxy
    by_cases hb:b=b₀
    · simpa only [S,ite_eq_left hb,MarkedAdjustment.FamilyData.separatingAdjusted] using F.ordered_pair x y hxy
    · simp only [S,ite_eq_right hb]
      exact (show 2≤4 by decide).trans (ordered_word_separation hd₄ hxy)
  · intro b i j hij
    by_cases hb:b=b₀
    · simpa only [S,ite_eq_left hb] using F.sparse_intersection i j hij
    · simp only [S,ite_eq_right hb]
      exact unmarked_special_intersection d h hd₄ hsparse hij

variable {b₀ : B} {M : Finset (TernaryWord d)} {C : Finset (Finset (TernaryWord d))}
variable {h : ℕ} (A : SpecialSetCertificate b₀ M C h)

theorem phase_count_per_root : Fintype.card (TernaryLevel d)=6*d+3 := by
  rw [level_count,ternary_card]
  omega

namespace SpecialSetCertificate

omit [Fintype B] [DecidableEq B] in
theorem certificate_trace_loss (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C)
    (X : Finset (TernaryWord d)) (hX : X⊆M) :
    traceLoss (A.localSet b₀) X=faceLoss C X := by
  classical
  let T := fun i=>A.localSet b₀ i∩M
  exact (full_special_trace_loss M (A.localSet b₀) T (fun _=>rfl) X hX).trans
    (trace_loss_eq C T hhered A.rootTraceFace A.maximalOccurs X)

end SpecialSetCertificate

end DoubleCritical.SpecialForms
end

-- DoubleCritical.SpecialSetBridge
section
namespace DoubleCritical.SpecialForms

universe u
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {d : ℕ} {b₀ : B} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))} {h : ℕ}
variable (A : SpecialSetCertificate b₀ M C h)

abbrev Vertices (B : Type u) (d : ℕ) := B×TernaryWord d
abbrev Phases (B : Type u) (d : ℕ) := B×TernaryLevel d

namespace SpecialSetCertificate

def special (π : Phases B d) : Finset (Vertices B d) :=
    globalSpecial A.localSet π

def globalMarks (_A : SpecialSetCertificate b₀ M C h) : Finset (Vertices B d) := M.map (tag b₀)

omit [Fintype B] [DecidableEq B] in
theorem special_root (π : Phases B d) {x : Vertices B d} (hx : x∈A.special π) :
    x.1=π.1 := ((global_membership A.localSet π x).mp hx).1

omit [Fintype B] [DecidableEq B] in
theorem special_card (π : Phases B d) : (A.special π).card=3^(d-1) :=
    global_special_size A.localSet _ A.localSize π

omit [Fintype B] [DecidableEq B] in
theorem global_marks_card (A : SpecialSetCertificate b₀ M C h) : A.globalMarks.card=M.card := Finset.card_map _

omit [Fintype B] [DecidableEq B] in
theorem global_marks_same_block {x y : Vertices B d} (hx : x∈A.globalMarks) (hy : y∈A.globalMarks) :
    x.1=y.1 := by
  obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
  rfl

theorem special_ordered_pair (hd : 4≤d) {x y : Vertices B d} (hne : x≠y) :
    2≤(Finset.univ.filter (fun π : Phases B d => x∈A.special π ∧ y∉A.special π)).card := by
  classical
  let _ : Nontrivial (TernaryWord d) :=
    ⟨⟨fun _=>0,fun _=>1,fun he=>zero_ne_one (congrFun he ⟨0,by omega⟩)⟩⟩
  exact global_ordered_pair A.localSet A.rootSeparation hne

omit [Fintype B] in
theorem special_sparse (hpos : h<3^(d-1)) {π ρ : Phases B d} (hne : π≠ρ) :
    (A.special π∩A.special ρ).card<3^(d-1)-h :=
    global_sparse_intersection A.localSet _ _ hpos A.rootSparse hne

omit [DecidableEq B] in
theorem global_phase_count : Fintype.card (Phases B d) = Fintype.card B*(6*d+3) := by
  rw [Fintype.card_prod,level_count,ternary_card]
  ring

omit [Fintype B] in
theorem lifted_intersection_card (X : Finset (TernaryWord d)) (π : Phases B d) :
    ((X.map (tag b₀))∩A.special π).card=
    if π.1=b₀ then (X∩A.localSet b₀ π.2).card else 0 := by
  classical
  rcases π with ⟨b,i⟩
  by_cases hb:b=b₀
  · subst b
    simp only [special,globalSpecial]
    rw [← Finset.map_inter,Finset.card_map,ite_true]
  · rw [ite_eq_right hb]
    have hem : (X.map (tag b₀))∩A.special (b,i)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨w,_,he⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).1
      have hr := A.special_root (b,i) (Finset.mem_inter.mp hx).2
      exact hb (hr.symm.trans (congrArg Prod.fst he).symm)
    simp [hem]

theorem global_special_trace_loss (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C)
    (X : Finset (TernaryWord d)) (hX : X⊆M) :
    traceLoss A.special (X.map (tag b₀))=faceLoss C X := by
  classical
  have hlocal := A.certificate_trace_loss hhered X hX
  rw [← hlocal]
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro π _
    rw [A.lifted_intersection_card X π]
    by_cases hb:π.1=b₀
    · rw [ite_eq_left hb]
      exact Finset.le_sup (f:=fun i => (X∩A.localSet b₀ i).card) (Finset.mem_univ π.2)
    · simp [hb]
  · apply Finset.sup_le_iff.mpr
    intro i _
    apply Finset.le_sup_of_le (b:=(b₀,i)) (Finset.mem_univ _)
    rw [A.lifted_intersection_card X (b₀,i),ite_eq_left rfl]

end SpecialSetCertificate

end DoubleCritical.SpecialForms
end

-- DoubleCritical.SpecialPhaseData
section
namespace DoubleCritical.SpecialForms

universe u v
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {N : Type v} [Fintype N] [DecidableEq N]
variable {d : ℕ} {b₀ : B} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))} {h : ℕ}
variable (A : SpecialSetCertificate b₀ M C h)

namespace SpecialSetCertificate

structure BinPacking (A : SpecialSetCertificate b₀ M C h) (N : Type v) where
  bin : Phases B d → N → Finset (Vertices B d)
  onePerBlock : ∀ π i x y,x∈bin π i → y∈bin π i → x.1=y.1 → x=y
  specialDisjoint : ∀ π i,Disjoint (A.special π) (bin π i)
  binDisjoint : ∀ π i j,i≠j → Disjoint (bin π i) (bin π j)
  covers : ∀ π x,x∈A.special π ∨ ∃ i,x∈bin π i

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

def toPhaseData (Q : BinPacking A N) :
    PhaseData (Vertices B d) (Phases B d) N B where
  block := Prod.fst
  root := Prod.fst
  marks := A.globalMarks
  markedGraph := G.comap Prod.snd
  special := A.special
  bin := Q.bin
  specialRoot := fun π _ hx=>A.special_root π hx
  marksSameBlock := fun _ _ hx hy=>A.global_marks_same_block hx hy
  binAtMostOnePerBlock := Q.onePerBlock
  specialBinDisjoint := Q.specialDisjoint
  binsDisjoint := Q.binDisjoint
  partition := Q.covers
  marksSpecialClique := by
    intro π x y hx hy hxs hys hxy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    have hr : b₀=π.1 := A.special_root π hxs
    have hx' : w∈A.localSet b₀ π.2 := by
      have hh := ((global_membership A.localSet π (tag b₀ w)).mp hxs).2
      change w∈A.localSet π.1 π.2 at hh
      rw [← hr] at hh
      exact hh
    have hy' : z∈A.localSet b₀ π.2 := by
      have hh := ((global_membership A.localSet π (tag b₀ z)).mp hys).2
      change z∈A.localSet π.1 π.2 at hh
      rw [← hr] at hh
      exact hh
    have hn : w≠z := fun he=>hxy (congrArg (tag b₀) he)
    exact hclique _ (A.rootTraceFace π.2) _ (Finset.mem_inter.mpr ⟨hx',hw⟩) _
      (Finset.mem_inter.mpr ⟨hy',hz⟩) hn

variable (Q : BinPacking A N)

omit [Fintype N] [DecidableEq N] in
theorem toPhaseData_recognitionCount (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C)
    (X : Finset (TernaryWord d)) (hx : X⊆M) :
    (A.toPhaseData G hclique Q).recognitionCount (X.map (tag b₀))=faceLoss C X :=
    A.global_special_trace_loss hhered X hx

theorem separate_twice (hd : 4≤d) {x y : Vertices B d} (hne : x≠y) :
    ∃ π ρ : Phases B d,π≠ρ ∧
      x∈A.special π ∧ y∉A.special π ∧ x∈A.special ρ ∧ y∉A.special ρ := by
  classical
  obtain ⟨π,ρ,hπ,hρ,hn⟩ := Finset.one_lt_card_iff.mp (A.special_ordered_pair hd hne)
  exact ⟨π,ρ,hn,(Finset.mem_filter.mp hπ).2.1,(Finset.mem_filter.mp hπ).2.2,
    (Finset.mem_filter.mp hρ).2.1,(Finset.mem_filter.mp hρ).2.2⟩

theorem special_twice (hd : 4≤d) (x : Vertices B d) :
    ∃ π ρ : Phases B d,π≠ρ ∧ x∈A.special π ∧ x∈A.special ρ := by
  let _ : Nontrivial (TernaryWord d) :=
    ⟨⟨fun _=>0,fun _=>1,fun he=>zero_ne_one (congrFun he ⟨0,by omega⟩)⟩⟩
  obtain ⟨y,hy⟩ := exists_ne x.2
  obtain ⟨π,ρ,hn,hπ,_,hρ,_⟩ := A.separate_twice hd (y:=(x.1,y))
    (fun he=>hy (congrArg Prod.snd he).symm)
  exact ⟨π,ρ,hn,hπ,hρ⟩

end SpecialSetCertificate

end DoubleCritical.SpecialForms
end

-- DoubleCritical.PhaseOuterGeometry
section
namespace DoubleCritical.PhaseData

open DoubleCritical.ProductIsolation

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B] [Nonempty P]
variable (D : PhaseData V P B K)

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P] in
theorem chi_induced_edge (x y : V) (ha : D.graph.Adj x y) :
    chi (D.graph.induce ({x,y} : Set V)) = 2 := by
  classical
  apply le_antisymm (chi_induce_pair_le D.graph x y)
  obtain ⟨C⟩ := colorable_chi (D.graph.induce ({x,y} : Set V))
  let a : ({x,y} : Set V) := ⟨x,by simp⟩
  let b : ({x,y} : Set V) := ⟨y,by simp⟩
  have hne : C a ≠ C b := C.valid ha
  have hv : (C a).val ≠ (C b).val := fun he => hne (Fin.ext he)
  have h1 := (C a).isLt
  have h2 := (C b).isLt
  omega

variable {p s q h : ℕ} (H : D.Conditions p s q h)

def prescribedMarkedGraph : SimpleGraph D.marks :=
    D.markedGraph.induce (D.marks:Set V)

noncomputable def markedTargetFinset (X : Set D.marks) : Finset V := by
  classical
  exact X.toFinset.image Subtype.val

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P] in
theorem markedTargetFinset_coe (X : Set D.marks) :
    (D.markedTargetFinset X : Set V) = Subtype.val '' X := by
  classical
  ext v
  simp [markedTargetFinset]

omit [Fintype P] [DecidableEq B] [Nonempty P] in
include H in
theorem markedTargetFinset_card (X : Set D.marks) :
    (D.markedTargetFinset X).card≤h := by
  classical
  have hu : X.toFinset.card ≤ Fintype.card D.marks := Finset.card_le_univ _
  have hi : (D.markedTargetFinset X).card≤X.toFinset.card := Finset.card_image_le
  have hm := H.markedCard
  rw [Fintype.card_coe] at hu
  omega

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P] in
noncomputable def markedTargetIso (X : Set D.marks) :
    (D.prescribedMarkedGraph.induce X) ≃g
      D.graph.induce (D.markedTargetFinset X : Set V) := by
  let f : X → ↥(D.markedTargetFinset X : Set V) := fun x => ⟨x.val.val,by
    rw [D.markedTargetFinset_coe]
    exact ⟨x.val,x.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : ↥(D.markedTargetFinset X : Set V) => z.val) hxy
    · intro y
      have hy : y.val ∈ Subtype.val '' X :=
        Eq.mp (congrArg (fun S : Set V => y.val ∈ S) (D.markedTargetFinset_coe X)) y.property
      obtain ⟨x,hx,hxy⟩ := hy
      exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  refine { toEquiv := Equiv.ofBijective f hf, map_rel_iff' := ?_ }
  intro a b
  exact D.adj_marked_iff a.val.property b.val.property

noncomputable def markedRecognition (X : Set D.marks) : ℕ :=
    D.recognitionCount (D.markedTargetFinset X)

include H in

theorem phase_marked_profile (hs : s=9*p) :
    MarkedProfile D.prescribedMarkedGraph D.graph
      (⟨Subtype.val,Subtype.val_injective⟩ : D.marks ↪ V)
      D.markedRecognition := by
  refine ⟨?_,?_⟩
  · intro x y
    exact (D.adj_marked_iff x.property y.property).symm
  · intro X
    have hl := D.loss_exact H hs (D.markedTargetFinset X) (D.markedTargetFinset_card H X)
    rw [D.markedTargetFinset_coe] at hl
    exact hl

end DoubleCritical.PhaseData

namespace DoubleCritical.SpecialForms.SpecialSetCertificate

open DoubleCritical

universe u v
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {N : Type v} [Fintype N] [DecidableEq N]
variable {d : ℕ} {b₀ : B} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))} {h : ℕ}
variable (A : SpecialSetCertificate b₀ M C h)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ X∈C,∀ x∈X,∀ y∈X,x≠y → G.Adj x y)
variable (Q : BinPacking A N)

noncomputable def originalMarkSubset (X : Set M) : Finset (TernaryWord d) := by
  classical
  exact X.toFinset.image Subtype.val

theorem originalMarkSubset_le (X : Set M) : originalMarkSubset X ⊆ M := by
  classical
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
  exact y.property

def originalMarkEmbedding : M ↪ Vertices B d :=
  (⟨Subtype.val,Subtype.val_injective⟩ : M ↪ TernaryWord d).trans (tag b₀)

theorem original_marked_face_profile [Nonempty (Phases B d)]
    {s q : ℕ}
    (K : (A.toPhaseData G hclique Q).Conditions (3^(d-1)) s q h)
    (hs : s=9*3^(d-1))
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C) :
    MarkedProfile (G.induce (M : Set (TernaryWord d)))
      (A.toPhaseData G hclique Q).graph (originalMarkEmbedding (b₀:=b₀))
      (fun X => faceLoss C (originalMarkSubset X)) := by
  classical
  let D := A.toPhaseData G hclique Q
  have hm (x : M) : originalMarkEmbedding (b₀:=b₀) x ∈ D.marks :=
    Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩
  refine ⟨?_,?_⟩
  · intro x y
    exact (D.adj_marked_iff (hm x) (hm y)).symm
  · intro X
    let Y := originalMarkSubset X
    have hy : Y⊆M := originalMarkSubset_le X
    have hycard : (Y.map (tag b₀)).card≤h := by
      rw [Finset.card_map]
      have h1 := Finset.card_le_card hy
      have h2 := K.markedCard
      change A.globalMarks.card≤h at h2
      rw [A.global_marks_card] at h2
      exact h1.trans h2
    have he : (Y.map (tag b₀) : Set (Vertices B d)) = originalMarkEmbedding (b₀:=b₀) '' X := by
      ext z
      constructor
      · intro hz
        obtain ⟨y,hyz,rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hyz
        exact ⟨x,by simpa using hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact Finset.mem_map.mpr ⟨x.val,Finset.mem_image.mpr ⟨x,by simpa using hx,rfl⟩,rfl⟩
    have hl := D.loss_exact K hs (Y.map (tag b₀)) hycard
    rw [he] at hl
    exact hl.trans (A.toPhaseData_recognitionCount G hclique Q hhered Y hy)

end DoubleCritical.SpecialForms.SpecialSetCertificate
end

-- DoubleCritical.ProductObstruction
section
namespace DoubleCritical.ProductIsolation

open DoubleCritical.PrivateCover

theorem optimal_from_used_palette {V A : Type*} [Fintype V] [DecidableEq A]
    (G : SimpleGraph V) (C : G.Coloring A)
    (h : (Finset.univ.image C).card=chi G) :
    ∃ D : G.Coloring (Fin (chi G)), ∀ x y, D x=D y ↔ C x=C y := by
  classical
  let U := Finset.univ.image C
  let D : G.Coloring U := SimpleGraph.Coloring.mk
    (fun x => ⟨C x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩)
    (fun hadj he => C.valid hadj (congrArg Subtype.val he))
  let e : U ≃ Fin (chi G) := Fintype.equivFinOfCardEq (by simpa [U] using h)
  let E := G.recolorOfEquiv e D
  refine ⟨E,?_⟩
  intro x y
  change e (D x)=e (D y) ↔ C x=C y
  constructor
  · intro he
    exact congrArg Subtype.val (e.injective he)
  · intro he
    exact congrArg e (Subtype.ext he)

theorem optimal_join_restrict {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (C : (join G H).Coloring (Fin (chi (join G H)))) :
    (∃ D : G.Coloring (Fin (chi G)), ∀ x y, D x=D y ↔ C (Sum.inl x)=C (Sum.inl y)) ∧
    (∃ D : H.Coloring (Fin (chi H)), ∀ x y, D x=D y ↔ C (Sum.inr x)=C (Sum.inr y)) := by
  classical
  let A := Finset.univ.image (restrictJoinLeft C)
  let B := Finset.univ.image (restrictJoinRight C)
  have hA : chi G ≤ A.card := chi_le_used_palette G (restrictJoinLeft C)
  have hB : chi H ≤ B.card := chi_le_used_palette H (restrictJoinRight C)
  have hd : Disjoint A B := join_palettes_disjoint C
  have hu := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hd,Fintype.card_fin] at hu
  have hu' := hu.trans_eq (chi_join G H)
  have ha : A.card=chi G := by omega
  have hb : B.card=chi H := by omega
  exact ⟨optimal_from_used_palette G (restrictJoinLeft C) ha,
    optimal_from_used_palette H (restrictJoinRight C) hb⟩

theorem optimal_copy_restrict {I W : Type*} [Fintype I] [Fintype W]
    {P : SimpleGraph W}
    (C : (copyJoin (I:=I) P).Coloring (Fin (chi (copyJoin (I:=I) P)))) (i : I) :
    ∃ D : P.Coloring (Fin (chi P)), ∀ x y, D x=D y ↔ C (i,x)=C (i,y) := by
  exact optimal_from_used_palette P (copyRestrict C i) (optimal_copy_palette C i)

theorem realized_blocking {V W E L : Type*} [Fintype V] [Fintype W] [Fintype E]
    {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (hbl : b<ell)
    (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E)
    (hbit : BitProperty P β)
    (hobs : ∀ C : F.Coloring (Fin (chi F)), ∃ i : Fin b,
      ∀ l∈S.blocks i, ¬ Served C (Q l))
    (C : (productBase width extra F P H).Coloring
      (Fin (chi (productBase width extra F P H)))) :
    ∃ p : ProductVertex S, Blocked C (productNeighbors (E:=E) S Q β extra) p := by
  classical
  obtain ⟨⟨CF,hF⟩,⟨CR,hR⟩⟩ := optimal_join_restrict C
  obtain ⟨⟨CP,hP⟩,_⟩ := optimal_join_restrict CR
  have opt (g : Fin b) (k : Fin (width g)) :
      ∃ D : P.Coloring (Fin (chi P)), ∀ x y,
        D x=D y ↔ C (Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,x))) =
          C (Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,y))) := by
    obtain ⟨D,hD⟩ := optimal_copy_restrict CP (Sum.inl ⟨g,k⟩)
    refine ⟨D,fun x y => (hD x y).trans ?_⟩
    exact (hP _ _).trans (hR _ _)
  choose D hD using opt
  have existsBit g k : ∃ i : Bool, Blocked (D g k) (bitNeighborhood β) i :=
    hbit.2.2.1 (D g k)
  choose w hw using existsBit
  obtain ⟨g,hg⟩ := hobs CF
  obtain ⟨p,hvalid,hactive,hlabel⟩ := active_labels_transversal S hbl w g
  let a : ProductVertex S := ⟨p,hvalid⟩
  refine ⟨a,?_⟩
  intro c
  obtain ⟨z,hz⟩ := optimal_surjective (productBase width extra F P H) C c
  rcases z with v|z
  · have hnot := hg (label S p) hlabel
    have hblocked : ∃ y : V, y∉Q (label S p) ∧ CF y=CF v := by
      by_contra hn
      apply hnot
      refine ⟨v,?_⟩
      intro y hy
      by_contra hbad
      exact hn ⟨y,hbad,hy⟩
    obtain ⟨y,hy,he⟩ := hblocked
    exact ⟨Sum.inl y,hy,((hF y v).mp he).trans hz⟩
  · rcases z with ⟨slot,x⟩|x
    · rcases slot with ⟨g,k⟩|r
      · obtain ⟨y,hy,he⟩ := hw g k (D g k x)
        exact ⟨Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,y)),
          active_bit_adjacent S Q β extra a w hactive g k y hy,
          ((hD g k y x).mp he).trans hz⟩
      · exact ⟨Sum.inr (Sum.inl (Sum.inr r,x)),True.intro,hz⟩
    · exact ⟨Sum.inr (Sum.inr x),True.intro,hz⟩

theorem realized_chi_extra {V W E L : Type*} [Fintype V] [Fintype W] [Fintype E]
    {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (hbl : b<ell)
    (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E)
    (hbit : BitProperty P β)
    (hobs : ∀ C : F.Coloring (Fin (chi F)), ∃ i : Fin b,
      ∀ l∈S.blocks i, ¬ Served C (Q l)) :
    chi (realizedGraph S Q β extra F P H) =
      chi (productBase width extra F P H)+1 := by
  apply extension_chi_eq_of_blocking
  exact realized_blocking S hbl Q β extra F P H hbit hobs

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.ProductDeletion
section
namespace DoubleCritical.ProductIsolation

theorem extend_after_deletion {V A K : Type*} {J : SimpleGraph V} {N : A→Set V}
    (X : Set V) (Y : Set A) (C : (deleteVertices J X).Coloring K)
    (c : (Yᶜ : Set A)→K)
    (h : ∀ a : (Yᶜ : Set A), ∀ v : (Xᶜ : Set V), v.val∈N a.val → C v≠c a) :
    Nonempty ((deleteVertices (extensionGraph J N) (joinVertexSet X Y)).Coloring K) := by
  let col : ((joinVertexSet X Y)ᶜ : Set (V⊕A))→K :=
    fun z => match z with
    | ⟨Sum.inl v,hv⟩ => C ⟨v,hv⟩
    | ⟨Sum.inr a,ha⟩ => c ⟨a,ha⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  rintro ⟨x|x,hx⟩ ⟨y|y,hy⟩ hadj he
  · exact C.valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) hadj he
  · exact h ⟨y,hy⟩ ⟨x,hx⟩ hadj he
  · exact h ⟨x,hx⟩ ⟨y,hy⟩ hadj he.symm
  · exact hadj

noncomputable def chooseIntactBitColoring {W : Type*} [Finite W]
    {P : SimpleGraph W} {β : W→Bool} (hbit : BitProperty P β) (i : Bool) :
    P.Coloring (Fin (chi P)) := Classical.choose (intact_bit_has_class hbit i)

theorem chosenIntactBitServed {W : Type*} [Finite W]
    {P : SimpleGraph W} {β : W→Bool} (hbit : BitProperty P β) (i : Bool) :
    Served (chooseIntactBitColoring hbit i) (bitNeighborhood β i) :=
  Classical.choose_spec (intact_bit_has_class hbit i)

theorem target_coloring {V W E L : Type*} [Fintype V] [Fintype W] [Fintype E]
    {b ell : ℕ} {width : Fin b→ℕ} (S : ReportSystem L b ell width) (he : 0<ell)
    (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E)
    (hbit : BitProperty P β) (X : Set V)
    (C : (deleteVertices F X).Coloring (Fin (chi (deleteVertices F X))))
    (D : Set L) (hD : ∀ g,∃ l∈S.blocks g,l∈D)
    (hserved : ∀ l∈D,ServedAfterDeletion C (Q l)) :
    (deleteVertices (realizedGraph S Q β extra F P H)
      (joinVertexSet (joinVertexSet X (∅ : Set ((Slots width extra×W)⊕E))) ∅)).Colorable
      (chi (deleteVertices F X) + Fintype.card (Slots width extra)*chi P + chi H) := by
  classical
  obtain ⟨w,_,hw⟩ := target_word S he D hD
  let part : Slots width extra→Bool := fun i =>
    match i with
    | Sum.inl ⟨g,k⟩ => w g k
    | Sum.inr _ => false
  let CP : ∀ i : Slots width extra,P.Coloring (Fin (chi P)) :=
    fun i => chooseIntactBitColoring hbit (part i)
  obtain ⟨CH⟩ := colorable_chi H
  let K := Fin (chi (deleteVertices F X)) ⊕
    ((Slots width extra×Fin (chi P)) ⊕ Fin (chi H))
  let R : Set (OldVertices V W E width extra) := joinVertexSet X ∅
  let oldCol : (Rᶜ : Set (OldVertices V W E width extra))→K :=
    fun z => match z with
    | ⟨Sum.inl v,hv⟩ => Sum.inl (C ⟨v,hv⟩)
    | ⟨Sum.inr (Sum.inl (i,x)),_⟩ => Sum.inr (Sum.inl (i,CP i x))
    | ⟨Sum.inr (Sum.inr x),_⟩ => Sum.inr (Sum.inr (CH x))
  have oldValid : ∀ x y : (Rᶜ : Set (OldVertices V W E width extra)),
      (deleteVertices (productBase width extra F P H) R).Adj x y →
      oldCol x≠oldCol y := by
    rintro ⟨x|⟨⟨i,x⟩|x⟩,hx⟩ ⟨y|⟨⟨j,y⟩|y⟩,hy⟩ hadj hcol
    · exact C.valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) hadj (Sum.inl.inj hcol)
    · cases hcol
    · cases hcol
    · cases hcol
    · have eqij : i=j := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hcol))
      subst j
      rcases hadj with h|h
      · exact h rfl
      · exact (CP i).valid h (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hcol)))
    · cases (Sum.inr.inj hcol)
    · cases hcol
    · cases (Sum.inr.inj hcol)
    · exact CH.valid hadj (Sum.inr.inj (Sum.inr.inj hcol))
  let oldC : (deleteVertices (productBase width extra F P H) R).Coloring K :=
    SimpleGraph.Coloring.mk oldCol (fun h => oldValid _ _ h)
  have canColor (a : ProductVertex S) :
      ∃ c : K, ∀ z : (Rᶜ : Set (OldVertices V W E width extra)),
        z.val∈productNeighbors (E:=E) S Q β extra a → oldC z≠c := by
    by_cases hactive : Active a.val w
    · obtain ⟨v,hv⟩ := hserved (label S a.val) (hw a.val a.property hactive)
      refine ⟨Sum.inl (C v),?_⟩
      rintro ⟨x|x,hx⟩ hadj hcolor
      · exact hadj (hv ⟨x,hx⟩ (Sum.inl.inj hcolor))
      · rcases x with ⟨i,x⟩|x <;> cases hcolor
    · obtain ⟨g,k,hno⟩ := inactive_bit_nonadjacent (E:=E) S Q β extra a w hactive
      let i : Slots width extra := Sum.inl ⟨g,k⟩
      obtain ⟨v,hv⟩ := chosenIntactBitServed hbit (part i)
      refine ⟨Sum.inr (Sum.inl (i,CP i v)),?_⟩
      rintro ⟨x|x,hx⟩ hadj hcolor
      · cases hcolor
      · rcases x with ⟨j,x⟩|x
        · have e : j=i := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hcolor))
          subst j
          have hc : CP i x=CP i v := congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hcolor))
          exact hno x (hv x hc) hadj
        · cases (Sum.inr.inj hcolor)
  choose c hc using canColor
  have hex := extend_after_deletion R (∅ : Set (ProductVertex S)) oldC
    (fun a => c a.val) (fun a z => hc a.val z)
  obtain ⟨col⟩ := hex
  have hcard : Fintype.card K =
      chi (deleteVertices F X)+Fintype.card (Slots width extra)*chi P+chi H := by
    simp [K,Nat.add_assoc]
  rw [←hcard]
  exact col.colorable

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.JoinExtension
section
namespace DoubleCritical

universe u v w
variable {V : Type u} {W : Type v} {A : Type w}

def joinExtensionNeighborhood (N : A→Set V) (a : A) : Set (V⊕W) :=
    joinVertexSet (N a) Set.univ

def joinExtensionIso (P : SimpleGraph V) (H : SimpleGraph W) (N : A→Set V) :
    extensionGraph (join P H) (joinExtensionNeighborhood N) ≃g join (extensionGraph P N) H where
  toEquiv := {
    toFun := fun x=>match x with
      | Sum.inl (Sum.inl v)=>Sum.inl (Sum.inl v)
      | Sum.inl (Sum.inr w)=>Sum.inr w
      | Sum.inr a=>Sum.inl (Sum.inr a)
    invFun := fun x=>match x with
      | Sum.inl (Sum.inl v)=>Sum.inl (Sum.inl v)
      | Sum.inr w=>Sum.inl (Sum.inr w)
      | Sum.inl (Sum.inr a)=>Sum.inr a
    left_inv := by rintro ((x|y)|z) <;> rfl
    right_inv := by rintro ((x|y)|z) <;> rfl }
  map_rel_iff' := by
    rintro ((x|y)|z) ((a|b)|c) <;> rfl

theorem extension_new_vertex_critical (P : SimpleGraph V) [Finite V] [Finite A]
    (N : A→Set V) (h : IsExtension P N) (a : A) :
    chi (deleteVertices (extensionGraph P N) {Sum.inr a})+1=chi (extensionGraph P N) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite A
  obtain ⟨z,hz⟩ := h.2.1 a
  have hpair := h.2.2.2.2 a z hz
  have hup := chi_delete_singleton_le_pair (extensionGraph P N) (Sum.inr a) (Sum.inl z)
  have hlo := chi_delete_singleton_bound (extensionGraph P N) (Sum.inr a)
  omega

theorem extension_join_other (P : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] [Finite A] (N : A→Set V)
    (hP : IsExtension P N) (hH : VertexCritical H) :
    IsExtension (join P H) (joinExtensionNeighborhood N) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite A
  let J := join P H
  let E := extensionGraph J (joinExtensionNeighborhood N)
  let Q := extensionGraph P N
  let e := joinExtensionIso P H N
  have hchi : chi E=chi Q+chi H := (chi_congr e).trans (chi_join Q H)
  have hJ : chi J=chi P+chi H := chi_join P H
  have hextra : chi E=chi J+1 := by
    rw [hchi,hJ,hP.2.2.2.1]; omega
  refine ⟨hP.1,?_,vertexCritical_join P H hP.2.2.1 hH,hextra,?_⟩
  · intro a
    obtain ⟨z,hz⟩ := hP.2.1 a
    exact ⟨Sum.inl z,hz⟩
  · intro a z hz
    cases z with
    | inl x =>
      have he := chi_delete_pair_congr e (Sum.inr a) (Sum.inl (Sum.inl x))
      change chi (deleteVertices E {Sum.inr a,Sum.inl (Sum.inl x)})=
        chi (deleteVertices (join Q H) {Sum.inl (Sum.inr a),Sum.inl (Sum.inl x)}) at he
      rw [chi_delete_join_pair_left] at he
      have hpair : chi (deleteVertices Q {Sum.inr a,Sum.inl x})+2=chi Q :=
        hP.2.2.2.2 a x hz
      change chi (deleteVertices E {Sum.inr a,Sum.inl (Sum.inl x)})+2=chi E
      calc
        chi (deleteVertices E {Sum.inr a,Sum.inl (Sum.inl x)})+2 =
            (chi (deleteVertices Q {Sum.inr a,Sum.inl x}) + chi H)+2 := by rw [he]
        _ = (chi (deleteVertices Q {Sum.inr a,Sum.inl x})+2) + chi H :=
            Nat.add_right_comm _ _ _
        _ = chi Q + chi H := by rw [hpair]
        _ = chi E := hchi.symm
    | inr y =>
      have he := chi_delete_pair_congr e (Sum.inr a) (Sum.inl (Sum.inr y))
      change chi (deleteVertices E {Sum.inr a,Sum.inl (Sum.inr y)})=
        chi (deleteVertices (join Q H) {Sum.inl (Sum.inr a),Sum.inr y}) at he
      rw [chi_delete_join_pair_cross] at he
      have ha : chi (deleteVertices Q {Sum.inr a})+1=chi Q :=
        extension_new_vertex_critical P N hP a
      have hy : chi (deleteVertices H {y})+1=chi H := hH.2 y
      change chi (deleteVertices E {Sum.inr a,Sum.inl (Sum.inr y)})+2=chi E
      calc
        chi (deleteVertices E {Sum.inr a,Sum.inl (Sum.inr y)})+2 =
            (chi (deleteVertices Q {Sum.inr a}) + chi (deleteVertices H {y}))+2 := by
          rw [he]
        _ = (chi (deleteVertices Q {Sum.inr a})+1) + (chi (deleteVertices H {y})+1) :=
            Nat.add_add_add_comm (chi (deleteVertices Q {Sum.inr a}))
              (chi (deleteVertices H {y})) 1 1
        _ = chi Q + chi H := by rw [ha,hy]
        _ = chi E := hchi.symm

theorem bit_property_join_extension (P : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (β : V→Bool) (hbit : BitProperty P β) (hH : VertexCritical H) :
    IsExtension (join P H) (joinExtensionNeighborhood (bitNeighborhood β)) :=
    extension_join_other P H (bitNeighborhood β) (bitProperty_extension P β hbit) hH

end DoubleCritical
end

