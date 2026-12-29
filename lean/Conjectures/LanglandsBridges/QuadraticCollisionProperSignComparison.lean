import Mathlib

namespace QCP
noncomputable section
open Module Submodule LinearMap.BilinForm
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {Q : QuadraticForm k V} {r : ℕ}

def family (Q : QuadraticForm k V) (r : ℕ) :=
  {U : Submodule k V | finrank k U = r ∧ ∀ x ∈ U, Q x = 0}

def next {Q : QuadraticForm k V} {r : ℕ} (U W : ↥(family Q r)) :=
  finrank k ↥(U.val ⊓ W.val) + 1 = r

omit [FiniteDimensional k V] in
lemma plus (Q : QuadraticForm k V) (x y : V) :
    Q (x+y) = Q x + Q y + Q.polarBilin x y := QuadraticMap.map_add _ _ _

omit [FiniteDimensional k V] in
lemma symmetry (Q : QuadraticForm k V) (x y : V) :
    Q.polarBilin x y = Q.polarBilin y x := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, add_comm x y]
  ring

omit [FiniteDimensional k V] in
lemma expand_iso {U : Submodule k V} {x : V} (h : ∀ a ∈ U, Q a = 0)
    (hx : Q x = 0) (ho : ∀ a ∈ U, Q.polarBilin a x = 0) :
    ∀ b ∈ U ⊔ k ∙ x, Q b = 0 := by
  intro b hb
  obtain ⟨a,ha,z,hz,rfl⟩ := Submodule.mem_sup.mp hb
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [plus, h a ha, QuadraticMap.map_smul, hx, map_smul, ho a ha, smul_zero, smul_zero,
    zero_add, zero_add]

omit [FiniteDimensional k V] in
lemma iso_orth {U : Submodule k V} (h : ∀ a ∈ U, Q a = 0) :
    U ≤ orthogonal Q.polarBilin U := by
  intro x hx
  rw [mem_orthogonal_iff]
  intro a ha
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    h _ (U.add_mem ha hx), h a ha, h x hx, sub_zero]

lemma outside {U W : Submodule k V} (h : finrank k U < finrank k W) :
    ∃ x ∈ W, x ∉ U := by
  by_contra! h'
  exact not_le.mpr h (finrank_mono (show W ≤ U from fun a ha => h' a ha))

open Polynomial in
omit [FiniteDimensional k V] in
lemma quadratic_zero [IsAlgClosed k] (Q : QuadraticForm k V) (x y : V) (hx : Q x ≠ 0) :
    ∃ t : k, Q (y + t • x) = 0 := by
  let P := C (Q x) * X^2 + C (Q.polarBilin y x) * X + C (Q y)
  have hn : P.natDegree = 2 := Polynomial.natDegree_quadratic hx
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P
    (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hn]; decide)))
  simp [Polynomial.IsRoot,P] at ht
  refine ⟨t, ?_⟩
  rw [plus, QuadraticMap.map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [QuadraticMap.polarBilin_apply_apply]
  linear_combination ht

lemma exists_iso [IsAlgClosed k] (hd : finrank k V = 2*r)
    (hn : Q.polarBilin.Nondegenerate) :
    Nonempty ↥(family Q r) := by
  suffices h : ∀ d, d ≤ r → ∃ U : Submodule k V, finrank k U = d ∧ ∀ x ∈ U, Q x = 0 by
    obtain ⟨U,hu⟩ := h r le_rfl
    exact ⟨⟨U,hu⟩⟩
  intro d
  induction d with
  | zero =>
    exact fun _ => ⟨⊥,by simp,by simp⟩
  | succ d ih =>
    intro hr
    obtain ⟨U,hu,h⟩ := ih (by omega)
    have hdim : finrank k ↥(orthogonal Q.polarBilin U) = 2*r - d := by
      rw [finrank_orthogonal hn,hd,hu]
    obtain ⟨x,hx,hx'⟩ := outside (U := U) (W := orthogonal Q.polarBilin U) (by omega)
    have ex : ∃ z ∈ orthogonal Q.polarBilin U, z ∉ U ∧ Q z = 0 := by
      by_cases he : Q x = 0
      · exact ⟨x,hx,hx',he⟩
      obtain ⟨y,hy,hy'⟩ := outside (U := U ⊔ k ∙ x) (W := orthogonal Q.polarBilin U)
        (by rw [finrank_sup_span_singleton hx']; omega)
      obtain ⟨t,ht⟩ := quadratic_zero Q x y he
      refine ⟨y + t • x, Submodule.add_mem _ hy (Submodule.smul_mem _ t hx), ?_, ht⟩
      intro he'
      apply hy'
      exact Submodule.mem_sup.mpr ⟨_, he', -(t • x),
        Submodule.neg_mem _ (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩), by abel⟩
    obtain ⟨z,hz,hz',hz0⟩ := ex
    exact ⟨U ⊔ k ∙ z, by rw [finrank_sup_span_singleton hz',hu],
      expand_iso h hz0 (mem_orthogonal_iff.mp hz)⟩

lemma selfdual (hd : finrank k V = 2*r) (hn : Q.polarBilin.Nondegenerate)
    (U : ↥(family Q r)) : U.val = orthogonal Q.polarBilin U.val := by
  apply eq_of_le_of_finrank_le (iso_orth U.property.2)
  rw [finrank_orthogonal hn,hd,U.property.1]
  omega

end
end QCP

namespace QCP
noncomputable section
open Module Submodule LinearMap.BilinForm
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {Q : QuadraticForm k V} {r : ℕ}

def wall (U : ↥(family Q r)) (x : V) := U.val ⊓ LinearMap.ker (Q.polarBilin x)

lemma wall_rank (hd : finrank k V = 2*r) (hn : Q.polarBilin.Nondegenerate)
    (U : ↥(family Q r)) {x : V} (hx : x ∉ U.val) :
    finrank k (wall U x) + 1 = r := by
  have hn' : wall U x ≠ U.val := by
    intro e
    apply hx
    rw [selfdual hd hn U, mem_orthogonal_iff]
    intro a ha
    rw [symmetry]
    have hh : a ∈ wall U x := e.symm ▸ ha
    exact hh.2
  have hlt := finrank_lt_finrank_of_lt
    (show wall U x < U.val from lt_of_le_of_ne inf_le_left hn')
  let f := Q.polarBilin x
  have hdim := finrank_sup_add_finrank_inf_eq U.val f.ker
  have hle := (U.val ⊔ f.ker).finrank_le
  have hs := f.finrank_range_add_finrank_ker
  have hr : finrank k f.range ≤ 1 := by simpa using f.range.finrank_le
  have hu := U.property.1
  change finrank k ↥(U.val ⊔ f.ker) + finrank k (wall U x) = _ at hdim
  omega

lemma adjacent_of_wall {U W : ↥(family Q r)} {x : V} (hx : finrank k (wall U x) + 1 = r)
    (h : wall U x ≤ W.val) (he : W.val ≠ U.val) : next U W := by
  have hlt : U.val ⊓ W.val < U.val := by
    apply lt_of_le_of_ne inf_le_left
    intro e
    exact he (eq_of_le_of_finrank_le (inf_eq_left.mp e)
      (by rw [U.property.1,W.property.1])).symm
  have hh := finrank_lt_finrank_of_lt hlt
  have hl := finrank_mono (show wall U x ≤ U.val ⊓ W.val from le_inf inf_le_left h)
  have hu := U.property.1
  unfold next
  omega

lemma advance (hd : finrank k V = 2*r) (hn : Q.polarBilin.Nondegenerate)
    (U W : ↥(family Q r)) (hne : U ≠ W) :
    ∃ U' : ↥(family Q r), next U U' ∧ U.val ⊓ W.val < U'.val ⊓ W.val := by
  have ex : ∃ x ∈ W.val, x ∉ U.val := by
    by_contra! h
    apply hne
    exact Subtype.ext (eq_of_le_of_finrank_le (show W.val ≤ U.val from fun a ha => h a ha)
      (by rw [U.property.1,W.property.1])).symm
  obtain ⟨x,hx,hx'⟩ := ex
  let H := wall U x
  have hH : H ≤ U.val := inf_le_left
  have hxH : x ∉ H := fun h => hx' (hH h)
  have hr := wall_rank hd hn U hx'
  let U' : ↥(family Q r) := ⟨H ⊔ k ∙ x, by
    refine ⟨?_, expand_iso (fun a ha => U.property.2 a (hH ha)) (W.property.2 x hx) ?_⟩
    · rw [finrank_sup_span_singleton hxH]
      exact hr
    · intro a ha
      rw [symmetry]
      exact ha.2⟩
  have hm : x ∈ U'.val := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  refine ⟨U', adjacent_of_wall hr le_sup_left (fun e => hx' (e ▸ hm)), ?_⟩
  apply lt_of_le_of_ne
  · refine le_inf ?_ inf_le_right
    intro a ha
    exact Submodule.mem_sup_left ⟨ha.1, mem_orthogonal_iff.mp (iso_orth W.property.2 ha.2) x hx⟩
  · intro e
    have h : x ∈ U'.val ⊓ W.val := ⟨hm,hx⟩
    rw [← e] at h
    exact hx' h.1

lemma sign_path {F : Type} [AddCommGroup F] (hd : finrank k V = 2*r)
    (hn : Q.polarBilin.Nondegenerate) (C : ↥(family Q r) → F)
    (hc : ∀ U W, next U W → C U + C W = 0)
    (U W : ↥(family Q r)) : C U = C W ∨ C U = -C W := by
  suffices h : ∀ d : ℕ, ∀ Y : ↥(family Q r),
      r ≤ finrank k ↥(Y.val ⊓ W.val) + d → C Y = C W ∨ C Y = -C W from
    h r U (Nat.le_add_left _ _)
  intro d
  induction d with
  | zero =>
    intro Y he
    have e : Y.val ⊓ W.val = Y.val :=
      eq_of_le_of_finrank_le inf_le_left (by rw [Y.property.1]; simpa using he)
    have e' : Y = W := Subtype.ext (eq_of_le_of_finrank_le (inf_eq_left.mp e)
      (by rw [W.property.1,Y.property.1]))
    exact Or.inl (congrArg C e')
  | succ d ih =>
    intro Y he
    by_cases e : Y = W
    · exact Or.inl (congrArg C e)
    obtain ⟨Z,ha,hdim⟩ := advance hd hn Y W e
    have hz := finrank_lt_finrank_of_lt hdim
    have e₁ := eq_neg_of_add_eq_zero_left (hc Y Z ha)
    rcases ih Z (by omega) with h | h
    · exact Or.inr (e₁.trans (congrArg Neg.neg h))
    · exact Or.inl (by rw [e₁,h,neg_neg])

lemma comparison_bijective {E T H : Type} [Field E] [AddCommGroup T] [Module E T]
    [AddCommGroup H] [Module E H] (hd : finrank k V = 2*r) (hn : Q.polarBilin.Nondegenerate)
    (C : ↥(family Q r) → T →ₗ[E] H) (hc : ∀ U W, next U W → C U + C W = 0)
    (hker : ∀ x, (∀ U, C U x = 0) → x = 0)
    (hspan : (⨆ U, LinearMap.range (C U)) = ⊤)
    (U : ↥(family Q r)) : Function.Bijective (C U) := by
  constructor
  · intro a b he
    apply sub_eq_zero.mp
    let x := a-b
    have hx : C U x = 0 := by rw [show x = a-b from rfl,map_sub,he,sub_self]
    apply hker x
    intro W
    rcases sign_path hd hn C hc W U with h | h
    · rw [h,hx]
    · rw [h, LinearMap.neg_apply,hx,neg_zero]
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hspan]
    apply iSup_le
    intro W
    rintro _ ⟨x,rfl⟩
    rcases sign_path hd hn C hc W U with h | h
    · exact ⟨x,by rw [h]⟩
    · exact ⟨-x,by rw [h, LinearMap.neg_apply, map_neg]⟩

end
end QCP

namespace QCP
noncomputable section
open Finset

variable {k : Type} [Field k] {r p : ℕ}

abbrev Col (r : ℕ) (k : Type) := Fin (2*r) → k
def unit (k : Type) [Field k] (i : Fin (2*r)) : Col r k := Pi.single i 1

def form (p r : ℕ) (k : Type) [Field k] : QuadraticForm k (Col r k) :=
  let f : Fin (2*r) → Col r k →ₗ[k] k := LinearMap.proj
  if p = 2 then ∑ i, ∑ j, if i < j then QuadraticMap.linMulLin (f i) (f j) else 0
  else ∑ i, QuadraticMap.linMulLin (f i) (f i)

lemma form_eval (x : Col r k) :
    form p r k x = if p = 2 then ∑ i, ∑ j, if i < j then x i * x j else 0
      else ∑ i, (x i)^2 := by
  unfold form
  split
  · simp
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    split <;> simp
  · simp [sq]

lemma polar_two (x y : Col r k) :
    (form 2 r k).polarBilin x y = (∑ i, x i)*(∑ j, y j) - ∑ i, x i * y i := by
  have e : (form 2 r k).polarBilin x y =
      (∑ i, ∑ j, if i < j then x i * y j else 0) +
      (∑ i, ∑ j, if i < j then y i * x j else 0) := by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, form_eval,
      ite_true, Pi.add_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    split <;> ring
  rw [e, Finset.sum_comm (f := fun i j => if i < j then y i * x j else 0),
    Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, eq_sub_iff_add_eq]
  calc
    _ = (∑ j, (((if i < j then x i * y j else 0) + (if j < i then y j * x i else 0)) +
        (if i = j then x i * y j else 0))) := by
      conv_rhs => rw [Finset.sum_add_distrib]
      simp
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h|h|h
      · simp [h,h.ne,h.not_gt]
      · simp [h]
      · simp [h,h.ne.symm,h.not_gt,mul_comm]

lemma polar_three (x y : Col r k) :
    (form 3 r k).polarBilin x y = 2 * ∑ i, x i * y i := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, form_eval,
    show (3:ℕ) ≠ 2 by decide, ite_false, Pi.add_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

lemma polar_unit2 (x : Col r k) (i : Fin (2*r)) :
    (form 2 r k).polarBilin x (unit k i) = (∑ j, x j) - x i := by
  rw [polar_two]
  simp [unit,Pi.single_apply]

lemma polar_unit3 (x : Col r k) (i : Fin (2*r)) :
    (form 3 r k).polarBilin x (unit k i) = 2*x i := by
  rw [polar_three]
  simp [unit,Pi.single_apply]

lemma unit_value2 (i : Fin (2*r)) : form 2 r k (unit k i) = 0 := by
  rw [form_eval, ite_eq_left rfl]
  refine sum_eq_zero fun j _ => sum_eq_zero fun l _ => ?_
  by_cases hj : j = i
  · subst j
    by_cases hl : l = i <;> simp [hl,unit]
  · simp [hj,unit,Pi.single_apply]

lemma unit_value3 (i : Fin (2*r)) : form 3 r k (unit k i) = 1 := by
  simp [form_eval,unit,Pi.single_apply,ite_pow]

lemma nondegenerate [CharP k p] (hp : p = 2 ∨ p = 3) :
    (form p r k).polarBilin.Nondegenerate := by
  have hleft : ∀ x : Col r k, (∀ y, (form p r k).polarBilin x y = 0) → x = 0 := by
    intro x hx
    rcases hp with rfl | rfl
    · have h (i : Fin (2*r)) : x i = ∑ j, x j := by
        have e := hx (unit k i)
        rw [polar_unit2] at e
        exact (sub_eq_zero.mp e).symm
      have he : ∑ j, x j = 0 := by
        calc
          _ = ∑ _i : Fin (2*r), (∑ j, x j) := sum_congr rfl (fun i _ => h i)
          _ = 0 := by
            rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
              Nat.cast_mul, CharP.cast_eq_zero k 2, zero_mul, zero_mul]
      exact funext fun i => (h i).trans he
    · have h2 : (2 : k) ≠ 0 := by
        have h3 := CharP.cast_eq_zero k 3
        norm_num at h3
        intro h
        apply one_ne_zero (α := k)
        linear_combination h3 - h
      funext i
      have e := hx (unit k i)
      rw [polar_unit3] at e
      exact (mul_eq_zero.mp e).resolve_left h2
  exact ⟨hleft, fun x hx => hleft x (fun y => by rw [symmetry, hx])⟩

end
end QCP

namespace QCP
noncomputable section
open Module Equiv Submodule LinearMap.BilinForm
variable {k : Type} [Field k] {r p : ℕ} {i j : Fin (2*r)}

def axis (k : Type) [Field k] (i j : Fin (2*r)) : Col r k := unit k i - unit k j

def flipLin (k : Type) [Field k] (i j : Fin (2*r)) :
    Col r k ≃ₗ[k] Col r k where
  toFun x := fun l => x (Equiv.swap i j l)
  invFun x := fun l => x (Equiv.swap i j l)
  left_inv x := by ext l; simp
  right_inv x := by ext l; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flip_eq (hij : i ≠ j) (x : Col r k) :
    flipLin k i j x = x + (x j - x i) • axis k i j := by
  funext l
  change x (Equiv.swap i j l) = _
  by_cases hi : l = i
  · subst l
    simp [axis,unit,hij]
  by_cases hj : l = j
  · subst l
    simp [axis,unit,hij.symm]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  simp [axis,unit,hi,hj]

lemma axis_value (k : Type) [Field k] [CharP k p] (hp : p = 2 ∨ p = 3) (hij : i ≠ j) :
    form p r k (axis k i j) ≠ 0 ∧
    ∀ x, (form p r k).polarBilin x (axis k i j) =
      (x i - x j) * form p r k (axis k i j) := by
  have eq : form p r k (axis k i j) =
      form p r k (unit k i) + form p r k (unit k j) -
        (form p r k).polarBilin (unit k i) (unit k j) := by
    rw [axis, sub_eq_add_neg, plus]
    simp [sub_eq_add_neg]
  rw [eq]
  rcases hp with rfl | rfl
  · rw [unit_value2, unit_value2, polar_unit2]
    have h0 : unit k i j = 0 := by simp [unit,hij.symm]
    have h1 : ∑ l, unit k i l = 1 := by simp [unit,Pi.single_apply]
    rw [h0,h1]
    refine ⟨by simp, fun x => ?_⟩
    rw [axis, map_sub, polar_unit2, polar_unit2]
    ring
  · rw [unit_value3,unit_value3,polar_unit3]
    have h0 : unit k i j = 0 := by simp [unit,hij.symm]
    rw [h0]
    constructor
    · have h3 := CharP.cast_eq_zero k 3
      norm_num at h3
      intro h
      apply one_ne_zero (α := k)
      linear_combination h3 - h
    · intro x
      rw [axis, map_sub, polar_unit3, polar_unit3]
      ring

lemma reflect_adjacent [CharP k p] (hp : p = 2 ∨ p = 3) (hij : i ≠ j)
    (U : ↥(family (form p r k) r)) :
    ∃ W : ↥(family (form p r k) r), next U W ∧
      ∀ x, x ∈ U.val ↔ (fun l => x (Equiv.swap i j l)) ∈ W.val := by
  obtain ⟨ha,hb⟩ := axis_value k hp hij
  let f := flipLin k i j
  have hf (x : Col r k) : form p r k (f x) = form p r k x := by
    rw [show f = flipLin k i j from rfl, flip_eq hij,plus,QuadraticMap.map_smul,
      map_smul, hb,smul_eq_mul,smul_eq_mul]
    ring
  let W : ↥(family (form p r k) r) := ⟨U.val.map f.toLinearMap, by
    refine ⟨(f.submoduleMap U.val).finrank_eq.symm.trans U.property.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hf x).trans (U.property.2 x hx)⟩
  have hm (x) : x ∈ U.val ↔ f x ∈ W.val :=
    ⟨fun h => ⟨x,h,rfl⟩, fun ⟨y,hy,e⟩ => f.injective e ▸ hy⟩
  have hx : axis k i j ∉ U.val := fun h => ha (U.property.2 _ h)
  have hd : finrank k (Col r k) = 2*r := by simp [Col]
  have hwall := wall_rank hd (nondegenerate hp) U hx
  refine ⟨W, adjacent_of_wall hwall ?_ ?_, hm⟩
  · intro x h
    have he : (form p r k).polarBilin (axis k i j) x = 0 := h.2
    rw [symmetry,hb] at he
    have he' : x i = x j := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right ha)
    have hfx := (hm x).mp h.1
    change flipLin k i j x ∈ W.val at hfx
    rwa [flip_eq hij,he',sub_self,zero_smul,add_zero] at hfx
  · intro he
    have hh : axis k i j ∈ orthogonal (form p r k).polarBilin U.val := by
      rw [mem_orthogonal_iff]
      intro x h
      have hfx := (hm x).mp h
      change flipLin k i j x ∈ W.val at hfx
      rw [he,flip_eq hij] at hfx
      have hy : (x j - x i) • axis k i j ∈ U.val := by
        simpa using U.val.sub_mem hfx h
      have h0 : x j - x i = 0 := by
        by_contra hs
        exact hx ((U.val.smul_mem_iff hs).mp hy)
      rw [hb,sub_eq_zero.mp h0,sub_self,zero_mul]
    exact hx ((selfdual hd (nondegenerate hp) U).symm ▸ hh)

end
end QCP

namespace QCP
noncomputable section
open Equiv Module

variable {k E T H : Type} [Field k] [Field E] [AddCommGroup H] [Module E H]
    [AddCommGroup T] [Module E T] {n r p : ℕ}

def sg (E : Type) [Field E] (g : Perm (Fin n)) : E := ((g.sign : ℤˣ) : ℤ)

lemma swap_embedding (a : Fin n ↪ Fin (2*r)) (e : Perm (Fin n) → Perm (Fin (2*r)))
    (hin : ∀ g i, e g (a i) = a (g⁻¹ i)) (hout : ∀ g i, i ∉ Set.range a → e g i = i)
    (i j : Fin n) :
    e (Equiv.swap i j) = Equiv.swap (a i) (a j) := by
  apply Equiv.ext
  intro l
  by_cases h : l ∈ Set.range a
  · obtain ⟨u,rfl⟩ := h
    rw [hin]
    by_cases h₁ : u = i
    · subst u; simp
    by_cases h₂ : u = j
    · subst u; simp
    simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂,
      Equiv.swap_apply_of_ne_of_ne (a.injective.ne h₁) (a.injective.ne h₂)]
  · rw [hout _ _ h, Equiv.swap_apply_of_ne_of_ne]
    · exact fun he => h ⟨i,he.symm⟩
    · exact fun he => h ⟨j,he.symm⟩

lemma intertwine [CharP k p] (hp : p = 2 ∨ p = 3)
    (a : Fin n ↪ Fin (2*r)) (e : Perm (Fin n) → Perm (Fin (2*r)))
    (hin : ∀ g i, e g (a i) = a (g⁻¹ i)) (hout : ∀ g i, i ∉ Set.range a → e g i = i)
    (A : Perm (Fin n) →* Module.End E H) (B : Perm (Fin n) →* Module.End E T)
    (C : ↥(family (form p r k) r) → T →ₗ[E] H)
    (hc : ∀ U W, next U W → C U + C W = 0)
    (hm : ∀ g U W, (∀ x : Col r k, x ∈ U.val ↔ (fun l => x (e g l)) ∈ W.val) →
      ∀ x, A g (C U x) = C W (B g x))
    (U : ↥(family (form p r k) r)) (g : Perm (Fin n)) (x : T) :
    A g (C U x) = sg E g • C U (B g x) := by
  induction g using Equiv.Perm.swap_induction_on generalizing x with
  | one => simp [sg]
  | swap_mul g i j hij ih =>
    obtain ⟨W,hn,hw⟩ := reflect_adjacent hp (a.injective.ne hij) U
    have he : ∀ y, A (swap i j) (C U y) = - C U (B (swap i j) y) := by
      intro y
      rw [hm (swap i j) U W (by rw [swap_embedding a e hin hout]; exact hw),
        eq_neg_of_add_eq_zero_right (hc U W hn), LinearMap.neg_apply]
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,ih,map_smul,he]
    simp [sg, Perm.sign_swap hij]

lemma eigenspan (A : Perm (Fin n) →* Module.End E H)
    (s : Perm (Fin n) → E) (x : H) :
    x ∈ Submodule.span E {y : H | ∀ g, A g y = s g • y} ↔ ∀ g, A g x = s g • x := by
  let Y : Submodule E H :=
    { carrier := {y | ∀ g, A g y = s g • y}
      zero_mem' := by intro g; simp, add_mem' := by
        intro y z hy hz g
        rw [map_add, hy g, hz g, smul_add]
      smul_mem' := by
        intro c y hy g
        rw [map_smul, hy g, smul_comm] }
  exact ⟨fun h => Submodule.span_le.mpr (show _ ⊆ (Y : Set H) from fun _ h => h) h,
    fun h => Submodule.subset_span h⟩

lemma fixed_map (A : Perm (Fin n) →* Module.End E H)
    (B : Perm (Fin n) →* Module.End E T) (f : T →ₗ[E] H)
    (hf : Function.Bijective f) (hs : ∀ g x, A g (f x) = sg E g • f (B g x)) :
    let fix := Submodule.span E {y : T | ∀ g, B g y = y}
    let alt := Submodule.span E {x : H | ∀ g, A g x = sg E g • x}
    ∃ e : ↥fix ≃ₗ[E] ↥alt, ∀ x : ↥fix, (e x).val = f x.val := by
  intro fix alt
  have he (x) : f x ∈ alt ↔ x ∈ fix := by
    have hh : x ∈ fix ↔ ∀ g, B g x = x := by
      simpa [fix] using eigenspan B (fun _ => 1) x
    unfold alt
    rw [hh,eigenspan]
    constructor
    · intro h g
      have hn : sg E g ≠ 0 := by
        have hu : IsUnit (sg E g) := (g.sign.isUnit).map (Int.castRingHom E)
        exact hu.ne_zero
      exact hf.1 ((smul_right_injective H hn) ((hs g x).symm.trans (h g)))
    · intro h g
      rw [hs,h g]
  let φ : ↥fix →ₗ[E] ↥alt := (f.comp fix.subtype).codRestrict alt
    (fun x => (he x.val).mpr x.property)
  have hb : Function.Bijective φ := by
    constructor
    · exact fun x y h => Subtype.ext (hf.1 (congrArg Subtype.val h))
    · intro y
      obtain ⟨x,hx⟩ := hf.2 y
      exact ⟨⟨x,(he x).mp (by rw [hx]; exact y.property)⟩,Subtype.ext hx⟩
  exact ⟨LinearEquiv.ofBijective φ hb,fun x => rfl⟩

end
end QCP

namespace QCP
noncomputable section

open Equiv

private lemma count_increasing (d n : ℕ) :
    Fintype.card {w : Fin n → Fin d // StrictMono w} = d.choose n := by
  let e : {w : Fin n → Fin d // StrictMono w} ≃ (Fin n ↪o Fin d) :=
    { toFun := fun w => OrderEmbedding.ofStrictMono w.val w.property
      invFun := fun i => ⟨i,i.strictMono⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (e.trans Set.powersetCard.ofFinEmbEquiv),
    Set.powersetCard.card, Nat.card_fin]

private def signedSum {E : Type} [Field E] {n d : ℕ} (p : (Fin n → Fin d) → E)
    (w : Fin n → Fin d) :=
  ∑ g : Perm (Fin n), (((Perm.sign g : ℤˣ) : ℤ) : E) * p (w ∘ g)

private lemma signedSum_action {E : Type} [Field E] {n d : ℕ}
    (p : (Fin n → Fin d) → E) (w : Fin n → Fin d) (g : Perm (Fin n)) :
    signedSum p (w ∘ g) = (((Perm.sign g : ℤˣ) : ℤ) : E) * signedSum p w := by
  unfold signedSum
  rw [Finset.mul_sum]
  refine (Equiv.sum_comp (Equiv.mulLeft g⁻¹) _).symm.trans ?_
  refine Finset.sum_congr rfl ?_
  intro h _
  change (((Perm.sign (g⁻¹*h) : ℤˣ) : ℤ) : E) * p ((w ∘ g) ∘ (g⁻¹*h : Perm (Fin n))) = _
  have e : ((w ∘ g) ∘ (g⁻¹*h : Perm (Fin n))) = w ∘ h := by
    funext i
    simp
  rw [e,Perm.sign_mul,Perm.sign_inv,Units.val_mul,Int.cast_mul,mul_assoc]

private lemma signedSum_at {E : Type} [Field E] {n d : ℕ}
    (p : (Fin n → Fin d) → E) (hp : ∀ v, ¬ StrictMono v → p v = 0)
    (w : Fin n → Fin d) (hw : StrictMono w) :
    signedSum p w = p w := by
  unfold signedSum
  rw [Finset.sum_eq_single (1 : Perm (Fin n))]
  · simp
  · intro g _ hg
    have ng : ¬ StrictMono (w ∘ g) := by
      intro he
      have h : StrictMono g := fun _ _ e => hw.lt_iff_lt.mp (he e)
      exact hg (Equiv.ext fun i => congrFun h.eq_id i)
    rw [hp _ ng,mul_zero]
  · simp

lemma alt_eval {E H : Type} [Field E] [CharZero E] [AddCommGroup H] [Module E H]
    {n : ℕ} (A : Equiv.Perm (Fin n) →* Module.End E H)
    (t d : ℕ)
    (b : H ≃ₗ[E] ((Fin t × (Fin n → Fin d)) → E))
    (hb : ∀ g x j w, b (A g x) (j,w) = b x (j,w ∘ g)) :
    let sign := fun g : Equiv.Perm (Fin n) => (((Equiv.Perm.sign g : ℤˣ) : ℤ) : E)
    let alt := Submodule.span E {x : H | ∀ g, A g x = sign g • x}
    Module.finrank E ↥alt = t * Nat.choose d n ∧
    ∃ f : ↥alt ≃ₗ[E] ((Fin t × {w : Fin n → Fin d // StrictMono w}) → E),
      ∀ (y : ↥alt) j w, f y (j,w) = b y.val (j,w.val) := by
  classical
  intro sign alt
  let T := {w : Fin n → Fin d // StrictMono w}
  let f : ↥alt →ₗ[E] ((Fin t × T) → E) :=
    { toFun := fun x p => b x.val (p.1,p.2.val)
      map_add' := by intro x y; funext p; simp
      map_smul' := by intro a x; funext p; simp }
  have ha (x : H) (hx : x ∈ alt) (g : Perm (Fin n)) : A g x = sign g • x := by
    induction hx using Submodule.span_induction with
    | mem x h => exact h g
    | zero => rw [map_zero,smul_zero]
    | add x y _ _ h h' => rw [map_add,h,h',smul_add]
    | smul r x _ h => rw [map_smul,h,smul_comm]
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have e (g : Perm (Fin n)) (j : Fin t) (w : Fin n → Fin d) :
        b x.val (j,w ∘ g) = sign g * b x.val (j,w) := by
      rw [← hb,ha _ x.property, map_smul,Pi.smul_apply,smul_eq_mul]
    apply Subtype.ext
    apply b.injective
    change b x.val = b 0
    rw [map_zero]
    funext p
    obtain ⟨j,w⟩ := p
    change b x.val (j,w) = 0
    by_cases h : Function.Injective w
    · let g := Tuple.sort w
      have hg : StrictMono (w ∘ g) :=
        (Tuple.monotone_sort w).strictMono_of_injective (h.comp g.injective)
      have hy : b x.val (j,w ∘ g) = 0 := congrFun hx (j,⟨_,hg⟩)
      rw [e] at hy
      have hn : sign g ≠ 0 := Int.cast_ne_zero.mpr (Perm.sign g).ne_zero
      exact (mul_eq_zero.mp hy).resolve_left hn
    · obtain ⟨a,c,hac,hne⟩ := Function.not_injective_iff.mp h
      have sw : w ∘ Equiv.swap a c = w := by
        funext i
        by_cases hi : i = a
        · simp [hi,hac]
        by_cases hic : i = c
        · simp [hic,hac]
        simp [Equiv.swap_apply_of_ne_of_ne hi hic]
      have hs := e (Equiv.swap a c) j w
      have hsg : sign (Equiv.swap a c) = -1 := by simp [sign,Perm.sign_swap hne]
      rw [sw,hsg,neg_one_mul] at hs
      have hz : (2 : E) * b x.val (j,w) = 0 := by
        rw [two_mul]
        exact eq_neg_iff_add_eq_zero.mp hs
      exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hu : Function.Surjective f := by
    intro y
    let P : Fin t → (Fin n → Fin d) → E := fun j v => if h : StrictMono v then y (j,⟨v,h⟩) else 0
    let z := fun p : Fin t × (Fin n → Fin d) => signedSum (P p.1) p.2
    have hy : b.symm z ∈ alt := by
      apply Submodule.subset_span
      intro g
      apply b.injective
      funext p
      obtain ⟨j,w⟩ := p
      rw [hb,map_smul,b.apply_symm_apply,Pi.smul_apply,smul_eq_mul]
      exact signedSum_action (P j) w g
    refine ⟨⟨_,hy⟩,?_⟩
    funext p
    obtain ⟨j,w⟩ := p
    change b (b.symm z) (j,w.val) = y (j,w)
    rw [b.apply_symm_apply]
    change signedSum (P j) w.val = _
    rw [signedSum_at _ (fun v h => by simp [P,h]) _ w.property]
    simp [P,w.property]
  let e := LinearEquiv.ofBijective f ⟨hi,hu⟩
  refine ⟨?_,e,fun _ _ _ => rfl⟩
  rw [e.finrank_eq,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,count_increasing]

end
end QCP

open QCP


theorem Conjectures.LanglandsBridges.QuadraticCollisionProperSignComparison : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [CharZero E]
      (p n r : ℕ) [CharP k p],
      (p = 2 ∨ p = 3) → 2 ≤ n → n ≤ 2*r → 2*r ≤ n+1 →
      let I := Fin (2*r)
      let G := Equiv.Perm (Fin n)
      let V := I → k
      let q := fun x : V =>
        if p = 2 then (∑ i, ∑ j, if i < j then x i * x j else (0 : k))
        else ∑ i, (x i)^2
      let M := {U : Submodule k V | Module.finrank k ↥U = r ∧ ∀ x ∈ U, q x = 0}
      let nextTo := fun U W : ↥M =>
        Module.finrank k ↥(U.val ⊓ W.val) + 1 = r
      let sign := fun g : G => (((Equiv.Perm.sign g : ℤˣ) : ℤ) : E)
      ∀ (a : Fin n ↪ I) (e : G → Equiv.Perm I),
        (∀ g i, e g (a i) = a (g⁻¹ i)) →
        (∀ g i, i ∉ Set.range a → e g i = i) →
        let moved := fun (g : G) (U W : ↥M) =>
          ∀ x : V, (x ∈ U.val ↔ (fun i => x (e g i)) ∈ W.val)
        ∀ (H T : Type) [AddCommGroup H] [Module E H] [AddCommGroup T] [Module E T]
          (A : G →* Module.End E H) (B : G →* Module.End E T)
          (C : ↥M → T →ₗ[E] H),
          (∀ U W, nextTo U W → C U + C W = 0) →
          (∀ x : T, (∀ U, C U x = 0) → x = 0) →
          (⨆ U, LinearMap.range (C U)) = ⊤ →
          (∀ g U W, moved g U W → ∀ x, A g (C U x) = C W (B g x)) →
          let fix := Submodule.span E {y : T | ∀ g, B g y = y}
          let alt := Submodule.span E {x : H | ∀ g, A g x = sign g • x}
          Nonempty ↥M ∧
          (∀ U, Function.Bijective (C U) ∧
            (∀ g x, A g (C U x) = sign g • C U (B g x)) ∧
            (∃ f : ↥fix ≃ₗ[E] ↥alt, ∀ x : ↥fix, (f x).val = C U x.val)) ∧
          (∀ t d : ℕ,
            let W := Fin t × (Fin n → Fin d)
            ∀ b : H ≃ₗ[E] (W → E),
              (∀ g x j w, b (A g x) (j,w) = b x (j,w ∘ g)) →
              Module.finrank E ↥fix = t * Nat.choose d n ∧
              ∀ U : ↥M,
                ∃ f : ↥fix ≃ₗ[E] ((Fin t × {w : Fin n → Fin d // StrictMono w}) → E),
                  ∀ (y : ↥fix) j w, f y (j,w) = b (C U y.val) (j,w.val))) := by
  classical
  intro k E _ _ _ _ p n r _ hp _ _ _ I G V q
  have hq : q = ⇑(form p r k) := funext (fun x => (form_eval x).symm)
  rw [hq]
  intro M nextTo sign a e hin hout moved H T _ _ _ _ A B C hc hker hspan hm fix alt
  have hd : Module.finrank k (Col r k) = 2*r := by simp [Col]
  have hn : (form p r k).polarBilin.Nondegenerate := nondegenerate hp
  have hb (U : ↥M) : Function.Bijective (C U) := comparison_bijective hd hn C hc hker hspan U
  have hi (U : ↥M) : ∀ g x, A g (C U x) = sign g • C U (B g x) :=
    intertwine hp a e hin hout A B C hc hm U
  have he (U : ↥M) : ∃ f : ↥fix ≃ₗ[E] ↥alt, ∀ x : ↥fix, (f x).val = C U x.val :=
    fixed_map A B (C U) (hb U) (hi U)
  have hM : Nonempty ↥M := exists_iso hd hn
  refine ⟨hM, fun U => ⟨hb U,hi U,he U⟩, ?_⟩
  intro t d W b h
  obtain ⟨hr,f,hf⟩ := alt_eval A t d b h
  constructor
  · obtain ⟨U⟩ := hM
    obtain ⟨l,_⟩ := he U
    exact l.finrank_eq.trans hr
  · intro U
    obtain ⟨l,hl⟩ := he U
    refine ⟨l.trans f, fun y j w => ?_⟩
    rw [LinearEquiv.trans_apply,hf,hl]
