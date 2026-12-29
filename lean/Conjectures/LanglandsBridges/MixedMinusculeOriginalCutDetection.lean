import Mathlib

/- The quadratic geometry below is adapted from the verified proof of
Conjectures.LanglandsBridges.QuadraticCollisionProperSignComparison. -/

namespace MixedCutGeometry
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
end MixedCutGeometry

namespace MixedCutGeometry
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
end MixedCutGeometry

namespace MixedCutGeometry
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
end MixedCutGeometry

namespace MixedCutGeometry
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
end MixedCutGeometry

namespace MixedCutGeometry
noncomputable section
open Equiv Module

variable {k E T H : Type} [Field k] [Field E] [AddCommGroup H] [Module E H]
    [AddCommGroup T] [Module E T] {n r p : ℕ}

def sg (E : Type) [Field E] (g : Perm (Fin n)) : E := ((g.sign : ℤˣ) : ℤ)

end
end MixedCutGeometry

open Module Submodule LinearMap.BilinForm MixedCutGeometry in
private theorem mcCompl {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {Q : QuadraticForm k V} {r : ℕ}
    (hd : finrank k V = 2*r) (hn : Q.polarBilin.Nondegenerate) (U : ↥(family Q r)) :
    ∃ W : ↥(family Q r), IsCompl U.val W.val := by
  classical
  have ex : ∃ d : ℕ, ∃ W : ↥(family Q r), finrank k ↥(U.val ⊓ W.val) = d :=
    ⟨_, U, rfl⟩
  obtain ⟨W, hw⟩ := Nat.find_spec ex
  refine ⟨W, (Submodule.isCompl_iff_disjoint _ _ ?_).mpr ?_⟩
  · rw [hd, U.property.1, W.property.1, two_mul]
  rw [Submodule.disjoint_def]
  intro v hv hu
  by_contra hv0
  have hvU := mem_orthogonal_iff.mp (iso_orth U.property.2 hv)
  have hvW := mem_orthogonal_iff.mp (iso_orth W.property.2 hu)
  obtain ⟨y, hy⟩ : ∃ y, Q.polarBilin y v ≠ 0 := by
    by_contra! he
    exact hv0 (hn.2 v he)
  let x := y + (-(Q y / Q.polarBilin y v)) • v
  have hx : Q x = 0 := by
    unfold x
    rw [MixedCutGeometry.plus, QuadraticMap.map_smul, U.property.2 v hv, smul_zero, add_zero,
      map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hy, add_neg_cancel]
  have hxv : Q.polarBilin x v ≠ 0 := by
    unfold x
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hvU v hv,
      smul_zero, add_zero]
    exact hy
  have hxW : x ∉ W.val := fun h => hxv (hvW x h)
  let Z := wall W x
  have hz : Z ≤ W.val := inf_le_left
  have hxZ : x ∉ Z := fun h => hxW (hz h)
  let W' : ↥(family Q r) := ⟨Z ⊔ k ∙ x, by
    refine ⟨?_, expand_iso (fun a ha => W.property.2 a (hz ha)) hx ?_⟩
    · rw [finrank_sup_span_singleton hxZ]
      exact wall_rank hd hn W hxW
    · intro a ha
      rw [MixedCutGeometry.symmetry]
      exact ha.2⟩
  have hlt : U.val ⊓ W'.val < U.val ⊓ W.val := by
    apply lt_of_le_of_ne
    · intro z h
      refine ⟨h.1, ?_⟩
      obtain ⟨w, hwz, u, hu', he⟩ := Submodule.mem_sup.mp h.2
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu'
      have he' := hvU z h.1
      rw [← he, map_add, LinearMap.add_apply, hvW w (hz hwz), zero_add, map_smul,
        LinearMap.smul_apply, smul_eq_mul] at he'
      have ha := (mul_eq_zero.mp he').resolve_right hxv
      rw [← he, ha, zero_smul, add_zero]
      exact hz hwz
    · intro he
      have hv' : v ∈ U.val ⊓ W'.val := he.symm ▸ (show v ∈ U.val ⊓ W.val from ⟨hv,hu⟩)
      have hx' : x ∈ W'.val := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      exact hxv (mem_orthogonal_iff.mp (iso_orth W'.property.2 hv'.2) x hx')
  have hm : Nat.find ex ≤ finrank k ↥(U.val ⊓ W'.val) := Nat.find_min' ex ⟨W', rfl⟩
  exact (not_lt_of_ge (hw.symm ▸ hm)) (finrank_lt_finrank_of_lt hlt)

open Equiv MixedCutGeometry in
private theorem mcMove {k E H T : Type} [Field k] [CharP k 2] [Field E] {r : ℕ}
    [AddCommGroup H] [Module E H] [AddCommGroup T] [Module E T]
    (Γ : Subgroup (Perm (Fin (2*r)))) (A : Γ →* Module.End E H) (B : Γ →* Module.End E T)
    (C : ↥(family (form 2 r k) r) → T →ₗ[E] H)
    (hc : ∀ U W, MixedCutGeometry.next U W → C U + C W = 0)
    (hm : ∀ (g : Γ) U W, (∀ x : Col r k, x ∈ U.val ↔ (fun i => x (g.val⁻¹ i)) ∈ W.val) →
      ∀ x, A g (C U x) = C W (B g x))
    (U : ↥(family (form 2 r k) r)) (g : Γ) (x : T) :
    A g (C U x) = (((Equiv.Perm.sign g.val : ℤˣ) : ℤ) : E) • C U (B g x) := by
  classical
  have transport (s : Perm (Fin (2*r))) :
      ∃ W : ↥(family (form 2 r k) r),
        (∀ y : Col r k, y ∈ U.val ↔ (fun i => y (s⁻¹ i)) ∈ W.val) ∧
        C W = sg E s • C U := by
    induction s using Equiv.Perm.swap_induction_on with
    | one => exact ⟨U, fun y => by simp, by simp [sg]⟩
    | swap_mul s i j hij ih =>
      obtain ⟨W, hw, hcw⟩ := ih
      obtain ⟨V, hn, hv⟩ := MixedCutGeometry.reflect_adjacent (Or.inl rfl) hij W
      refine ⟨V, ?_, ?_⟩
      · intro y
        simpa [Perm.mul_apply] using (hw y).trans (hv (fun l => y (s⁻¹ l)))
      · rw [eq_neg_of_add_eq_zero_right (hc W V hn), hcw]
        simp [sg, Perm.sign_swap hij]
  obtain ⟨V, hv, hcv⟩ := transport g.val
  rw [hm g U V hv, hcv, LinearMap.smul_apply]
  rfl

private theorem mcDetect {E H T O Z Y P Γ : Type} [Field E] [CharZero E] [Group Γ] [Finite Γ]
    [AddCommGroup H] [Module E H] [AddCommGroup T] [Module E T]
    [AddCommGroup O] [Module E O] [AddCommGroup Z] [Module E Z] [AddCommGroup Y] [Module E Y]
    (parts : P → Prop) (block : P → Γ → Prop)
    (sgn : Γ → E) (hn : ∀ g, sgn g ≠ 0)
    (A : Γ →* Module.End E H) (B : Γ →* Module.End E T) (R : Γ →* Module.End E O)
    (C : T →ₗ[E] H) (u : H →ₗ[E] T) (v : Z →ₗ[E] Y)
    (f : H →ₗ[E] Z) (h : T →ₗ[E] Y) (j : O →ₗ[E] T)
    (hinj : Function.Injective C) (hs : ∀ g x, A g (C x) = sgn g • C (B g x))
    (hinv : ∀ x, C (u x) = x) (hcomp : h.comp u = v.comp f)
    (hker : LinearMap.ker h = LinearMap.range j)
    (hj : ∀ g x, B g (j x) = j (R g x))
    (hr : ∀ p, parts p → ∀ x, (∀ g, block p g → R g x = x) → x = 0) :
    Set.InjOn f (Submodule.span E {x : H | ∃ p, parts p ∧
      ∀ g, block p g → A g x = sgn g • x}) := by
  classical
  let _ := Fintype.ofFinite Γ
  obtain ⟨s,hsect⟩ := j.rangeRestrict.exists_rightInverse_of_surjective j.range_rangeRestrict
  obtain ⟨σ,hσ⟩ := s.exists_extend
  have hsec (x : T) (hx : x ∈ LinearMap.range j) : j (σ x) = x := by
    let y : LinearMap.range j := ⟨x,hx⟩
    have h₁ : σ x = s y := DFunLike.congr_fun hσ y
    have h₂ : j.rangeRestrict (s y) = y := DFunLike.congr_fun hsect y
    rw [h₁]
    exact congrArg Subtype.val h₂
  let S : T →ₗ[E] O := ∑ g : Γ, (R g).comp (σ.comp (B g⁻¹))
  have hsum (x : T) : S x = ∑ g : Γ, R g (σ (B g⁻¹ x)) := by
    simp only [S, LinearMap.sum_apply, LinearMap.comp_apply]
  have hact (a : Γ) (x : T) : R a (S x) = S (B a x) := by
    rw [hsum, hsum, map_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft a)
    intro g
    change R a (R g (σ (B g⁻¹ x))) = R (a*g) (σ (B (a*g)⁻¹ (B a x)))
    rw [map_mul R, ← mul_apply_eq_comp (B _) (B a), ← map_mul B,
      mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, mul_apply_eq_comp]
  have hlift (x : T) (hx : x ∈ LinearMap.range j) :
      j (S x) = (Fintype.card Γ : E) • x := by
    rw [hsum, map_sum, Nat.cast_smul_eq_nsmul]
    calc
      _ = ∑ _ : Γ, x := by
        apply Finset.sum_congr rfl
        intro g _
        have hmem : B g⁻¹ x ∈ LinearMap.range j := by
          obtain ⟨z,rfl⟩ := hx
          exact ⟨R g⁻¹ z, (hj _ _).symm⟩
        rw [← hj, hsec _ hmem, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
        rfl
      _ = _ := by rw [Finset.sum_const, Finset.card_univ]
  let W := Submodule.span E {x : H | ∃ p, parts p ∧
      ∀ g, block p g → A g x = sgn g • x}
  have hzero : W ≤ LinearMap.ker (S.comp u) := by
    apply Submodule.span_le.mpr
    rintro x ⟨p,hp,hx⟩
    change S (u x) = 0
    apply hr p hp
    intro g hg
    rw [hact]
    have hfix : B g (u x) = u x := by
      apply hinj
      rw [← smul_right_inj (hn g)]
      rw [← hs, hinv, hx g hg]
    rw [hfix]
  intro x hx y hy hxy
  have hmem : u (x-y) ∈ LinearMap.range j := by
    rw [← hker, LinearMap.mem_ker]
    change (h.comp u) (x-y) = 0
    rw [hcomp, LinearMap.comp_apply, map_sub, hxy, sub_self, map_zero]
  have hz : S (u (x-y)) = 0 := hzero (W.sub_mem hx hy)
  have hm := hlift _ hmem
  rw [hz, map_zero] at hm
  have hc : (Fintype.card Γ : E) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hu := (smul_eq_zero.mp hm.symm).resolve_left hc
  apply sub_eq_zero.mp
  rw [← hinv (x-y), hu, map_zero]

theorem Conjectures.LanglandsBridges.MixedMinusculeOriginalCutDetection : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharP k 2] [Field E] [CharZero E]
      (r : ℕ), 0 < r →
      let I := Fin (2*r)
      let G := Equiv.Perm I
      let V := I → k
      let q := fun x : V => ∑ i, ∑ j, if i < j then x i * x j else (0 : k)
      let M := {U : Submodule k V | Module.finrank k ↥U = r ∧ ∀ x ∈ U, q x = 0}
      let adj := fun U W : ↥M => Module.finrank k ↥(U.val ⊓ W.val) + 1 = r
      let moved := fun (g : G) (U W : ↥M) =>
        ∀ x : V, (x ∈ U.val ↔ (fun i => x (g⁻¹ i)) ∈ W.val)
      ∀ (col : I → Option Bool) (m : Bool → ℕ) (Γ : Subgroup G),
        let slots := fun c : Bool => Finset.univ.filter (fun i => col i = some c)
        let parts := fun p : I → ℕ => ∀ c, ((slots c).image p).card ≤ m c
        let block := fun (p : I → ℕ) (g : Γ) => ∀ i, p (g.val i) = p i
        let sgn := fun g : Γ => (((Equiv.Perm.sign g.val : ℤˣ) : ℤ) : E)
        (Finset.univ.filter (fun i => col i = none)).card ≤ 1 →
        (∀ c, m c ≤ (slots c).card ∧ ((slots c).Nonempty → 0 < m c)) →
        (∀ g : G, (g ∈ Γ ↔ ∀ i, col (g i) = col i)) →
        ∀ (H T Z Y O : Type) [AddCommGroup H] [Module E H]
          [AddCommGroup T] [Module E T] [AddCommGroup Z] [Module E Z]
          [AddCommGroup Y] [Module E Y] [AddCommGroup O] [Module E O]
          (A : Γ →* Module.End E H) (B : Γ →* Module.End E T) (R : Γ →* Module.End E O)
          (C : ↥M → T →ₗ[E] H) (u : ↥M → H →ₗ[E] T)
          (v : ↥M → Z →ₗ[E] Y) (f : H →ₗ[E] Z) (h : T →ₗ[E] Y) (j : O →ₗ[E] T),
          (∀ U W, (adj U W → C U + C W = 0)) →
          (∀ x : T, ((∀ U, C U x = 0) → x = 0)) →
          (⨆ U, LinearMap.range (C U)) = ⊤ →
          (∀ (g : Γ) U W, (moved g.val U W → ∀ x, A g (C U x) = C W (B g x))) →
          (∀ U W : ↥M, (IsCompl U.val W.val → ∀ x, C W (u U x) = x)) →
          (∀ U, h.comp (u U) = (v U).comp f) →
          LinearMap.ker h = LinearMap.range j →
          (∀ g x, B g (j x) = j (R g x)) →
          (∀ p, (parts p → ∀ x, ((∀ g, (block p g → R g x = x)) → x = 0))) →
          let D := Submodule.span E {x : H | ∃ p, parts p ∧
            ∀ g, (block p g → A g x = sgn g • x)}
          (∃ U W : ↥M, IsCompl U.val W.val) ∧
          (∀ W, Function.Bijective (C W) ∧
            ∀ g x, A g (C W x) = sgn g • C W (B g x)) ∧
          Set.InjOn f D) := by
  classical
  intro k E _ _ _ _ _ r _ I G V q
  have hq : q = ⇑(MixedCutGeometry.form 2 r k) := by
    funext x
    simpa [q] using
      (MixedCutGeometry.form_eval (p := 2) (r := r) x).symm
  rw [hq]
  intro M adj moved col m Γ slots parts block sgn _ _ _
    H T Z Y O _ _ _ _ _ _ _ _ _ _ A B R C u v f h j hc hker hspan hm hcu hcomp hk hj hr D
  have hd : Module.finrank k (MixedCutGeometry.Col r k) = 2*r := by simp [MixedCutGeometry.Col]
  have hn : (MixedCutGeometry.form 2 r k).polarBilin.Nondegenerate := MixedCutGeometry.nondegenerate (Or.inl rfl)
  obtain ⟨U⟩ := MixedCutGeometry.exists_iso hd hn
  obtain ⟨W,hw⟩ := mcCompl hd hn U
  have bij (L : ↥M) : Function.Bijective (C L) :=
    MixedCutGeometry.comparison_bijective hd hn C hc hker hspan L
  have hi (L : ↥M) : ∀ g x, A g (C L x) = sgn g • C L (B g x) :=
    mcMove Γ A B C hc hm L
  have hs (g : Γ) : sgn g ≠ 0 :=
    Int.cast_ne_zero.mpr (Equiv.Perm.sign g.val).ne_zero
  exact ⟨⟨U,W,hw⟩,fun L => ⟨bij L,hi L⟩,
    mcDetect parts block sgn hs A B R (C W) (u U) (v U) f h j (bij W).1 (hi W)
      (hcu U W hw) (hcomp U) hk hj hr⟩
