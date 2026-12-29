import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.GaussAction
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.GeometricLine
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.RationalApproximation

section WLRatGround

noncomputable section
open scoped Classical
namespace WL

/-! The action of a homomorphism on a rational function field is
determined by the coefficients and the variable. -/

open IntermediateField

variable {M C L D : Type} [Field M] [Field C] [Field L] [Field D]

theorem adjoin_into [Algebra M C] (u : C →+* L) (B : Subfield L)
    (hc : ∀ a : M, u (algebraMap M C a) ∈ B) {S : Set C}
    (hS : ∀ x ∈ S, u x ∈ B) :
    ∀ x ∈ IntermediateField.adjoin M S, u x ∈ B := by
  let W := (B.comap u).toIntermediateField hc
  have hw : IntermediateField.adjoin M S ≤ W := adjoin_le_iff.mpr fun _ hx => hS _ hx
  exact fun _ hx => hw hx

theorem rat_into (u : RatFunc M →+* L) (B : Subfield L)
    (hc : ∀ a : M, u (RatFunc.C a) ∈ B) (hx : u RatFunc.X ∈ B) :
    ∀ x, u x ∈ B := by
  have ht := adjoin_into (M := M) u B hc (S := {RatFunc.X}) (by
    intro x h
    rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ hx)
  rw [RatFunc.adjoin_X] at ht
  exact fun x => ht x (IntermediateField.mem_top)

theorem rat_hom_ext (u v : RatFunc M →+* L) (hc : ∀ a : M, u (RatFunc.C a) = v (RatFunc.C a))
    (hx : u RatFunc.X = v RatFunc.X) : u = v := by
  have h : ∀ x, RingHom.id (RatFunc M) x ∈ u.eqLocusField v :=
    rat_into _ _ hc hx
  exact RingHom.ext h

theorem rat_field_contained (B : Subfield L) [Algebra (RatFunc M) L]
    (hc : ∀ a : M, algebraMap (RatFunc M) L (RatFunc.C a) ∈ B)
    (hx : algebraMap (RatFunc M) L RatFunc.X ∈ B)
    {y z : L} (hy : y ∈ B) (hz : z ∈ B) :
    ∀ x ∈ (RatFunc M)⟮y,z⟯, x ∈ B := by
  apply adjoin_into (RingHom.id _) B (rat_into _ B hc hx)
  intro x h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl | rfl
  · exact hy
  · exact hz

theorem rat_x_trans (M : Type) [Field M] :
    Transcendental M (inc (RatFunc.X : RatFunc M)) :=
  (transcendental_algebraMap_iff (inc (F := RatFunc M)).injective).mpr RatFunc.transcendental_X

theorem rat_scalar (M : Type) [Field M] (a : M) :
    algebraMap M (AlgebraicClosure (RatFunc M)) a = inc (RatFunc.C a) := by
  rw [IsScalarTower.algebraMap_apply M (RatFunc M) _]
  rfl

theorem rat_constants (M C : Type) [Field M] [Field C] [Algebra M C]
    [Algebra.IsAlgebraic M C] :
    ∃ i : C →+* AlgebraicClosure (RatFunc M), ∀ a : M,
      i (algebraMap M C a) = inc (RatFunc.C a) := by
  let i := IsAlgClosed.lift (R := M) (S := C) (M := AlgebraicClosure (RatFunc M))
  exact ⟨i.toRingHom,fun a => (i.commutes a).trans (rat_scalar M a)⟩

end WL

end

end WLRatGround

section WLRatTower

noncomputable section
open scoped Classical
namespace WL

/-! The arithmetic ground field is obtained by adjoining one root of
the variable and one generator of the constant extension. -/

open IntermediateField

abbrev RL (M : Type) [Field M] := AlgebraicClosure (RatFunc M)

variable {M C : Type} [Field M] [Field C] [Algebra M C] [Algebra C (RL M)]
  {e : ℕ} {y : RL M} {η : C} {s : C ≃+* C}

abbrev lineField (y : RL M) (η : C) : IntermediateField (RatFunc M) (RL M) :=
  (RatFunc M)⟮y,algebraMap C (RL M) η⟯

structure RatTower (y : RL M) (η : C) (s : C ≃+* C) (e : ℕ) : Prop where
  coeff : ∀ a : M, algebraMap C (RL M) (algebraMap M C a) = inc (RatFunc.C a)
  root : y ^ e = inc RatFunc.X
  constant : ∀ a : C, a ∈ M⟮η⟯ ↔ s a = a

omit [Algebra M C] in
theorem lineField_subgroup (y : RL M) (η : C) (g : AG (RatFunc M)) :
    g ∈ (lineField y η).fixingSubgroup ↔
      g y = y ∧ g (algebraMap C (RL M) η) = algebraMap C (RL M) η := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  change (∀ x ∈ lineField y η, g • x = x) ↔ _
  rw [lineField,forall_mem_adjoin_smul_eq_self_iff]
  constructor
  · exact fun h => ⟨h _ (Set.mem_insert _ _),h _ (Set.mem_insert_of_mem _ rfl)⟩
  · rintro ⟨h,h'⟩ x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact h
    · exact h'

namespace RatTower

theorem subfield (D : RatTower y η s e) (B : Subfield (RL M))
    (hy : y ∈ B) (hc : ∀ a : C, s a = a → algebraMap C (RL M) a ∈ B) :
    ∀ x ∈ lineField y η, x ∈ B := by
  refine rat_field_contained B (fun a => ?_) ?_ hy
    (hc η ((D.constant η).mp (mem_adjoin_simple_self _ _)))
  · change inc (RatFunc.C a) ∈ B
    rw [← D.coeff]
    exact hc _ ((D.constant _).mp (M⟮η⟯.algebraMap_mem a))
  · change inc (RatFunc.X : RatFunc M) ∈ B
    rw [← D.root]
    exact pow_mem hy e

theorem contains (D : RatTower y η s e) :
    ∀ a : lineField y η, algebraMap (lineField y η) (RL M) a ∈ C⟮y⟯ :=
  fun a => D.subfield (C⟮y⟯).toSubfield (mem_adjoin_simple_self C _)
    (fun b _ => C⟮y⟯.algebraMap_mem b) a a.property

theorem contains_constant (D : RatTower y η s e) {a : C} (ha : s a = a) :
    algebraMap C (RL M) a ∈ lineField y η := by
  apply adjoin_into (M := M) (algebraMap C (RL M)) (lineField y η).toSubfield
    _ _ a ((D.constant a).mpr ha)
  · intro m
    rw [D.coeff]
    exact (lineField y η).algebraMap_mem _
  · intro t ht
    obtain rfl := Set.mem_singleton_iff.mp ht
    exact mem_adjoin_pair_right _ _ _

theorem arithmetic [IsAlgClosed C] [Algebra.IsAlgebraic M C] (D : RatTower y η s e) :
    ArithmeticLine (lineField y η) y s := by
  have : IsScalarTower M C (RL M) :=
    IsScalarTower.of_algebraMap_eq fun m => (rat_scalar M m).trans (D.coeff m).symm
  refine ⟨?_,D.contains,fun g => maps_constants (J := M) g.toRingEquiv ?_,fun g => ?_⟩
  · have h := (rat_x_trans M).extendScalars C
    rw [← D.root] at h
    exact fun ha => h (ha.pow e)
  · intro m
    change g (algebraMap C (RL M) (algebraMap M C m)) = _
    rw [D.coeff]
    exact g.commutes ⟨_,(lineField y η).algebraMap_mem _⟩
  · constructor
    · exact fun h => ⟨h ⟨y,mem_adjoin_pair_left _ _ _⟩,fun _ ha => h ⟨_,D.contains_constant ha⟩⟩
    · rintro ⟨hy,hc⟩ a
      exact D.subfield (g.toRingHom.eqLocusField (RingHom.id _)) hy hc a a.property

end RatTower

end WL

end

end WLRatTower

section WLRatPoint

noncomputable section
open scoped Classical
namespace WL

/-! Evaluate both coordinate fields, respecting the inclusion given
by the chosen ramification exponent. -/

open Polynomial IntermediateField

variable {C M L : Type} [Field C] [Field M] [Field L]

def ratPoint [Algebra C L] {y : L} (hy : Transcendental C y) : RatFunc C →+* L :=
  (C⟮y⟯.val.comp (RatFunc.algEquivOfTranscendental y hy).toAlgHom).toRingHom

section
variable [Algebra C L] {y : L} (hy : Transcendental C y)

theorem ratPoint_C (a : C) : ratPoint hy (RatFunc.C a) = algebraMap C L a :=
  (C⟮y⟯.val.comp (RatFunc.algEquivOfTranscendental y hy).toAlgHom).commutes a

theorem ratPoint_X : ratPoint hy RatFunc.X = y :=
  RatFunc.algEquivOfTranscendental_X _ _

theorem ratPoint_apply (z : RatFunc C) :
    ratPoint hy z = z.num.eval₂ (algebraMap C L) y / z.denom.eval₂ (algebraMap C L) y :=
  RatFunc.algEquivOfTranscendental_apply _ _ _

end

variable [Algebra M C] [Algebra C (RL M)] {e : ℕ} {y z : RL M}

theorem rat_base_pair (hc : ∀ a : M,
      algebraMap C (RL M) (algebraMap M C a) = inc (RatFunc.C a)) (he : 0 < e)
    (hy : Transcendental C y) (hz : Transcendental C z)
    (hx : y^e = inc RatFunc.X) {r : RatFunc M} (hr : z^e = inc r) :
    ∃ s : RatFunc M →+* RatFunc M, (∀ m, s (RatFunc.C m) = RatFunc.C m) ∧
      ∀ x, ∃ w, ratPoint hy w = inc x ∧ ratPoint hz w = inc (s x) := by
  have : IsScalarTower M C (RL M) :=
    IsScalarTower.of_algebraMap_eq fun m => (rat_scalar M m).trans (hc m).symm
  have tr : Transcendental M r := by
    apply (transcendental_algebraMap_iff (inc (F := RatFunc M)).injective).mp
    rw [← hr]
    exact (hz.pow he).restrictScalars (algebraMap M C).injective
  let s := ratPoint tr
  have ty : Transcendental M ((RatFunc.X : RatFunc C)^e) :=
    (RatFunc.transcendental_X.pow he).restrictScalars (algebraMap M C).injective
  let d := ratPoint ty
  have dc (m : M) : d (RatFunc.C m) = RatFunc.C (algebraMap M C m) := by
    rw [show d (RatFunc.C m) = algebraMap M (RatFunc C) m from ratPoint_C ty _,
      IsScalarTower.algebraMap_apply M C (RatFunc C)]
    rfl
  have dx : d RatFunc.X = RatFunc.X^e := ratPoint_X ty
  have sc (m : M) : s (RatFunc.C m) = RatFunc.C m := ratPoint_C tr _
  have a : (ratPoint hy).comp d = inc := by
    apply rat_hom_ext
    · intro m
      rw [RingHom.comp_apply,dc,ratPoint_C,hc]
    · rw [RingHom.comp_apply,dx,map_pow,ratPoint_X,hx]
  have b : (ratPoint hz).comp d = inc.comp s := by
    apply rat_hom_ext
    · intro m
      rw [RingHom.comp_apply,dc,ratPoint_C,hc,RingHom.comp_apply,sc]
    · rw [RingHom.comp_apply,dx,map_pow,ratPoint_X,hr,RingHom.comp_apply]
      exact congrArg inc (ratPoint_X tr).symm
  exact ⟨s,sc,fun x => ⟨d x,DFunLike.congr_fun a x,DFunLike.congr_fun b x⟩⟩

end WL

end

end WLRatPoint

section WLMotion

noncomputable section
open scoped Classical
namespace WL

/-! Record a parameter change together with both contravariant group
maps and its effect on the special field. -/

variable {M C k E Δ : Type} [Field M] [Field C] [Field k] [Field E]
    [Algebra (PowerSeries k) E] [Algebra C (RL M)] [Group Δ] [TopologicalSpace Δ]
    {φ : Δ →* AG (RatFunc M)} {ν : Δ →* AG (RatFunc k)} {y : RL M}
    {S T : RL M ≃+* RL M} {a a' : AG (RatFunc M) →* AG (RatFunc M)} {b b' : Δ →* Δ}

structure Motion (C E : Type) [Field C] [Field E] [Algebra C (RL M)]
    [Algebra (PowerSeries k) E] (φ : Δ →* AG (RatFunc M)) (ν : Δ →* AG (RatFunc k))
    (y : RL M) (S : RL M ≃+* RL M) (a : AG (RatFunc M) →* AG (RatFunc M)) (b : Δ →* Δ) :
    Prop where
  left : Continuous a
  right : Continuous b
  comm : ∀ g, a (φ g) = φ (b g)
  coeff : ∀ c : C, S (algebraMap C (RL M) c) = algebraMap C (RL M) c
  rat : ∀ x, S (inc x) ∈ Set.range inc
  param : ∃ r : RatFunc M, S y = y * inc r
  pull : ∀ (g : AG (RatFunc M)) x, S (a g x) = g (S x)
  special : ∃ Y : RL k ≃+* RL k, LocalChange k E Y ∧
    ∀ (g : Δ) x, Y (ν (b g) x) = ν g (Y x)

def moved (C E : Type) [Field C] [Field E] [Algebra C (RL M)]
    [Algebra (PowerSeries k) E] (φ : Δ →* AG (RatFunc M)) (ν : Δ →* AG (RatFunc k))
    (y : RL M) (a : AG (RatFunc M) →* AG (RatFunc M)) (b : Δ →* Δ) : Prop :=
  ∃ S, Motion C E φ ν y S a b

def permits (C E : Type) [Field C] [Field E] [Algebra C (RL M)]
    [Algebra (PowerSeries k) E] (φ : Δ →* AG (RatFunc M)) (ν : Δ →* AG (RatFunc k))
    (y : RL M) (S : RL M ≃+* RL M) : Prop :=
  ∃ a b, Motion C E φ ν y S a b

namespace Motion

theorem refl (C E : Type) [Field C] [Field E] [Algebra C (RL M)] [Algebra (PowerSeries k) E]
    [IsFractionRing (PowerSeries k) E]
    (φ : Δ →* AG (RatFunc M)) (ν : Δ →* AG (RatFunc k)) (y : RL M) :
    Motion C E φ ν y (RingEquiv.refl _) (MonoidHom.id _) (MonoidHom.id _) :=
  ⟨continuous_id,continuous_id,fun _ => rfl,fun _ => rfl,fun x => ⟨x,rfl⟩,
   ⟨1,by rw [map_one,mul_one]; rfl⟩,fun _ _ => rfl,⟨_,LocalChange.refl k E,fun _ _ => rfl⟩⟩

theorem trans [Finite k] (h : Motion C E φ ν y S a b) (h' : Motion C E φ ν y T a' b') :
    Motion C E φ ν y (S.trans T) (a.comp a') (b.comp b') := by
  refine ⟨h.left.comp h'.left,h.right.comp h'.right,fun g => ?_,fun c => ?_,fun x => ?_,
    ?_,fun g x => ?_,?_⟩
  · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,h'.comm,h.comm]
  · rw [RingEquiv.trans_apply,h.coeff,h'.coeff]
  · obtain ⟨u,hu⟩ := h.rat x
    rw [RingEquiv.trans_apply,← hu]
    exact h'.rat u
  · obtain ⟨r,hr⟩ := h.param
    obtain ⟨s,hs⟩ := h'.param
    obtain ⟨t,ht⟩ := h'.rat r
    exact ⟨s*t,by rw [RingEquiv.trans_apply,hr,map_mul,hs,← ht,map_mul,mul_assoc]⟩
  · rw [RingEquiv.trans_apply,MonoidHom.comp_apply,h.pull,h'.pull,RingEquiv.trans_apply]
  · obtain ⟨Y,hy,hY⟩ := h.special
    obtain ⟨Z,hz,hZ⟩ := h'.special
    refine ⟨Y.trans Z,hy.trans hz,fun g x => ?_⟩
    rw [RingEquiv.trans_apply,MonoidHom.comp_apply,hY,hZ,RingEquiv.trans_apply]

variable [Finite k] [IsFractionRing (PowerSeries k) E]

theorem steps (C E : Type) [Field C] [Field E] [Algebra C (RL M)]
    [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (φ : Δ →* AG (RatFunc M)) (ν : Δ →* AG (RatFunc k)) (y : RL M) :
    Steps φ (moved C E φ ν y) where
  refl := ⟨_,refl C E φ ν y⟩
  comp := by
    rintro _ _ _ _ ⟨S,h⟩ ⟨T,h'⟩
    exact ⟨_,h.trans h'⟩
  continuous_left := by rintro _ _ ⟨S,h⟩; exact h.left
  continuous_right := by rintro _ _ ⟨S,h⟩; exact h.right
  comm := by rintro _ _ ⟨S,h⟩; exact h.comm

theorem allowed [Algebra M C] {η : C} {s : C ≃+* C} {e : ℕ} (D : RatTower y η s e)
    (E : Type) [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (φ : Δ →* AG (RatFunc M)) (ν : Δ →* AG (RatFunc k)) :
    Allowed (lineField y η) C (permits C E φ ν y) := by
  refine ⟨⟨_,_,refl C E φ ν y⟩,?_,?_,?_⟩
  · rintro S T ⟨a,b,h⟩ ⟨a',b',h'⟩
    exact ⟨_,_,h.trans h'⟩
  · rintro S ⟨a,b,h⟩
    exact h.coeff
  · rintro S ⟨a,b,h⟩ u
    let K := lineField y η
    have hy : S y ∈ K := by
      obtain ⟨r,hr⟩ := h.param
      rw [hr]
      exact K.mul_mem (IntermediateField.mem_adjoin_pair_left _ _ _) (K.algebraMap_mem r)
    have hc (x : C) (hx : s x = x) : S (algebraMap C (RL M) x) ∈ K := by
      rw [h.coeff]
      exact D.contains_constant hx
    have hu : S u ∈ K := D.subfield (K.toSubfield.comap S.toRingHom) hy hc _ u.property
    exact ⟨⟨S u,hu⟩,rfl⟩

end Motion

end WL

end

end WLMotion

section WLDiscGaussLine

/-! Gauss evaluation at any unit with transcendental residue, allowing
algebraic constants. After normalization their bounded residues are
algebraic. Factorization then reduces the comparison to linear factors. -/

namespace WL.GaussData

open Polynomial

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
variable [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
variable [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)
variable (hr : ResidueLaws r) {C : Type} [Field C] [Algebra M C] [Algebra.IsAlgebraic M C]
variable (i : C →+* Ω) (hi : ∀ m, i (algebraMap M C m) = algebraMap V Ω (D.b (RatFunc.C m)))

include hr hi

theorem residue_constant (a : C) (ha : ‖i a‖ ≤ 1) : IsAlgebraic k (D.res (i a)) := by
  obtain ⟨P, hP, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := M) a
  obtain ⟨m, _, _, hb, n, hn⟩ := scale_gauss hP
  let Q := Polynomial.C m⁻¹ * P
  let f := i.comp (algebraMap M C)
  have hf (z : M) : ‖f z‖ = ‖z‖ := by rw [RingHom.comp_apply, hi, D.ext, D.norm_C]
  have he : Q.eval₂ f (i a) = 0 := by
    rw [show f = i.comp (algebraMap M C) from rfl, ← Polynomial.hom_eval₂,
      ← aeval_def, show Q = Polynomial.C m⁻¹ * P from rfl, map_mul, hp, mul_zero, map_zero]
  refine ⟨coeffMap r Q, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun S : k[X] => S.coeff n) h
    rw [coeff_coeffMap hr.res_zero, hn, hr.res_one, coeff_zero] at hc
    exact one_ne_zero hc
  · have hc (l : ℕ) : D.res (f (Q.coeff l)) =
        algebraMap k (AlgebraicClosure (RatFunc k)) (r (Q.coeff l)) := by
      rw [RingHom.comp_apply, hi, D.const _ (hb l)]
      rfl
    have h := (D.laws.eval_res f _ r Q ha (fun l => (hf _).le.trans (hb l)) hc).2
    rw [aeval_def, ← h, he, D.laws.res_zero]

theorem norm_sub_constant {x : Ω} (hx : ‖x‖ = 1) (tx : Transcendental k (D.res x))
    (a : C) : ‖x - i a‖ = max 1 ‖i a‖ := by
  have hb : ‖x - i a‖ ≤ max 1 ‖i a‖ := by
    rw [sub_eq_add_neg]
    exact (D.laws.ultrametric _ _).trans (by rw [hx, norm_neg])
  refine hb.antisymm ?_
  by_cases ha : ‖i a‖ ≤ 1
  · rw [max_eq_left ha]
    apply le_of_not_gt
    intro h
    have he := (D.laws.equal_iff hx.le ha).mpr h
    exact tx (he.symm ▸ D.residue_constant hr i hi a ha)
  · have hgt : 1 < ‖i a‖ := lt_of_not_ge ha
    rw [max_eq_right hgt.le]
    apply le_of_not_gt
    intro h
    have he := D.laws.ultrametric (i a - x) x
    rw [sub_add_cancel, norm_sub_rev, hx] at he
    exact he.not_gt (max_lt h hgt)

variable [IsAlgClosed C]

private theorem gauss_line_pair {x y : Ω} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (tx : Transcendental k (D.res x)) (ty : Transcendental k (D.res y)) (P : C[X]) :
    ‖P.eval₂ i x‖ = ‖P.eval₂ i y‖ ∧ (P ≠ 0 → P.eval₂ i x ≠ 0) := by
  have hs := IsAlgClosed.splits P
  induction hs using Submonoid.closure_induction with
  | mem p hp =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hp
    · rw [eval₂_C, eval₂_C]
      exact ⟨rfl, fun h he => h (by rw [i.injective (he.trans (map_zero i).symm), C_0])⟩
    · have h (z : Ω) : (X + Polynomial.C a).eval₂ i z = z - i (-a) := by
        rw [eval₂_add, eval₂_C, eval₂_X, map_neg, sub_neg_eq_add]
      rw [h, h, D.norm_sub_constant hr i hi hx tx, D.norm_sub_constant hr i hi hy ty]
      refine ⟨rfl, fun _ => norm_pos_iff.mp ?_⟩
      rw [D.norm_sub_constant hr i hi hx tx]
      exact zero_lt_one.trans_le (le_max_left _ _)
  | one => simp
  | mul p q _ _ hp hq =>
    rw [eval₂_mul, eval₂_mul, norm_mul, norm_mul, hp.1, hq.1]
    exact ⟨rfl, fun h => mul_ne_zero (hp.2 (left_ne_zero_of_mul h))
      (hq.2 (right_ne_zero_of_mul h))⟩

theorem gauss_line {x y : Ω} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (tx : Transcendental k (D.res x)) (ty : Transcendental k (D.res y)) (P : C[X]) :
    ‖P.eval₂ i x‖ = ‖P.eval₂ i y‖ :=
  (D.gauss_line_pair hr i hi hx hy tx ty P).1

theorem gauss_line_ne_zero {x : Ω} (hx : ‖x‖ = 1) (tx : Transcendental k (D.res x))
    {P : C[X]} (hP : P ≠ 0) : P.eval₂ i x ≠ 0 :=
  (D.gauss_line_pair hr i hi hx hx tx tx P).2 hP

end WL.GaussData

end WLDiscGaussLine

section WLGaussPoint

noncomputable section
open scoped Classical
namespace WL

/-! The Gauss point on a tame coordinate after passing to algebraic
constants. A second coordinate with transcendental reduction gives
exactly the same norm. -/

open Polynomial

namespace GaussData

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)
variable {C : Type} [Field C] [Algebra M C] [Algebra C (RL M)]
    [IsAlgClosed C] [Algebra.IsAlgebraic M C] {e : ℕ} {y z : RL M}
    {φ : Gal(Ω/V) →* AG (RatFunc M)} {ν : Gal(Ω/V) →* AG (RatFunc k)}

theorem tame_norm (he : 0 < e) (hx : y^e = inc RatFunc.X) :
    ‖D.j y‖ = 1 ∧ D.res (D.j y)^e = inc RatFunc.X ∧ Transcendental k (D.res (D.j y)) := by
  have hn := norm_of_power he (x := D.j y) (by rw [← map_pow,hx,D.norm_j,D.norm_X])
  have h : D.res (D.j y)^e = inc RatFunc.X := by
    rw [← D.laws.power hn,← map_pow,hx,D.comm,D.var]
  exact ⟨hn,h,fun ha => (rat_x_trans k) (h ▸ ha.pow e)⟩

theorem point_free (hr : ResidueLaws r) (hc : ∀ a : M,
      algebraMap C (RL M) (algebraMap M C a) = inc (RatFunc.C a))
    (hy : ‖D.j z‖ = 1) (ty : Transcendental k (D.res (D.j z))) :
    Transcendental C z := by
  rintro ⟨P,hP,hz⟩
  apply D.gauss_line_ne_zero hr (D.j.comp (algebraMap C (RL M))) _ hy ty hP
  · rw [← hom_eval₂,← aeval_def,hz,map_zero]
  · intro a
    rw [RingHom.comp_apply,hc,D.comm]

theorem point_same_norm (hr : ResidueLaws r) (hc : ∀ a : M,
      algebraMap C (RL M) (algebraMap M C a) = inc (RatFunc.C a))
    (hy : ‖D.j y‖ = 1) (ty : Transcendental k (D.res (D.j y)))
    (hz : ‖D.j z‖ = 1) (tz : Transcendental k (D.res (D.j z)))
    (h : Transcendental C y) (h' : Transcendental C z) (w : RatFunc C) :
    ‖D.j (ratPoint h w)‖ = ‖D.j (ratPoint h' w)‖ := by
  let i := D.j.comp (algebraMap C (RL M))
  have hi (a : M) : i (algebraMap M C a) = algebraMap V Ω (D.b (RatFunc.C a)) := by
    rw [show i _ = D.j _ from rfl,hc,D.comm]
  have hw (P : Polynomial C) :
      ‖D.j (P.eval₂ (algebraMap C (RL M)) y)‖ =
      ‖D.j (P.eval₂ (algebraMap C (RL M)) z)‖ := by
    rw [hom_eval₂,hom_eval₂]
    exact D.gauss_line hr i hi hy hz ty tz P
  rw [ratPoint_apply,ratPoint_apply,map_div₀,map_div₀,norm_div,norm_div,hw,hw]

theorem at_point (hr : ResidueLaws r) (hc : ∀ a : M,
      algebraMap C (RL M) (algebraMap M C a) = inc (RatFunc.C a))
    (he : 0 < e) (hx : y^e = inc RatFunc.X) (hn : ‖D.j z‖ = 1)
    (ht : Transcendental k (D.res (D.j z))) (hu : ∃ t, z = y * inc t) :
    ∃ (Y : Ω →+* Ω) (S : RL M ≃+* RL M),
      S y = z ∧ (∀ c : C, S (algebraMap C (RL M) c) = algebraMap C (RL M) c) ∧
      (∀ u, S (inc u) ∈ Set.range inc) ∧
      (∀ x, Y (D.j x) = D.j (S x)) ∧ (∀ x, ‖Y x‖ = ‖x‖) ∧
      ∀ x : V, Y (algebraMap V Ω x) ∈ Set.range (algebraMap V Ω) := by
  obtain ⟨hy,_,ty⟩ := D.tame_norm he hx
  have ay := D.point_free hr hc hy ty
  have az := D.point_free hr hc hn ht
  obtain ⟨t,ht'⟩ := hu
  have hze : z^e = inc (RatFunc.X * t^e) := by rw [ht',mul_pow,hx,map_mul,map_pow]
  obtain ⟨s,hsc,hpair⟩ := rat_base_pair hc he ay az hx hze
  obtain ⟨Y,S,hS,hb,hj,hY,hV⟩ := D.extend_substitution (ratPoint ay) (ratPoint az)
    (D.point_same_norm hr hc hy ty hn ht ay az) s hpair hsc
  refine ⟨Y,S,?_,fun c => ?_,fun u => ⟨s u,(hb u).symm⟩,hj,hY,hV⟩
  · simpa only [ratPoint_X] using hS RatFunc.X
  · simpa only [ratPoint_C] using hS (RatFunc.C c)

end GaussData

end WL

end

end WLGaussPoint

section WLPointMotion

noncomputable section
open scoped Classical
namespace WL

/-! The Gauss-compatible substitutions act on the two Galois groups.
The induced substitution on residues controls the local field. -/

namespace GaussData

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)
variable {C : Type} [Field C] [Algebra M C] [Algebra C (RL M)]
    [IsAlgClosed C] [Algebra.IsAlgebraic M C] {e : ℕ} {y z : RL M}
    {φ : Gal(Ω/V) →* AG (RatFunc M)} {ν : Gal(Ω/V) →* AG (RatFunc k)}

theorem point_motion (E : Type) [Field E] [Algebra (PowerSeries k) E]
    (hr : ResidueLaws r) (hc : ∀ a : M,
      algebraMap C (RL M) (algebraMap M C a) = inc (RatFunc.C a))
    (hφ : ∀ g x, D.j (φ g x) = g (D.j x))
    (hν : ∀ g x, ‖x‖ ≤ 1 → D.res (g x) = ν g (D.res x))
    (he : 0 < e) (hx : y^e = inc RatFunc.X) (hn : ‖D.j z‖ = 1)
    (ht : Transcendental k (D.res (D.j z))) (hu : ∃ t, z = y * inc t)
    (hl : ∀ Y : RL k ≃+* RL k, (∀ a : k, Y (inc (RatFunc.C a)) = inc (RatFunc.C a)) →
      Y (inc RatFunc.X) = D.res (D.j z)^e → LocalChange k E Y) :
    ∃ S, permits C E φ ν y S ∧ S y = z := by
  obtain ⟨U,S,hS,hC,hb,hj,hU,hV⟩ := D.at_point hr hc he hx hn ht hu
  have hm (m : M) : U (D.j (inc (RatFunc.C m))) = D.j (inc (RatFunc.C m)) := by
    rw [hj,← hc,hC]
  obtain ⟨Y,hYc,hY⟩ := D.residue_substitution hr U hU hV hm
  have hYX : Y (inc RatFunc.X) = D.res (D.j z)^e := by
    obtain ⟨hny,hey,_⟩ := D.tame_norm he hx
    rw [← hey,map_pow,← hY _ hny.le,hj,hS]
  obtain ⟨a,b,ha,hb',haS,hbU,hab⟩ := D.pullback φ hφ U S hj hV hb
  refine ⟨S,⟨a,b,ha,hb',hab,hC,hb,hS.symm ▸ hu,haS,⟨Y,hl _ hYc hYX,?_⟩⟩,hS⟩
  intro g x
  obtain ⟨u,hu,rfl⟩ := D.laws.onto x
  rw [← hν _ _ hu,← hY _ (by rw [aut_norm D.ext]; exact hu),hbU,
     hν _ _ (by rw [hU]; exact hu),hY _ hu]

end GaussData

end WL

end

end WLPointMotion

section WLResiduePoint

noncomputable section
open scoped Classical
namespace WL

/-! Keep norm bounds and reductions together when evaluating explicit
changes of uniformizer. -/

variable {Ω k : Type} [NontriviallyNormedField Ω] [Field k]
    {r : Ω → k} {x y : Ω} {a b : k}

def Represents (r : Ω → k) (x : Ω) (a : k) : Prop := ‖x‖ ≤ 1 ∧ r x = a

namespace Represents

theorem power (h : Represents r x a) (R : ResidueLaws r) (n : ℕ) :
    Represents r (x^n) (a^n) := by
  exact ⟨by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h.1,
    (R.pow_res h.1 n).trans (congrArg (fun t => t^n) h.2)⟩

theorem mul (h : Represents r x a) (R : ResidueLaws r) (h' : Represents r y b) :
    Represents r (x*y) (a*b) := by
  refine ⟨?_,(R.operations _ _ h.1 h'.1).2.trans (congrArg₂ (· * ·) h.2 h'.2)⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.1).trans h'.1

theorem sub (h : Represents r x a) (R : ResidueLaws r) (h' : Represents r y b) :
    Represents r (x-y) (a-b) := by
  have hb : ‖x-y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact R.bounded_add h.1 (by rw [norm_neg]; exact h'.1)
  have he := (R.operations _ _ hb h'.1).1
  rw [sub_add_cancel,h.2,h'.2] at he
  exact ⟨hb,eq_sub_of_add_eq he.symm⟩

theorem unit (h : Represents r x a) (R : ResidueLaws r) (ha : a ≠ 0) :
    ‖x‖ = 1 := by
  apply h.1.eq_of_not_lt
  exact fun hl => ha (h.2.symm.trans ((R.zero_iff _ h.1).mpr hl))

theorem inv (h : Represents r x a) (R : ResidueLaws r) (ha : a ≠ 0) :
    Represents r x⁻¹ a⁻¹ := by
  have hu := h.unit R ha
  have hx : x ≠ 0 := fun e => zero_ne_one (by rw [e,norm_zero] at hu; exact hu)
  have hxi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv,hu,inv_one]
  have he := (R.operations _ _ hxi h.1).2
  rw [inv_mul_cancel₀ hx,R.res_one,h.2] at he
  exact ⟨hxi,eq_inv_of_mul_eq_one_left he.symm⟩

theorem twist (h : Represents r x a) (R : ResidueLaws r) (h' : Represents r y b) (n : ℕ) :
    Represents r (x^n-y^(n-1)*x) (a^n-b^(n-1)*a) :=
  (h.power R n).sub R ((h'.power R _).mul R h)

end Represents

open Polynomial

theorem trans_twist {K L : Type} [Field K] [Field L] [Algebra K L]
    {w : L} (hw : Transcendental K w) (b : K) {n : ℕ} (hn : 1 < n) :
    Transcendental K (w^n-algebraMap K L b * w) := by
  let P : Polynomial K := X^n - Polynomial.C b * X
  have hd : P.natDegree = n := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt
      ((natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X,natDegree_X_pow]; exact hn)),
      natDegree_X_pow]
  have hp : P ≠ 0 := fun h => by rw [h,natDegree_zero] at hd; omega
  have h := hw.aeval P (by omega) (mem_nonZeroDivisors_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr hp))
  simpa only [P,map_sub,map_pow,map_mul,aeval_X,aeval_C] using h

end WL

end

end WLResiduePoint

section WLShiftPoint

noncomputable section
open scoped Classical
namespace WL

/-! The direct polynomial shift has either a pure Frobenius or an
invertible parameter as its reduction. The reciprocal shift is used
only when its reduction is a power. -/

theorem twist_shape {L : Type} [Field L] {x t : L} {Q e l : ℕ}
    (hQ : 1 < Q) (h : Q-1 = e*l) :
    x^Q - t^(Q-1)*x = x * ((x^e)^l - t^(Q-1)) := by
  have hx : x^Q = x * (x^e)^l := by
    rw [← pow_mul,← h,← pow_succ',Nat.sub_add_cancel hQ.le]
  rw [hx,mul_sub,mul_comm x (t^(Q-1))]

namespace GaussData

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)

theorem direct_value {e Q : ℕ} (he : 0 < e) (hQ : 1 < Q)
    {y : RL M} (hx : y^e = inc RatFunc.X) {c : M} (hc : ‖c‖ ≤ 1) :
    let z := y^Q - inc (RatFunc.C c)^(Q-1)*y
    let a := D.res (D.j y)
    ‖D.j z‖ = 1 ∧ Transcendental k (D.res (D.j z)) ∧
      D.res (D.j z) = a^Q - inc (RatFunc.C (r c))^(Q-1)*a := by
  obtain ⟨hy,_,ht⟩ := D.tame_norm he hx
  have hu : Represents D.res (D.j y) (D.res (D.j y)) := ⟨hy.le,rfl⟩
  have hv : Represents D.res (D.j (inc (RatFunc.C c))) (inc (RatFunc.C (r c))) :=
    ⟨by rw [D.norm_j,D.norm_C]; exact hc,by rw [D.comm];exact D.const _ hc⟩
  have h := hu.twist D.laws hv Q
  have t := trans_twist ht ((r c)^(Q-1)) hQ
  rw [rat_scalar,map_pow,map_pow] at t
  have hn := h.unit D.laws t.ne_zero
  dsimp only
  rw [map_sub,map_pow,map_mul,map_pow]
  exact ⟨hn,h.2.symm ▸ t,h.2⟩

theorem reverse_value {e Q : ℕ} (he : 0 < e) (hQ : 1 < Q)
    {y : RL M} (hx : y^e = inc RatFunc.X) {c : M} (hc : ‖c‖ < 1) :
    let z := ((y⁻¹)^Q - inc (RatFunc.C c)^(Q-1)*y⁻¹)⁻¹
    ‖D.j z‖ = 1 ∧ Transcendental k (D.res (D.j z)) ∧ D.res (D.j z) = D.res (D.j y)^Q := by
  obtain ⟨hy,_,ht⟩ := D.tame_norm he hx
  have hu : Represents D.res (D.j y) (D.res (D.j y)) := ⟨hy.le,rfl⟩
  have hc' : ‖D.j (inc (RatFunc.C c))‖ < 1 := by rw [D.norm_j,D.norm_C];exact hc
  have hv : Represents D.res (D.j (inc (RatFunc.C c))) 0 :=
    ⟨hc'.le,(D.laws.zero_iff _ hc'.le).mpr hc'⟩
  have h := (hu.inv D.laws ht.ne_zero).twist D.laws hv Q
  rw [zero_pow (by omega : Q-1 ≠ 0),zero_mul,sub_zero] at h
  have h' := h.inv D.laws (pow_ne_zero Q (inv_ne_zero ht.ne_zero))
  rw [inv_pow (D.res (D.j y)),inv_inv] at h'
  have t := ht.pow (Nat.zero_lt_of_lt hQ)
  dsimp only
  rw [map_inv₀,map_sub,map_pow,map_mul,map_pow,map_inv₀]
  exact ⟨h'.unit D.laws t.ne_zero,h'.2.symm ▸ t,h'.2⟩

end GaussData

end WL

end

end WLShiftPoint

section WLShiftDirect

noncomputable section
open scoped Classical
namespace WL

/-! A direct shift commutes with the tame-coordinate rotations when
the exponent is one modulo the ramification order. -/

namespace GaussData

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)
variable {C : Type} [Field C] [Algebra M C] [Algebra C (RL M)]
    [IsAlgClosed C] [Algebra.IsAlgebraic M C] {e : ℕ} {y z : RL M}
    {φ : Gal(Ω/V) →* AG (RatFunc M)} {ν : Gal(Ω/V) →* AG (RatFunc k)}

theorem move_direct (E : Type) [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (hr : ResidueLaws r) (hc : ∀ a : M,
      algebraMap C (RL M) (algebraMap M C a) = inc (RatFunc.C a))
    (hφ : ∀ g x, D.j (φ g x) = g (D.j x))
    (hν : ∀ g x, ‖x‖ ≤ 1 → D.res (g x) = ν g (D.res x))
    (he : 0 < e) (hx : y^e = inc RatFunc.X)
    {N Q l : ℕ} (hQ : 1 < Q) (hQk : Q = Nat.card k ^ N) (hl : Q - 1 = e*l)
    (c : M) (hcb : ‖c‖ ≤ 1) :
    ∃ S, permits C E φ ν y S ∧ S y = y^Q - inc (RatFunc.C c)^(Q-1)*y := by
  obtain ⟨hn,ht,ha⟩ := D.direct_value he hQ hx hcb
  refine D.point_motion E hr hc hφ hν he hx hn ht ?_ ?_
  · exact ⟨RatFunc.X^l - RatFunc.C c^(Q-1),by
      rw [twist_shape hQ hl,hx,map_sub,map_pow,map_pow]⟩
  · intro Y hY hX
    obtain ⟨_,hpow,_⟩ := D.tame_norm he hx
    rw [ha] at hX
    by_cases hz : r c = 0
    · apply LocalChange.power E Y hY N
      rw [hX,hz,map_zero,map_zero,zero_pow (by omega : Q-1 ≠ 0),zero_mul,sub_zero,
        ← pow_mul,Nat.mul_comm,pow_mul,hpow,hQk]
    · have hl' : 0 < l := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hl; omega)
      apply LocalChange.twist E Y hY hl' e (pow_ne_zero (Q-1) hz)
      rw [hX,twist_shape hQ hl,hpow,mul_pow,hpow,map_pow,map_pow]

theorem move_reverse (E : Type) [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (hr : ResidueLaws r) (hc : ∀ a : M,
      algebraMap C (RL M) (algebraMap M C a) = inc (RatFunc.C a))
    (hφ : ∀ g x, D.j (φ g x) = g (D.j x))
    (hν : ∀ g x, ‖x‖ ≤ 1 → D.res (g x) = ν g (D.res x))
    (he : 0 < e) (hx : y^e = inc RatFunc.X)
    {N Q l : ℕ} (hQ : 1 < Q) (hQk : Q = Nat.card k ^ N) (hl : Q - 1 = e*l)
    (c : M) (hcb : ‖c‖ < 1) :
    ∃ S, permits C E φ ν y S ∧ S y⁻¹ = (y⁻¹)^Q - inc (RatFunc.C c)^(Q-1)*y⁻¹ := by
  obtain ⟨hn,ht,ha⟩ := D.reverse_value he hQ hx hcb
  have hu : ∃ t : RatFunc M, ((y⁻¹)^Q - inc (RatFunc.C c)^(Q-1)*y⁻¹)⁻¹ = y * inc t := by
    refine ⟨((RatFunc.X⁻¹)^l - RatFunc.C c^(Q-1))⁻¹,?_⟩
    rw [twist_shape hQ hl,inv_pow y,hx,mul_inv,inv_inv,map_inv₀,map_sub,map_pow,map_pow,map_inv₀]
  have hv : ∀ Y : RL k ≃+* RL k, (∀ a : k, Y (inc (RatFunc.C a)) = inc (RatFunc.C a)) →
      Y (inc RatFunc.X) = D.res (D.j (((y⁻¹)^Q - inc (RatFunc.C c)^(Q-1)*y⁻¹)⁻¹))^e →
      LocalChange k E Y := by
    intro Y hY hX
    apply LocalChange.power E Y hY N
    obtain ⟨_,hpow,_⟩ := D.tame_norm he hx
    rw [hX,ha,← pow_mul,Nat.mul_comm,pow_mul,hpow,hQk]
  obtain ⟨S,hS,hs⟩ := D.point_motion E hr hc hφ hν he hx hn ht hu hv
  exact ⟨S,hS,by rw [map_inv₀,hs,inv_inv]⟩

end GaussData

end WL

end

end WLShiftDirect
