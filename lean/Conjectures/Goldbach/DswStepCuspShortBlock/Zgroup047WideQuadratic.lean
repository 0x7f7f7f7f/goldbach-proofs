import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup046Translate
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup024Tip

section zWideQuadratic

/-! Quadratic levels with any split component of the determinant. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q H G B : K[X]} {ψ : K → ℂ}
  {i j d s m : ℕ} {ε δ N : ℝ}

def ShortResidual (Q H : K[X]) (i j d : ℕ) (N δ : ℝ) : Prop :=
  ∃ G B : K[X], H=G*B ∧ G.Splits ∧
    (B.natDegree:ℝ) ≤ (allowance Q i j:ℝ)+N+2*δ*d

theorem block_short_residual (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hε : 0 < ε)
    (hδ : δ < ε) (hd₀ : 0 ≤ δ) (hn₀ : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → Q.natDegree=2 →
      ShortResidual Q H i j d N δ → H ≠ 0 → IsCoprime Q H → i ≤ 2 → j ≤ 2 → 2 ≤ d →
      i+j+H.natDegree ≤ 2*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        C*(Fintype.card K:ℝ)^(2*(1+ε)*d)*mass (V K j) f := by
  obtain ⟨C,hC,hc⟩ := block_partial hψ ho hε hδ hd₀ hn₀
  obtain ⟨B,_,hb⟩ := block_repeated hψ ho hε
  refine ⟨max C B,lt_max_of_lt_left hC,?_⟩
  intro Q H i j d hm hr hH hn hu hi hj hd he f
  by_cases hf : Squarefree Q
  · obtain ⟨U,Z,rfl,hU,hZ⟩ := hH
    have ht : TameAt Q U := tame_quadratic ho hm hr hf (left_ne_zero_of_mul hn) hu.of_mul_right_left hU
    exact (hc Q (U*Z) U Z i j d hm (level_gap_two hm hr) hn hu (by omega) (by omega)
      (by omega) he rfl ht hZ f).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (mass_nonneg _ _))
  obtain ⟨a,rfl⟩ := repeated_form hm hr hf
  exact (hb a H i j d hn hu hi hj hd he f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (mass_nonneg _ _))

end DSWBlock

end

end zWideQuadratic

section zLastPair

/-! The last incomplete projection of a root has at most two components. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic) {r : ℕ}
variable {F : Vec (AdjoinRoot Q)} {u : Kˣ} {g : K → ℂ}

lemma D_radial (u : Kˣ) :
    D (AdjoinRoot.mk Q) u (tipLift hQ (radial K)) = tipLift hQ (radial K) := by
  rw [D_tipLift]
  congr 1
  exact funext fun t => by simp [radial,u.ne_zero]

lemma D_sign (u : Kˣ) :
    D (AdjoinRoot.mk Q) u (tipLift hQ (qSign K)) = qSign K u • tipLift hQ (qSign K) := by
  rw [D_tipLift,tipLift,tipLift,← map_smul]
  congr 1
  exact funext fun t => qSign_mul _ _

lemma D_neg_sign (hu : quadraticChar K u = -1) :
    D (AdjoinRoot.mk Q) u (tipLift hQ (qSign K)) = -tipLift hQ (qSign K) := by
  rw [D_sign,show qSign K u = -1 by rw [qSign,hu,Int.cast_neg,Int.cast_one],neg_one_smul]

lemma tip_inv (hr : Q.natDegree = r+1) (hi : invariant (AdjoinRoot.mk Q) (tipLift hQ g)) :
    ∀ (v : Kˣ) t, g (↑v*↑v*t) = g t := by
  intro v t
  have h := congrArg (fun H : Vec (AdjoinRoot Q) => H (of Q t*mk Q (X^r),1)) (hi v)
  simp only [D_tipLift,tipLift_one,tip_scale,tip_base hQ hr,mul_one,Units.val_mul] at h
  exact h

variable [Fintype (AdjoinRoot Q)]

lemma Root.last_pair (hr : Q.natDegree = r+1) (ho : Odd (Fintype.card K))
    (hx : Root (AdjoinRoot.mk Q) F) : ∃ a b : ℂ, P (AdjoinRoot.mk Q) r F - A F =
      a • tipLift hQ (radial K) + b • tipLift hQ (qSign K) := by
  have hp : P (AdjoinRoot.mk Q) r (P (AdjoinRoot.mk Q) r F - A F) = P (AdjoinRoot.mk Q) r F - A F := by
    rw [map_sub,PP,PA]
  have ha : A (P (AdjoinRoot.mk Q) r F - A F) = 0 := by rw [map_sub,AP,AA,sub_self]
  obtain ⟨g,hg,he⟩ := last_is_tipLift hQ hr hp ha
    (((hx.regular.P (AdjoinRoot.mk Q) r).sub hx.regular.A).scale)
  have hi : invariant (AdjoinRoot.mk Q) (tipLift hQ g) := by
    rw [← he,← P_complete hQ.ne_zero]
    exact fun v => by rw [map_sub,hx.invariant_P (AdjoinRoot.mk Q) _ v,hx.invariant_P (AdjoinRoot.mk Q) _ v]
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' (char_ne_two ho)
  obtain ⟨a,b,h⟩ := class_pair ho hu hg (tip_inv hQ hr hi)
  exact ⟨a,b,he.trans (tipLift_lin hQ g _ _ a b h)⟩

def invertForm (F : Vec (AdjoinRoot Q)) := (Fintype.card K:ℝ)*⟪W F,F⟫_ℝ

structure InversionBounds : Prop where
  radial_le : invertForm (tipLift hQ (radial K)) ≤ ‖tipLift hQ (radial K)‖^2
  sign_le : invertForm (tipLift hQ (qSign K)) ≤ 3*‖tipLift hQ (qSign K)‖^2
  sign_nil : ¬IsReduced (AdjoinRoot Q) →
    invertForm (tipLift hQ (qSign K)) ≤ ‖tipLift hQ (qSign K)‖^2

end DSWBlock.Plane

end

end zLastPair

section zCubicReduction

/-! Reduction of the cubic gap to inversion on linear residues and to a
quadratic character sum. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic)
variable {ψ : K → ℂ} (hψ : Good ψ)

include hψ in
theorem cubic_reduction [Fintype (AdjoinRoot Q)] (hr : Q.natDegree = 3)
    (ho : Odd (Fintype.card K)) (hb : InversionBounds hQ) :
    FiniteGap (mk Q) 1 := by
  have := nontriv_residue hQ (by omega)
  have he : Fintype.card (AdjoinRoot Q) = Fintype.card K ^ 3 := by
    rw [residue_card hQ.ne_zero,hr]
  have hp : ∀ F, P (mk Q) 3 F = A F := by rw [← hr]; exact P_complete hQ.ne_zero
  obtain ⟨μ,β,hd⟩ := small_modes (of Q) he le_rfl
  have hf := freq_family hQ hψ
  have hc := compress_basic hd he (q_three ho) hf (tip_band hQ hψ (radial_sum K)) hb.radial_le
  have hs := compress_sign hd he (q_three ho) hf (tip_band hQ hψ (qSign_sum ho))
    (by rw [tipLift_one,map_zero,qSign_zero]) hb.sign_le hb.sign_nil
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' (char_ne_two ho)
  apply cubic_test (mk Q) hp
  intro F hx
  obtain ⟨a,b,he⟩ := hx.last_pair hQ (r := 2) hr ho
  rw [he]
  exact ⟨μ,hc.sum_modes (mk Q) hp hs (tipLift_reg hQ _).scale (tipLift_reg hQ _).scale
    (D_radial hQ u) (D_neg_sign hQ hu) a b⟩

end DSWBlock.Plane

end

end zCubicReduction

section zCubicCoeff

/-! Coordinates and evaluation homomorphisms on a cubic quotient. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic) {u : K}

def evalRing (hu : Q.eval u = 0) : AdjoinRoot Q →+* K :=
  AdjoinRoot.lift (RingHom.id K) u (by rw [eval₂_id,hu])

omit [Fintype K] in
@[simp] lemma evalRing_of (hu : Q.eval u = 0) (a : K) : evalRing hu (of Q a) = a :=
  AdjoinRoot.lift_of _

omit [Fintype K] in
@[simp] lemma evalRing_X (hu : Q.eval u = 0) : evalRing hu (root Q) = u :=
  AdjoinRoot.lift_root _

@[simp] lemma tip_of (hr : Q.natDegree = 3) (a : K) : tip hQ (of Q a) = 0 := by
  rw [← mk_C]
  exact tip_short hQ (r := 2) hr (mem_iff.mpr (.inr (by rw [natDegree_C]; omega)))

lemma tip_one (hr : Q.natDegree = 3) : tip hQ 1 = 0 := by
  rw [← map_one (of Q),tip_of hQ hr]

lemma tip_root (hr : Q.natDegree = 3) : tip hQ (root Q) = 0 := by
  rw [← mk_X]
  exact tip_short hQ (r := 2) hr (mem_iff.mpr (.inr (by rw [natDegree_X]; omega)))

lemma tip_root_sq (hr : Q.natDegree = 3) : tip hQ (root Q ^ 2) = 1 := by
  rw [← mk_X,← map_pow]
  exact tip_base hQ (r := 2) hr

def lin (Q : K[X]) (a b : K) := of Q a + of Q b * root Q

lemma tip_lin (hr : Q.natDegree = 3) (a b : K) : tip hQ (lin Q a b) = 0 := by
  rw [lin,map_add,tip_of hQ hr,tip_scale,tip_root hQ hr,mul_zero,add_zero]

lemma tip_lin_X (hr : Q.natDegree = 3) (a b : K) :
    tip hQ (lin Q a b * root Q) = b := by
  rw [lin,add_mul,mul_assoc,← sq,map_add,tip_scale,tip_scale,tip_root hQ hr,
    tip_root_sq hQ hr,mul_zero,mul_one,zero_add]

lemma tip_lin_mul (hr : Q.natDegree = 3) (a b c d : K) :
    tip hQ (lin Q a b * lin Q c d) = b*d := by
  rw [show lin Q a b = of Q a + of Q b * root Q by rfl,add_mul,mul_assoc,map_add,tip_scale,tip_scale,tip_lin hQ hr,
    mul_comm (root Q),tip_lin_X hQ hr,mul_zero,zero_add]

include hQ in
lemma lin_inj (hr : Q.natDegree = 3) {a b c d : K} (he : lin Q a b = lin Q c d) :
    a = c ∧ b = d := by
  have := nontriv_residue hQ (by omega)
  have hb : b = d := by rw [← tip_lin_X hQ hr a b,he,tip_lin_X hQ hr]
  subst d
  exact ⟨(of Q).injective (add_right_cancel he),rfl⟩

lemma exists_lin (hr : Q.natDegree = 3) {t : AdjoinRoot Q} (ht : tip hQ t = 0) :
    ∃ a b : K, lin Q a b = t := by
  obtain ⟨p,hp,rfl⟩ := (tip_zero hQ (r := 2) hr).mp ht
  have hd : p.natDegree < 2 :=
    (mem_iff.mp hp).elim (fun h => by rw [h,natDegree_zero]; omega) id
  refine ⟨p.coeff 0,p.coeff 1,?_⟩
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' hd]
  simp [lin,sum_range_succ,mk_C,mk_X]

end DSWBlock.Plane

end

end zCubicCoeff

section zCubicLine

/-! Dividing a monic cubic by a monic linear polynomial. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] {Q : K[X]} (hQ : Q.Monic) {u : K}

def line (Q : K[X]) (u : K) := root Q - of Q u

def secPoly (Q : K[X]) (u : K) : K[X] :=
  X^2 + C (u+Q.coeff 2)*X + C (u^2 + Q.coeff 2*u + Q.coeff 1)

def secant (Q : K[X]) (u : K) := mk Q (secPoly Q u)

def slope (Q : K[X]) (u : K) := eval u (secPoly Q u)

include hQ in
lemma cubic_repr (hr : Q.natDegree = 3) :
    Q = X^3 + C (Q.coeff 2)*X^2 + C (Q.coeff 1)*X + C (Q.coeff 0) := by
  have h : Q.coeff 3 = 1 := by rw [← hr]; exact hQ
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' (by omega : Q.natDegree < 4)]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one,h,map_one,one_mul]
  ring

include hQ in
lemma cubic_eval (hr : Q.natDegree = 3) (u : K) :
    Q.eval u = u^3 + Q.coeff 2*u^2 + Q.coeff 1*u + Q.coeff 0 := by
  conv_lhs => rw [cubic_repr hQ hr]
  simp

include hQ in
lemma cubic_div (hr : Q.natDegree = 3) (u : K) :
    Q = (X-C u)*secPoly Q u + C (Q.eval u) := by
  rw [cubic_eval hQ hr]
  conv_lhs => rw [cubic_repr hQ hr]
  simp only [secPoly,map_add,map_mul,map_pow]
  ring

include hQ in
lemma line_sec (hr : Q.natDegree = 3) (u : K) :
    line Q u * secant Q u = -of Q (Q.eval u) := by
  have he := congrArg (mk Q) (cubic_div hQ hr u)
  rw [mk_self,map_add,map_mul,map_sub,mk_X,mk_C,mk_C] at he
  exact eq_neg_of_add_eq_zero_left he.symm

lemma sec_expr (Q : K[X]) (u : K) :
    secant Q u = root Q^2 + of Q (u+Q.coeff 2)*root Q +
      of Q (u^2 + Q.coeff 2*u + Q.coeff 1) := by
  simp only [secant,secPoly,map_add,map_mul,map_pow,mk_C,mk_X]

lemma line_lin (Q : K[X]) (a u : K) : of Q a * line Q u = lin Q (-(a*u)) a := by
  rw [line,lin,map_neg,map_mul]
  ring

include hQ in
lemma line_unit (hr : Q.natDegree = 3) : IsUnit (line Q u) ↔ Q.eval u ≠ 0 := by
  constructor
  · intro h he
    have ha := h.map (evalRing he)
    simp only [line,map_sub,evalRing_X,evalRing_of,sub_self] at ha
    exact not_isUnit_zero ha
  intro h
  have hs : IsUnit (line Q u * secant Q u) := by
    rw [line_sec hQ hr]
    exact ((isUnit_iff_ne_zero.mpr h).map (of Q)).neg
  exact (IsUnit.mul_iff.mp hs).1

variable [Fintype K]

lemma tip_line (hr : Q.natDegree = 3) (u : K) : tip hQ (line Q u) = 0 := by
  rw [line,map_sub,tip_root hQ hr,tip_of hQ hr,sub_self]

lemma tip_sec (hr : Q.natDegree = 3) (u : K) : tip hQ (secant Q u) = 1 := by
  rw [sec_expr,map_add,map_add,tip_scale,tip_root hQ hr,tip_root_sq hQ hr,
    tip_of hQ hr,mul_zero,add_zero,add_zero]

end DSWBlock.Plane

end

end zCubicLine

section zUnitCount

/-! Counting units of degree at most one in a cubic algebra. -/

noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic)

def unitSet (R : Type) [CommRing R] [Fintype R] := (univ : Finset R).filter IsUnit

@[simp] lemma unitSet_mem {R : Type} [CommRing R] [Fintype R] (x : R) :
    x ∈ unitSet R ↔ IsUnit x := by simp [unitSet]

def roots0 (Q : K[X]) := univ.filter (fun x => Q.eval x = 0)
def nonroots (Q : K[X]) := univ.filter (fun x => Q.eval x ≠ 0)

omit [Fintype K] in
lemma roots0_le [Fintype K] (hQ : Q ≠ 0) : (roots0 Q).card ≤ Q.natDegree := by
  have he : roots0 Q = Q.roots.toFinset := by
    ext u
    simp [roots0,mem_roots hQ,IsRoot]
  rw [he]
  exact (Multiset.toFinset_card_le _).trans (card_roots' Q)

lemma root_count (Q : K[X]) : (roots0 Q).card + (nonroots Q).card = Fintype.card K :=
  (card_filter_add_card_filter_not (s := univ) (fun x => Q.eval x = 0)).trans card_univ

def linearUnit (Q : K[X]) (p : Kˣ × Option ↥(nonroots Q)) : AdjoinRoot Q :=
  match p.2 with
  | none => of Q p.1
  | some t => of Q p.1 * line Q t

omit [Fintype K] in
lemma lin_zero (Q : K[X]) (a : K) : lin Q a 0 = of Q a := by
  rw [lin,map_zero,zero_mul,add_zero]

include hQ in
lemma linearUnit_inj (hr : Q.natDegree = 3) : Function.Injective (linearUnit Q) := by
  rintro ⟨a,_|u⟩ ⟨b,_|v⟩ he <;> simp only [linearUnit,line_lin] at he
  · have := nontriv_residue hQ (by omega)
    exact Prod.ext (Units.ext ((of Q).injective he)) rfl
  · rw [← lin_zero] at he
    exact (b.ne_zero (lin_inj hQ hr he).2.symm).elim
  · rw [← lin_zero] at he
    exact (a.ne_zero (lin_inj hQ hr he).2).elim
  obtain ⟨hh,ha⟩ := lin_inj hQ hr he
  have hab : a = b := Units.ext ha
  subst b
  have huv : u = v := Subtype.ext (mul_left_cancel₀ a.ne_zero (neg_injective hh))
  rw [huv]

variable [Fintype (AdjoinRoot Q)]

def shortUnits := (unitSet (AdjoinRoot Q)).filter (fun t => tip hQ t = 0)

omit [Fintype K] in
@[simp] lemma shortUnits_mem (t : AdjoinRoot Q) :
    t ∈ shortUnits hQ ↔ IsUnit t ∧ tip hQ t = 0 := by simp [shortUnits]

lemma shortUnits_lower (hr : Q.natDegree = 3) :
    (Fintype.card K - 1)*((nonroots Q).card+1) ≤ (shortUnits hQ).card := by
  have h : (univ.image (linearUnit Q)) ⊆ shortUnits hQ := by
    intro t ht
    obtain ⟨⟨a,_|u⟩,_,rfl⟩ := mem_image.mp ht <;> rw [shortUnits_mem] <;>
      simp only [linearUnit]
    · exact ⟨a.isUnit.map (of Q),tip_of hQ hr a⟩
    have hn := (mem_filter.mp u.property).2
    exact ⟨(a.isUnit.map (of Q)).mul ((line_unit hQ hr).mpr hn),
      by rw [tip_scale,tip_line hQ hr,mul_zero]⟩
  have he := card_le_card h
  rwa [card_image_of_injective _ (linearUnit_inj hQ hr),card_univ,Fintype.card_prod,
    Fintype.card_option,Fintype.card_coe,Fintype.card_units] at he

end DSWBlock.Plane

end

end zUnitCount

section zUnitMax

/-! Two distinct roots give a sharper upper bound for the total number of units. -/

noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic)

lemma two_eval {u v : K} (hr : Q.natDegree = 3) (hu : Q.eval u = 0)
    (hv : Q.eval v = 0) (hne : u ≠ v) {t : AdjoinRoot Q}
    (ht : tip hQ t = 0) (he : evalRing hu t = 0) (hf : evalRing hv t = 0) :
    t = 0 := by
  obtain ⟨a,b,rfl⟩ := exists_lin hQ hr ht
  simp only [lin,map_add,map_mul,evalRing_of,evalRing_X] at he hf
  have hb : b = 0 := (mul_eq_zero.mp (show b*(u-v) = 0 by linear_combination he-hf)).resolve_right
    (sub_ne_zero.mpr hne)
  rw [hb,zero_mul,add_zero] at he
  rw [hb,lin_zero,he,map_zero]

variable [Fintype (AdjoinRoot Q)]

include hQ in
lemma units_upper (hr : Q.natDegree = 3) (hs : 1 < (roots0 Q).card) :
    (unitSet (AdjoinRoot Q)).card ≤ Fintype.card K * (Fintype.card K-1)^2 := by
  obtain ⟨u,v,hu,hv,hne⟩ := one_lt_card_iff.mp hs
  have hu' := (mem_filter.mp hu).2
  have hv' := (mem_filter.mp hv).2
  let f := fun t : AdjoinRoot Q => (tip hQ t,evalRing hu' t,evalRing hv' t)
  let S := (univ : Finset K) ×ˢ ((univ.erase (0:K)) ×ˢ (univ.erase (0:K)))
  have hm : Set.MapsTo f ↑(unitSet (AdjoinRoot Q)) (↑S : Set (K × K × K)) := by
    intro t ht
    have ha := (unitSet_mem t).mp ht
    simp [S,f,(ha.map (evalRing hu')).ne_zero,(ha.map (evalRing hv')).ne_zero]
  have hi : Function.Injective f := by
    intro a b he
    simp only [f,Prod.mk.injEq] at he
    apply sub_eq_zero.mp
    exact two_eval hQ hr hu' hv' hne (by rw [map_sub,he.1,sub_self])
      (by rw [map_sub,he.2.1,sub_self]) (by rw [map_sub,he.2.2,sub_self])
  have hh := card_le_card_of_injOn f hm hi.injOn
  simpa [S,card_erase_of_mem,sq] using hh

lemma shortUnits_large (hr : Q.natDegree = 3) (ho : Odd (Fintype.card K)) :
    ((unitSet (AdjoinRoot Q)).card : ℝ) ≤
      2*(Fintype.card K:ℝ)*(shortUnits hQ).card := by
  have hp := q_three ho
  have ha : ((Fintype.card K:ℝ)-1)*((nonroots Q).card+1 : ℝ) ≤ (shortUnits hQ).card := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (shortUnits_lower hQ hr)
    rwa [Nat.cast_mul,Nat.cast_sub Fintype.card_pos,Nat.cast_add,Nat.cast_one] at h
  have hc : ((roots0 Q).card:ℝ)+(nonroots Q).card = Fintype.card K := by
    exact_mod_cast root_count Q
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (by positivity))
  by_cases h : 1 < (roots0 Q).card
  · have h3 : ((roots0 Q).card:ℝ) ≤ 3 := by
      exact_mod_cast (roots0_le hQ.ne_zero).trans hr.le
    have hh := Nat.cast_le (α := ℝ) |>.mpr (units_upper hQ hr h)
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub Fintype.card_pos,Nat.cast_one] at hh
    apply hh.trans
    have h1 : (Fintype.card K:ℝ)-1 ≤ 2*((nonroots Q).card+1:ℝ) := by linarith
    convert mul_le_mul_of_nonneg_left h1
      (show 0 ≤ (Fintype.card K:ℝ)*((Fintype.card K:ℝ)-1) by nlinarith) using 1 <;> ring
  have h1 : ((roots0 Q).card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt h
  have hh := card_filter_le (univ : Finset (AdjoinRoot Q)) IsUnit
  rw [card_univ,residue_card hQ.ne_zero,hr] at hh
  have hb : ((unitSet (AdjoinRoot Q)).card:ℝ) ≤ (Fintype.card K:ℝ)^3 := by exact_mod_cast hh
  apply hb.trans
  have h2 : (Fintype.card K:ℝ)^2 ≤ 2*((Fintype.card K:ℝ)-1)*((nonroots Q).card+1:ℝ) := by
    nlinarith [mul_nonneg (show 0 ≤ (Fintype.card K:ℝ)-1 by linarith)
      (show 0 ≤ ((nonroots Q).card:ℝ)+1-Fintype.card K by linarith)]
  convert mul_le_mul_of_nonneg_left h2 (show 0 ≤ (Fintype.card K:ℝ) by positivity) using 1 <;> ring

end DSWBlock.Plane

end

end zUnitMax

section zDoubleShort

/-! A unit that is short in both affine charts must be a scalar. -/

noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {R : Type} [CommRing R] [Fintype R]

def negInv (t : R) := -Ring.inverse t

omit [Fintype R] in
lemma negInv_unit {t : R} (ht : IsUnit t) : IsUnit (negInv t) := (unit_inv ht).neg

omit [Fintype R] in
lemma negInv_inv {t : R} (ht : IsUnit t) : negInv (negInv t) = t := by
  rw [negInv,negInv,inv_neg_unit (unit_inv ht),Ring.inverse_inverse ht,neg_neg]

lemma units_sum_inv {E : Type} [AddCommMonoid E] (f : R → E) :
    (∑ t ∈ unitSet R, f (negInv t)) = ∑ t ∈ unitSet R, f t := by
  have h1 {x : R} (h : x ∈ unitSet R) : negInv x ∈ unitSet R :=
    (unitSet_mem _).mpr (negInv_unit ((unitSet_mem _).mp h))
  have h2 {x : R} (h : x ∈ unitSet R) : negInv (negInv x) = x :=
    negInv_inv ((unitSet_mem _).mp h)
  exact sum_nbij' negInv negInv (fun _ h => h1 h) (fun _ h => h1 h)
    (fun _ h => h2 h) (fun _ h => h2 h) (by intros; rfl)

variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic)

lemma double_constant (hr : Q.natDegree = 3) {t : AdjoinRoot Q}
    (ht : IsUnit t) (ha : tip hQ t = 0) (hb : tip hQ (negInv t) = 0) :
    ∃ a : Kˣ, of Q a = t := by
  have := nontriv_residue hQ (by omega)
  obtain ⟨a,b,he⟩ := exists_lin hQ hr ha
  obtain ⟨c,d,hf⟩ := exists_lin hQ hr hb
  have hi : lin Q a b * lin Q c d = -1 := by
    rw [he,hf,negInv,mul_neg,Ring.mul_inverse_cancel _ ht]
  have hbd : b*d = 0 := by
    rw [← tip_lin_mul hQ hr a b c d,hi,map_neg,tip_one hQ hr,neg_zero]
  have hz : b = 0 := by
    rcases mul_eq_zero.mp hbd with h|h
    · exact h
    rw [h,lin_zero] at hf hi
    have hc : c ≠ 0 := fun he => (negInv_unit ht).ne_zero (by rw [← hf,he,map_zero])
    apply (mul_eq_zero.mp (show c*b = 0 from ?_)).resolve_left hc
    rw [← tip_lin_X hQ hr a b,← tip_scale,mul_left_comm,← mul_assoc,hi,neg_one_mul,map_neg,
      tip_root hQ hr,neg_zero]
  rw [hz,lin_zero] at he
  have hn : a ≠ 0 := fun h => ht.ne_zero (by rw [← he,h,map_zero])
  exact ⟨Units.mk0 _ hn,he⟩

variable [Fintype (AdjoinRoot Q)]

def doubleShort := (shortUnits hQ).filter (fun t => tip hQ (negInv t) = 0)

lemma double_bound (hr : Q.natDegree = 3) :
    ((doubleShort hQ).card:ℝ) ≤ (Fintype.card K:ℝ)-1 := by
  have hs : doubleShort hQ ⊆ univ.image (fun a : Kˣ => of Q a) := by
    intro t ht
    obtain ⟨ha,hb⟩ := mem_filter.mp ht
    rw [shortUnits_mem] at ha
    obtain ⟨a,he⟩ := double_constant hQ hr ha.1 ha.2 hb
    exact mem_image.mpr ⟨a,mem_univ a,he⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans card_image_le)
  rwa [card_univ,Fintype.card_units,Nat.cast_sub Fintype.card_pos,Nat.cast_one] at h

end DSWBlock.Plane

end

end zDoubleShort

section zRadialForm

/-! Evaluating the radial quadratic form by an incidence count. -/

noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical InnerProductSpace ComplexConjugate
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic)

lemma real_inner_complex (a b : ℝ) : ⟪(a:ℂ),(b:ℂ)⟫_ℝ = a*b := by
  rw [real_inner_eq_re_inner (𝕜 := ℂ),RCLike.inner_apply]
  change Complex.re ((b:ℂ)*conj (a:ℂ)) = _
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,mul_comm]

def shortMark (t : AdjoinRoot Q) : ℝ := if tip hQ t = 0 then 1 else 0

lemma radial_mark (t : AdjoinRoot Q) :
    radial K (tip hQ t) = ((((Fintype.card K:ℝ)*shortMark hQ t)-1:ℝ):ℂ) := by
  by_cases ht : tip hQ t = 0 <;> simp [shortMark,radial,ht]

lemma radial_pair (s t : AdjoinRoot Q) :
    ⟪radial K (tip hQ s),radial K (tip hQ t)⟫_ℝ =
      (Fintype.card K:ℝ)^2*(shortMark hQ s*shortMark hQ t) -
      (Fintype.card K:ℝ)*shortMark hQ s - (Fintype.card K:ℝ)*shortMark hQ t + 1 := by
  rw [radial_mark,radial_mark,real_inner_complex]
  ring

variable [Fintype (AdjoinRoot Q)]

omit [Fintype K] in
lemma mark_sum :
    ∑ t ∈ unitSet (AdjoinRoot Q), shortMark hQ t = (shortUnits hQ).card := by
  simp only [shortMark,← sum_filter,sum_const,nsmul_eq_mul,mul_one,shortUnits]

omit [Fintype K] in
lemma double_sum :
    ∑ t ∈ unitSet (AdjoinRoot Q), shortMark hQ t*shortMark hQ (negInv t) =
      (doubleShort hQ).card := by
  simp only [shortMark,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma radial_form :
    ⟪W (tipLift hQ (radial K)),tipLift hQ (radial K)⟫_ℝ =
      copies (AdjoinRoot Q)*((Fintype.card K:ℝ)^2 * (doubleShort hQ).card -
        (Fintype.card K:ℝ)*(shortUnits hQ).card - (Fintype.card K:ℝ)*(shortUnits hQ).card +
        (unitSet (AdjoinRoot Q)).card) := by
  have he : ⟪W (tipLift hQ (radial K)),tipLift hQ (radial K)⟫_ℝ =
      copies (AdjoinRoot Q) * ∑ t ∈ unitSet (AdjoinRoot Q),
        ⟪radial K (tip hQ t),radial K (tip hQ (negInv t))⟫_ℝ := by
    rw [real_inner_comm,tipLift,aff_inner_real _ (aff_reg _).scale.W,unitSet,sum_filter]
    apply congrArg
    exact sum_congr rfl fun t _ => by
      rw [W_eval,aff_def,neg_one_mul]
      split <;> simp [negInv]
  rw [he]
  simp_rw [radial_pair]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    units_sum_inv (shortMark hQ),mark_sum,double_sum,sum_const,nsmul_eq_mul,mul_one]

end DSWBlock.Plane

end

end zRadialForm

section zRadialBound

/-! The radial inversion estimate, including the split cubic over the field of three elements. -/

noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic)

lemma radial_norm (K : Type) [Field K] [Fintype K] :
    ∑ t, ‖radial K t‖^2 = (Fintype.card K:ℝ)*((Fintype.card K:ℝ)-1) := by
  have hv (a : Kˣ) : ‖radial K a‖^2 = 1 := by simp [radial,a.ne_zero]
  have ht : radial K 0 = (((Fintype.card K:ℝ)-1:ℝ):ℂ) := by simp [radial]
  rw [← units_sum_field (fun t => ‖radial K t‖^2),sum_congr rfl (fun a _ => hv a),
    sum_const,card_univ,Fintype.card_units,nsmul_eq_mul,Nat.cast_sub Fintype.card_pos,
    Nat.cast_one,ht,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

lemma sign_norm (K : Type) [Field K] [Fintype K] :
    ∑ t, ‖qSign K t‖^2 = (Fintype.card K:ℝ)-1 := by
  have hv (a : Kˣ) : ‖qSign K a‖^2 = 1 := by rw [← norm_pow,qSign_sq a.ne_zero,norm_one]
  rw [← units_sum_field (fun t => ‖qSign K t‖^2),sum_congr rfl (fun a _ => hv a),
    sum_const,card_univ,Fintype.card_units,nsmul_eq_mul,Nat.cast_sub Fintype.card_pos,
    Nat.cast_one,qSign_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_one]

variable [Fintype (AdjoinRoot Q)]

theorem invert_radial (hr : Q.natDegree = 3) (ho : Odd (Fintype.card K)) :
    invertForm (tipLift hQ (radial K)) ≤ ‖tipLift hQ (radial K)‖^2 := by
  have hp := copies_pos (AdjoinRoot Q)
  rw [invertForm,radial_form,tipLift_norm hQ (r := 2) hr,radial_norm]
  have hb := double_bound hQ hr
  have hc := shortUnits_large hQ hr ho
  have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg (Fintype.card K:ℝ))
  have he := add_le_add hh hc
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ (Fintype.card K:ℝ) * copies (AdjoinRoot Q) by positivity)]

end DSWBlock.Plane

end

end zRadialBound
