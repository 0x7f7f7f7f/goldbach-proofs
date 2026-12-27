import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup007Bruhat
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup011Wave

section zCellSum

/-! Evaluating the continued-fraction sum in the affine chart. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {k : ℕ} {Q : K[X]}

lemma sum_cell {E : Type} [AddCommMonoid E] (k : ℕ) (G : K[X] → K[X] → K[X] → E) :
    (∑ c : Cell K k, G c.B (-c.w) (-c.z)) =
      ∑ b ∈ M K k, ∑ z ∈ V K k, ∑ w ∈ V K k, if b ∣ z*w-1 then G b z w else 0 := by
  let S := (M K k) ×ˢ ((V K k) ×ˢ (V K k))
  let valid := fun v : K[X] × K[X] × K[X] => v.1 ∣ v.2.1*v.2.2-1
  have hs : ∀ v, v ∈ S.filter valid ↔
      (v.1 ∈ M K k ∧ v.2.1 ∈ V K k ∧ v.2.2 ∈ V K k) ∧ v.1 ∣ v.2.1*v.2.2-1 := by
    simp only [S,valid,mem_filter,mem_product,implies_true]
  trans ∑ v ∈ S.filter valid, G v.1 v.2.1 v.2.2
  · refine sum_bij (fun c _ => (c.B,-c.w,-c.z)) ?_ ?_ ?_ (by intros; rfl)
    · intro c _
      exact (hs _).mpr ⟨⟨c.hB,V_neg c.hw,V_neg c.hz⟩,by simpa [mul_comm] using c.hd⟩
    · intro a _ b _ he
      simp only [Prod.mk.injEq,neg_inj] at he
      exact Cell.ext he.1 he.2.1 he.2.2
    · rintro ⟨b,z,w⟩ h
      obtain ⟨⟨hb,hz,hw⟩,hd⟩ := (hs _).mp h
      refine ⟨⟨b,-z,-w,hb,V_neg hz,V_neg hw,?_⟩,mem_univ _,?_⟩
      · simpa [mul_comm] using hd
      · simp
  simp only [sum_filter,S,sum_product,valid]

omit [Fintype K] in
lemma coprime_one (Q : K[X]) : IsCoprime Q 1 := ⟨0,1,by simp⟩

namespace Plane

lemma act_point (Q : K[X]) (a : K[X]) (c : Cell K k) :
    act (mk Q) c (1,mk Q a) =
      (mk Q (-((-c.z)*a+c.p)),mk Q (-c.w+c.B*a)) := by
  simp only [act,map_neg,map_add,map_mul,mul_one]
  apply Prod.ext <;> dsimp ; ring

omit [Fintype K] in
lemma denom_unit {b w z a t : K[X]} (hb : b ≠ 0) (hd : b ∣ z*w-1)
    (hc : connects Q 1 b z w a t) : IsUnit (mk Q (z+b*a)) := by
  have h := (dvd_mul_right Q b).trans ((split_det hb Q 1 z w a t).mpr ⟨hd,hc⟩)
  rw [mul_comm (z+b*a)] at h
  have h' := (coprime_det (coprime_one Q) h).map (mk Q)
  rw [mk_eq_zero.mpr (dvd_refl Q),isCoprime_zero_right] at h'
  exact h'

lemma chart_cell (Q : K[X]) (F : K[X] → ℂ) (a : K[X]) (c : Cell K k) :
    chart Q F (act (mk Q) c (1,mk Q a)) =
      ∑ t ∈ V K Q.natDegree, if connects Q 1 c.B (-c.w) (-c.z) a t then F t else 0 := by
  rw [act_point,chart_def]
  refine sum_congr rfl fun t _ => ?_
  have hd : c.B ∣ -c.w * -c.z - 1 := by simpa [mul_comm] using c.hd
  have he : mk Q t * mk Q (-c.w+c.B*a) = mk Q (-(-c.z*a+c.p)) ↔
      connects Q 1 c.B (-c.w) (-c.z) a t := by
    rw [← map_mul,mk_eq_mk,sub_neg_eq_add,mul_comm t,← add_assoc,connects,
      neg_mul_neg,mul_comm c.w, Cell.p]
  apply if_congr _ rfl rfl
  rw [he]
  exact Iff.intro (fun h => h.2) (fun h =>
    ⟨denom_unit c.monic.ne_zero hd h,h⟩)

end Plane
end DSWBlock

end

end zCellSum

section zTwistCell

/-! Index the primitive determinant-H sum by determinant-one cells.
The quotient in the second coordinate is the polynomial part of H w/B. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {k : ℕ}

namespace Cell
variable (c : Cell K k) (H : K[X])

def shift : K[X] := H*c.w/c.B

def residue : K[X] := -(H*c.w % c.B)

lemma residue_eq : c.residue H = -H*c.w + c.B * c.shift H := by
  unfold residue shift
  linear_combination -EuclideanDomain.mod_add_div (H*c.w) c.B

lemma residue_mem : c.residue H ∈ V K k := by
  have h := mod_mem c.monic.ne_zero (H*c.w)
  rw [c.deg] at h
  exact V_neg h

lemma valid : admissible H c.B (c.residue H) (-c.z) := by
  refine ⟨(coprime_of_inv c.hd).neg_left, ?_⟩
  rw [residue, neg_mul_neg]
  exact mul_sub_det c.z H (by rw [mul_comm]; exact c.hd)

lemma quotient :
    (c.residue H * -c.z - H) / c.B = H*c.p - c.z*c.shift H := by
  apply (EuclideanDomain.eq_div_of_mul_eq_right c.monic.ne_zero _).symm
  rw [residue_eq]
  linear_combination H*c.det

lemma ext_Bz {c' : Cell K k} (hb : c.B = c'.B) (hz : c.z = c'.z) : c = c' := by
  apply Cell.ext hb _ hz
  have hh := c'.hd
  rw [← hb, ← hz] at hh
  exact inv_unique c.monic.ne_zero (by rw [c.deg]; exact c.hw)
    (by rw [c.deg]; exact c'.hw) c.hd hh

end Cell

lemma sum_twist {E : Type} [AddCommMonoid E] (k : ℕ) (H : K[X])
    (G : K[X] → K[X] → K[X] → E) :
    (∑ c : Cell K k, G c.B (c.residue H) (-c.z)) =
      ∑ b ∈ M K k, ∑ z ∈ V K k, ∑ w ∈ V K k, if admissible H b z w then G b z w else 0 := by
  let S := (M K k) ×ˢ ((V K k) ×ˢ (V K k))
  let valid := fun v : K[X] × K[X] × K[X] => admissible H v.1 v.2.1 v.2.2
  have hs : ∀ v, v ∈ S.filter valid ↔
      (v.1 ∈ M K k ∧ v.2.1 ∈ V K k ∧ v.2.2 ∈ V K k) ∧ admissible H v.1 v.2.1 v.2.2 := by
    simp only [S,valid,mem_filter,mem_product,implies_true]
  trans ∑ v ∈ S.filter valid, G v.1 v.2.1 v.2.2
  · refine sum_bij (fun c _ => (c.B,c.residue H,-c.z)) ?_ ?_ ?_ (by intros; rfl)
    · intro c _
      exact (hs _).mpr ⟨⟨c.hB,c.residue_mem H,V_neg c.hz⟩,c.valid H⟩
    · intro a _ b _ he
      simp only [Prod.mk.injEq,neg_inj] at he
      exact a.ext_Bz he.1 he.2.2
    · rintro ⟨b,z,w⟩ h
      obtain ⟨⟨hb,hz,hw⟩,hc,hd⟩ := (hs _).mp h
      obtain ⟨hb',hdeg⟩ := mem_M.mp hb
      obtain ⟨x,hx,hx'⟩ := inv_exists hb'.ne_zero hc.neg_left
      rw [hdeg] at hx
      let c : Cell K k := ⟨b,x,-w,hb,hx,V_neg hw,hx'⟩
      have eh : -c.z = w := neg_neg _
      have hh : b ∣ c.residue H*w-H := by rw [← eh]; exact (c.valid H).2
      have he := det_unique hb'.ne_zero hc (by rw [hdeg]; exact c.residue_mem H)
        (by rw [hdeg]; exact hz) hh hd
      exact ⟨c,mem_univ _,by rw [he,eh]⟩
  simp only [sum_filter,S,sum_product,valid]

end DSWBlock

end

end zTwistCell

section zTwist

/-! Triangular precomposition and the twisted cell operator. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [CommRing R]
variable (π : K[X] →+* R) {H : K[X]} {F : Vec R}

def triangular (H L : K[X]) (z : R × R) : R × R :=
  (π H*z.1,z.2+π L*z.1)

def twist (H L : K[X]) : Op R := pull (triangular π H L)

@[simp] lemma twist_eval (H L : K[X]) (F : Vec R) (x y : R) :
    twist π H L F (x,y) = F (π H*x,y+π L*x) := rfl

lemma hom.twist (hF : hom F) (H L : K[X]) : hom (twist π H L F) := by
  intro u x y
  rw [twist_eval,twist_eval, mul_left_comm (π H), mul_left_comm (π L),← mul_add,hF u]

lemma twist_norm [Fintype R] (hH : IsUnit (π H)) (L : K[X]) (F : Vec R) :
    ‖twist π H L F‖ = ‖F‖ := by
  have he : Function.Injective (triangular π H L) := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    simp only [triangular,Prod.mk.injEq] at h
    have hx := hH.mul_left_cancel h.1
    subst x'
    exact Prod.ext rfl (add_right_cancel h.2)
  exact pull_norm (Equiv.ofBijective _ he.bijective_of_finite) _

variable [Fintype K]

def UH (H : K[X]) (n : ℕ) : Op R :=
  ((Fintype.card K:ℂ)^n)⁻¹ •
    ∑ c : Cell K n, twist π H (c.shift H) ∘ₗ pull (act π c)

lemma UH_def (H : K[X]) (n : ℕ) (F : Vec R) :
    UH π H n F = ((Fintype.card K:ℂ)^n)⁻¹ •
      ∑ c : Cell K n, twist π H (c.shift H) (pull (act π c) F) := by
  simp only [UH, LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply]

lemma hom.UH (hF : hom F) (H : K[X]) (n : ℕ) : hom (UH π H n F) := by
  rw [UH_def]
  exact (hom.sum fun _ _ => (hF.act π _).twist π H _).smul _

lemma UH_zero (H : K[X]) (F : Vec R) : UH π H 0 F = twist π H 0 F := by
  rw [UH_def,pow_zero,inv_one,one_smul,Fintype.sum_unique]
  change twist π H ((Cell.base K).shift H) (pull (act π (Cell.base K)) F) = _
  have h : pull (act π (Cell.base K)) F = F := by
    refine PiLp.ext fun ⟨x,y⟩ => ?_
    simp [act, Cell.base, Cell.p]
  rw [h]
  simp [Cell.shift, Cell.base]

end DSWBlock.Plane

end

end zTwist

section zPrecision

/-! Each common initial digit of degree s gains 2s coefficients at infinity. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cell
variable {K : Type} [Field K] [Fintype K] {n s h : ℕ}

def close (h : ℕ) (c d : Cell K n) : Prop :=
  c.w*d.B - d.w*c.B = 0 ∨ (c.w*d.B - d.w*c.B).natDegree + h < n+n

lemma close_zero (c d : Cell K n) : close 0 c d := by
  have hv := V_sub (V_prod d.hB c.hw) (V_prod c.hB d.hw)
  simpa only [close, Nat.add_zero, mul_comm d.B c.w, mul_comm c.B d.w] using mem_iff.mp hv

lemma close_short (c d : Cell K n) (hc : c.w.natDegree + h < n)
    (hd : d.w.natDegree + h < n) : close h c d := by
  have ha : (c.w*d.B).natDegree ≤ c.w.natDegree+n := by simpa only [d.deg] using (natDegree_mul_le (p := c.w) (q := d.B))
  have hb : (d.w*c.B).natDegree ≤ d.w.natDegree+n := by simpa only [c.deg] using (natDegree_mul_le (p := d.w) (q := c.B))
  have := natDegree_sub_le (c.w*d.B) (d.w*c.B)
  exact Or.inr (by omega)

lemma join_cross (c d : Cell K n) (u : Kˣ) (a : ↥(M K s)) (hs : 0 < s) :
    (c.join u a hs).w * (d.join u a hs).B -
    (d.join u a hs).w * (c.join u a hs).B = c.w*d.B - d.w*c.B := by
  simp only [join_w,join_B]
  linear_combination (c.w*d.B-d.w*c.B)*kc_inv u

lemma close.join {c d : Cell K n} (hh : close (h-2*s) c d)
    (u : Kˣ) (a : ↥(M K s)) (hs : 0 < s) :
    close h (c.join u a hs) (d.join u a hs) := by
  rw [close,join_cross]
  exact hh.imp_right (fun e => by omega)

lemma shift_eq (H : K[X]) {c d : Cell K n} (hh : close H.natDegree c d) :
    c.shift H = d.shift H := by
  have hv : H * (c.w*d.B - d.w*c.B) ∈ V K (n+n) := by
    rcases hh with he|he
    · exact mem_iff.mpr (Or.inl (by rw [he,mul_zero]))
    have h1 : (H * (c.w*d.B - d.w*c.B)).natDegree ≤
        H.natDegree + (c.w*d.B - d.w*c.B).natDegree := natDegree_mul_le
    exact mem_iff.mpr (Or.inr (by omega))
  have hs := V_add hv (V_sub (V_prod d.hB (c.residue_mem H)) (V_prod c.hB (d.residue_mem H)))
  have he : H * (c.w*d.B - d.w*c.B) + (d.B*c.residue H - c.B*d.residue H) =
      (c.B*d.B)*(c.shift H - d.shift H) := by
    rw [residue_eq,residue_eq]
    ring
  rw [he] at hs
  have hn := mul_ne_zero c.monic.ne_zero d.monic.ne_zero
  have hd : (c.B*d.B).natDegree = n+n := (mem_M.mp (M_prod c.hB d.hB)).2
  have hz : (c.B*d.B)*(c.shift H - d.shift H) = 0 := by
    rw [← hd] at hs
    rw [← CuspFiber.lower hn hs]
    exact EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right _ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)

end DSWBlock.Cell

end

end zPrecision

section zCharge

/-! The cost of subdividing the cell sum by h coefficients. -/

noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Plane

variable (K : Type) [Field K] [Fintype K]

def charge (h : ℕ) : ℝ := 4 * (Fintype.card K:ℝ)^((h+1)/2) - 3

omit [Field K] in
lemma charge_zero : charge K 0 = 1 := by norm_num [charge]

omit [Field K] in
lemma charge_add_two (h : ℕ) :
    charge K (h+2) = (Fintype.card K:ℝ) * (charge K h+3) - 3 := by
  rw [charge, charge, show (h+2+1)/2 = (h+1)/2 + 1 by omega,pow_succ]
  ring

lemma charge_one (h : ℕ) : 1 ≤ charge K h := by
  rw [charge]
  linarith [one_le_pow₀ (show (1:ℝ) ≤ Fintype.card K by exact_mod_cast Fintype.card_pos) (n := (h+1)/2)]

lemma card_unit_real : (Fintype.card Kˣ:ℝ) = (Fintype.card K:ℝ) - 1 := by
  classical
  rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

def charge_sum (h : ℕ) : ℝ := ∑ j ∈ range h, (1 + charge K (h - 2*(j+1)))

omit [Field K] in
lemma charge_sum_add_two (h : ℕ) :
    charge_sum K (h+2) = charge_sum K h + charge K h + 3 := by
  rw [charge_sum,sum_range_succ',sum_range_succ]
  have he : ∀ j, h+2-2*(j+1+1) = h-2*(j+1) := fun j => by omega
  simp only [he,show h-2*(h+1) = 0 by omega,show h+2-2*(0+1) = h by omega,charge_zero]
  rw [charge_sum]
  ring

lemma charge_rec (h : ℕ) :
    1 + (Fintype.card Kˣ:ℝ) * charge_sum K h ≤ charge K h := by
  rw [card_unit_real]
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    match h with
    | 0 => simp [charge_sum,charge_zero]
    | 1 =>
      norm_num [charge_sum,charge]
      linarith [show (1:ℝ) ≤ Fintype.card K by exact_mod_cast Fintype.card_pos]
    | h+2 =>
      rw [charge_sum_add_two,charge_add_two]
      linarith [ih h (by omega)]

lemma charge_bound (n h : ℕ) {B : ℝ} (hb : 0 ≤ B) :
    B + (∑ j ∈ range (min n h),
      (Fintype.card Kˣ:ℝ) * ((1 + charge K (h-2*(j+1))) * B)) ≤ charge K h * B := by
  simp_rw [← mul_assoc]
  rw [← sum_mul,← mul_sum]
  conv_lhs => lhs; rw [← one_mul B]
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (charge_rec K h)) hb
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right n h))
    fun j _ _ => by linarith [charge_one K (h-2*(j+1))]

end DSWBlock.Plane

end

end zCharge

section zWeight

/-! A contraction-valued weight which is constant on sufficiently close cells. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {n h s t : ℕ}

def weighted (G : Cell K n → Op R) (F : Vec R) : Vec R :=
  ((Fintype.card K:ℂ)^n)⁻¹ • ∑ c : Cell K n, G c (pull (act π c) F)

def layer (G : Cell K n → Op R) (F : Vec R) (t : ℕ) : Vec R :=
  ((Fintype.card K:ℂ)^n)⁻¹ • ∑ c : Cell K n with c.w.natDegree = t,
    G c (pull (act π c) F)

def branch (G : Cell K (t+s) → Op R) (u : Kˣ) (a : ↥(M K s)) (hs : 0 < s)
    (c : Cell K t) : Op R :=
  G (c.join u a hs) ∘ₗ pull (step π (-u⁻¹) a.val)

lemma layer_eq (G : Cell K (t+s) → Op R) (F : Vec R) (hs : 0 < s) :
    layer π G F t = ((Fintype.card K:ℂ)^s)⁻¹ • ∑ u : Kˣ, ∑ a : ↥(M K s),
      weighted π (branch π G u a hs) F := by
  rw [layer, Cell.sum_join hs, sum_comm]
  simp only [weighted,← smul_sum,smul_smul,pow_add,mul_inv]
  rw [mul_comm ((Fintype.card K:ℂ)^t)⁻¹]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  rw [branch,LinearMap.comp_apply]
  exact congrArg _ (PiLp.ext fun z => by simp only [pull_eval,act_join])

lemma weighted_const (A : Op R) (F : Vec R) :
    weighted π (fun _ : Cell K n => A) F = A (U π n F) := by
  rw [weighted,U_def,map_smul,map_sum]

lemma weighted_zero (G : Cell K 0 → Op R) (F : Vec R) :
    weighted π G F = G default (U π 0 F) := by
  rw [weighted,U_def,map_smul,Fintype.sum_unique,Fintype.sum_unique]

variable [Fintype R]

omit [Fintype K] in
lemma step_norm (u : Kˣ) (a : K[X]) (F : Vec R) :
    ‖pull (step π u a) F‖ = ‖F‖ := by
  have he : Function.Injective (step π u a) := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ hh
    simp only [step,Prod.mk.injEq] at hh
    have hy := (unit_kc π u).neg.mul_left_cancel hh.1
    subst y'
    exact Prod.ext ((unit_kc π u⁻¹).mul_left_cancel (add_right_cancel hh.2)) rfl
  exact pull_norm (Equiv.ofBijective _ he.bijective_of_finite) F

structure Controlled (h : ℕ) (G : Cell K n → Op R) : Prop where
  norm : ∀ c F, ‖G c F‖ ≤ ‖F‖
  eq : ∀ c d, Cell.close h c d → G c = G d

lemma Controlled.branch {G : Cell K (t+s) → Op R} (hg : Controlled h G)
    (u : Kˣ) (a : ↥(M K s)) (hs : 0 < s) :
    Controlled (h-2*s) (branch π G u a hs) where
  norm c F := (hg.norm _ _).trans_eq (step_norm π _ _ F)
  eq c d hh := by rw [Plane.branch,Plane.branch, hg.eq _ _ (hh.join u a hs)]

omit [CommRing R] in
lemma Controlled.tail {G : Cell K n → Op R} (hg : Controlled h G) :
    ∃ A : Op R, (∀ F, ‖A F‖ ≤ ‖F‖) ∧ ∀ c, c.w.natDegree + h < n → G c = A := by
  by_cases he : ∃ c : Cell K n, c.w.natDegree + h < n
  · obtain ⟨d,hd⟩ := he
    exact ⟨G d,hg.norm d, fun c hc => hg.eq _ _ (Cell.close_short c d hc hd)⟩
  exact ⟨0,fun F => by simp,fun c hc => (he ⟨c,hc⟩).elim⟩

end DSWBlock.Plane

end

end zWeight

section zWeightLayer

/-! Subtract a common weight on the long first digits. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {n h s t : ℕ}

lemma weighted_layers (hn : 0 < n) (G : Cell K n → Op R) (F : Vec R) :
    weighted π G F = ∑ j ∈ range n, layer π G F (n-(j+1)) := by
  have ht : ∀ c : Cell K n, c ∈ univ → c.w.natDegree ∈ range n :=
    fun c _ => mem_range.mpr (c.w_lt hn)
  rw [weighted,← sum_fiberwise_of_maps_to ht,smul_sum]
  symm
  refine sum_bij (fun j _ => n-(j+1)) ?_ ?_ ?_ (by intros; rfl)
  · intro j hj
    exact mem_range.mpr (by omega)
  · intro i hi j hj he
    rw [mem_range] at hi hj
    omega
  · intro i hi
    rw [mem_range] at hi
    exact ⟨n-(i+1),mem_range.mpr (by omega),by omega⟩

lemma weighted_decomp (hn : 0 < n) {G : Cell K n → Op R} (F : Vec R)
    {A : Op R} (ha : ∀ c : Cell K n, c.w.natDegree + h < n → G c = A) :
    weighted π G F = A (U π n F) + ∑ j ∈ range (min n h),
      (layer π G F (n-(j+1)) - layer π (fun _ : Cell K n => A) F (n-(j+1))) := by
  rw [← sub_eq_iff_eq_add',← weighted_const π,weighted_layers π hn,weighted_layers π hn,
    ← sum_sub_distrib]
  symm
  refine sum_subset (range_mono (min_le_left n h)) ?_
  intro j hj hnj
  rw [mem_range] at hj
  rw [mem_range] at hnj
  rw [sub_eq_zero,layer,layer]
  congr 1
  refine sum_congr rfl fun c hc => ?_
  have := (mem_filter.mp hc).2
  rw [ha c (by omega)]

variable [Fintype R]

omit [CommRing R] in
lemma digit_average_norm (G : Kˣ → ↥(M K s) → Vec R) {B : ℝ}
    (hg : ∀ u a, ‖G u a‖ ≤ B) :
    ‖((Fintype.card K:ℂ)^s)⁻¹ • ∑ u : Kˣ, ∑ a : ↥(M K s), G u a‖ ≤
    (Fintype.card Kˣ:ℝ) * B := by
  rw [norm_smul,norm_inv,norm_pow,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity)]
  have he := norm_sum_le_of_le (univ : Finset Kˣ) (f := fun u => ∑ a, G u a)
    (fun u _ => norm_sum_le_of_le univ (n := fun _ => B) (fun a _ => hg u a))
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe,card_M,Nat.cast_pow] at he
  exact he.trans_eq (by ring)

lemma layer_bound {G : Cell K n → Op R} {A : Op R} (F : Vec R)
    (hs : 0 < s) (hn : n = t+s) (ha : ∀ X, ‖A X‖ ≤ ‖X‖)
    {B : ℝ} (hu : ‖U π t F‖ ≤ B) (hg : Controlled h G)
    (hb : ∀ G' : Cell K t → Op R, Controlled (h-2*s) G' →
      ‖weighted π G' F‖ ≤ charge K (h-2*s) * B) :
    ‖layer π G F t - layer π (fun _ : Cell K n => A) F t‖ ≤
      (Fintype.card Kˣ:ℝ) * ((1+charge K (h-2*s))*B) := by
  subst n
  rw [layer_eq π G F hs,layer_eq π _ F hs,← smul_sub,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  apply digit_average_norm
  intro u a
  apply (norm_sub_le _ _).trans
  rw [add_mul,one_mul,add_comm B]
  refine add_le_add (hb _ (hg.branch π u a hs)) ?_
  have he : branch π (fun _ : Cell K (t+s) => A) u a hs =
      fun _ : Cell K t => A ∘ₗ pull (step π (-u⁻¹) a.val) := rfl
  rw [he,weighted_const,LinearMap.comp_apply]
  exact (ha _).trans ((step_norm π _ _ _).trans_le hu)

end DSWBlock.Plane

end

end zWeightLayer

section zWeightBound

/-! Reducing arbitrary twists to the untwisted norm problem. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {n h : ℕ} {B : ℝ} {F : Vec R}

theorem weighted_bound (hu : ∀ t ≤ n, ‖U π t F‖ ≤ B)
    {G : Cell K n → Op R} (hg : Controlled h G) :
    ‖weighted π G F‖ ≤ charge K h * B := by
  induction n using Nat.strong_induction_on generalizing h with
  | ind n ih =>
    have hp := (norm_nonneg _).trans (hu n le_rfl)
    by_cases hn : n = 0
    · subst n
      rw [weighted_zero]
      exact (hg.norm _ _).trans ((hu 0 le_rfl).trans
        (le_mul_of_one_le_left hp (charge_one K h)))
    obtain ⟨A,ha,he⟩ := hg.tail
    rw [weighted_decomp π (by omega) F he]
    refine (norm_add_le _ _).trans (le_trans ?_ (charge_bound K n h hp))
    apply add_le_add ((ha _).trans (hu n le_rfl))
    refine norm_sum_le_of_le _ fun j hj => ?_
    rw [mem_range] at hj
    apply layer_bound π F (s := j+1) (by omega) (by omega) ha (hu _ (by omega)) hg
    intro G' hg'
    exact ih _ (by omega) (fun t ht => hu t (by omega)) hg'

theorem UH_bound {H : K[X]} (hH : IsUnit (π H)) (hu : ∀ t ≤ n, ‖U π t F‖ ≤ B) :
    ‖UH π H n F‖ ≤ charge K H.natDegree * B := by
  rw [UH_def]
  exact weighted_bound π hu (G := fun c : Cell K n => twist π H (c.shift H))
    ⟨fun c X => (twist_norm π hH _ X).le,
      fun _ _ hc => congrArg (twist π H) (Cell.shift_eq H hc)⟩

end DSWBlock.Plane

end

end zWeightBound

section zTwistChart

/-! The determinant-H cell operator in the affine chart. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {k : ℕ} {Q H : K[X]}

omit [Fintype K] in
lemma unit_mk (hH : IsCoprime Q H) : IsUnit (mk Q H) := by
  have h := hH.symm.map (mk Q)
  rwa [mk_eq_zero.mpr (dvd_refl Q),isCoprime_zero_right] at h

omit [Fintype K] in
lemma denom_unit_twist {b w z a t : K[X]} (hb : b ≠ 0) (hH : IsCoprime Q H)
    (hd : b ∣ z*w-H) (hc : connects Q H b z w a t) : IsUnit (mk Q (z+b*a)) := by
  have h := (dvd_mul_right Q b).trans ((split_det hb Q H z w a t).mpr ⟨hd,hc⟩)
  rw [mul_comm (z+b*a)] at h
  exact unit_mk (coprime_det hH h).symm

lemma twist_point (Q H : K[X]) (a : K[X]) (c : Cell K k) :
    act (mk Q) c (triangular (mk Q) H (c.shift H) (1,mk Q a)) =
      (mk Q (-((-c.z)*a+(c.residue H * -c.z - H)/c.B)),mk Q (c.residue H+c.B*a)) := by
  rw [c.quotient, c.residue_eq]
  simp only [triangular,act,map_neg,map_add,map_mul,map_sub,mul_one]
  apply Prod.ext <;> dsimp <;> ring

lemma chart_twist (hH : IsCoprime Q H) (F : K[X] → ℂ) (a : K[X]) (c : Cell K k) :
    twist (mk Q) H (c.shift H) (pull (act (mk Q) c) (chart Q F)) (1,mk Q a) =
      ∑ t ∈ V K Q.natDegree, if connects Q H c.B (c.residue H) (-c.z) a t then F t else 0 := by
  rw [twist,pull_eval,pull_eval,twist_point,chart_def]
  refine sum_congr rfl fun t _ => ?_
  apply if_congr _ rfl rfl
  rw [← map_mul,mk_eq_mk,sub_neg_eq_add,mul_comm t,← add_assoc]
  exact Iff.intro (fun h => h.2) (fun h =>
    ⟨denom_unit_twist c.monic.ne_zero hH (c.valid H).2 h,h⟩)

lemma walk_twist (hH : IsCoprime Q H) (k : ℕ) (F : K[X] → ℂ) (a : K[X]) :
    walk Q H k F a = (Fintype.card K:ℂ)^k * UH (mk Q) H k (chart Q F) (1,mk Q a) := by
  rw [UH_def,PiLp.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (pow_ne_zero _ (q_ne K)),eval_sum]
  simp_rw [chart_twist hH]
  rw [sum_twist k H (fun b z w => ∑ t ∈ V K Q.natDegree,
      if connects Q H b z w a t then F t else 0),walk]
  refine sum_congr rfl fun b hb => ?_
  rw [shell,(mem_M.mp hb).2]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  by_cases h : admissible H b z w <;> simp [incidence,h]

lemma walk_mass_twist (hH : IsCoprime Q H) (k : ℕ) (F : K[X] → ℂ) :
    mass (V K Q.natDegree) (walk Q H k F) =
    ((Fintype.card K:ℝ)^k)^2 *
      mass (V K Q.natDegree) (fun a => UH (mk Q) H k (chart Q F) (1,mk Q a)) := by
  rw [mass,mass,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [walk_twist hH,norm_mul,norm_pow,Complex.norm_natCast,mul_pow]

lemma walk_transfer_twist [Fintype (AdjoinRoot Q)] (hQ : Q ≠ 0) (hH : IsCoprime Q H) {A : ℝ}
    {F : K[X] → ℂ} (h : ‖UH (mk Q) H k (chart Q F)‖^2 ≤ A * ‖chart Q F‖^2) :
    mass (V K Q.natDegree) (walk Q H k F) ≤
    ((Fintype.card K:ℝ)^k)^2 * A * mass (V K Q.natDegree) F := by
  have he := (affine_le hQ ((chart_hom Q F).UH (mk Q) H k)).trans h
  rw [chart_norm hQ, mul_left_comm A] at he
  rw [walk_mass_twist hH,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left he (copies_pos _)) (sq_nonneg _)

end DSWBlock.Plane

end

end zTwistChart

section zWalkChart

/-! Transfer from the plane estimate to the residue walk on the level. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {k : ℕ} {Q : K[X]}

namespace Plane

lemma walk_chart (Q : K[X]) (k : ℕ) (F : K[X] → ℂ) (a : K[X]) :
    walk Q 1 k F a = (Fintype.card K:ℂ)^k * U (mk Q) k (chart Q F) (1,mk Q a) := by
  rw [U_def,PiLp.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (pow_ne_zero _ (q_ne K)),eval_sum]
  simp only [pull_eval,chart_cell]
  rw [sum_cell k (fun b z w => ∑ t ∈ V K Q.natDegree,
      if connects Q 1 b z w a t then F t else 0),walk]
  refine sum_congr rfl fun b hb => ?_
  rw [shell,(mem_M.mp hb).2]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  by_cases h : b ∣ z*w-1
  · have h' := coprime_det (coprime_one b) h
    simp [incidence,admissible,h,h']
  simp [incidence,admissible,h]

lemma walk_mass (Q : K[X]) (k : ℕ) (F : K[X] → ℂ) :
    mass (V K Q.natDegree) (walk Q 1 k F) =
    ((Fintype.card K:ℝ)^k)^2 *
      mass (V K Q.natDegree) (fun a => U (mk Q) k (chart Q F) (1,mk Q a)) := by
  rw [mass,mass,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [walk_chart,norm_mul,norm_pow,Complex.norm_natCast,mul_pow]

lemma walk_transfer [Fintype (AdjoinRoot Q)] (hQ : Q ≠ 0) {A : ℝ}
    {F : K[X] → ℂ} (h : ‖U (mk Q) k (chart Q F)‖^2 ≤ A * ‖chart Q F‖^2) :
    mass (V K Q.natDegree) (walk Q 1 k F) ≤
    ((Fintype.card K:ℝ)^k)^2 * A * mass (V K Q.natDegree) F := by
  have he := (affine_le hQ ((chart_hom Q F).U (mk Q) k)).trans h
  rw [chart_norm hQ, mul_left_comm A] at he
  rw [walk_mass,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left he (copies_pos _)) (sq_nonneg _)

end Plane

theorem walk_off (hQ : Q ≠ 0) (k : ℕ) {F : K[X] → ℂ} (h : off (V K Q.natDegree) F) :
    mass (V K Q.natDegree) (walk Q 1 k F) ≤
      ((Fintype.card K:ℝ)^k)^2 * Fintype.card K * mass (V K Q.natDegree) F := by
  let := Plane.fin hQ
  exact Plane.walk_transfer hQ
    (Plane.U_sq_le (mk Q) k (Plane.chart_hom Q F) (Plane.chart_off h))

end DSWBlock

end

end zWalkChart
