import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup042SplitAverage
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup032FieldAction
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup040StripCount
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup014ChargeWindow

section zSplitTest

/-! The compact prime test for a split quadratic level and a linear prime.
The adjoint exchanges the two heights, so a single block estimate suffices. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
    {π : K[X] →+* R} {P : K[X]} {F : HeckeFamily K R}

omit [Field K] [Fintype K] in
lemma NoMean.atZero (h : NoMean F) : NoMean (Plane.atZero F) := by
  intro s D
  by_cases hs : s=0
  · subst s; rw [atZero_zero,h]
  rw [Plane.atZero,ite_eq_right hs,map_zero]

namespace SplitData
variable (S : SplitData π P)
include S

lemma up (ho : Odd (Fintype.card K)) (hu : IsUnit (π P))
    (hp : P.natDegree=1) (hm : P.Monic) (hf : Clean F) (hs : Stops 2 F) :
    heightSq 1 (lowPart (move π P F)) ≤ (4*Fintype.card K:ℝ)*heightSq 0 F := by
  have he := S.whole ho hu hp hm hf hs
  unfold heightSq
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card K:ℝ)+1 by positivity)
  rw [mul_left_comm, mul_assoc 4 (Fintype.card K:ℝ) (volume K 0 * _)]
  refine (mul_le_mul_of_nonneg_left he (volume_pos K 1).le).trans_eq ?_
  linear_combination 4*(Fintype.card K:ℝ)*(∑ D, ‖F 0 D‖^2) * volume_ratio K

lemma down (ho : Odd (Fintype.card K)) (hu : IsUnit (π P))
    (hp : P.natDegree=1) (hm : P.Monic) (hf : Clean F) (hs : Stops 2 F) (hn : NoMean F) :
    heightSq 0 (lowPart (move π P F)) ≤ (4*Fintype.card K:ℝ)*heightSq 1 F := by
  let W := lowPart (move π P F)
  let G := atZero W
  have hg : Clean G := (hf.move π hu).low.atZero
  have ht : Stops 2 G := atZero_stops _
  have hg₀ : NoMean G := (low_zero _).atZero
  have hx : heightPair 0 W G=heightSq 0 W := by
    rw [← height_self]
    simp [heightPair,G]
  have he : heightSq 0 G=heightSq 0 W := by simp [heightSq,G]
  have ha : heightPair 1 (lowPart (move π P G)) F=heightSq 0 W :=
    (height_adj hp hm hu hs ht hg hn hg₀).symm.trans hx
  have hl : 0 < 4*(Fintype.card K:ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  have hb := height_ineq 1 (lowPart (move π P G)) F hl.le
  rw [ha] at hb
  have hc := S.up ho hu hp hm hg ht
  rw [he] at hc
  change heightSq 0 W ≤ _
  apply le_of_mul_le_mul_left _ hl
  linear_combination hb + hc

theorem test (ho : Odd (Fintype.card K)) (hu : IsUnit (π P))
    (hp : P.natDegree=1) (hm : P.Monic) : LowTest π P 2 := by
  intro F hf _ hs hn
  have ha := S.up ho hu hp hm hf hs
  have hb := S.down ho hu hp hm hf hs hn
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) (rootSize_pos P).le)
    (normN_pos 2 F))
  rw [mul_pow,mul_pow,rootSize_sq,hp,pow_one,heights_two,heights_two]
  linear_combination ha + hb

end SplitData
end DSWBlock.Plane

end

end zSplitTest

section zLowField

/-! Subtracting an arbitrary scalar in the field chart overestimates
the squared norm after removing the translation average. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
open Lin
variable {E : Type} [Field E] [Fintype E] {F : Vec E}

lemma field_top (F : Vec E) : (F-A F) (1,0)=0 := by
  rw [PiLp.sub_apply,A_eval]
  simp only [mul_zero,add_zero,sum_const,card_univ,nsmul_eq_mul,
    inv_mul_cancel_left₀ (card_ne E),sub_self]

lemma field_const (F : Vec E) (x : E) : A F (x,1)=A F (0,1) := by
  rw [A_eval,A_eval]
  simp only [mul_one,zero_add]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.addLeft x) (fun y => F (y,1)))

lemma field_mean (F : Vec E) : ∑ x, (F-A F) (x,1)=0 := by
  simp only [PiLp.sub_apply,field_const,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [A_eval]
  simp only [zero_add,mul_one,mul_inv_cancel_left₀ (card_ne E),sub_self]

lemma low_field (hF : Regular F) (c : ℂ) :
    ‖F-A F‖^2 ≤ (Fintype.card Eˣ:ℝ) * ∑ x, ‖F (x,1)-c‖^2 := by
  rw [(hF.sub hF.A).proj_norm,Fintype.sum_option]
  simp only [column,field_top,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he (x : E) : F (x,1)-c=(F-A F) (x,1)+(A F (0,1)-c) := by
    rw [PiLp.sub_apply,field_const,sub_add_sub_cancel]
  simp only [he,norm_add_sq_real,sum_add_distrib,← mul_sum,← sum_inner,field_mean,
    inner_zero_left,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

end DSWBlock.Plane

end

end zLowField

section zFieldCoordinates

/-! Identifying the height-one output with the field sample. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Plane
open Lin
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {π : K[X] →+* E} {P : K[X]} {F : HeckeFamily K E}

structure FieldData (π : K[X] →+* E) (P : K[X]) where
  B : Lin.Basis K E
  diag : ∀ x : K, π (C x)=algebraMap K E x
  prime : B.r=(π P)⁻¹

namespace FieldData
variable (S : FieldData π P)

omit [Fintype E] in
include S in
lemma konst_field (a : Special K) {G : Vec E} (h : Regular G) (p : Pt E) :
    op π (konst a) G (column p)=G (column (mob (Basis.extend E a.val) p)) := by
  have he : op π (konst a) G (column p)=G ((Basis.extend E a.val).val.act (column p)) := by
    simp only [op_eval,konst,Arr.map,Arr.act,Basis.extend_val,S.diag]
  exact he.trans (h.proj_eq (act_ne _ (column_ne p)))

omit [Fintype E] in
lemma step_field {G : Vec E} (h : Regular G) (hu : IsUnit (π P)) (x : E) (t : K) :
    op π (linearStep P t) G (x,1)=G (column (some ((x+(algebraMap K E) t)*S.B.r))) := by
  have he : op π (linearStep P t) G (x,1)=G (x+(algebraMap K E) t,π P) := by
    simp only [op_eval,linearStep,map_one,map_zero,one_mul,mul_one,zero_mul,zero_add,S.diag]
  rw [he,h.proj_eq (v:=(x+(algebraMap K E) t,π P)) (by simp [Prod.mk_eq_zero,hu.ne_zero])]
  simp [proj,hu.ne_zero,S.prime,div_eq_mul_inv]

lemma move_values (hu : IsUnit (π P)) (hp : P.natDegree=1) (hm : P.Monic)
    (hf : Clean F) (hs : Stops 2 F) (D : Arr K) (a : Special K) (x : E) :
    move π P F 1 (a.val.val*D) (x,1) =
      S.B.fieldSample (fun p => frameAvg π F D (column p)) a.val⁻¹ x := by
  rw [hs.linear π hp hm,eval_sum,Basis.fieldSample]
  refine sum_congr rfl fun t _ => ?_
  rw [S.step_field (hf.frame_reg π _) hu,frame_cov]
  exact S.konst_field a⁻¹ (hf.frame_reg π _) _

lemma low_sample (hu : IsUnit (π P)) (hp : P.natDegree=1) (hm : P.Monic)
    (hf : Clean F) (hs : Stops 2 F) (D : Arr K) (a : Special K) (c : ℂ) :
    ‖lowPart (move π P F) 1 (a.val.val*D)‖^2 ≤
      (Fintype.card Eˣ:ℝ) * ∑ x,
        ‖S.B.fieldSample (fun p => frameAvg π F D (column p)) a.val⁻¹ x-c‖^2 := by
  have hx := low_field ((hf.move π hu) 1 (a.val.val*D)).1 c
  simp only [S.move_values hu hp hm hf hs] at hx
  exact hx

end FieldData
end DSWBlock.Plane

end

end zFieldCoordinates

section zFieldFrame

/-! The estimate on all frames for a linear prime and a quadratic field. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Plane
open Lin
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {π : K[X] →+* E} {P : K[X]} {F : HeckeFamily K E}

namespace FieldData
variable (S : FieldData π P)

include S

lemma frame_bound (ho : Odd (Fintype.card K)) (hu : IsUnit (π P))
    (hp : P.natDegree=1) (hm : P.Monic) (hf : Clean F) (hs : Stops 2 F) (D : Arr K) :
    ((Fintype.card K:ℝ)+1)*(∑ a : Special K, ‖lowPart (move π P F) 1 (a.val.val*D)‖^2) ≤
      (Fintype.card K:ℝ)^2 * (4 * Fintype.card (Special K) * ‖frameAvg π F D‖^2) := by
  obtain ⟨c,hc⟩ := S.B.field_sample_bound ho (fun p => frameAvg π F D (column p))
  have he := sum_le_sum (s:=univ) (fun a _ => S.low_sample hu hp hm hf hs D a c)
  rw [← mul_sum] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (Fintype.card K:ℝ)+1)).trans ?_
  rw [mul_left_comm,(hf.frame_reg π D).proj_norm]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (Fintype.card Eˣ:ℝ))).trans_eq ?_
  rw [S.B.deg.card,Nat.cast_pow]
  ring

lemma whole (ho : Odd (Fintype.card K)) (hu : IsUnit (π P))
    (hp : P.natDegree=1) (hm : P.Monic) (hf : Clean F) (hs : Stops 2 F) :
    ((Fintype.card K:ℝ)+1)*(∑ D, ‖lowPart (move π P F) 1 D‖^2) ≤
      4*(Fintype.card K:ℝ)^2 * ∑ D, ‖F 0 D‖^2 := by
  have hx := sum_le_sum (s:=univ) (fun D _ => S.frame_bound ho hu hp hm hf hs D)
  have he (a : Special K) : (∑ D : Arr K, ‖lowPart (move π P F) 1 (a.val.val*D)‖^2)=
      ∑ D, ‖lowPart (move π P F) 1 D‖^2 :=
    Equiv.sum_comp (frameAct a) (fun D => ‖lowPart (move π P F) 1 D‖^2)
  simp only [← mul_sum] at hx
  rw [sum_comm] at hx
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (frame_contract π F) (by positivity :
    0 ≤ 4*(Fintype.card K:ℝ)^2))
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Special K):ℝ) by positivity)
  linear_combination hx

end FieldData
end DSWBlock.Plane

end

end zFieldFrame

section zFieldTest

/-! Combine the two height bounds for an irreducible quadratic level. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [Field R] [Fintype R] [Algebra K R] [Module.Finite K R]
    {π : K[X] →+* R} {P : K[X]} {F : HeckeFamily K R}

namespace FieldData
variable (S : FieldData π P)
include S

lemma up (ho : Odd (Fintype.card K)) (hu : IsUnit (π P))
    (hp : P.natDegree=1) (hm : P.Monic) (hf : Clean F) (hs : Stops 2 F) :
    heightSq 1 (lowPart (move π P F)) ≤ (4*Fintype.card K:ℝ)*heightSq 0 F := by
  have he := S.whole ho hu hp hm hf hs
  unfold heightSq
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card K:ℝ)+1 by positivity)
  rw [mul_left_comm, mul_assoc 4 (Fintype.card K:ℝ) (volume K 0 * _)]
  refine (mul_le_mul_of_nonneg_left he (volume_pos K 1).le).trans_eq ?_
  linear_combination 4*(Fintype.card K:ℝ)*(∑ D, ‖F 0 D‖^2) * volume_ratio K

lemma down (ho : Odd (Fintype.card K)) (hu : IsUnit (π P))
    (hp : P.natDegree=1) (hm : P.Monic) (hf : Clean F) (hs : Stops 2 F) (hn : NoMean F) :
    heightSq 0 (lowPart (move π P F)) ≤ (4*Fintype.card K:ℝ)*heightSq 1 F := by
  let W := lowPart (move π P F)
  let G := atZero W
  have hg : Clean G := (hf.move π hu).low.atZero
  have ht : Stops 2 G := atZero_stops _
  have hg₀ : NoMean G := (low_zero _).atZero
  have hx : heightPair 0 W G=heightSq 0 W := by
    rw [← height_self]
    simp [heightPair,G]
  have he : heightSq 0 G=heightSq 0 W := by simp [heightSq,G]
  have ha : heightPair 1 (lowPart (move π P G)) F=heightSq 0 W :=
    (height_adj hp hm hu hs ht hg hn hg₀).symm.trans hx
  have hl : 0 < 4*(Fintype.card K:ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  have hb := height_ineq 1 (lowPart (move π P G)) F hl.le
  rw [ha] at hb
  have hc := S.up ho hu hp hm hg ht
  rw [he] at hc
  change heightSq 0 W ≤ _
  apply le_of_mul_le_mul_left _ hl
  linear_combination hb + hc

theorem test (ho : Odd (Fintype.card K)) (hu : IsUnit (π P))
    (hp : P.natDegree=1) (hm : P.Monic) : LowTest π P 2 := by
  intro F hf _ hs hn
  have ha := S.up ho hu hp hm hf hs
  have hb := S.down ho hu hp hm hf hs hn
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) (rootSize_pos P).le)
    (normN_pos 2 F))
  rw [mul_pow,mul_pow,rootSize_sq,hp,pow_one,heights_two,heights_two]
  linear_combination ha + hb

end FieldData
end DSWBlock.Plane

end

end zFieldTest

section zTwoRoots

/-! Interpolation at two distinct roots realizes the residue ring as a
product. A coprime linear polynomial takes distinct nonzero values. -/
noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
namespace DSWBlock
open Plane
variable {K : Type} [Field K] {Q P : K[X]} {a b : K}

lemma split_quadratic (hm : Q.Monic) (hr : Q.natDegree=2) (hs : Q.Splits) (hf : Squarefree Q) :
    ∃ a b, a ≠ b ∧ eval a Q=0 ∧ eval b Q=0 := by
  obtain ⟨x,y,hxy⟩ := Multiset.card_eq_two.mp (hs.natDegree_eq_card_roots.symm.trans hr)
  have he := hs.eq_prod_roots_of_monic hm
  rw [hxy] at he
  simp at he
  refine ⟨x,y,?_,by rw [he];simp,by rw [he];simp⟩
  intro e
  subst y
  exact not_isUnit_X_sub_C x (hf _ (dvd_of_eq he.symm))

lemma linear_diff (hp : P.natDegree=1) (hab : a ≠ b) : eval a P ≠ eval b P := by
  obtain ⟨x,hx,y,rfl⟩ := natDegree_eq_one.mp hp
  simpa [hx] using hab

lemma root_away (hc : IsCoprime Q P) (ha : eval a Q=0) : eval a P ≠ 0 := by
  intro he
  obtain ⟨x,y,h⟩ := hc
  have ht := congrArg (eval a) h
  simp [ha,he] at ht

def twoEval (ha : eval a Q=0) (hb : eval b Q=0) : AdjoinRoot Q →+* K × K :=
  (Hyper.value Q a ha).prod (Hyper.value Q b hb)

lemma twoEval_mk (ha : eval a Q=0) (hb : eval b Q=0) (f : K[X]) :
    twoEval ha hb (mk Q f)=(eval a f,eval b f) := by
  simp [twoEval]

lemma twoEval_onto (ha : eval a Q=0) (hb : eval b Q=0) (hab : a ≠ b) :
    Function.Surjective (twoEval ha hb) := by
  rintro ⟨x,y⟩
  refine ⟨mk Q (C ((x-y)/(a-b))*(X-C b)+C y),?_⟩
  rw [twoEval_mk]
  simp [div_mul_cancel₀ _ (sub_ne_zero.mpr hab)]

variable [Fintype K] [Fintype (AdjoinRoot Q)]

lemma twoEval_bij (hm : Q.Monic) (hr : Q.natDegree=2)
    (ha : eval a Q=0) (hb : eval b Q=0) (hab : a ≠ b) : Function.Bijective (twoEval ha hb) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨twoEval_onto ha hb hab,?_⟩
  rw [← Fintype.card_congr (residueEquiv hm.ne_zero),Fintype.card_coe,CuspWindow.count,hr,sq,
    Fintype.card_prod]

theorem twoRoots (hm : Q.Monic) (hr : Q.natDegree=2) (hs : Q.Splits) (hf : Squarefree Q)
    (hp : P.natDegree=1) (hc : IsCoprime Q P) : Nonempty (SplitData (mk Q) P) := by
  obtain ⟨x,y,hxy,hx,hy⟩ := split_quadratic hm hr hs hf
  let e := RingEquiv.ofBijective (twoEval hx hy) (twoEval_bij hm hr hx hy hxy)
  have he (p : K[X]) : e.symm (eval x p,eval y p)=mk Q p := by
    rw [← twoEval_mk hx hy]
    exact e.symm_apply_apply _
  exact ⟨⟨e.symm,eval x P,eval y P,fun t => by simpa using he (C t),he P,
    root_away hc hx,root_away hc hy,linear_diff hp hxy⟩⟩

end DSWBlock

end

end zTwoRoots

section zCentreBound

/-! Equidistribution of the constant matrix for any prescribed
determinant with nonzero constant term, initially at leading frame I. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {H : K[X]} {ψ : K → ℂ} {f : Arr K → ℂ}

def cost (Q : Quad K) (u : ℕ) (H : K[X]) :=
  1 + sieveCost u H + 4*(Fintype.card (Arr K):ℝ)*Q.weight H

lemma cost_ge (Q : Quad K) (u : ℕ) (H : K[X]) : 1 + sieveCost u H ≤ cost Q u H := by
  unfold cost Quad.weight
  exact le_add_of_nonneg_right (by positivity)

lemma one_cost (Q : Quad K) (u : ℕ) (H : K[X]) : 1 ≤ cost Q u H :=
  le_trans (le_add_of_nonneg_right (by unfold sieveCost; positivity)) (cost_ge Q u H)

lemma centre_zero (H : K[X]) (f : Arr K → ℂ) :
    ‖∑ A ∈ framed 0 0 0 0 H 1, f (layer 0 A)‖ ≤ size f := by
  have hu : (framed 0 0 0 0 H 1).card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    obtain ⟨_,ha,ea⟩ := central_iff.mp hA
    obtain ⟨_,hb,eb⟩ := central_iff.mp hB
    apply layer_ext
    rintro (_|i)
    · rw [ea,eb]
    rw [layers_shape.mp ha _ (by omega),layers_shape.mp hb _ (by omega)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _A ∈ framed 0 0 0 0 H 1, size f := sum_le_sum fun _ _ => at_size f _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left (size_nonneg _) (by exact_mod_cast hu)

theorem centre_bound (Q : Quad K) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (hh : eval 0 H ≠ 0) (hf : Ground (eval 0 H) f) (u : ℕ) :
    ‖∑ A ∈ framed u u 0 0 H 1, f (layer 0 A)‖ ≤
      cost Q u H * (Fintype.card K:ℝ)^u * size f := by
  have hn : H ≠ 0 := by rintro rfl; simp at hh
  cases u with
  | zero =>
    rw [pow_zero,mul_one]
    exact (centre_zero H f).trans (le_mul_of_one_le_left (size_nonneg _) (one_cost _ _ _))
  | succ m =>
    let h := eval 0 H
    let S := framed (m+1) (m+1) 0 0 H 1
    have he : (∑ A ∈ S, f (layer 0 A)) = (∑ A ∈ S, rest h f (layer 0 A)) +
        portion h f * ∑ A ∈ S, correction h (layer 0 A) := by
      simp only [rest,sum_sub_distrib,← mul_sum,sub_add_cancel]
    rw [he]
    have hr := balanced_bound Q ho hψ hh (hf.balanced ho hh) hn m
    rw [central_sum (two_ne ho)] at hr
    have hq : 0 ≤ Q.weight H := by unfold Quad.weight; positivity
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (hr.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (rest_le h f) hq) (by positivity)))
      (mul_le_mul (portion_le h f) (correction_bound (m+1) H)
        (norm_nonneg _) (size_nonneg _))).trans ?_
    unfold cost
    have hn' := size_nonneg f
    apply le_of_sub_nonneg
    ring_nf
    positivity

end DSWBlock.Transfer

end

end zCentreBound

section zLeftFrame

/-! Changing the leading matrix by an invertible constant map. -/
noncomputable section
open Polynomial Finset
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {D E : Arr K} {A : Arr K[X]} {H : K[X]} {u : ℕ}

lemma has_inverse (hD : D.det ≠ 0) : ∃ E : Arr K, E*D=1 ∧ D*E=1 := by
  refine ⟨Arr.scalar D.det⁻¹ * D.adj,?_,?_⟩
  · rw [mul_assoc,Arr.adj_mul,Arr.scalar_mul,inv_mul_cancel₀ hD,Arr.scalar_one]
  rw [← mul_assoc,← Arr.scalar_comm,mul_assoc,Arr.mul_adj,Arr.scalar_mul,
    inv_mul_cancel₀ hD,Arr.scalar_one]

def leftEquiv (D E : Arr K) (h : E*D=1) (h' : D*E=1) : Equiv.Perm (Arr K) where
  toFun A := D*A
  invFun A := E*A
  left_inv A := by dsimp; rw [← mul_assoc,h,one_mul]
  right_inv A := by dsimp; rw [← mul_assoc,h',one_mul]

lemma clift (D : Arr K) (u : ℕ) : Shape u u u u (D.map C) := by
  constructor <;> right <;> simp [Arr.map]

lemma edge_clift (D : Arr K) (u : ℕ) : edge u u u u (D.map C) = D := by
  simp [edge,rim,Arr.map]

lemma layer_clift (D : Arr K) (A : Arr K[X]) : layer 0 (D.map C * A) = D*layer 0 A := by
  rw [layer_zero,layer_zero,Arr.map_mul]
  have he : (D.map C).map (evalRingHom 0) = D := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map]
  rw [he]

variable [Fintype K]

lemma clift_mem (D : Arr K) (hd : D.det ≠ 0) (h : A ∈ framed u u 0 0 H E) :
    D.map C * A ∈ framed u u 0 0 (C D.det * H) (D*E) := by
  obtain ⟨ht,he⟩ := mem_filter.mp h
  obtain ⟨hh,hs⟩ := mem_bases.mp ht
  have hf : Tight u u u u (D.map C) := ⟨clift _ _,by rw [edge_clift]; exact hd⟩
  exact mem_filter.mpr ⟨mem_bases.mpr ⟨by rw [Arr.det_mul,Arr.det_map,hh],hf.mul hs⟩,
    by rw [edge_mul hf.toShape hs.toShape,edge_clift,he]⟩

lemma change_sum (h : E*D=1) (h' : D*E=1) (u : ℕ) (H : K[X]) (f : Arr K → ℂ) :
    (∑ A ∈ framed u u 0 0 H D, f (layer 0 A)) =
    ∑ A ∈ framed u u 0 0 (C E.det * H) 1, f (D*layer 0 A) := by
  have he : D.det*E.det=1 := by rw [← Arr.det_mul,h',Arr.det_one]
  symm
  refine sum_nbij' (D.map C * ·) (E.map C * ·) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    have hv := clift_mem D (left_ne_zero_of_mul (he ▸ one_ne_zero : D.det*E.det ≠ 0)) hA
    rwa [← mul_assoc,← map_mul,he,map_one,one_mul,mul_one] at hv
  · intro A hA
    have hv := clift_mem E (right_ne_zero_of_mul (he ▸ one_ne_zero : D.det*E.det ≠ 0)) hA
    rwa [h] at hv
  · intro A _
    rw [← mul_assoc,← Arr.map_mul,h,Arr.map_one,one_mul]
  · intro A _
    rw [← mul_assoc,← Arr.map_mul,h',Arr.map_one,one_mul]
  intro A _
  rw [layer_clift]

lemma divs_unit {a : K} (ha : a ≠ 0) (hh : H ≠ 0) : divs (C a*H) = divs H := by
  have he := isUnit_C.mpr ha.isUnit
  ext p
  rw [divs_mem (mul_ne_zero he.ne_zero hh),divs_mem hh,he.dvd_mul_left]

lemma cost_unit (Q : Quad K) (u : ℕ) {a : K} (ha : a ≠ 0) (hh : H ≠ 0) :
    cost Q u (C a*H)=cost Q u H := by
  unfold cost sieveCost Quad.weight
  rw [divs_unit ha hh,Polynomial.map_mul,Polynomial.map_C,
    divs_unit (fun h => ha (Q.σ.injective (h.trans (map_zero _).symm))) (Polynomial.map_ne_zero hh)]

end DSWBlock.Transfer

end

end zLeftFrame

section zFlatFrame

/-! The estimate at equal row heights and source height zero for
arbitrary leading frame. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {H : K[X]} {ψ : K → ℂ}
  {f : Arr K → ℂ} {D : Arr K}

lemma cost_nonneg (Q : Quad K) (u : ℕ) (H : K[X]) : 0 ≤ cost Q u H :=
  zero_le_one.trans (one_cost Q u H)

lemma empty_bound (Q : Quad K) (u v s : ℕ) (H : K[X]) (D : Arr K) (f : Arr K → ℂ)
    (he : ¬ Valid u v s H D) :
    ‖∑ A ∈ framed u v s 0 H D, f (layer 0 A)‖ ≤
      cost Q u H * (Fintype.card K:ℝ)^u * size f := by
  have hx := cost_nonneg Q u H
  have hf := size_nonneg f
  rw [eq_empty_of_forall_notMem (s := framed u v s 0 H D) (fun _ hh => he (frame_valid hh)),
    sum_empty,norm_zero]
  positivity

lemma flat_bound (Q : Quad K) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (hh : eval 0 H ≠ 0) (hf : Ground (eval 0 H) f) (u : ℕ) (D : Arr K) :
    ‖∑ A ∈ framed u u 0 0 H D, f (layer 0 A)‖ ≤
      cost Q u H * (Fintype.card K:ℝ)^u * size f := by
  by_cases hv : Valid u u 0 H D
  swap
  · exact empty_bound Q _ _ _ _ _ _ hv
  obtain ⟨E,h,h'⟩ := has_inverse hv.full
  have he : D.det*E.det = 1 := by rw [← Arr.det_mul,h',Arr.det_one]
  have hE : E.det ≠ 0 := right_ne_zero_of_mul (he ▸ one_ne_zero : D.det*E.det ≠ 0)
  have hg : Ground (eval 0 (C E.det * H)) (fun M => f (D*M)) := by
    refine ⟨?_,(Equiv.sum_comp (leftEquiv D E h h') f).trans hf.2⟩
    intro M hM
    apply hf.1
    intro hm
    apply hM
    rw [eval_mul,eval_C,← hm,Arr.det_mul,← mul_assoc,show E.det*D.det = 1 by
      rw [mul_comm,he],one_mul]
  have hn : eval 0 (C E.det * H) ≠ 0 := by
    rw [eval_mul,eval_C]
    exact mul_ne_zero hE hh
  have hc : size (fun M => f (D*M))=size f := Equiv.sum_comp (leftEquiv D E h h') (fun M => ‖f M‖)
  rw [change_sum h h']
  have hb := centre_bound Q ho hψ hn hg u
  rwa [hc,cost_unit Q u hE hv.ne] at hb

end DSWBlock.Transfer

end

end zFlatFrame

section zRightShift

/-! At positive source height right translation by the constant upper
unipotent group preserves the leading frame. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {u v s : ℕ} {H : K[X]} {D : Arr K} {A : Arr K[X]}

lemma const_low (hs : 0 < s) (a : K) : Pin s 0 0 (C a) :=
  ⟨.inr (by simp),rim_lt (by simpa using hs)⟩

lemma shift_layer (A : Arr K[X]) (a : K) :
    layer 0 (A*Arr.upper (C a)) = layer 0 A * Arr.upper a := by
  rw [layer_zero,layer_zero,Arr.map_mul]
  have he : (Arr.upper (C a)).map (evalRingHom 0) = Arr.upper a := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,Arr.upper]
  rw [he]

variable [Fintype K]

lemma shift_mem (hs : 0 < s) (a : K) (h : A ∈ framed u v s 0 H D) :
    A * Arr.upper (C a) ∈ framed u v s 0 H D := by
  obtain ⟨hh,hn,hp,hq,hr,ht⟩ := framed_iff.mp h
  rw [framed_iff,Arr.det_mul,Arr.det_upper,mul_one]
  refine ⟨hh,hn,?_,?_,?_,?_⟩
  · simpa [Arr.upper] using hp
  · simpa [Arr.upper,add_comm] using hp.change hq (const_low hs a)
  · simpa [Arr.upper] using hr
  simpa [Arr.upper,add_comm] using hr.change ht (const_low hs a)

lemma shift_sum (hs : 0 < s) (a : K) (u v : ℕ) (H : K[X]) (D : Arr K) (f : Arr K → ℂ) :
    (∑ A ∈ framed u v s 0 H D, f (layer 0 A * Arr.upper a)) =
      ∑ A ∈ framed u v s 0 H D, f (layer 0 A) := by
  refine sum_nbij' (· * Arr.upper (C a)) (· * Arr.upper (C (-a)))
    (fun _ h => shift_mem hs _ h) (fun _ h => shift_mem hs _ h) ?_ ?_ ?_
  · intro A _; simp [mul_assoc]
  · intro A _; simp [mul_assoc]
  intro A _
  rw [shift_layer]

def column (f : Arr K → ℂ) (a c : K) :=
  (∑ M : Arr K with col M = (a,c), f M)/(Fintype.card K:ℂ)

lemma col_size (f : Arr K → ℂ) (a c : K) : ‖column f a c‖ ≤ size f := by
  rw [column,norm_div,Complex.norm_natCast]
  refine (div_le_self (norm_nonneg _) (by exact_mod_cast Fintype.card_pos)).trans ?_
  exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => norm_nonneg _))

lemma col_ground {h : K} (hh : h ≠ 0) {f : Arr K → ℂ} (hf : Ground h f) :
    ColGround (column f) := by
  constructor
  · rw [column,sum_eq_zero,zero_div]
    intro M hM
    have he := (mem_filter.mp hM).2
    have ha : M.a = 0 := congrArg Prod.fst he
    have hc : M.c = 0 := congrArg Prod.snd he
    exact hf.1 _ (by simp [Arr.det,ha,hc,Ne.symm hh])
  simp only [column,← sum_div]
  rw [← Fintype.sum_prod_type' (fun a c => ∑ M : Arr K with col M = (a,c), f M)]
  simp only [Prod.mk.eta,sum_fiberwise,hf.2,zero_div]

end DSWBlock.Transfer

end

end zRightShift

section zColumnOrbit

/-! The upper unipotent group is simply transitive on second columns
with fixed first column and fixed nonzero determinant. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {A M : Arr K} {x y : K}

lemma col_ne (h : A.det ≠ 0) : A.a ≠ 0 ∨ A.c ≠ 0 := by
  by_contra! he
  exact h (by simp [Arr.det,he.1,he.2])

lemma orbit_unique (h : A.det ≠ 0) (e : A*Arr.upper x=A*Arr.upper y) : x=y := by
  rcases col_ne h with ha|hc
  · apply mul_left_cancel₀ ha
    simpa [Arr.upper] using congrArg Arr.b e
  apply mul_left_cancel₀ hc
  simpa [Arr.upper] using congrArg Arr.d e

lemma orbit_surj (h : A.det ≠ 0) (he : M.det=A.det) (hc : col M=col A) :
    ∃ x, A*Arr.upper x=M := by
  have ha := congrArg Prod.fst hc
  have hr := congrArg Prod.snd hc
  change M.a=A.a at ha
  change M.c=A.c at hr
  rw [Arr.det,Arr.det,ha,hr] at he
  rcases col_ne h with h'|h'
  · refine ⟨(M.b-A.b)/A.a,?_⟩
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.upper,ha,hr,mul_div_cancel₀ _ h']
    field_simp
    linear_combination -he
  refine ⟨(M.d-A.d)/A.c,?_⟩
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.upper,ha,hr,mul_div_cancel₀ _ h']
  field_simp
  linear_combination he

variable [Fintype K] {h : K} {f : Arr K → ℂ}

lemma column_orbit (hh : h ≠ 0) (hf : Supported h f) (he : A.det=h) :
    column f A.a A.c = (∑ x, f (A*Arr.upper x))/(Fintype.card K:ℂ) := by
  have hn := he ▸ hh
  rw [column]
  congr 1
  let S := univ.filter (fun M : Arr K => col M=(A.a,A.c))
  have ht : (∑ M ∈ S, f M) = ∑ M ∈ S with M.det=h, f M := by
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun M _ => ?_
    split
    · rfl
    exact hf _ (by assumption)
  rw [ht]
  symm
  refine sum_bij (fun x _ => A*Arr.upper x) ?_ (fun _ _ _ _ e => orbit_unique hn e)
    ?_ (fun _ _ => rfl)
  · intro x _
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simp [col,Arr.upper]⟩,by simp [he]⟩
  intro M hM
  obtain ⟨hs,hd⟩ := mem_filter.mp hM
  obtain ⟨x,hx⟩ := orbit_surj hn (hd.trans he.symm) (mem_filter.mp hs).2
  exact ⟨x,mem_univ _,hx⟩

end DSWBlock.Transfer

end

end zColumnOrbit

section zPositiveFrame

/-! Local estimate for positive source height. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {u v s : ℕ} {H : K[X]} {f : Arr K → ℂ}

lemma average_column (hh : eval 0 H ≠ 0) (hf : Supported (eval 0 H) f) (hs : 0 < s)
    (u v : ℕ) (D : Arr K) :
    (∑ A ∈ framed u v s 0 H D, f (layer 0 A)) =
      ∑ A ∈ framed u v s 0 H D, column f (eval 0 A.a) (eval 0 A.c) := by
  have he (A) (hA : A ∈ framed u v s 0 H D) :
      column f (eval 0 A.a) (eval 0 A.c) =
      (∑ x, f (layer 0 A * Arr.upper x))/(Fintype.card K:ℂ) := by
    rw [← column_orbit hh hf (layer_det H A (framed_iff.mp hA).1),layer_zero]
    rfl
  rw [sum_congr rfl he,← sum_div,sum_comm]
  simp only [shift_sum hs _ u v H D f,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (q_nonzero K)]

theorem positive_bound (Q : Quad K) (hh : eval 0 H ≠ 0) (hf : Ground (eval 0 H) f)
    (hvu : v ≤ u) (hs : 0 < s) (D : Arr K) :
    ‖∑ A ∈ framed u v s 0 H D, f (layer 0 A)‖ ≤
      cost Q u H * (Fintype.card K:ℝ)^u * size f := by
  rw [average_column hh hf.1 hs]
  refine (first_bound hvu s D H (col_ground hh hf) (size_nonneg f) (col_size f)).trans ?_
  have hc : sieveCost u H ≤ cost Q u H :=
    (le_add_of_nonneg_left zero_le_one).trans (cost_ge Q u H)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (size_nonneg _)

end DSWBlock.Transfer

end

end zPositiveFrame

section zLocalMatrix

/-! Equidistribution at one rational point in every framed determinant
sum, including arbitrary source and target heights. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {H : K[X]} {D : Arr K} {A : Arr K[X]}
  {u v s : ℕ} {ψ : K → ℂ} {f : Arr K → ℂ}

def adjEquiv (K : Type) [Field K] : Equiv.Perm (Arr K) :=
  ⟨Arr.adj,Arr.adj,Arr.adj_adj,Arr.adj_adj⟩

lemma layer_adj (A : Arr K[X]) : layer 0 A.adj = (layer 0 A).adj := by
  simp [layer,Arr.adj]

lemma shift_pin {a : K} {p : K[X]} (hv : v ≤ u) :
    Pin v 0 a p ↔ Pin u (u-v) a p := by
  rw [Pin,Pin,rim_shift p (show v+(u-v)=u+0 by omega)]
  exact and_congr ⟨fun h => h.mono (by omega),fun h => h.mono (by omega)⟩ Iff.rfl

variable [Fintype K]

lemma adj_frames (hv : v ≤ u) :
    A ∈ framed u v 0 0 H D ↔ A.adj ∈ framed u u (u-v) 0 H D.adj := by
  rw [framed_iff,framed_iff,Arr.det_adj,Arr.det_adj]
  simp only [Arr.adj]
  constructor
  · rintro ⟨h,hn,ha,hb,hc,hd⟩
    exact ⟨h,hn,(shift_pin hv).mp hd,hb.neg,(shift_pin hv).mp hc.neg,ha⟩
  rintro ⟨h,hn,hd,hb,hc,ha⟩
  exact ⟨h,hn,ha,by simpa using hb.neg,by simpa using ((shift_pin hv).mpr hc).neg,
    (shift_pin hv).mpr hd⟩

lemma adj_sum (hv : v ≤ u) (H : K[X]) (D : Arr K) (f : Arr K → ℂ) :
    (∑ A ∈ framed u v 0 0 H D, f (layer 0 A)) =
      ∑ A ∈ framed u u (u-v) 0 H D.adj, f (layer 0 A).adj := by
  refine sum_nbij' Arr.adj Arr.adj (fun A h => (adj_frames hv).mp h) ?_
    (fun _ _ => Arr.adj_adj _) (fun _ _ => Arr.adj_adj _) ?_
  · intro A h
    rwa [adj_frames hv,Arr.adj_adj]
  intro A _
  rw [layer_adj,Arr.adj_adj]

theorem local_matrix (Q : Quad K) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (hh : eval 0 H ≠ 0) (hf : Ground (eval 0 H) f) (hv : v ≤ u) (s : ℕ) (D : Arr K) :
    ‖∑ A ∈ framed u v s 0 H D, f (layer 0 A)‖ ≤
      cost Q u H * (Fintype.card K:ℝ)^u * size f := by
  by_cases hs : 0 < s
  · exact positive_bound Q hh hf hv hs D
  rw [Nat.eq_zero_of_not_pos hs]
  obtain rfl|h := hv.eq_or_lt
  · exact flat_bound Q ho hψ hh hf _ _
  have hf' : Ground (eval 0 H) (fun M => f M.adj) :=
    ⟨fun _ h => hf.1 _ (by rwa [Arr.det_adj]),(Equiv.sum_comp (adjEquiv K) f).trans hf.2⟩
  have he : size (fun M => f M.adj)=size f := Equiv.sum_comp (adjEquiv K) (fun M => ‖f M‖)
  rw [adj_sum hv,← he]
  exact positive_bound Q hh hf' (le_refl _) (by omega : 0 < u-v) D.adj

end DSWBlock.Transfer

end

end zLocalMatrix
