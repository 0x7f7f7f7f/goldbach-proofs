import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup021AffineStep
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup014ChargeWindow

section zNormCircle

/-! The character sum over an affine norm circle reduces to a
projective quotient with four distinct roots. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {x a b : E} {χ : MulChar E ℂ}

structure CircleData (K : Type) [Field K] [Fintype K] [Algebra K E] [Module.Finite K E]
    (a b : E) : Prop where
  fixed : bar K E a = a
  center : a ≠ 0
  radius : b ≠ 0
  away : a^2 ≠ b*bar K E b

omit [Fintype E] in
lemma CircleData.add_ne (h : CircleData K a b) : a+b ≠ 0 := by
  intro he
  have hb := eq_neg_of_add_eq_zero_right he
  exact h.away (by rw [hb,map_neg,h.fixed,neg_mul_neg,sq])

omit [Fintype E] in
lemma CircleData.conj_ne (h : CircleData K a b) : a+bar K E b ≠ 0 := by
  have hz := map_ne_zero_iff (bar K E) (bar K E).injective |>.mpr h.add_ne
  rwa [map_add,h.fixed] at hz

def secondRoot (K : Type) [Field K] [Fintype K] [Algebra K E] [Module.Finite K E]
    (a b x : E) := (a*x + b*bar K E x)/(a+b)

lemma CircleData.apart (h : CircleData K a b) (hd : DegreeTwo K E) (hx : bar K E x ≠ x) :
    Apart K (secondRoot K a b x) x := by
  have h₁ := sub_ne_zero.mpr hx
  unfold secondRoot
  refine ⟨?_,hx,?_,?_⟩
  · rw [map_div₀,map_add,map_mul,map_mul,h.fixed,hd.invol,map_add,h.fixed]
    intro he
    have hu := (div_eq_div_iff h.conj_ne h.add_ne).mp he
    apply mul_ne_zero (sub_ne_zero.mpr h.away) h₁
    linear_combination hu
  · intro he
    have hu := (div_eq_iff h.add_ne).mp he
    apply mul_ne_zero h.radius h₁
    linear_combination hu
  rw [map_div₀,map_add,map_mul,map_mul,h.fixed,hd.invol,map_add,h.fixed]
  intro he
  have hu := (div_eq_iff h.conj_ne).mp he
  apply mul_ne_zero h.center h₁
  linear_combination hu

omit [Fintype E] in
lemma CircleData.factor (h : CircleData K a b) (hx : bar K E x ≠ x) (t : Option K) :
    a+b*normOne K x t = (a+b)*project K (secondRoot K a b x) x t := by
  cases t with
  | none => simp [project,normOne]
  | some t =>
    have hv := off_scalar hx t
    have h₁ := h.add_ne
    simp only [project,normOne,secondRoot]
    field_simp
    ring

lemma circle_sum (hd : DegreeTwo K E) (hx : bar K E x ≠ x)
    (h : CircleData K a b) (f : E → ℂ) :
    (∑ z : E with (z-a)*bar K E (z-a)=b*bar K E b, f z) =
      ∑ t : Option K, f (a+b*normOne K x t) := by
  symm
  refine sum_bij (fun t _ => a + b*normOne K x t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t _
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [add_sub_cancel_left,map_mul,mul_mul_mul_comm, normOne_mul hd hx, mul_one]
  · intro t _ u _ e
    exact normOne_inj hx (mul_left_cancel₀ h.radius (add_left_cancel e))
  intro z hz
  have h₁ := (mem_filter.mp hz).2
  have hb := h.radius
  have hb' : bar K E b ≠ 0 := (map_ne_zero_iff _ (bar K E).injective).mpr hb
  have he : (z-a)/b * bar K E ((z-a)/b) = 1 := by
    rw [map_div₀,div_mul_div_comm,h₁,div_self (mul_ne_zero hb hb')]
  obtain ⟨t,ht⟩ := normOne_onto hd hx he
  exact ⟨t,mem_univ _,by rw [ht,mul_div_cancel₀ _ hb,add_sub_cancel]⟩

theorem circle_bound (hd : DegreeTwo K E) (h : CircleData K a b) (hn : χ ≠ 1) :
    ‖∑ z : E with (z-a)*bar K E (z-a)=b*bar K E b, χ z‖ ≤
      2 * Real.sqrt (Fintype.card K) := by
  obtain ⟨x,hx⟩ := hd.has_point
  rw [circle_sum hd hx h]
  simp only [h.factor hx,map_mul,← mul_sum,norm_mul,char_unit_norm _ h.add_ne,one_mul]
  exact ratio_bound hd (h.apart hd hx) hn

end DSWBlock.Hyper

end

end zNormCircle

section zTorusAction

/-! Realize the multiplicative group of a quadratic field in GL₂ by
prescribing the action on the column (r,1), for any nonrational r. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]

structure Basis (K E : Type) [Field K] [Fintype K] [Field E] [Algebra K E] [Module.Finite K E] where
  deg : DegreeTwo K E
  r : E
  away : bar K E r ≠ r

namespace Basis
variable (B : Basis K E)

def form (A : Arr K) (z : E) : Prop :=
  (algebraMap K E) A.a*B.r+(algebraMap K E) A.b=z*B.r ∧ (algebraMap K E) A.c*B.r+(algebraMap K E) A.d=z

lemma unique {A C : Arr K} {z : E} (hA : B.form A z) (hC : B.form C z) : A=C := by
  have h₁ : coords B.r (A.b,A.a) = coords B.r (C.b,C.a) := by
    simp only [coords,add_comm ((algebraMap K E) A.b),add_comm ((algebraMap K E) C.b),hA.1,hC.1]
  have h₂ : coords B.r (A.d,A.c) = coords B.r (C.d,C.c) := by
    simp only [coords,add_comm ((algebraMap K E) A.d),add_comm ((algebraMap K E) C.d),hA.2,hC.2]
  obtain ⟨hb,ha⟩ := Prod.mk.inj ((B.deg.coords_bij B.away).1 h₁)
  obtain ⟨hd,hc⟩ := Prod.mk.inj ((B.deg.coords_bij B.away).1 h₂)
  exact Arr.ext ha hb hc hd

lemma exists_form (z : E) : ∃ A : Arr K, B.form A z := by
  obtain ⟨⟨b,a⟩,h₁⟩ := (B.deg.coords_bij B.away).2 (z*B.r)
  obtain ⟨⟨d,c⟩,h₂⟩ := (B.deg.coords_bij B.away).2 z
  exact ⟨⟨a,b,c,d⟩,(add_comm ..).trans h₁,(add_comm ..).trans h₂⟩

omit [Fintype E] in
lemma form_mul {A C : Arr K} {z w : E} (hA : B.form A z) (hC : B.form C w) :
    B.form (A*C) (z*w) := by
  simp only [form,Arr.mul_a,Arr.mul_b,Arr.mul_c,Arr.mul_d,map_add,map_mul]
  constructor
  · linear_combination (algebraMap K E) A.a*hC.1 + (algebraMap K E) A.b*hC.2 + w*hA.1
  · linear_combination (algebraMap K E) A.c*hC.1 + (algebraMap K E) A.d*hC.2 + w*hA.2

def rep : E →* Arr K where
  toFun z := (B.exists_form z).choose
  map_one' := B.unique (B.exists_form 1).choose_spec (by simp [form])
  map_mul' z w := B.unique (B.exists_form (z*w)).choose_spec
    (B.form_mul (B.exists_form z).choose_spec (B.exists_form w).choose_spec)

def tor : Eˣ →* Lin K := Units.map B.rep

lemma tor_form (z : Eˣ) : B.form (B.tor z).val z := (B.exists_form z).choose_spec

def incl (K E : Type) [Field K] [Field E] [Algebra K E] : Kˣ →* Eˣ :=
  Units.map (algebraMap K E)

lemma tor_incl (u : Kˣ) : B.tor (incl K E u)=center u := by
  apply Units.ext
  apply B.unique (B.tor_form _)
  change B.form (Arr.scalar u) ((algebraMap K E) u)
  simp [form,Arr.scalar]

lemma rational (z : Eˣ) : bar K E (z:E)=z ↔ ∃ u, incl K E u=z := by
  rw [fixed_iff]
  constructor
  · rintro ⟨u,hu⟩
    have hn : u ≠ 0 := fun e => z.ne_zero (by rw [← hu,e,map_zero])
    exact ⟨Units.mk0 _ hn,Units.ext hu⟩
  rintro ⟨u,rfl⟩
  exact ⟨u,rfl⟩

lemma big_tor {z : Eˣ} (hz : bar K E (z:E) ≠ z) : (B.tor z).val.c ≠ 0 := by
  intro hc
  have he := (B.tor_form z).2
  rw [hc,map_zero,zero_mul,zero_add] at he
  exact hz ((fixed_iff _).mpr ⟨_,he⟩)

end Basis
end DSWBlock.Lin

end

end zTorusAction

section zTorusRoots

/-! A nonsplit torus element has eigenvalues z and its Frobenius conjugate. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]
namespace Basis
variable (B : Basis K E)

def conjU (K : Type) [Field K] [Fintype K] [Algebra K E] [Module.Finite K E] :
    Eˣ →* Eˣ := Units.map (bar K E).toMonoidHom

omit [Fintype E] in
@[simp] lemma conjU_coe (z : Eˣ) : (conjU K z:E)=(bar K E) z := rfl

lemma poly (z : Eˣ) : (z:E)^2-(algebraMap K E) (tr (B.tor z))*z+(algebraMap K E) (B.tor z).val.det=0 := by
  obtain ⟨h₁,h₂⟩ := B.tor_form z
  simp only [tr,Arr.det,map_sub,map_add,map_mul]
  linear_combination -((algebraMap K E) (B.tor z).val.c)*h₁ - ((z:E)-(algebraMap K E) (B.tor z).val.a)*h₂

lemma tor_tr (z : Eˣ) : (algebraMap K E) (tr (B.tor z)) = (z:E)+(bar K E) z := by
  by_cases hz : (bar K E) (z:E)=z
  · obtain ⟨x,rfl⟩ := (rational _).mp hz
    rw [hz,B.tor_incl,tr]
    simp [Arr.scalar,incl]
  have hp := B.poly z
  have hq := congrArg (bar K E) hp
  rw [map_add,map_sub,map_mul,map_pow,bar_scalar,bar_scalar,map_zero] at hq
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
  rw [mul_zero]
  linear_combination hp - hq

lemma tor_det (z : Eˣ) : (algebraMap K E) (detU (B.tor z)) = (z:E)*(bar K E) z := by
  have hp := B.poly z
  rw [B.tor_tr] at hp
  rw [detU_coe]
  linear_combination hp

def key (z : Eˣ) : Kˣ × K := (detU (B.tor z),tr (B.tor z))

lemma key_iff (z : Eˣ) (u : Kˣ) (t : K) :
    B.key z=(u,t) ↔ (algebraMap K E) (u:K)=(z:E)*(bar K E) z ∧ (algebraMap K E) t=(z:E)+(bar K E) z := by
  rw [key,Prod.mk.injEq,Units.ext_iff,← (algebraMap K E).injective.eq_iff (a:=(detU (B.tor z):K)),
    ← (algebraMap K E).injective.eq_iff (a:=tr (B.tor z)),B.tor_tr,B.tor_det]
  exact and_congr eq_comm eq_comm

lemma key_conj (z : Eˣ) : B.key (conjU K z)=B.key z := by
  change B.key _=(_, _)
  rw [B.key_iff,conjU_coe,B.deg.invol,B.tor_tr,B.tor_det,add_comm,mul_comm]
  exact ⟨rfl,rfl⟩

lemma key_fixed (x : Kˣ) : B.key (incl K E x)=(x*x,(x:K)+x) := by
  rw [key,B.tor_incl]
  exact Prod.ext (Units.ext (by simp [Arr.det,Arr.scalar])) rfl

lemma key_eq (z w : Eˣ) : B.key z=B.key w ↔ z=w ∨ z=conjU K w := by
  constructor
  · intro h
    have hp := B.poly z
    change (z:E)^2-(algebraMap K E) (B.key z).2*z+(algebraMap K E) ((B.key z).1:K)=0 at hp
    rw [h] at hp
    change (z:E)^2-(algebraMap K E) (tr (B.tor w))*z+(algebraMap K E) (detU (B.tor w))=0 at hp
    rw [B.tor_tr,B.tor_det] at hp
    rw [Units.ext_iff,Units.ext_iff,conjU_coe,← sub_eq_zero,← sub_eq_zero (a:=(z:E)) (b:=(bar K E) w),
      ← mul_eq_zero]
    linear_combination hp
  rintro (rfl|rfl)
  · rfl
  exact B.key_conj w

end Basis
end DSWBlock.Lin

end

end zTorusRoots

section zCompress

/-! Isolate the last incomplete translation window from the complete average.
The complete part is controlled by the mixing inequality on finite rings. -/

noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R : Type} [CommRing R] [Fintype R]
variable {K : Type} [Field K] [Fintype K] {Y G : Vec R} {q μ : ℝ}

structure Compressed (q μ : ℝ) (G : Vec R) : Prop where
  eigen : N (N G) = (μ:ℂ) • N G
  pos : 0 < 1-q*μ
  bound : (1-q*μ)*q*⟪W G,G⟫_ℝ + q^2*‖N G‖^2 ≤ 3*(1-q*μ)*‖G‖^2

omit [Fintype R] in
lemma Regular.real_smul (h : Regular G) (a : ℝ) : Regular (a • G) := by
  rw [← Complex.coe_smul]
  exact h.smul _

lemma N_inner (X : Vec R) (hy : A Y = Y) : ⟪N X,Y⟫_ℝ = ⟪W X,Y⟫_ℝ := by
  rw [N_def,A_real,hy]

lemma W_symm (X : Vec R) (h : hom Y) : ⟪W X,Y⟫_ℝ = ⟪W Y,X⟫_ℝ := by
  rw [W_real X h,real_inner_comm]

lemma mix_positive {n : ℕ} (hm : Mix R n) (hy : Regular Y) (ht : total Y = 0) (ha : A Y = Y) :
    (n:ℝ)*⟪W Y,Y⟫_ℝ ≤ ‖Y‖^2 := by
  have hs := re_inner_le_norm (𝕜 := ℝ) (A (W Y)) Y
  change ⟪A (W Y),Y⟫_ℝ ≤ _ at hs
  rw [A_real,ha] at hs
  rw [sq]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (n:ℝ))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm Y hy ht ha) (norm_nonneg _)

lemma schur_algebra {a b c x z Y₀ : ℝ} (hp : 0 < 1-q*μ)
    (h1 : (1-q*μ)*q*a + q^2*b ≤ 3*(1-q*μ)*c)
    (h2 : q*((1-q*μ)*((1-q*μ)*x)-q*((1-q*μ)*(μ*z))-
      ((1-q*μ)*(q*(μ*z))-q*(q*(μ*b)))) ≤
        (1-q*μ)*((1-q*μ)*Y₀)-q*((1-q*μ)*z)-((1-q*μ)*(q*z)-q*(q*b))) :
    q*(x+z+(z+a)) ≤ Y₀ + 3*c := by
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linear_combination h2 + (1-q*μ)*h1

lemma Compressed.combine {n : ℕ} (hc : Compressed n μ G) (hm : Mix R n)
    (hg : Regular G) (ht : total G = 0)
    (hy : Regular Y) (hu : total Y = 0) (ha : A Y = Y) :
    (n:ℝ)*⟪W (Y+G),Y+G⟫_ℝ ≤ ‖Y‖^2+3*‖G‖^2 := by
  let B := N G
  let D : ℝ := 1-(n:ℝ)*μ
  let J := D • Y - (n:ℝ) • B
  have hB : Regular B := hg.W.A
  have hb : A B = B := AA _
  have hbt : total B = 0 := by rw [show B = A (W G) by rfl,total_A,total_W,ht]
  have hj : Regular J := (hy.real_smul D).sub (hB.real_smul _)
  have hjt : total J = 0 := by
    simp only [J,← Complex.coe_smul,map_sub,map_smul,hu,hbt,smul_zero,sub_zero]
  have hja : A J = J := by
    simp only [J,← Complex.coe_smul,map_sub,map_smul,ha,hb]
  have hh := mix_positive hm hj hjt hja
  have be : N B = μ • B := by rw [← Complex.coe_smul]; exact hc.eigen
  have hby : ⟪W B,Y⟫_ℝ = μ*⟪B,Y⟫_ℝ := by rw [← N_inner _ ha,be,real_inner_smul_left]
  have hbb : ⟪W B,B⟫_ℝ = μ*‖B‖^2 := by
    rw [← N_inner _ hb,be,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hwb : ⟪W Y,B⟫_ℝ = μ*⟪B,Y⟫_ℝ := (W_symm Y hB.scale).trans hby
  rw [← real_inner_self_eq_norm_sq] at hh
  have hw : W J = D • W Y - (n:ℝ) • W B := by
    simp only [J,← Complex.coe_smul,map_sub,map_smul]
  rw [hw] at hh
  simp only [J,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    hby,hbb,hwb,real_inner_comm B Y] at hh
  simp only [real_inner_self_eq_norm_sq] at hh
  unfold D B at hh
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,W_symm Y hg.scale,← N_inner G ha]
  apply schur_algebra hc.pos hc.bound
  linarith only [hh]

end DSWBlock.Plane

end

end zCompress

section zCubicTest

/-! The degree-three test only needs the difference of two projections. -/

noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R : Type} [CommRing R] [Fintype R]
variable {K : Type} [Field K] [Fintype K] (π : K[X] →+* R) {X Y G : Vec R}

lemma Root.test_double (h : Root π X) (hy : Root π (starOp π Y)) (hp : P π 1 Y = Y)
    (h1 : ‖Y‖^2 + (Fintype.card K:ℝ) * ⟪W Y,Y⟫_ℝ ≤ 4*⟪Y,X⟫_ℝ) :
    ((Fintype.card K:ℝ)+1) * ⟪Y,X⟫_ℝ ≤ 4*‖X‖^2 := by
  have he := sq_nonneg ‖starOp π Y - (4:ℝ) • X‖
  rw [norm_sub_sq_real,hy.starOp_sq π hp,real_inner_smul_right,h.inner π Y,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)] at he
  linarith only [he,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (Fintype.card K:ℝ)+1 by positivity)]

lemma inner_A (X : Vec R) : ⟪A X,X⟫_ℝ = ‖A X‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← A_real (A X) _, AA]

lemma inner_P (X : Vec R) (s : ℕ) : ⟪P π s X,X⟫_ℝ = ‖P π s X‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← P_real π s (P π s X) _, PP]

lemma combine_compressed [Nontrivial R] {μ : ℝ} (hx : Root π X)
    (hc : Compressed (Fintype.card K) μ (P π 2 X - A X)) :
    ‖P π 2 X + A X‖^2 + (Fintype.card K:ℝ) * ⟪W (P π 2 X + A X),P π 2 X + A X⟫_ℝ ≤
      4 * ⟪P π 2 X + A X,X⟫_ℝ := by
  have hh := hc.combine (mix_finite (π.comp C))
    ((hx.regular.P π 2).sub hx.regular.A) (by rw [map_sub,total_P,total_A,sub_self])
    (hx.regular.A.add hx.regular.A) (by rw [map_add,total_A,hx.centered,add_zero])
    (by rw [map_add,AA])
  have he : A X + A X + (P π 2 X - A X) = P π 2 X + A X := by abel
  have hp : ⟪P π 2 X,A X⟫_ℝ = ‖A X‖^2 := by
    rw [← A_real,AP,inner_A]
  rw [he,norm_add_sq_real,real_inner_self_eq_norm_sq,norm_sub_sq_real,hp] at hh
  rw [norm_add_sq_real,hp,inner_add_left,inner_A,inner_P]
  linarith only [hh]

theorem cubic_test [Nontrivial R] (hp : ∀ F, P π 3 F = A F)
    (hc : ∀ X, Root π X → ∃ μ, Compressed (Fintype.card K) μ (P π 2 X - A X)) :
    FiniteGap π 1 := by
  intro X hx
  obtain ⟨μ,hm⟩ := hc X hx
  have h1 := hx.starOp_P π (s := 3) (by omega)
  rw [hp] at h1
  have hs : Root π (starOp π (P π 2 X + A X)) := by
    rw [map_add]
    exact (hx.starOp_P π (s := 2) (by omega)).add π h1
  have h := hx.test_double π hs (by rw [map_add,PP_le π (by omega : 1 ≤ 2),PA])
    (combine_compressed π hx hm)
  rw [inner_add_left,inner_P,inner_A] at h
  norm_num [limitWindow,window]
  linarith only [h]

end DSWBlock.Plane

end

end zCubicTest

section zAffine

/-! The affine chart in arbitrary finite quotient rings. -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R : Type} [CommRing R]

def aff : (R → ℂ) →ₗ[ℂ] Vec R where
  toFun f := WithLp.toLp 2 fun z =>
    if IsUnit z.2 then f (z.1 * Ring.inverse z.2) else 0
  map_add' f g := PiLp.ext fun ⟨x,y⟩ => by simp; split <;> simp
  map_smul' a f := PiLp.ext fun ⟨x,y⟩ => by simp

lemma aff_def (f : R → ℂ) (x y : R) :
    aff f (x,y) = if IsUnit y then f (x * Ring.inverse y) else 0 := rfl

@[simp] lemma aff_one (f : R → ℂ) (x : R) : aff f (x,1) = f x := by
  simp [aff_def]

lemma aff_reg (f : R → ℂ) : Regular (aff f) where
  scale u x y := by
    simp only [aff_def,IsUnit.mul_iff,and_iff_right u.isUnit,
      Ring.inverse_mul (.inl u.isUnit),Ring.inverse_unit]
    have h : (u:R)*x * (Ring.inverse y * (↑u⁻¹:R)) = x*Ring.inverse y := by
      rw [mul_comm (Ring.inverse y),mul_mul_mul_comm, Units.mul_inv,one_mul]
    rw [h]
  vanish x y hn := by rw [aff_def,ite_eq_right (fun h => hn (regular_unit h))]

lemma hom.unit_point {G : Vec R} (hg : hom G) (x : R) {y : R} (hy : IsUnit y) :
    G (x,y) = G (x*Ring.inverse y,1) := by
  obtain ⟨u,rfl⟩ := hy
  rw [Ring.inverse_unit,mul_comm x]
  simpa only [Units.inv_mul] using (hg u⁻¹ x u).symm

lemma hom.eq_aff {G : Vec R} (hg : hom G) (f : R → ℂ) (hu : ∀ t, G (t,1) = f t)
    (hn : ∀ x y, ¬IsUnit y → G (x,y) = 0) : G = aff f := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [aff_def]
  by_cases h : IsUnit y
  · rw [ite_eq_left h,hg.unit_point x h,hu]
  rw [ite_eq_right h,hn x y h]

variable [Fintype R]

lemma aff_norm (f : R → ℂ) :
    ‖aff f‖^2 = copies R * ∑ x : R, ‖f x‖^2 := by
  rw [col_eq (aff_reg f).scale (fun x y hy => by rw [aff_def,ite_eq_right hy])]
  simp only [aff_one]

lemma aff_inner (f : R → ℂ) {G : Vec R} (hg : hom G) :
    ⟪aff f,G⟫_ℂ = (copies R:ℂ) * ∑ t, ⟪f t,G (t,1)⟫_ℂ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,sum_comm,copies,Complex.ofReal_natCast,
    ← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : IsUnit y
  · rw [ite_eq_left hy]
    obtain ⟨u,rfl⟩ := hy
    symm
    refine Fintype.sum_equiv (Units.mulLeft u) _ _ fun x => ?_
    change _ = ⟪aff f ((u:R)*x,u),G ((u:R)*x,u)⟫_ℂ
    simpa only [mul_one,aff_one] using
      (congrArg₂ (fun a b : ℂ => ⟪a,b⟫_ℂ) ((aff_reg f).scale u x 1) (hg u x 1)).symm
  simp [aff_def,hy]

lemma aff_inner_real (f : R → ℂ) {G : Vec R} (hg : hom G) :
    ⟪aff f,G⟫_ℝ = copies R * ∑ t, ⟪f t,G (t,1)⟫_ℝ := by
  rw [real_re,aff_inner f hg]
  change Complex.re _ = _
  rw [Complex.re_ofReal_mul, Complex.re_sum]
  rfl

end DSWBlock.Plane

end

end zAffine

section zMode

/-! Primitive additive characters in the affine chart. -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate
namespace DSWBlock.Plane
variable {R : Type} [CommRing R] {χ φ : AddChar R ℂ}

lemma prim_witness (h : χ.IsPrimitive) {t : R} (ht : t ≠ 0) :
    ∃ a, χ (t*a) ≠ 1 := by
  by_contra! he
  exact h ht (by ext x; exact he x)

lemma inv_neg_unit {a : R} (h : IsUnit a) :
    Ring.inverse (-a) = -Ring.inverse a := by
  apply h.neg.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ h.neg,neg_mul_neg,Ring.mul_inverse_cancel _ h]

lemma unit_inv {a : R} (h : IsUnit a) : IsUnit (Ring.inverse a) :=
  isUnit_iff_exists_inv.mpr ⟨a,Ring.inverse_mul_cancel _ h⟩

variable [Fintype R]

def response (χ : AddChar R ℂ) := N (aff χ)

lemma response_reg (χ : AddChar R ℂ) : Regular (response χ) := (aff_reg χ).W.A

lemma A_response (χ : AddChar R ℂ) : A (response χ) = response χ := AA _

lemma response_at (χ : AddChar R ℂ) :
    response χ (0,1) = (Fintype.card R:ℂ)⁻¹ * ∑ a : R with IsUnit a, χ a := by
  rw [response,N_def,A_eval]
  simp only [mul_one,zero_add,W_eval,aff_def,neg_one_mul,← sum_filter]
  congr 1
  have h1 {x : R} (hx : x ∈ univ.filter IsUnit) : -Ring.inverse x ∈ univ.filter IsUnit :=
    mem_filter.mpr ⟨mem_univ _,(unit_inv (mem_filter.mp hx).2).neg⟩
  have h2 {x : R} (hx : x ∈ univ.filter IsUnit) : -Ring.inverse (-Ring.inverse x) = x := by
    have hu := (mem_filter.mp hx).2
    rw [inv_neg_unit (unit_inv hu),Ring.inverse_inverse hu,neg_neg]
  exact sum_nbij' (fun a => -Ring.inverse a) (fun a => -Ring.inverse a)
    (fun _ h => h1 h) (fun _ h => h1 h) (fun _ h => h2 h) (fun _ h => h2 h) (by intros; rfl)

def covariance (χ φ : AddChar R ℂ) := ∑ t : R, conj (χ t) * response φ (-1,t)

lemma response_inner (χ φ : AddChar R ℂ) :
    ⟪response χ,response φ⟫_ℂ = (copies R:ℂ)*covariance χ φ := by
  change ⟪A (W (aff χ)),response φ⟫_ℂ = _
  rw [A_inner,A_response,W_inner _ (response_reg φ).scale,
    aff_inner χ (response_reg φ).scale.W,covariance]
  congr 1
  exact sum_congr rfl fun t _ => by rw [W_eval,RCLike.inner_apply,mul_comm]

lemma mode_inner (χ φ : AddChar R ℂ) :
    ⟪aff χ,aff φ⟫_ℂ =
      (copies R:ℂ)*∑ t : R, (φ / χ) t := by
  rw [aff_inner χ (aff_reg φ).scale]
  congr 1
  exact sum_congr rfl fun t _ => by rw [aff_one,RCLike.inner_apply,AddChar.div_apply,
    AddChar.map_neg_eq_conj]

lemma mode_norm (χ : AddChar R ℂ) :
    ‖aff χ‖^2 = copies R * Fintype.card R := by
  rw [aff_norm]
  simp [AddChar.norm_apply]

end DSWBlock.Plane

end

end zMode

section zLocalMode

/-! On a local quotient the nonaffine values are supported exactly on the
square-zero elements. -/

noncomputable section
open Finset IsLocalRing
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R : Type} [CommRing R] [Fintype R] [IsLocalRing R]
variable {χ φ : AddChar R ℂ} {t : R}

omit [Fintype R] in
lemma local_den (ht : ¬IsUnit t) (a : R) : IsUnit (1-a*t) := by
  rw [← residue_ne_zero_iff_isUnit,map_sub,map_one,map_mul,
    not_ne_iff.mp (mt (residue_ne_zero_iff_isUnit _).mp ht),mul_zero,sub_zero]
  exact one_ne_zero

omit [Fintype R] in
lemma local_transform_inj (ht : ¬IsUnit t) :
    Function.Injective (fun a => a * Ring.inverse (1-a*t)) := by
  intro a b he
  have hh := congrArg (fun x => x * ((1-a*t)*(1-b*t))) he
  rw [mul_assoc a,← mul_assoc (Ring.inverse (1-a*t)),
    Ring.inverse_mul_cancel _ (local_den ht a),one_mul,mul_comm (1-a*t) (1-b*t),
    mul_assoc b,← mul_assoc (Ring.inverse (1-b*t)),
    Ring.inverse_mul_cancel _ (local_den ht b),one_mul] at hh
  linear_combination hh

omit [Fintype R] in
lemma local_transform (ht : ¬IsUnit t) (a : R) :
    -t * Ring.inverse (-1+a*t) = t + t^2 * (a * Ring.inverse (1-a*t)) := by
  rw [show -1+a*t = -(1-a*t) by ring,inv_neg_unit (local_den ht a),neg_mul_neg]
  linear_combination t * Ring.mul_inverse_cancel _ (local_den ht a)

lemma response_nonunit (hχ : χ.IsPrimitive) (ht : ¬IsUnit t) :
    response χ (-1,t) = if t^2 = 0 then χ t else 0 := by
  let e : R ≃ R := Equiv.ofBijective _ (local_transform_inj ht).bijective_of_finite
  have hu (a : R) : IsUnit (-1+a*t) := by
    rw [show -1+a*t = -(1-a*t) by ring]
    exact (local_den ht a).neg
  have he : (∑ a : R, W (aff χ) (-1+a*t,t)) = χ t * ∑ u, χ.mulShift (t^2) u := by
    rw [mul_sum]
    refine Fintype.sum_equiv e _ _ fun a => ?_
    rw [W_eval,aff_def,ite_eq_left (hu a),local_transform ht, AddChar.map_add_eq_mul]
    rfl
  rw [response,N_def,A_eval,he]
  split
  next hz =>
    simp only [hz,AddChar.mulShift_zero, one_apply,sum_const,card_univ,nsmul_eq_mul,
      mul_one,mul_comm (χ t),inv_mul_cancel_left₀ (card_ne R)]
  next hn => rw [AddChar.sum_eq_zero_of_ne_one (hχ hn),mul_zero,mul_zero]

omit [Fintype R] in
lemma prim_nontriv (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  simpa only [AddChar.mulShift_one] using hχ (one_ne_zero : (1:R) ≠ 0)

lemma response_total (hχ : χ.IsPrimitive) : total (response χ) = 0 := by
  have he : A (aff χ) = 0 := by
    refine PiLp.ext fun ⟨x,y⟩ => ?_
    rw [PiLp.zero_apply]
    by_cases hy : IsUnit y
    · rw [affine_value (aff_reg χ).A.scale (AA _) x hy,A_eval]
      simp only [mul_one,zero_add,aff_one,AddChar.sum_eq_zero_of_ne_one (prim_nontriv hχ),
        mul_zero]
    rw [A_eval]
    simp [aff_def,hy]
  rw [response,N_def,total_A,total_W,← total_A (aff χ),he,map_zero]

end DSWBlock.Plane

end

end zLocalMode
