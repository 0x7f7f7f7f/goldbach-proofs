import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup072StampResidue
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup070JetWhole

section zMeanSpace

/-! Keep the recurrence in an invariant real subspace. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec R} {D : Arr K}

variable {J : Submodule ℝ (Vec R)}

def Preserves (π : K[X] →+* R) (J : Submodule ℝ (Vec R)) :=
  ∀ M : Arr K[X], M.det=1 → ∀ U ∈ J, op π M U ∈ J

def Within (J : Submodule ℝ (Vec R)) (F : HeckeFamily K R) :=
  ∀ s, F s 1 ∈ J

omit [Fintype R] in
lemma Preserves.travel (hs : Preserves π J) (hf : Within J F) (n : ℕ) :
    Within J (travel π n F) := by
  intro s
  refine J.sum_mem (fun t _ => J.smul_mem _ ?_)
  exact J.sum_mem (fun _ hm => hs _ (far_det hm) _ (hf t))

omit [CommRing R] [Fintype R] [Fintype K] in
lemma within_pin (hu : U ∈ J) (s : ℕ) : Within J (pin s (1:Arr K) U) := by
  intro t
  by_cases h : t=s
  · simpa only [pin,h,and_self,↓reduceIte] using hu
  simp [pin,h]

omit [Fintype K] in
lemma meanOrbit_preserves (π : K[X] →+* R) : Preserves (triple π) (meanOrbit R) :=
  fun _ hm _ h => meanOrbit_op π hm h

end DSWBlock.Cover

end

end zMeanSpace

section zAngleHeight

/-! Only the scalar product between the first two stationary spaces needs a field-size saving. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec R} {D : Arr K}

def Angle (π : K[X] →+* R) (J : Submodule ℝ (Vec R)) (c : ℝ) : Prop :=
  ∀ U Y, Fixed π 0 U → Fixed π 1 Y → U ∈ J → Y ∈ J →
    Real.sqrt (Fintype.card K:ℝ)*⟪U,Y⟫_ℝ ≤ c*‖U‖*‖Y‖

def stepScale (K : Type) [Fintype K] (s : ℕ) :=
  (Real.sqrt (Fintype.card K:ℝ))^(s-1)

lemma stepScale_pos (K : Type) [Field K] [Fintype K] (s : ℕ) : 0 < stepScale K s := by
  unfold stepScale
  positivity

omit [Field K] in
lemma stepScale_next (K : Type) [Fintype K] (hs : 0<s) :
    stepScale K (s+1)=Real.sqrt (Fintype.card K:ℝ)*stepScale K s := by
  rw [stepScale,stepScale,← pow_succ',show s-1+1=s+1-1 by omega]

def Controlled (F : HeckeFamily K R) (x : ℝ) :=
  ∀ s, ‖F s 1‖ ≤ stepScale K s*x

lemma held (hf : Clean F) (hs : Stationary π F) (s : ℕ) :
    Fixed π s (F s 1) :=
  ⟨(hf s 1).1,(hf s 1).2,fun A h => hs s A h 1⟩

lemma stationary_row (hs : Stationary π F) (hy : Fixed π s Y) :
    ⟪travel π 1 F s 1,Y⟫_ℝ = ∑ x : Option K, ⟪F (nextH s x) 1,Y⟫_ℝ := by
  rw [travel_first π hs,sum_inner]
  refine sum_congr rfl fun x _ => ?_
  have ha := first_auto s x
  have hu : IsUnit (π (first s x).det) := by rw [(mem_autos.mp ha).1,dswRoot_map_one];exact isUnit_one
  rw [op_real π hu _ hy.regular.scale,hy.hold _ (adj_auto ha)]

end DSWBlock.Cover

end

end zAngleHeight

section zAngleEdge

/-! Both orientations of the first edge use the same scalar-product estimate. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec R} {D : Arr K} {J : Submodule ℝ (Vec R)}

lemma Angle.down (h : Angle π J c) (hu : Fixed π 0 U) (hy : Fixed π 1 Y)
    (i : U ∈ J) (j : Y ∈ J) :
    (Fintype.card K:ℝ)*⟪U,Y⟫_ℝ ≤ c*Real.sqrt (Fintype.card K:ℝ)*‖U‖*‖Y‖ := by
  have ht := mul_le_mul_of_nonneg_left (h _ _ hu hy i j)
    (Real.sqrt_nonneg (Fintype.card K:ℝ))
  rw [← mul_assoc,← sq,Real.sq_sqrt (by positivity)] at ht
  exact ht.trans_eq (by ring)

lemma Angle.up (h : Angle π J c) (hc : 1≤c) (hu : Fixed π 0 U) (hy : Fixed π 1 Y)
    (i : U ∈ J) (j : Y ∈ J) :
    ((Fintype.card K:ℝ)+1)*⟪Y,U⟫_ℝ ≤ 2*c*Real.sqrt (Fintype.card K:ℝ)*‖Y‖*‖U‖ := by
  rw [real_inner_comm,add_mul,one_mul]
  have hq : 1≤Real.sqrt (Fintype.card K:ℝ) := by
    exact Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α:=K))
  have he := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hc hq)
    (show 0≤‖U‖*‖Y‖ by positivity)
  linear_combination h.down hu hy i j + real_inner_le_norm U Y + he

lemma Angle.origin (h : Angle π J c) (hc : 1≤c)
    (hf : Clean F) (hs : Stationary π F) (hm : Controlled F x) (hy : Fixed π 0 Y)
    (i : Within J F) (j : Y ∈ J) :
    ⟪travel π 1 F 0 1,Y⟫_ℝ ≤ 2*c*Real.sqrt (Fintype.card K:ℝ)*x*‖Y‖ := by
  rw [stationary_row hs hy,Fintype.sum_option]
  simp only [nextH,↓reduceIte,sum_const,card_univ,nsmul_eq_mul]
  have ht := hm 1
  simp [stepScale] at ht
  have hp : 0≤c := by linarith
  linear_combination h.up hc hy (held hf hs 1) j (i 1) + 2*c*Real.sqrt (Fintype.card K:ℝ)*‖Y‖*ht

end DSWBlock.Cover

end

end zAngleEdge

section zAngleDown

/-! At positive height one uses the angle only for steps that return to height zero. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec R} {D : Arr K} {J : Submodule ℝ (Vec R)}

omit [CommRing R] in
lemma angle_deep (hm : Controlled F x) (hx : 0≤x) (hc : 1≤c) (hs : 0<s) (Y : Vec R) :
    (Fintype.card K:ℝ)*⟪F s 1,Y⟫_ℝ ≤
      c*Real.sqrt (Fintype.card K:ℝ)*(stepScale K (s+1)*x)*‖Y‖ := by
  rw [stepScale_next K hs]
  have ht := (real_inner_le_norm (F s 1) Y).trans (mul_le_mul_of_nonneg_right (hm s) (norm_nonneg _))
  have hp := stepScale_pos K s
  have hq := Real.sq_sqrt (show 0≤(Fintype.card K:ℝ) by positivity)
  linear_combination (Fintype.card K:ℝ)*ht +
    (Fintype.card K:ℝ)*(stepScale K s*x)*‖Y‖*hc -
    c*(stepScale K s*x)*‖Y‖*hq

lemma Angle.nonzero (h : Angle π J c) (hc : 1≤c) (hf : Clean F) (hs : Stationary π F)
    (hm : Controlled F x) (hx : 0≤x) (hy : Fixed π (s+1) Y)
    (i : Within J F) (j : Y ∈ J) :
    ⟪travel π 1 F (s+1) 1,Y⟫_ℝ ≤
      2*c*Real.sqrt (Fintype.card K:ℝ)*(stepScale K (s+1)*x)*‖Y‖ := by
  have hd : (Fintype.card K:ℝ)*⟪F s 1,Y⟫_ℝ ≤
      c*Real.sqrt (Fintype.card K:ℝ)*(stepScale K (s+1)*x)*‖Y‖ := by
    rcases Nat.eq_zero_or_pos s with rfl|ht
    · have hh := hm 0
      simp only [stepScale,Nat.zero_sub,pow_zero,one_mul] at hh
      have hp : 0≤c := by linarith
      simp only [stepScale,Nat.zero_add,Nat.sub_self,pow_zero,one_mul]
      linear_combination h.down (held hf hs 0) hy (i 0) j + c*Real.sqrt (Fintype.card K:ℝ)*‖Y‖*hh
    exact angle_deep hm hx hc ht _
  rw [stationary_row hs hy,Fintype.sum_option]
  simp only [nextH,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,sum_const,card_univ,nsmul_eq_mul]
  have hu := (real_inner_le_norm (F (s+1+1) 1) Y).trans
    (mul_le_mul_of_nonneg_right (hm (s+1+1)) (norm_nonneg _))
  rw [stepScale_next K (Nat.succ_pos s)] at hu
  have hp := stepScale_pos K (s+1)
  linear_combination hd + hu + Real.sqrt (Fintype.card K:ℝ)*(stepScale K (s+1)*x)*‖Y‖*hc

end DSWBlock.Cover

end

end zAngleDown

section zAngleMove

/-! One-step propagation and the contractive starting average. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec R} {D : Arr K} {J : Submodule ℝ (Vec R)}

lemma Angle.move (h : Angle π J c) (hc : 1≤c) (hf : Clean F) (hs : Stationary π F)
    (hm : Controlled F x) (hx : 0≤x) (hp : Preserves π J) (i : Within J F) :
    Controlled (travel π 1 F) (2*c*Real.sqrt (Fintype.card K:ℝ)*x) := by
  intro s
  let Y := travel π 1 F s 1
  have hy : Fixed π s Y := held (Infinity.clean π hf 1) (stationary π F 1) s
  have hi : ⟪Y,Y⟫_ℝ ≤ 2*c*Real.sqrt (Fintype.card K:ℝ)*(stepScale K s*x)*‖Y‖ := by
    cases s with
    | zero => simpa only [stepScale,Nat.zero_sub,pow_zero,one_mul] using h.origin hc hf hs hm hy i (hp.travel i 1 0)
    | succ s => exact h.nonzero hc hf hs hm hx hy i (hp.travel i 1 _)
  rw [real_inner_self_eq_norm_sq,sq] at hi
  change ‖Y‖ ≤ _
  rcases (norm_nonneg Y).eq_or_lt with he|he
  · rw [← he]
    have hp := stepScale_pos K s
    have : 0≤c := by linarith
    positivity
  exact (le_of_mul_le_mul_right hi he).trans_eq (by ring)

lemma begin_read (π : K[X] →+* R) (F : HeckeFamily K R) (s : ℕ) :
    ‖travel π 0 F s 1‖ ≤ ‖F s 1‖ := by
  rw [travel_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (volume_pos K s)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (volume_pos K s).le).trans ?_
  have he (M : Arr K[X]) (h : M ∈ autos K s 0) : ‖op π M (F s 1)‖=‖F s 1‖ := by
    apply op_norm
    rw [(mem_autos.mp h).1,dswRoot_map_one]
    exact isUnit_one
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,volume,invAut]
  exact le_of_eq (inv_mul_cancel_left₀ (card_autos_pos K s 0).ne' _)

lemma controlled_start (π : K[X] →+* R) (s : ℕ) (U : Vec R) :
    Controlled (travel π 0 (pin s 1 U)) (‖U‖ / stepScale K s) := by
  intro t
  refine (begin_read π _ _).trans ?_
  have h := stepScale_pos K s
  by_cases ht : t=s
  · subst t
    simp [pin,mul_div_cancel₀, h.ne']
  have ht' := stepScale_pos K t
  simpa [pin,ht] using (show 0 ≤ stepScale K t*(‖U‖/stepScale K s) by positivity)

end DSWBlock.Cover

end

end zAngleMove

section zAngleRecur

/-! The alternating sign in the packet recurrence costs at most one additional square root. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec R} {D : Arr K}

def angleBase (K : Type) [Fintype K] (c : ℝ) := (2*c+1)*Real.sqrt (Fintype.card K:ℝ)

lemma angle_one (K : Type) [Field K] [Fintype K] (hc : 1≤c) : 1≤angleBase K c :=
  one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.mpr
    (by exact_mod_cast Fintype.card_pos (α:=K)))

lemma angle_calc (K : Type) [Field K] [Fintype K] (hc : 1≤c) (hx : 0≤x) (n : ℕ) :
    let b := angleBase K c
    2*c*Real.sqrt (Fintype.card K:ℝ)*(b^(n+1)*x)+
      Real.sqrt (Fintype.card K:ℝ)^2*(b^n*x) ≤ b^(n+2)*x := by
  intro b
  rw [pow_succ b (n+1),pow_succ b n]
  have hp : 0≤c := by linarith
  have hb : 0≤b := zero_le_one.trans (angle_one K hc)
  have hn : 0≤2*c*Real.sqrt (Fintype.card K:ℝ)^2*b^n*x := by positivity
  dsimp only [b,angleBase] at hn ⊢
  linear_combination hn

lemma angle_combine (hx : Controlled (travel π 1 (travel π (n+1) F)) x)
    (hy : Controlled (travel π n F) y) (hh : x+Real.sqrt (Fintype.card K:ℝ)^2*y ≤ z) :
    Controlled (travel π (n+2) F) z := by
  intro t
  rw [eq_sub_of_add_eq (travel_next π F n).symm]
  simp only [Pi.sub_apply,Pi.smul_apply]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have ht := stepScale_pos K t
  linear_combination hx t + Real.sqrt (Fintype.card K:ℝ)^2*hy t + stepScale K t*hh

end DSWBlock.Cover

end

end zAngleRecur

section zAnglePowers

/-! Standing waves at every height have the same weak diagonal bound. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec R} {D : Arr K} {J : Submodule ℝ (Vec R)}

lemma Angle.packet (h : Angle π J c) (hc : 1≤c) (hf : Clean F) (hp : Preserves π J) (i : Within J F)
    (hm : Controlled (travel π 0 F) x) (hx : 0≤x) (n : ℕ) :
    Controlled (travel π n F) ((angleBase K c)^n*x) := by
  have hb := zero_le_one.trans (angle_one K hc)
  let a (n : ℕ) := Controlled (travel π n F) ((angleBase K c)^n*x)
  suffices a n ∧ a (n+1) from this.1
  induction n with
  | zero =>
    refine ⟨by simpa only [a,pow_zero,one_mul] using hm,?_⟩
    have hh := h.move hc (Infinity.clean π hf 0) (stationary π F 0) hm hx hp (hp.travel i 0)
    rw [travel_init] at hh
    intro t
    have hp := stepScale_pos K t
    simp only [Nat.zero_add,pow_one,angleBase]
    linear_combination hh t + stepScale K t*Real.sqrt (Fintype.card K:ℝ)*hx
  | succ n ih =>
    exact ⟨ih.2,angle_combine
      (h.move hc (Infinity.clean π hf _) (stationary π F _) ih.2 (by positivity) hp (hp.travel i _)) ih.1
      (angle_calc K hc hx n)⟩

lemma Angle.diagonal (h : Angle π J c) (hc : 1≤c) (hu : Regular U) (hz : total U=0)
    (hpJ : Preserves π J) (i : U ∈ J)
    (s n : ℕ) :
    ‖travel π n (pin s 1 U) s 1‖ ≤ angleBase K c^n * ‖U‖ := by
  have hp := stepScale_pos K s
  have hh := h.packet hc (pin_clean hu hz s 1) hpJ (within_pin i s) (controlled_start π s U)
    (by positivity) n s
  exact hh.trans_eq (by field_simp)

end DSWBlock.Cover

end

end zAnglePowers

section zAngleBound

/-! Translate the stationary-space angle estimate into the weak discrepancy estimate over a residue ring. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec R} {D : Arr K}

lemma discrepancy_pair (π : K[X] →+* R) (g : SL R) (s n : ℕ) :
    ⟪travel (triple π) (2*n) (pin s 1 (mark g)) s 1,mark 1⟫_ℝ =
      Congruence.weight R * discrepancy π g s n := by
  rw [travel_origin,far_self,real_inner_smul_left,sum_inner,discrepancy,testSum,
    mul_left_comm (Congruence.weight R),mul_sum (a:=Congruence.weight R)]
  refine congrArg (_*·) (sum_congr rfl (fun M hm => ?_))
  have he : M.map π=scalar ((↑(1:Rˣ)):R)*mat (groupValue π M) := by
    rw [Units.val_one,scalar_one,one_mul,mat_value π (mem_box.mp hm).1]
  rw [mark_inner he,mul_one]

lemma Angle.weak (h : Angle (triple π) (meanOrbit R) c) (hc : 1≤c) :
    WeakBoxes π (angleBase K c) := by
  intro B hb
  have hp := Congruence.weight_pos R
  have hl := zero_le_one.trans (angle_one K hc)
  let D := ∑ g : SL R, ‖mark g‖*‖mark (1:SL R)‖
  have hd : 0 ≤ D := sum_nonneg (fun _ _ => by positivity)
  refine ⟨(D+1)/Congruence.weight R,by positivity,fun g s n => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ (Congruence.weight R),← abs_of_pos hp,
    ← abs_mul,← discrepancy_pair,← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
    (h.diagonal hc (mark_regular g) (mark_total g) (meanOrbit_preserves π) (meanOrbit_mark g) s (2*n)) (norm_nonneg _)).trans ?_)
  rw [mul_assoc,mul_comm (D+1)]
  have he : ‖mark g‖*‖mark (1:SL R)‖ ≤ D :=
    single_le_sum (f:=fun z : SL R => ‖mark z‖*‖mark (1:SL R)‖)
      (fun _ _ => by positivity) (mem_univ g)
  exact mul_le_mul (pow_le_pow_left₀ hl hb.le _) (he.trans (le_add_of_nonneg_right zero_le_one))
    (by positivity) (pow_nonneg (hl.trans hb.le) _)

end DSWBlock.Cover

end

end zAngleBound

section zAngleSplit

/-! Choose an arbitrarily large finite field extension in which every level root becomes rational. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}

lemma split_large (V : K[X]) (ho : Odd (Fintype.card K)) (n : ℕ) :
    ∃ d ≥ n, ∃ (E : Type) (_ : Field E) (_ : Fintype E) (κ : K →+* E),
      Fintype.card E=Fintype.card K^d ∧ Odd (Fintype.card E) ∧ (V.map κ).Splits := by
  induction n with
  | zero =>
    have : Finite V.SplittingField := Module.finite_of_finite K
    let := Fintype.ofFinite V.SplittingField
    have he := Module.card_eq_pow_finrank (K:=K) (V:=V.SplittingField)
    exact ⟨_,Nat.zero_le _,_,inferInstance,inferInstance,algebraMap K V.SplittingField,
      he,by rw [he];exact ho.pow,SplittingField.splits V⟩
  | succ n ih =>
    obtain ⟨d,hd,E,_,_,κ,he,hp,hs⟩ := ih
    have ht : d≠0 := by
      intro h
      rw [h,pow_zero] at he
      exact Fintype.one_lt_card.ne' he
    obtain ⟨L⟩ := Transfer.quad_exists hp
    refine ⟨d*2,by omega,L.F,inferInstance,inferInstance,L.σ.comp κ,?_,L.odd hp,?_⟩
    · rw [L.count,he,pow_mul]
    rw [← Polynomial.map_map]
    exact hs.map _

omit [Field E] in
lemma sqrt_card_pow (he : Fintype.card E=Fintype.card K^d) :
    Real.sqrt (Fintype.card E:ℝ) = Real.sqrt (Fintype.card K:ℝ)^d := by
  have hh : (Real.sqrt (Fintype.card K:ℝ)^d)^2=(Fintype.card E:ℝ) := by
    rw [← pow_mul,mul_comm d,pow_mul,Real.sq_sqrt (by positivity),he,Nat.cast_pow]
  exact (congrArg Real.sqrt hh.symm).trans (Real.sqrt_sq (by positivity))

end DSWBlock.Cover

end

end zAngleSplit

section zUniformKernel

/-! A sparse rate at one pulse gives a kernel estimate uniform in the pulse and the cutoff. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

variable {W : ℕ → FamilyEnd K R} {F : HeckeFamily K R}

def cushion (x z : ℝ) : ℝ :=
  let y := (x^2+z^2)/2
  max 1 (2*y*x^2/((y-x^2)*(z^2-y)))

lemma cushion_pos (x z : ℝ) : 0 < cushion x z := lt_max_of_lt_left one_pos

lemma cushion_bound (hx : 0<x) (hc : 0≤c) (heq : a 0=c)
    (ha : ∀ y, x^2<y → ∀ i, slope a (x^2) y c i ≤ 0) (hz : x<z) (m : ℕ) :
    a m ≤ cushion x z * c * z^(2*m) := by
  let q := x^2
  let y := (x^2+z^2)/2
  have hq : 0<q := sq_pos_of_pos hx
  have hy : q<y := by unfold q y; nlinarith
  have hb : y<z^2 := by unfold y; nlinarith
  have hp := hq.trans hy
  have he : 2*y*q ≤ cushion x z*((y-q)*(z^2-y)) :=
    (div_le_iff₀ (mul_pos (sub_pos.mpr hy) (sub_pos.mpr hb))).mp (le_max_right _ _)
  rw [pow_mul]
  induction m with
  | zero =>
    rw [pow_zero,mul_one,heq]
    exact le_mul_of_one_le_left hc (le_max_left _ _)
  | succ m ih =>
    have hi := ha y hy m
    change slope a q y c m ≤ 0 at hi
    rw [slope,pow_succ] at hi
    have hg := pow_le_pow_left₀ hq.le (hy.trans hb).le m
    rw [pow_succ]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hy)
    linear_combination hi + (y-q)*y*ih + (z^2)^m*c*he + 2*y*q*c*hg

lemma uniform_kernel (h : GramLaw k x W) (hx : 0<x) (hf : Clean F) (hs : Stops n F)
    (hr : RareRate x (fun i => pairN n (W (2*(i+1)) F) F - x^2 * pairN n (W (2*i) F) F))
    (hz : x<z) (m : ℕ) :
    kernel k n W F F m ≤ cushion x z * normN n F ^ 2 * z^(2*m) := by
  refine (cushion_bound (z:=z) (a:=kernel k n W F F) hx (h.base_pos hf hs) (h.zero hf hs)
    ?_ hz m).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.base_le hf hs)
      (cushion_pos x z).le) (by rw [pow_mul];positivity))
  intro y hy
  apply slope_nonpos (a:=kernel k n W F F) hx rfl hy (h.base_pos hf hs) (fun _ => pairN_pos _ _)
    (weighted_square h hf hs y)
  apply (hr.shift hx 1).tail 0
  intro i _
  dsimp only [curvature]
  linear_combination h.square hf hf hs hs (i+1) - x^2 * h.square hf hf hs hs i

end DSWBlock.Cover

end

end zUniformKernel

section zUniformHeights

/-! The sparse cone estimate controls the Chebyshev difference at every fixed height. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

lemma step_focus_at (π : K[X] →+* R) (hs : s ≤ n) :
    stepExcess π s n ≤ (∑ s ∈ range (n+1), stepExcess π s n)+stepCost K R n := by
  have hh := single_le_sum
    (f:=fun s => stepExcess π s n + 2*(Fintype.card K:ℝ)^(n+1)*otherCost R)
    (fun s _ => neg_le_iff_add_nonneg.mp (by rw [← neg_mul];exact step_floor π s n))
    (mem_range.mpr (Nat.lt_succ_of_le hs))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at hh
  have hp := other_nonneg R
  exact (le_add_of_nonneg_right (by positivity :
    0 ≤ 2*(Fintype.card K:ℝ)^(n+1)*otherCost R)).trans hh


lemma SparseTest.at_height [Fintype (AdjoinRoot V)] (h : SparseTest V) (hv : X ∣ V) (s : ℕ) :
    RareRate (Real.sqrt (Fintype.card K:ℝ)) (stepExcess (res V) s) := by
  obtain ⟨a,ha,hc⟩ := return_cost V
  have hp := factor_pos K (AdjoinRoot V)
  have hl : 0<Real.sqrt (Fintype.card K:ℝ) := by positivity
  have hr : RareRate (Real.sqrt (Fintype.card K:ℝ)) (jump V) := by
    unfold SparseTest at h
    apply ((h.shift hl 1).plus (ha.scale hp)).tail 0
    intro i _
    dsimp only [jump,cyclicExcess]
    linear_combination factor K (AdjoinRoot V)*hc i
  have ht := stepCost_rate K (AdjoinRoot V)
  apply (((hr.scale (centers_pos (AdjoinRoot V))).plus ht).plus ht).tail (s+1)
  intro i hi
  refine (step_focus_at (res V) (by omega : s ≤ i)).trans ?_
  rw [steps_total hv (by omega : 0 < i)]
  exact add_le_add_left (add_le_add_right (last_step (res V) i) _) _

end DSWBlock.Cover

end

end zUniformHeights

section zUniformPulse

/-! All translates of a pulse have the same diagonal return. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

lemma balance_pin (π : K[X] →+* R) (g : SL R) (s n : ℕ) :
    pairN (s+1) (travel (triple π) (2*n) (pin s 1 (mark g))) (pin s 1 (mark g)) =
      volume K s * (Congruence.weight R * balanceAt π s n) := by
  rw [pin_pair,travel_origin,far_self,real_inner_smul_left,sum_inner,balanceAt,
    mul_left_comm (Congruence.weight R)]
  congr 2
  rw [mul_sum]
  refine sum_congr rfl fun M hm => ?_
  let u : SL R := ⟨M.map π,by rw [det_map,(mem_box.mp hm).1,dswRoot_map_one]⟩
  have e : M.map π=scalar ((↑(1:Rˣ)):R)*mat u := by rw [Units.val_one,scalar_one,one_mul];rfl
  rw [mark_inner e,← mul_assoc,bias_conj]
  exact congrArg (Congruence.weight R * ·) (excess_mat u).symm


lemma SparseTest.pulse [Fintype (AdjoinRoot V)] (h : SparseTest V) (hv : X ∣ V)
    (g : SL (AdjoinRoot V)) (s : ℕ) :
    let U := pin s (1:Arr K) (mark g)
    let W := travel (triple (res V))
    RareRate (Real.sqrt (Fintype.card K:ℝ)) (fun i =>
      pairN (s+1) (W (2*(i+1)) U) U -
        (Real.sqrt (Fintype.card K:ℝ))^2 * pairN (s+1) (W (2*i) U) U) := by
  have hp := mul_pos (volume_pos K s) (Congruence.weight_pos (AdjoinRoot V))
  apply ((h.at_height hv s).scale hp).tail 0
  intro i _
  rw [balance_pin,balance_pin,Real.sq_sqrt (by positivity),stepExcess]
  exact le_of_eq (by ring)

end DSWBlock.Cover

end

end zUniformPulse

section zUniformCross

/-! A common absolute bound for all signed pairings at the same height. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

variable {W : ℕ → FamilyEnd K R} {F G : HeckeFamily K R}

lemma cross_bound (h : GramLaw k x W) (hx : 0<x) (hf : Clean F) (hg : Clean G)
    (hs : Stops n F) (ht : Stops n G) (hz : x<z) (hc : 0 ≤ c)
    (he : ∀ m, |kernel k n W F G m| ≤ c*z^(2*m)) (m : ℕ) :
    |pairN n (W (2*m) F) G| ≤ 2*c*z^(2*m) := by
  cases m with
  | zero =>
    have hh := he 0
    rw [kernel,h.drop hg hs ht 0 le_rfl] at hh
    rw [Nat.mul_zero]
    apply hh.trans
    simp
    linarith only [hc]
  | succ m =>
    rw [← sub_eq_iff_eq_add.mpr (h.square hf hg hs ht m)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
    refine (add_le_add (he _) (mul_le_mul_of_nonneg_left (he m) (sq_nonneg x))).trans ?_
    have hm : x^2 ≤ z^2 := by nlinarith
    rw [Nat.mul_succ,pow_add]
    have hp := hx.trans hz
    linear_combination c*z^(2*m)*hm

lemma uniform_cross (h : GramLaw k x W) (hx : 0<x) (hf : Clean F) (hg : Clean G)
    (hs : Stops n F) (ht : Stops n G)
    (hr : RareRate x (fun i => pairN n (W (2*(i+1)) F) F - x^2 * pairN n (W (2*i) F) F))
    (hu : RareRate x (fun i => pairN n (W (2*(i+1)) G) G - x^2 * pairN n (W (2*i) G) G))
    (hz : x<z) (m : ℕ) :
    |pairN n (W (2*m) F) G| ≤ 2*(cushion x z*(normN n F^2+normN n G^2))*z^(2*m) := by
  apply cross_bound h hx hf hg hs ht hz
    (mul_nonneg (cushion_pos _ _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))) _ m
  intro i
  rw [mul_add,add_mul]
  exact (kernel_cost ..).trans (add_le_add (uniform_kernel h hx hf hs hr hz i)
    (uniform_kernel h hx hg ht hu hz i))

end DSWBlock.Cover

end

end zUniformCross

section zUniformBoxes

/-! Sparse cone estimates imply the sharp box growth at the same modulus. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

variable [Fintype (AdjoinRoot V)]

lemma SparseTest.boxes (h : SparseTest V) (hv : X ∣ V) :
    WeakBoxes (res V) (Real.sqrt (Fintype.card K:ℝ)) := by
  intro B hb
  let R := AdjoinRoot V
  let D := ∑ g : SL R, (‖mark g‖^2+‖mark (1:SL R)‖^2)
  have hd : 0 ≤ D := sum_nonneg (fun _ _ => by positivity)
  let x := Real.sqrt (Fintype.card K:ℝ)
  have hx : 0 < x := by unfold x;positivity
  have hp := cushion_pos x B
  have hw := Congruence.weight_pos R
  have hB := hx.trans hb
  refine ⟨2*(cushion x B*(D+1))/Congruence.weight R,by positivity,fun g s n => ?_⟩
  have hh := uniform_cross (gram_travel (triple (res V))) hx
    (pin_clean (mark_regular g) (mark_total g) s 1)
    (pin_clean (mark_regular 1) (mark_total 1) s 1)
    (pin_stops s 1 _) (pin_stops s 1 _) (h.pulse hv g s) (h.pulse hv 1 s) hb n
  rw [pin_pair,discrepancy_pair,pin_norm (Nat.lt_succ_self s),
    pin_norm (Nat.lt_succ_self s),abs_mul,abs_of_pos (volume_pos K s),abs_mul,
    abs_of_pos (Congruence.weight_pos _)] at hh
  have hl : ‖mark g‖^2+‖mark (1:SL R)‖^2 ≤ D :=
    single_le_sum (f:=fun g : SL R => ‖mark g‖^2+‖mark (1:SL R)‖^2)
      (fun _ _ => by positivity) (mem_univ g)
  rw [div_mul_eq_mul_div,le_div_iff₀ hw]
  apply le_of_mul_le_mul_left _ (volume_pos K s)
  have hv' := volume_pos K s
  linear_combination hh + 2*cushion x B*volume K s*B^(2*n)*(hl.trans
    (le_add_of_nonneg_right zero_le_one))

end DSWBlock.Cover

end

end zUniformBoxes

section zUniformSplit

/-! For every degree one may restrict the cone problem to sufficiently large fields and split level polynomials. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

def SplitCones : Prop :=
  ∀ r : ℕ, ∃ t : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    t ≤ Fintype.card K → Odd (Fintype.card K) → ∀ V : K[X], V.Monic → X ∣ V →
    V.natDegree=r → V.Splits → ∀ [Fintype (AdjoinRoot V)], SparseCone V

lemma SplitCones.weak (h : SplitCones) : AllWeak := by
  intro K _ _ ho V hm hx B hb
  obtain ⟨t,ht⟩ := h V.natDegree
  obtain ⟨d,hd,E,_,_,κ,he,hp,hs⟩ := split_large V ho (t+2)
  have ht' : t ≤ Fintype.card E := by
    rw [he]
    exact le_trans (by omega : t ≤ d) (Nat.lt_pow_self Fintype.one_lt_card).le
  refine ⟨d,by omega,E,_,_,κ,he,Real.sqrt (Fintype.card E:ℝ),
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α:=E)),?_,?_⟩
  · rw [sqrt_card_pow he]
    exact pow_lt_pow_left₀ hb (Real.sqrt_nonneg _) (by omega)
  intro _
  have hv := ht E ht' hp (V.map κ) (hm.map κ) (zero_map κ hx) (natDegree_map _) hs
  exact (hv.test (hm.map κ).ne_zero (Transfer.two_ne hp)).boxes (zero_map κ hx)

theorem SplitCones.infinite (h : SplitCones) : AllInfinite := h.weak.infinite

end DSWBlock.Cover

end

end zUniformSplit

section zSurfaceBase

/-! Normalize frames at the zero place and compute the exact size of the normalized group. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}
variable {K E : Type} [Field K] [Field E] {κ : K →+* E}
  {π : R →+* S} {p : S →+* E} {ι : K →+* R} {θ : E →+* E} {σ : S →+* S}
  [Fintype R] [Fintype S] [Fintype K] [Fintype E]

def based (p : R →+* K) := univ.filter fun g : SL R => send p g=1

omit [Fintype R] [Fintype K] in
lemma section_send {p : R →+* K} (hc : ∀ x, p (ι x)=x) (g : SL K) :
    send p (send ι g)=g := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> exact hc _

lemma based_card {p : R →+* K} (hc : ∀ x, p (ι x)=x) :
    #(based p)*Fintype.card (SL K)=Fintype.card (SL R) := by
  rw [← Fintype.card_coe,← Fintype.card_prod]
  let f : (based p) × SL K → SL R := fun a => a.1.val * send ι a.2
  refine Fintype.card_congr (Equiv.ofBijective f ?_)
  have he (a : (based p) × SL K) : send p (f a)=a.2 := by
    unfold f
    rw [send_mul,section_send hc,(mem_filter.mp a.1.property).2,one_mul]
  constructor
  · intro a b hab
    have h₂ : a.2=b.2 := by rw [← he a,← he b,hab]
    unfold f at hab
    rw [h₂] at hab
    exact Prod.ext (Subtype.ext (mul_right_cancel hab)) h₂
  intro g
  let k := send p g
  have ht : g*(send ι k)⁻¹ ∈ based p := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [send_mul,send_inv,section_send hc]
    exact mul_inv_cancel k
  exact ⟨⟨⟨_,ht⟩,k⟩,inv_mul_cancel_right _ _⟩

def framedAt (p : S →+* E) (σ : S →+* S) (g : SL S) :=
  (based p).filter fun x => send σ x=g*x

end DSWBlock.Cover

end

end zSurfaceBase
