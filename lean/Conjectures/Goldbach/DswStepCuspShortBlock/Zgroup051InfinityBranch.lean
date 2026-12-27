import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup050FiniteMotion
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zInfinityBranch

/-! Projection onto height stabilizers and the first-step formula. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

omit [Fintype R] in
lemma branch (n : ℕ) (F : HeckeFamily K R) (D : Arr K) (h : s+1+n < l) :
    (∑ x : Option K, op π (first s x) (travel π n F (nextH s x) D)) =
      ∑ t ∈ range l, volume K t • ∑ x : Option K,
        ∑ B ∈ far K (nextH s x) t n, op π (B*first s x) (F t D) := by
  have he (x : Option K) : nextH s x+n < l := by have := next_bound s x; omega
  simp_rw [fun x => expand π n F D (he x),map_sum,LinearMap.map_smul_of_tower,
    through,map_sum,← op_mul,smul_sum]
  rw [sum_comm]

omit [Fintype R] in
lemma travel_one (F : HeckeFamily K R) (s : ℕ) (D : Arr K) :
    travel π 1 F s D =
      ∑ x : Option K, op π (first s x) (travel π 0 F (nextH s x) D) := by
  rw [branch π 0 F D (show s+1+0 < s+1+1 by omega)]
  unfold travel through
  exact sum_congr rfl fun t _ =>
    congrArg (volume K t • ·) (far_one s t (fun M => op π M (F t D))).symm

omit [Fintype R] in
lemma travel_first (hf : Stationary π F) (s : ℕ) (D : Arr K) :
    travel π 1 F s D = ∑ x : Option K, op π (first s x) (F (nextH s x) D) := by
  rw [travel_one,zero_fixed π hf]

omit [Fintype R] in
lemma travel_init (F : HeckeFamily K R) :
    travel π 1 (travel π 0 F) = travel π 1 F := by
  funext s D
  rw [travel_first π (stationary π F 0),travel_one π F]

end DSWBlock.Infinity

end

end zInfinityBranch

section zInfinityLaw

/-! The Hecke recurrence for the infinite place. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

omit [Fintype R] in
lemma travel_next (F : HeckeFamily K R) (n : ℕ) :
    travel π 1 (travel π (n+1) F) =
      travel π (n+2) F + Real.sqrt (Fintype.card K:ℝ)^2 • travel π n F := by
  funext s D
  let l := s+n+3
  simp only [Pi.add_apply,Pi.smul_apply]
  rw [travel_first π (stationary π F (n+1)),
    branch π (n+1) F D (show s+1+(n+1)<l by unfold l; omega),
    expand π (n+2) F D (show s+(n+2)<l by unfold l; omega),
    expand π n F D (show s+n<l by unfold l; omega),smul_sum,← sum_add_distrib,
    Real.sq_sqrt (by positivity)]
  refine sum_congr rfl fun t _ => ?_
  rw [far_rec s t n (fun M => op π M (F t D)),smul_add,← Nat.cast_smul_eq_nsmul ℝ]
  exact congrArg (_ + ·) (smul_comm _ _ _)

lemma travel_moments :
    MomentLaw (travel π 1) (Real.sqrt (Fintype.card K:ℝ)) (travel π) where
  zero := fun {_} _ => travel_init π _
  one := rfl
  succ := fun {_} _ j => travel_next π _ j

omit [Fintype R] in
lemma travel_origin (s n : ℕ) (f : Vec R) :
    travel π n (pin s 1 f) s 1 =
      volume K s • ∑ M ∈ far K s s n, op π M f := by
  rw [travel,sum_eq_single_of_mem s (mem_range.mpr (by omega))]
  · simp [through,pin]
  intro t _ ht
  simp [through,pin,ht]

end DSWBlock.Infinity

end

end zInfinityLaw

section zInfinityTrace

/-! From the scalar trace estimate on determinant-one boxes to the sharp adjacency estimate at infinity. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

def BoxTrace : Prop :=
  ∀ s, UpperRate (Real.sqrt (Fintype.card K:ℝ))
    (fun m => lineSum π (box (s+m) m s 0 1))

lemma far_self (K : Type) [Field K] [Fintype K] (s m : ℕ) :
    far K s s (2*m) = box (s+m) m s 0 1 := by
  rw [far,show dropBy s s (2*m)=m by unfold dropBy; omega,ite_eq_left rfl]

variable {π}

lemma BoxTrace.adjacency (ht : BoxTrace π) (hf : Clean F) (hs : Stops n F) :
    normN n (travel π 1 F) ≤ 2*Real.sqrt (Fintype.card K:ℝ)*normN n F := by
  have h (s : ℕ) : EvenReturns (Real.sqrt (Fintype.card K:ℝ)) (travel π) s := by
    refine matrix_rate (π:=π) (S:=fun m => far K s s (2*m)) ?_ ?_
      (fun m => travel_origin π s (2*m)) ?_
    · intro m M hm
      rw [far_det hm,dswRoot_map_one]
      exact isUnit_one
    · intro m F hf
      exact clean π hf _
    simp_rw [far_self]
    exact ht s
  exact (travel_symmetric π 1).bound (travel_moments π)
    (by positivity) h hf hs

lemma BoxTrace.score (ht : BoxTrace π) (hf : Clean F) (hs : Stops n F) :
    pairN n (travel π 1 F) F ≤ 2*Real.sqrt (Fintype.card K:ℝ)*pairN n F F := by
  rw [← normN_sq,sq,← mul_assoc]
  exact (pairN_le ..).trans (mul_le_mul_of_nonneg_right (ht.adjacency hf hs)
    (normN_pos _ _))

end DSWBlock.Infinity

end

end zInfinityTrace

section zUpperFixed

/-! Upper triangular stabilizers act through shifts and square scalings. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

variable {Z : Vec R}

omit [Fintype R] in
lemma shear_fixed (hz : P π (s+1) Z = Z) {b : K[X]} (h : Slot s 0 b) :
    T (π b) Z = Z := by
  simpa only [hz] using TP_fix π h.mem Z

omit [Fintype R] in
lemma upper_fixed (hz : P π (s+1) Z = Z) (hi : invariant π Z) (hf : hom Z)
    (ha : A ∈ autos K s 0) (hc : A.c=0) : op π A Z = Z := by
  obtain ⟨hd,hs⟩ := mem_autos.mp ha
  rw [det,hc,mul_zero,sub_zero] at hd
  have hu : rim s s A.a * rim 0 0 A.d = 1 := by
    apply C_injective
    rw [dswRoot_map_mul,hs.a.constant,hs.d.constant,dswRoot_map_one,hd]
  let w : Kˣ := ⟨_,_,hu,by rwa [mul_comm]⟩
  have hw : kc w=A.a := hs.a.constant
  have hd' : kc w⁻¹=A.d := hs.d.constant
  have he : scalar (kc w⁻¹) * upper (A.b*kc w) * Arr.dil (kc (w*w)) = A := by
    rw [kc_prod]
    apply Arr.ext <;> simp only [scalar,upper,Arr.dil,mul_a,mul_b,mul_c,mul_d,
      zero_mul,mul_zero,zero_add,add_zero,mul_one,hc,hw,hd']
    · linear_combination A.a * hd
    · linear_combination A.b * hd
  have ht : Slot s 0 (A.b*kc w) := hs.b.mul (Or.inr (by simp [kc]))
  rw [← he,op_mul,op_mul,op_scalar (unit_kc π _) hf,op_upper,
    shear_fixed π hz ht,op_dil,hi w]

end DSWBlock.Infinity

end

end zUpperFixed

section zRootFixed

/-! The root is fixed by all determinant-one constant matrices. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

variable {Z : Vec R}

omit [Fintype R] in
lemma simple_auto (y : K) :
    upper (C y) ∈ autos K 0 0 ∧ (turn : Arr K[X]) ∈ autos K 0 0 := by
  constructor
  · exact mem_autos.mpr ⟨by simp [upper,det],Or.inr (by simp [upper]),
      Or.inr (by simp [upper]),Or.inl rfl,Or.inr (by simp [upper])⟩
  · exact mem_autos.mpr ⟨by simp [turn,det],Or.inl rfl,Or.inr (by simp [turn]),
      Or.inr (by simp [turn]),Or.inl rfl⟩

omit [Fintype R] in
lemma auto_mul (ha : A ∈ autos K s 0) (hb : B ∈ autos K s 0) : A*B ∈ autos K s 0 :=
  mem_autos.mpr ⟨by rw [det_mul,(mem_autos.mp ha).1,(mem_autos.mp hb).1,one_mul],
    (mem_autos.mp ha).2.mul (mem_autos.mp hb).2⟩

lemma root_fixed (hz : Root π Z) (ha : A ∈ autos K 0 0) : op π A Z = Z := by
  have hu (B : Arr K[X]) (hb : B ∈ autos K 0 0) (hc : B.c=0) :=
    upper_fixed π hz.fix (hz.inv π) hz.regular.scale hb hc
  by_cases hc : A.c=0
  · exact hu A ha hc
  have hs := (mem_autos.mp ha).2
  have hn : rim 0 0 A.c ≠ 0 := fun he => hc (by rw [← hs.c.constant,he,dswRoot_map_zero])
  let y := -(rim 0 0 A.a / rim 0 0 A.c)
  have he : A.a+C y*A.c=0 := by
    have ht : rim 0 0 A.a+y*rim 0 0 A.c=0 := by
      unfold y
      rw [neg_mul,div_mul_cancel₀ _ hn,add_neg_cancel]
    simpa only [dswRoot_map_add,dswRoot_map_mul,hs.a.constant,hs.c.constant,
      dswRoot_map_zero] using congrArg (C (R:=K)) ht
  have h := hu _ (auto_mul (auto_mul (simple_auto y).2 (simple_auto y).1) ha)
    (by simpa [turn,upper] using he)
  rw [op_mul,op_mul,op_turn,hz.flip,op_upper,shear_fixed π hz.fix
    (show Slot 0 0 (C y) from Or.inr (by simp))] at h
  exact h

end DSWBlock.Infinity

end

end zRootFixed

section zHeightFixed

/-! Vectors fixed at a height, and projections of a root onto deeper translation ranges. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

structure Fixed (s : ℕ) (Y : Vec R) : Prop where
  regular : Regular Y
  centered : total Y=0
  hold : ∀ A ∈ autos K s 0, op π A Y=Y

variable {π} {Y Z : Vec R}

lemma Fixed.zero (π : K[X] →+* R) (s : ℕ) : Fixed π s 0 where
  regular := ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  centered := map_zero _
  hold := fun _ _ => map_zero _

lemma Fixed.add (h : Fixed π s Y) (g : Fixed π s Z) : Fixed π s (Y+Z) where
  regular := h.regular.add g.regular
  centered := by rw [map_add,h.centered,g.centered,add_zero]
  hold := fun A ha => by rw [map_add,h.hold A ha,g.hold A ha]

lemma Fixed.scale (h : Fixed π s Y) (c : ℝ) : Fixed π s (c • Y) where
  regular := by rw [← Complex.coe_smul]; exact h.regular.smul _
  centered := by rw [LinearMap.map_smul_of_tower,h.centered,smul_zero]
  hold := fun A ha => by rw [LinearMap.map_smul_of_tower,h.hold A ha]

lemma root_level (h : Root π Z) : Fixed π 0 Z :=
  ⟨h.regular,h.centered,fun _ ha => root_fixed π h ha⟩

lemma root_deep (h : Root π Z) (hs : 0 < s) (hl : s+1 ≤ l) : Fixed π s (P π l Z) := by
  refine ⟨h.regular.P π l,by rw [total_P,h.centered],?_⟩
  intro A ha
  have hc : A.c=0 := (mem_autos.mp ha).2.c.resolve_right (by omega)
  exact upper_fixed π (PP_le π hl _) (h.invariant_P π l) (h.regular.P π l).scale ha hc

omit [Fintype R] in
lemma first_auto (s : ℕ) (y : Option K) : first s y ∈ autos K s 0 := by
  cases y with
  | none =>
    rw [first]
    exact mem_autos.mpr ⟨det_one,Or.inr (by simp),Or.inl rfl,Or.inl rfl,Or.inr (by simp)⟩
  | some a =>
    cases s with
    | zero =>
      have he : first 0 (some a)=turn * upper (C a) := by
        apply Arr.ext <;> simp [first,turn,upper]
      rw [he]
      exact auto_mul (simple_auto a).2 (simple_auto a).1
    | succ s =>
      rw [first,ite_eq_right (Nat.succ_ne_zero _)]
      refine mem_autos.mpr ⟨by simp [upper,det],Or.inr (by simp [upper]),Or.inr ?_,
        Or.inl rfl,Or.inr (by simp [upper])⟩
      exact (Nat.add_zero _).le.trans
        (natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow,zero_add]))

end DSWBlock.Infinity

end

end zHeightFixed

section zHeightPath

/-! A finitely supported path in the height spaces, with the stabilizer weights normalized. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

variable {z : ℕ → Vec R}

def path (K : Type) [Field K] [Fintype K] (z : ℕ → Vec R) : HeckeFamily K R :=
  fun s D => if D=1 then heightScale K s • z s else 0

omit [Fintype R] [CommRing R] in
lemma path_one (K : Type) [Field K] [Fintype K] (z : ℕ → Vec R) (s : ℕ) :
    path K z s 1 = heightScale K s • z s := by simp [path]

variable {π}

lemma path_fixed (h : ∀ s, Fixed π s (z s)) (s : ℕ) (D : Arr K) :
    Fixed π s (path K z s D) := by
  rw [path]
  split
  · exact (h s).scale _
  exact Fixed.zero π _

lemma path_clean (h : ∀ s, Fixed π s (z s)) : Clean (path K z) :=
  fun s D => ⟨(path_fixed h s D).regular,(path_fixed h s D).centered⟩

lemma path_hold (h : ∀ s, Fixed π s (z s)) : Stationary π (path K z) :=
  fun s A ha D => (path_fixed h s D).hold A ha

omit [CommRing R] [Fintype R] in
lemma path_stops (K : Type) [Field K] [Fintype K] (h : ∀ s, n ≤ s → z s=0) :
    Stops n (path K z) := by
  intro s hs D
  simp [path,h s hs]

omit [CommRing R] in
lemma path_pair (F : HeckeFamily K R) (z : ℕ → Vec R) (n : ℕ) :
    pairN n F (path K z) =
      ∑ s ∈ range n, volume K s * ⟪F s 1,path K z s 1⟫_ℝ := by
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  intro D _ hd
  simp [path,hd]

lemma path_step (h : ∀ s, Fixed π s (z s)) (s : ℕ) :
    ⟪travel π 1 (path K z) s 1,path K z s 1⟫_ℝ =
      ∑ x : Option K, ⟪path K z (nextH s x) 1,path K z s 1⟫_ℝ := by
  rw [travel_first π (path_hold h),sum_inner]
  refine sum_congr rfl fun x _ => ?_
  have ha := first_auto s x
  have hu : IsUnit (π (first s x).det) := by
    rw [(mem_autos.mp ha).1,dswRoot_map_one]
    exact isUnit_one
  rw [op_real π hu _ (path_fixed h s 1).regular.scale,
    (path_fixed h s 1).hold _ (adj_auto ha)]

end DSWBlock.Infinity

end

end zHeightPath

section zHeightScale

/-! Exact height weights for the two orientations of every edge. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

def factor (K : Type) [Field K] [Fintype K] :=
  volume K 0 * (Fintype.card K+1 : ℝ)

def upCount (K : Type) [Fintype K] (s : ℕ) : ℝ := if s=0 then Fintype.card K+1 else 1

lemma vol_root (K : Type) [Field K] [Fintype K] :
    heightScale K 0 = 1 := by simp [heightScale]

omit [Field K] in
lemma scale_next (K : Type) [Fintype K] (s : ℕ) :
    heightScale K (s+1) = heightScale K s * Real.sqrt (Fintype.card K:ℝ) := by
  rw [heightScale,heightScale,pow_succ,Real.sqrt_mul (by positivity)]

lemma vol_pos (K : Type) [Field K] [Fintype K] (s : ℕ) :
    volume K (s+1) * heightScale K (s+1)^2 = factor K := by
  rw [heightScale_sq,factor,← volume_ratio,volume,volume,invAut,invAut]
  simp only [positive_autos K (Nat.succ_pos s),positive_autos K (Nat.succ_pos 0),
    Nat.cast_mul,Nat.cast_pow]
  have h₀ : (Fintype.card K : ℝ) ≠ 0 := by positivity
  have h₁ : (Fintype.card Kˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [pow_succ (Fintype.card K:ℝ) (s+1)]
  push_cast
  field_simp

lemma vol_up (K : Type) [Field K] [Fintype K] (s : ℕ) :
    volume K s * upCount K s * heightScale K (s+1) * heightScale K s =
      factor K * Real.sqrt (Fintype.card K:ℝ) := by
  rw [scale_next]
  cases s with
  | zero => simp [upCount,vol_root,factor]
  | succ s =>
    rw [← vol_pos K s,upCount,ite_eq_right (Nat.succ_ne_zero _)]
    ring

lemma vol_down (K : Type) [Field K] [Fintype K] (s : ℕ) :
    volume K (s+1) * Fintype.card K * heightScale K s * heightScale K (s+1) =
      factor K * Real.sqrt (Fintype.card K:ℝ) := by
  rw [← vol_pos K s,scale_next]
  have he := Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card K:ℝ))
  linear_combination -volume K (s+1)*heightScale K s^2*Real.sqrt (Fintype.card K:ℝ) * he

end DSWBlock.Infinity

end

end zHeightScale

section zHeightPairing

/-! After normalization the two orientations give the same inner product. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

variable {π} {z : ℕ → Vec R}

def coupling (K : Type) [Field K] [Fintype K] (z : ℕ → Vec R) (s : ℕ) :=
  factor K * Real.sqrt (Fintype.card K:ℝ) * ⟪z s,z (s+1)⟫_ℝ

omit [CommRing R] in
lemma up_entry (K : Type) [Field K] [Fintype K] (z : ℕ → Vec R) (s : ℕ) :
    volume K s * (upCount K s * ⟪path K z (s+1) 1,path K z s 1⟫_ℝ) =
      coupling K z s := by
  rw [path_one,path_one,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm,coupling,← vol_up K s]
  ring

omit [CommRing R] in
lemma down_entry (K : Type) [Field K] [Fintype K] (z : ℕ → Vec R) (s : ℕ) :
    volume K (s+1) * (Fintype.card K * ⟪path K z s 1,path K z (s+1) 1⟫_ℝ) =
      coupling K z s := by
  rw [path_one,path_one,real_inner_smul_left,real_inner_smul_right,
    coupling,← vol_down K s]
  ring

lemma path_row (h : ∀ s, Fixed π s (z s)) (s : ℕ) :
    volume K s * ⟪travel π 1 (path K z) s 1,path K z s 1⟫_ℝ =
      coupling K z s + if s=0 then 0 else coupling K z (s-1) := by
  rw [path_step h,Fintype.sum_option]
  cases s with
  | zero =>
    rw [ite_eq_left rfl,add_zero,← up_entry]
    simp only [nextH,↓reduceIte,sum_const,card_univ,nsmul_eq_mul,upCount]
    ring
  | succ s =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,← up_entry,← down_entry]
    simp only [nextH,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,sum_const,card_univ,
      nsmul_eq_mul,upCount]
    ring

end DSWBlock.Infinity

end

end zHeightPairing

section zHeightEnergy

/-! The adjacency bound is the nonnegativity of the continued-fraction energy on these paths. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

variable {π} {z : ℕ → Vec R}

lemma path_score (h : ∀ s, Fixed π s (z s)) (hn : z (n+1)=0) :
    pairN (n+1) (travel π 1 (path K z)) (path K z) =
      2*(factor K * Real.sqrt (Fintype.card K:ℝ)) *
        ∑ s ∈ range n, ⟪z s,z (s+1)⟫_ℝ := by
  rw [path_pair]
  simp_rw [path_row h]
  rw [sum_add_distrib,sum_range_succ,
    show coupling K z n=0 by simp [coupling,hn], add_zero]
  conv_lhs => rhs; rw [sum_range_succ']
  simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,add_zero]
  simp only [coupling,← mul_sum]
  ring

omit [CommRing R] in
lemma path_mass (K : Type) [Field K] [Fintype K] (n : ℕ) (z : ℕ → Vec R) :
    pairN (n+1) (path K z) (path K z) =
      volume K 0 * ‖z 0‖^2 + factor K * ∑ s ∈ range n, ‖z (s+1)‖^2 := by
  rw [path_pair,sum_range_succ',add_comm,mul_sum]
  simp only [path_one,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,vol_root,one_pow,one_mul,← mul_assoc,vol_pos]

lemma BoxTrace.energy (ht : BoxTrace π) (h : ∀ s, Fixed π s (z s))
    (hs : ∀ s, n+1 ≤ s → z s = 0) : 0 ≤ waveEnergy (Fintype.card K) n z := by
  have he := ht.score (path_clean h) (path_stops K hs)
  rw [path_score h (hs _ le_rfl),path_mass,factor] at he
  have hv := volume_pos K 0
  have hp : 0 < 2*Real.sqrt (Fintype.card K:ℝ)*volume K 0 := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  simp only [waveEnergy,localCost,sum_sub_distrib]
  linarith only [he]

end DSWBlock.Infinity

end

end zHeightEnergy

section zOptimalPath

/-! The minimizing finite path for a prescribed root. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

variable (Z : Vec R)

def tailVec (n s : ℕ) : Vec R :=
  ∑ j ∈ Ico s (n+1), ((j:ℝ)*(j+1))⁻¹ • P π (j+1) Z

def best (n s : ℕ) : Vec R := if s=0 then Z else (s:ℝ) • tailVec π Z n s

omit [Fintype R] in
lemma best_zero (n : ℕ) : best π Z n 0 = Z := by simp [best]

omit [Fintype R] in
lemma best_end (hs : n+1 ≤ s) : best π Z n s = 0 := by
  simp [best,show s ≠ 0 by omega,tailVec,Ico_eq_empty_of_le hs]

variable {π Z}

lemma best_fixed (hz : Root π Z) (n s : ℕ) : Fixed π s (best π Z n s) := by
  rw [best]
  split
  · subst s
    exact root_level hz
  rename_i hs
  apply Fixed.scale
  have hj {j : ℕ} (h : s ≤ j) := root_deep hz (Nat.pos_of_ne_zero hs)
    (show s+1 ≤ j+1 by omega)
  refine ⟨Regular.sum (fun j h => ?_),?_,?_⟩
  · rw [← Complex.coe_smul]
    exact (hj (mem_Ico.mp h).1).regular.smul _
  · rw [tailVec,map_sum]
    refine sum_eq_zero fun j h => ?_
    rw [LinearMap.map_smul_of_tower,(hj (mem_Ico.mp h).1).centered,smul_zero]
  · intro A ha
    rw [tailVec,map_sum]
    refine sum_congr rfl fun j h => ?_
    rw [LinearMap.map_smul_of_tower,(hj (mem_Ico.mp h).1).hold A ha]

omit [Fintype R] in
lemma best_fix (hz : P π 1 Z=Z) (n s u : ℕ) (hu : u ≤ s+1) :
    P π u (best π Z n s) = best π Z n s := by
  rw [best]
  split
  · subst s
    simpa only [hz] using PP_le π hu Z
  rw [LinearMap.map_smul_of_tower,tailVec,map_sum]
  congr 1
  refine sum_congr rfl fun j h => ?_
  have := (mem_Ico.mp h).1
  rw [LinearMap.map_smul_of_tower,PP_le π (by omega)]

end DSWBlock.Infinity

end

end zOptimalPath

section zOptimalStep

/-! Equality in the local completed-square bound. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

omit [Fintype R] in
lemma best_rec (Z : Vec R) (hs : 1 ≤ s) (hn : s ≤ n) :
    ((s:ℝ)+1) • best π Z n s - (s:ℝ) • best π Z n (s+1) - P π (s+1) Z = 0 := by
  have hh : (s:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg : (s:ℝ)+1 ≠ 0 := by positivity
  rw [best,ite_eq_right (by omega),tailVec,sum_eq_sum_Ico_succ_bot (by omega),best,
    ite_eq_right (by omega),tailVec,Nat.cast_succ,smul_smul,smul_add,smul_smul,
    mul_comm ((s:ℝ)+1),smul_smul, mul_inv_cancel₀ (mul_ne_zero hh hg),one_smul]
  abel

omit [CommRing R] in
lemma sharp_step (X Y Z : Vec R) {a : ℝ} (ha : 0 < a)
    (he : (a+1) • X - a • Y - Z = 0) :
    ((a+1)*‖X‖^2 - 2*⟪Z,X⟫_ℝ) / a + ‖Z‖^2 / (a*(a+1)) +
    2*(‖Y‖^2 - ⟪X,Y⟫_ℝ) = ((a+2)*‖Y‖^2 - 2*⟪Z,Y⟫_ℝ) / (a+1) := by
  have hu : ⟪(a+1) • X - a • Y - Z,(a+1) • X - a • Y - Z⟫_ℝ = 0 := by
    rw [he,inner_zero_left]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm X Y,real_inner_comm Z X,real_inner_comm Z Y] at hu
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hu
  field_simp
  linarith only [hu]

end DSWBlock.Infinity

end

end zOptimalStep

section zOptimalGap

/-! The minimizing path gives the truncated spectral inequality at every length. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

variable {π} {Z : Vec R}

lemma best_potential (hz : Root π Z) (hn : i ≤ n) :
    (((i:ℝ)+2)*‖best π Z n (i+1)‖^2 - 2*⟪Z,best π Z n (i+1)⟫_ℝ) / (i+1) =
      2*(∑ j ∈ range (i+1), localCost (best π Z n) j) + window π Z i := by
  induction i with
  | zero =>
    simp [window,localCost,best_zero]
    ring
  | succ i ih =>
    have he := sharp_step _ _ _ (show (0:ℝ) < ↑(i+1:ℕ) by positivity)
      (best_rec π Z (by omega) hn)
    rw [P_real,best_fix hz.fix n (i+1) (i+2) le_rfl,
      P_real,best_fix hz.fix n (i+2) (i+2) (by omega),Nat.cast_succ,
      show (i:ℝ)+1+1 = i+2 by ring] at he
    rw [window_succ,sum_range_succ,Nat.cast_succ,
      show (i:ℝ)+1+1 = i+2 by ring]
    have hi := ih (by omega)
    unfold localCost at hi ⊢
    linarith only [hi,he]

lemma best_cost (hz : Root π Z) (n : ℕ) :
    2*(∑ j ∈ range n, localCost (best π Z n) j) + window π Z n = 0 := by
  have h := best_potential hz (le_refl n)
  rw [sum_range_succ,show localCost (best π Z n) n = 0 by
    simp [localCost,best_end π Z (le_refl (n+1))]] at h
  simpa [best_end π Z (le_refl (n+1))] using h.symm

theorem BoxTrace.gap (ht : BoxTrace π) : Gap π := by
  intro Z hz n
  have h := ht.energy (n:=n) (best_fixed hz n) (fun _ hs => best_end π Z hs)
  rw [waveEnergy,best_zero] at h
  have he := congrArg (((Fintype.card K:ℝ)+1) * ·) (best_cost hz n)
  linarith only [he,h]

end DSWBlock.Infinity

end

end zOptimalGap

section zTraceGap

/-! Recover the full finite spectral inequality by taking the endpoint to infinity. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

lemma constant_limit (hp : ∀ Y, P π (m+2) Y = Plane.A Y) (Z : Vec R) (hn : m ≤ n) :
    limitWindow π Z m = limitWindow π Z n := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have he : P π (n+2) Z = A Z := by
      rw [← PP_le π (Nat.add_le_add_right hn 2) Z,hp,AP]
    exact ih.trans (limit_succ π Z he).symm

omit [CommRing R] [Fintype R] in
lemma endpoint {c d e : ℝ}
    (h : ∀ n : ℕ, m ≤ n → c ≤ d+e/(n+1)) : c ≤ d := by
  by_contra! he
  have hx := sub_pos.mpr he
  obtain ⟨n,hn⟩ := exists_nat_gt (e/(c-d))
  have hl : e/(c-d) < ((m+n:ℕ):ℝ)+1 := by
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hr : e/(((m+n:ℕ):ℝ)+1) < c-d := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hx).mp hl
  linarith only [hr,h (m+n) (by omega)]

theorem finite_of_gap (hp : ∀ Y, P π (m+2) Y = Plane.A Y) (hg : Gap π) : FiniteGap π m := by
  intro Z hz
  let c := ((Fintype.card K:ℝ)+1)
  apply endpoint (m:=m) (e:=c*‖Plane.A Z‖^2)
  intro n hn
  rw [constant_limit π hp Z hn,limitWindow,mul_add,← mul_div_assoc]
  exact add_le_add (hg Z hz n) le_rfl

end DSWBlock.Infinity

end

end zTraceGap

section zTraceResult

/-! A scalar criterion for the whole statement. Each rate is at fixed local data. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
open Plane
variable {K : Type} [Field K] [Fintype K] {Q H G B : K[X]} {ψ : K → ℂ}
  {i j d s m : ℕ} {ε δ N : ℝ}

structure TraceBounds (Q : K[X]) : Prop where
  infinity : ∀ [Fintype (AdjoinRoot Q)], Infinity.BoxTrace (AdjoinRoot.mk Q)
  finite : ∀ [Fintype (AdjoinRoot Q)], ∀ P : K[X],
    Irreducible P → P.Monic → IsCoprime Q P → FiniteTrace (AdjoinRoot.mk Q) P

lemma TraceBounds.level (h : TraceBounds Q) (hm : Q.Monic) : LevelGap Q := by
  intro _
  refine Infinity.finite_of_gap (AdjoinRoot.mk Q) ?_ h.infinity.gap
  intro Y
  rw [← PP_le (AdjoinRoot.mk Q) (show Q.natDegree ≤ Q.natDegree-2+2 by omega) Y,
    P_complete hm.ne_zero,AP]

lemma TraceBounds.primes (h : TraceBounds Q) : AllPrimes Q := by
  intro _ P hp hm hu
  exact (h.finite P hp hm hu).prime hp hm (unit_mk hu)

theorem target_of_traces (hψ : Good ψ) (ho : Odd (Fintype.card K))
    (ht : ∀ Q : K[X], Q.Monic → 1 ≤ Q.natDegree → TraceBounds Q) : Target ψ :=
  target_of_primes hψ ho (fun Q hm hd => (ht Q hm hd).level hm)
    (fun Q hm hd => (ht Q hm hd).primes)

end DSWBlock

end

end zTraceResult

section zBatch

/-! Unify the two packets and their free comparison boxes. The extra predicate sees only the determinant and leading matrix. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

def batch (s n : ℕ) (G : K[X] → Arr K → Prop) :=
  (((V K (s+n+1) ×ˢ V K (s+n+1)) ×ˢ (V K (n+1) ×ˢ V K (n+1))).image
    (fun y => (⟨y.1.1,y.1.2,y.2.1,y.2.2⟩ : Arr K[X]))).filter
    fun M => Shape (s+n) n s 0 M ∧ G M.det (edge (s+n) n s 0 M)

lemma in_batch : M ∈ batch s n G ↔ Shape (s+n) n s 0 M ∧ G M.det (edge (s+n) n s 0 M) := by
  rw [batch,mem_filter,and_iff_right_of_imp]
  intro h
  exact mem_image.mpr ⟨((M.a,M.b),(M.c,M.d)),mem_product.mpr
    ⟨mem_product.mpr ⟨h.1.a.mem,h.1.b.mem⟩,mem_product.mpr ⟨h.1.c.mem,h.1.d.mem⟩⟩,rfl⟩

lemma batch_box (s n : ℕ) (H : K[X]) :
    batch s n (fun h _ => h=H) = box (s+n) n s 0 H := by
  ext M
  rw [in_batch,mem_box,and_comm]

lemma batch_frame (s n : ℕ) (H : K[X]) :
    batch s n (fun h D => h=H ∧ D=1) = framed (s+n) n s 0 H 1 := by
  ext M
  rw [in_batch,framed,mem_filter,mem_bases]
  constructor
  · rintro ⟨hs,hd,he⟩
    exact ⟨⟨hd,hs,by rw [he,Arr.det_one]; exact one_ne_zero⟩,he⟩
  rintro ⟨⟨hd,hs⟩,he⟩
  exact ⟨hs.toShape,hd,he⟩

omit [Fintype K] in
lemma constant_upper (hs : 0 < s) (n : ℕ) (a : K) :
    Shape (s+n) n (s+n) n (Arr.upper (C a)) ∧
    edge (s+n) n (s+n) n (Arr.upper (C a))=1 := by
  refine ⟨⟨Or.inr (by simp [Arr.upper]),Or.inr (by simp [Arr.upper]),Or.inl rfl,
    Or.inr (by simp [Arr.upper])⟩,?_⟩
  apply Arr.ext
  · simp [edge,rim,Arr.upper]
  · exact rim_lt (by simp [Arr.upper,hs])
  · simp [edge,rim,Arr.upper]
  simp [edge,rim,Arr.upper]

end DSWBlock.Balanced

end

end zBatch
