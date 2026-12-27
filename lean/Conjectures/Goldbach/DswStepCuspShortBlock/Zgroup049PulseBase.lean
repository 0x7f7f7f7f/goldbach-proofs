import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup048SignStar

section zPulseBase

/-! Centered point masses on the primitive projective line, written on pairs. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K} {F : Vec R}

def prims (R : Type) [CommRing R] [Fintype R] := (univ : Finset (R×R)).filter prim

def turnPair (u : Rˣ) (x : R×R) : R×R := ((u:R)*x.1,(u:R)*x.2)

def pointMass (x : R×R) : Vec R := WithLp.toLp 2 fun y => if x=y then 1 else 0

def constMass (R : Type) [CommRing R] : Vec R := WithLp.toLp 2 fun x => if prim x then 1 else 0

def orb (x : R×R) : Vec R := ∑ u : Rˣ, pointMass (turnPair u x)

def pulse (x : R×R) : Vec R :=
  (Fintype.card Rˣ:ℂ)⁻¹ • orb x - (primCount R:ℂ)⁻¹ • constMass R

omit [Fintype R] in
lemma turn_prim (u : Rˣ) (x : R×R) : prim (turnPair u x) ↔ prim x :=
  prim_scale u.isUnit

omit [Fintype R] in
lemma turn_mul (u v : Rˣ) (x : R×R) :
    turnPair (u*v) x = turnPair u (turnPair v x) := by
  simp [turnPair,mul_assoc]

omit [Fintype R] in
lemma turn_inj (u : Rˣ) : Function.Injective (turnPair u) := by
  intro x y h
  have := congrArg (turnPair u⁻¹) h
  simpa [← turn_mul,show ∀ x : R×R, turnPair 1 x = x by simp [turnPair]] using this

lemma orb_regular {x : R×R} (hx : prim x) : Regular (orb x) where
  scale := by
    intro a y z
    rw [orb,eval_sum,eval_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun u => ?_
    change pointMass _ _ = pointMass (turnPair (a*u) x) (turnPair a (y,z))
    simp only [pointMass,WithLp.ofLp_toLp,turn_mul,(turn_inj a).eq_iff]
  vanish := by
    intro y z h
    rw [orb,eval_sum]
    refine sum_eq_zero fun u _ => ?_
    have he : turnPair u x ≠ (y,z) := by
      intro he
      exact h (show prim (y,z) from he ▸ (turn_prim u _).mpr hx)
    simp [pointMass,he]

omit [Fintype R] in
lemma const_regular (R : Type) [CommRing R] : Regular (constMass R) where
  scale := by
    intro a x y
    by_cases h : IsCoprime x y <;> simp [constMass,prim,prim_scale a.isUnit,h]
  vanish := by intro x y h; simp [constMass,prim,h]

lemma pulse_regular {x : R×R} (hx : prim x) : Regular (pulse x) :=
  ((orb_regular hx).smul _).sub ((const_regular R).smul _)

end DSWBlock.Plane

end

end zPulseBase

section zPulseEval

/-! The centered point masses reproduce evaluations on regular vectors of total zero. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K} {F : Vec R}

lemma total_orb (x : R×R) : total (orb x) = (Fintype.card Rˣ:ℂ) := by
  simp [orb,map_sum,total_def,pointMass]

lemma total_const (R : Type) [CommRing R] [Fintype R] :
    total (constMass R) = (primCount R:ℂ) := by
  rw [total_def,primCount]
  simp [constMass]

lemma pulse_total (x : R×R) : total (pulse x) = 0 := by
  have hm : (primCount R:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (primCount_pos R).ne'
  have hu : (Fintype.card Rˣ:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  simp only [pulse,map_sub,map_smul,total_const,total_orb,smul_eq_mul,
    inv_mul_cancel₀ hu,inv_mul_cancel₀ hm,sub_self]

lemma pulse_inner (hf : Regular F) (hz : total F=0) (x : R×R) :
    ⟪pulse x,F⟫_ℂ = F x := by
  have hc : ⟪constMass R,F⟫_ℂ = 0 := by
    rw [← hz,PiLp.inner_apply,total_def]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : prim y
    · simp [constMass,h,RCLike.inner_apply]
    have hy : F y = 0 := hf.vanish _ _ h
    change ⟪constMass R y,F y⟫_ℂ=_
    rw [hy,inner_zero_right]
  have he (u : Rˣ) : ⟪pointMass (turnPair u x),F⟫_ℂ = F x := by
    rw [PiLp.inner_apply,sum_eq_single_of_mem (turnPair u x) (mem_univ _)]
    · simp only [pointMass,WithLp.ofLp_toLp,↓reduceIte,RCLike.inner_apply,
        map_one,mul_one,turnPair]
      exact hf.scale u x.1 x.2
    intro y _ hn
    simp [pointMass,Ne.symm hn]
  have hu : (Fintype.card Rˣ:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  rw [pulse,inner_sub_left,inner_smul_left,inner_smul_left,hc,mul_zero,sub_zero,
    orb,sum_inner]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,map_inv₀,map_natCast,← mul_assoc,
    inv_mul_cancel₀ hu,one_mul]

lemma pulse_real (hf : Regular F) (hz : total F=0) (x : R×R) :
    ⟪pulse x,F⟫_ℝ = (F x).re := by
  rw [real_re,pulse_inner hf hz]
  rfl

end DSWBlock.Plane

end

end zPulseEval

section zPulseTrace

/-! Arithmetic trace on the primitive projective line, with its constant removed. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K} {F : Vec R}

omit [Fintype R] in
lemma prim_of_act (A : Arr R) (x : R×R) (h : prim (A.act x)) : prim x := by
  obtain ⟨a,b,h⟩ := h
  rw [Arr.act] at h
  dsimp only at h
  refine ⟨a*A.a+b*A.c,a*A.b+b*A.d,?_⟩
  linear_combination h

omit [Fintype R] in
lemma act_prim {A : Arr R} (hu : IsUnit A.det) {x : R×R} (hx : prim x) :
    prim (A.act x) := by
  apply prim_of_act A.adj
  rw [← Arr.act_mul,Arr.adj_mul]
  simpa [prim,Arr.act,Arr.scalar] using
    (prim_scale (x:=x.1) (y:=x.2) hu).mpr hx

def hits (A : Arr R) (x : R×R) :=
  (univ.filter fun u : Rˣ => turnPair u x = A.act x).card

def deviation (A : Arr R) : ℝ :=
  (∑ x ∈ prims R, (hits A x:ℝ))/(Fintype.card Rˣ:ℝ) - 1

lemma pulse_at {A : Arr R} (hu : IsUnit A.det) {x : R×R} (hx : prim x) :
    (pulse x (A.act x)).re =
      (hits A x:ℝ)/(Fintype.card Rˣ:ℝ) - (primCount R:ℝ)⁻¹ := by
  have e : orb x (A.act x) = (hits A x:ℂ) := by
    rw [orb,eval_sum]
    simp [hits,pointMass]
  rw [pulse,PiLp.sub_apply,PiLp.smul_apply,PiLp.smul_apply,e,
    show constMass R (A.act x)=1 from ite_eq_left (act_prim hu hx)]
  simp only [smul_eq_mul,mul_one]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,← Complex.ofReal_inv,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.ofReal_re,div_eq_inv_mul]

omit [Fintype K] in
lemma pulse_trace {M : Arr K[X]} (hu : IsUnit (π M.det)) :
    (∑ x ∈ prims R, (op π M (pulse x) x).re) = deviation (M.map π) := by
  have h : IsUnit (M.map π).det := by rwa [Arr.det_map]
  have e : (primCount R:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (primCount_pos R).ne'
  have hc : (prims R).card = primCount R := rfl
  change (∑ x ∈ prims R, (pulse x ((M.map π).act x)).re) = _
  rw [sum_congr rfl (fun (x : R×R) (hx : x ∈ prims R) => pulse_at (x:=x) h (mem_filter.mp hx).2),sum_sub_distrib,
    sum_const,hc,nsmul_eq_mul,mul_inv_cancel₀ e,deviation,← sum_div]

end DSWBlock.Plane

end

end zPulseTrace

section zMotion

/-! Self-adjoint operators of bounded height displacement. They may be iterated without truncation. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

def atFrame (D : Arr K) (F : HeckeFamily K R) : HeckeFamily K R :=
  fun s E => F s (E*D)

structure SymmetricStep (k : ℕ) (T : HeckeFamily K R → HeckeFamily K R) : Prop where
  clean : ∀ {X}, Clean X → Clean (T X)
  stops : ∀ {X n}, Stops n X → Stops (n+k) (T X)
  adj : ∀ {X Y n}, Clean Y → Stops n X → Stops n Y →
      pairN n (T X) Y = pairN n X (T Y)
  frame : ∀ D X, T (atFrame D X) = atFrame D (T X)
  add : ∀ X Y, T (X+Y) = T X + T Y
  scale : ∀ (a : ℂ) X, T (a • X) = a • T X

variable (h : SymmetricStep k T)
include h

lemma SymmetricStep.power (hf : Clean F) (m : ℕ) : Clean (T^[m] F) := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact h.clean ih

lemma SymmetricStep.support (hf : Stops n F) (m : ℕ) : Stops (n+m*k) (T^[m] F) := by
  induction m with
  | zero => simpa only [zero_mul,add_zero,Function.iterate_zero_apply] using hf
  | succ m ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← add_assoc]
    exact h.stops ih

lemma SymmetricStep.power_frame (D : Arr K) (F : HeckeFamily K R) (m : ℕ) :
    T^[m] (atFrame D F) = atFrame D (T^[m] F) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',ih,h.frame,Function.iterate_succ_apply']

lemma SymmetricStep.power_add (F G : HeckeFamily K R) (m : ℕ) :
    T^[m] (F+G) = T^[m] F + T^[m] G := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',ih,h.add,
      Function.iterate_succ_apply',Function.iterate_succ_apply']

lemma SymmetricStep.power_scale (a : ℂ) (F : HeckeFamily K R) (m : ℕ) :
    T^[m] (a • F) = a • T^[m] F := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',ih,h.scale,Function.iterate_succ_apply']

end DSWBlock.Plane

end

end zMotion

section zMotionPowers

/-! The diagonal entry at an even power is a squared norm. The resulting sequence has increasing norm ratios. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

def iterSize (k : ℕ) (T : HeckeFamily K R → HeckeFamily K R)
    (n : ℕ) (F : HeckeFamily K R) (m : ℕ) := normN (n+m*k) (T^[m] F)

variable (h : SymmetricStep k T)
include h

lemma SymmetricStep.transfer (hs : Stops n F) (hg : Clean G) (ht : Stops t G)
    (hx : n+m*k ≤ l) (hy : t+m*k ≤ l) :
    pairN l (T^[m] F) G = pairN l F (T^[m] G) := by
  induction m generalizing t G with
  | zero => rfl
  | succ m ih =>
    rw [Nat.succ_mul] at hx hy
    rw [Function.iterate_succ_apply',h.adj hg ((h.support hs m).mono (by omega))
      (ht.mono (by omega)),ih (h.clean hg) (h.stops ht) (by omega) (by omega),
      Function.iterate_succ_apply]

lemma SymmetricStep.diag (hf : Clean F) (hs : Stops n F) (m : ℕ) :
    pairN n (T^[2*m] F) F = iterSize k T n F m ^ 2 := by
  let l := n+2*m*k
  have hx : (n+m*k)+m*k ≤ l := by unfold l; rw [two_mul,add_mul]; omega
  have he := h.transfer (h.support hs m) hf hs hx (show n+m*k ≤ l by omega)
  rw [← hs.pair (show n ≤ l by omega),two_mul,Function.iterate_add_apply,he,
    iterSize,← (h.support hs m).norm (show n+m*k ≤ l by omega),normN_sq]

lemma SymmetricStep.convex (hf : Clean F) (hs : Stops n F) (m : ℕ) :
    iterSize k T n F (m+1)^2 ≤ iterSize k T n F m * iterSize k T n F (m+2) := by
  let l := n+(m+2)*k
  have hl : n+m*k ≤ l := by unfold l; gcongr; omega
  have hh : n+(m+1)*k ≤ l := by unfold l; gcongr; omega
  rw [iterSize,iterSize,iterSize,← (h.support hs (m+1)).norm hh,
    ← (h.support hs m).norm hl,normN_sq]
  have he := h.adj (h.power hf (m+1)) ((h.support hs m).mono hl)
    ((h.support hs (m+1)).mono hh)
  rw [← Function.iterate_succ_apply' T m F,← Function.iterate_succ_apply' T (m+1) F] at he
  rw [he]
  exact pairN_le ..

end DSWBlock.Plane

end

end zMotionPowers

section zMotionTrace

/-! Trace of returns to a single frame and height. A positive moment dominates every starting point. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

abbrev FamilyEnd (K R : Type) := HeckeFamily K R → HeckeFamily K R

def origin (K : Type) [Field K] (s : ℕ) (x : R×R) : HeckeFamily K R :=
  pin s 1 (pulse x)

def returnTrace (V : FamilyEnd K R) (s : ℕ) : ℝ :=
  ∑ x ∈ prims R, pairN (s+1) (V (origin K s x)) (origin K s x)

omit [Fintype K] in
lemma origin_clean {x : R×R} (hx : x ∈ prims R) (s : ℕ) :
    Clean (origin K s x) :=
  pin_clean (pulse_regular (mem_filter.mp hx).2) (pulse_total x) s 1

omit [Fintype K] in
lemma origin_stops (K : Type) [Field K] (s : ℕ) (x : R×R) :
    Stops (s+1) (origin K s x) := pin_stops s 1 _

lemma origin_pair (hf : Clean F) (s : ℕ) (x : R×R) :
    pairN (s+1) (origin K s x) F = volume K s * (F s 1 x).re := by
  rw [pairN,sum_eq_single_of_mem s (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [sum_eq_single_of_mem 1 (mem_univ _)]
    · simpa only [origin,pin,↓reduceIte] using
        congrArg (volume K s * ·) (pulse_real (hf s 1).1 (hf s 1).2 x)
    intro E _ hn
    simp [origin,pin,hn]
  intro u _ hn
  simp [origin,pin,hn]

lemma SymmetricStep.trace_square (h : SymmetricStep k T) (m s : ℕ) :
    Plane.returnTrace (T^[2*m]) s =
      ∑ x ∈ prims R, iterSize k T (s+1) (origin K s x) m ^ 2 :=
  sum_congr rfl fun x hx => h.diag (origin_clean hx s) (origin_stops K s x) m

lemma SymmetricStep.origin_le (h : SymmetricStep k T) (m s : ℕ) {x : R×R}
    (hx : x ∈ prims R) :
    iterSize k T (s+1) (origin K s x) m ^ 2 ≤ returnTrace (T^[2*m]) s := by
  rw [h.trace_square]
  exact single_le_sum (f:=fun y => iterSize k T (s+1) (origin K s y) m ^ 2) (fun y _ => sq_nonneg _) hx

end DSWBlock.Plane

end

end zMotionTrace

section zMomentLaw

/-! The two-term recurrence for the traces. The identity term can be a stabilizer average. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

structure MomentLaw (T : FamilyEnd K R) (L : ℝ) (V : ℕ → FamilyEnd K R) : Prop where
  zero : ∀ {F}, Clean F → T (V 0 F) = T F
  one : V 1 = T
  succ : ∀ {F}, Clean F → ∀ j, T (V (j+1) F) =
    V (j+2) F + L^2 • V j F

def moment (T : FamilyEnd K R) (V : ℕ → FamilyEnd K R) (s i j : ℕ) :=
  returnTrace (T^[i] ∘ V j) s

variable {V : ℕ → FamilyEnd K R}

lemma moment_zero (h : MomentLaw T L V) (s i : ℕ) :
    moment T V s (i+1) 0 = moment T V s i 1 := by
  refine sum_congr rfl fun x hx => ?_
  simp only [Function.comp_apply,Function.iterate_succ_apply,
    h.zero (origin_clean hx s),h.one]

lemma moment_next (hh : SymmetricStep k T) (h : MomentLaw T L V) (s i j : ℕ) :
    moment T V s (i+1) (j+1) = moment T V s i (j+2)+L^2*moment T V s i j := by
  unfold moment returnTrace
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  simp only [Function.comp_apply,Function.iterate_succ_apply,h.succ (origin_clean hx s),
    hh.power_add,pairN_add]
  have e (Y : HeckeFamily K R) : T^[i] (L^2 • Y) = L^2 • T^[i] Y := by
    rw [← Complex.coe_smul,hh.power_scale,Complex.coe_smul]
  rw [e,pairN_smul]

lemma moment_power (h : MomentLaw T L V) (s i : ℕ) :
    moment T V s i 1 = returnTrace (T^[i+1]) s := by
  rw [moment,h.one,Function.iterate_succ]

end DSWBlock.Plane

end

end zMomentLaw

section zMomentBound

/-! Only one side of the trace estimate and only even indices are needed. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {A B : ℝ} {V : ℕ → FamilyEnd K R}

def EvenReturns (L : ℝ) (V : ℕ → FamilyEnd K R) (s : ℕ) : Prop :=
  ∀ B : ℝ, L < B → ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, returnTrace (V (2*m)) s ≤ A*B^(2*m)

lemma moment_cost (ha : 0 < A) (hl : 0 < L) (hb : L < B) (i j : ℕ) :
    A*(2*B)^i*B^(j+2)+L^2*(A*(2*B)^i*B^j) ≤ A*(2*B)^(i+1)*B^(j+1) := by
  have hp := hl.trans hb
  rw [pow_add,pow_succ (2*B),pow_succ B j]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hl.le hb.le 2) (by positivity : 0 ≤ A*(2*B)^i*B^j))) ?_
  exact le_of_eq (by ring)

lemma moment_bound (hh : SymmetricStep k T) (h : MomentLaw T L V) (ha : 0 < A)
    (hl : 0 < L) (hb : L < B)
    (ht : ∀ m : ℕ, returnTrace (V (2*m)) s ≤ A*B^(2*m))
    (i j : ℕ) (he : 2 ∣ i+j) : moment T V s i j ≤ A*(2*B)^i*B^j := by
  have hp := hl.trans hb
  induction i generalizing j with
  | zero =>
    rw [zero_add] at he
    obtain ⟨m,rfl⟩ := he
    rw [pow_zero,mul_one]
    exact ht m
  | succ i ih =>
    cases j with
    | zero =>
      rw [moment_zero h]
      apply le_trans (ih 1 (by omega))
      rw [pow_one,pow_zero,mul_one,pow_succ]
      nlinarith only [show 0 ≤ A*(2*B)^i*B by positivity]
    | succ j =>
      rw [moment_next hh h]
      exact le_trans (add_le_add (ih (j+2) (by omega))
        (mul_le_mul_of_nonneg_left (ih j (by omega)) (sq_nonneg _)))
        (moment_cost ha hl hb i j)

lemma trace_even_bound (hh : SymmetricStep k T) (h : MomentLaw T L V) (ha : 0 < A)
    (hl : 0 < L) (hb : L < B)
    (ht : ∀ m : ℕ, returnTrace (V (2*m)) s ≤ A*B^(2*m))
    (m : ℕ) (hm : 0 < m) : returnTrace (T^[2*m]) s ≤ A*(2*B)^(2*m) := by
  have hp := hl.trans hb
  let i := 2*m-1
  have he : 2*m=i+1 := by unfold i; omega
  rw [he,← moment_power h]
  apply le_trans (moment_bound hh h ha hl hb ht i 1 (by omega))
  rw [pow_one,pow_succ (2*B)]
  nlinarith only [show 0 ≤ A*(2*B)^i*B by positivity]

end DSWBlock.Plane

end

end zMomentBound

section zMomentPoint

/-! Control any matrix element from the norm of a return starting at a single frame. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

open scoped ComplexConjugate
def atInput (F : HeckeFamily K R) (s : ℕ) (D : Arr K) (x : R×R) :=
  conj (F s D x) • atFrame D F

omit [Fintype K] in
lemma Clean.atInput (hf : Clean F) (s : ℕ) (D : Arr K) (x : R×R) :
    Clean (Plane.atInput F s D x) := by
  intro t E
  simp only [Plane.atInput,Pi.smul_apply,atFrame,map_smul,(hf t _).2,smul_zero]
  exact ⟨(hf t _).1.smul _,trivial⟩

omit [Fintype K] [Fintype R] [CommRing R] in
lemma Stops.atInput (hs : Stops n F) (s : ℕ) (D : Arr K) (x : R×R) :
    Stops n (Plane.atInput F s D x) := by
  intro t ht E
  simp [Plane.atInput,atFrame,hs t ht]

lemma SymmetricStep.entry (h : SymmetricStep k T) (hf : Clean F)
    (m s : ℕ) (D : Arr K) (x : R×R) :
    volume K s * (⟪F s D x,T^[m] F s D x⟫_ℂ).re =
      pairN (s+1) (origin K s x) (T^[m] (atInput F s D x)) := by
  rw [origin_pair (h.power (hf.atInput s D x) m),atInput,h.power_scale,h.power_frame]
  simp only [Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,atFrame,one_mul,RCLike.inner_apply]
  rw [mul_comm (conj _)]

lemma SymmetricStep.entry_le (h : SymmetricStep k T) (hf : Clean F) (hs : Stops n F)
    {x : R×R} (hx : x ∈ prims R) (m s : ℕ) (D : Arr K) :
    volume K s * (⟪F s D x,T^[m] F s D x⟫_ℂ).re ≤
      normN n (atInput F s D x) * iterSize k T (s+1) (origin K s x) m := by
  let l := n+(s+1)+m*k
  have hu : n+m*k ≤ l := by unfold l; omega
  have hv : s+1+m*k ≤ l := by unfold l; omega
  have hz := origin_stops K s x
  have ht := hs.atInput s D x
  rw [h.entry hf,pairN_comm,← hz.pair (show s+1 ≤ l by omega),
    h.transfer ht (origin_clean hx s) hz hu hv,iterSize,← ht.norm (show n ≤ l by omega),
    ← (h.support hz m).norm hv]
  exact pairN_le ..

end DSWBlock.Plane

end

end zMomentPoint

section zMomentSum

/-! Growth of even iterates for every input from one scalar estimate per starting height. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

lemma regular_entry {X : Vec R} (hx : Regular X) (Y : Vec R) :
    ⟪X,Y⟫_ℝ = ∑ x ∈ prims R, (⟪X x,Y x⟫_ℂ).re := by
  rw [real_re,PiLp.inner_apply]
  change (∑ x, ⟪X x,Y x⟫_ℂ).re = _
  rw [Complex.re_sum]
  symm
  apply sum_subset (filter_subset _ _)
  intro x _ h
  have he : X x = 0 := hx.vanish _ _ (fun g => h (mem_filter.mpr ⟨mem_univ _,g⟩))
  rw [he,inner_zero_left,Complex.zero_re]

def startCost (A : ℕ → ℝ) (n : ℕ) (F : HeckeFamily K R) : ℝ :=
  ∑ s ∈ range n, ∑ D, ∑ x ∈ prims R, normN n (atInput F s D x) * Real.sqrt (A s)

lemma SymmetricStep.even_iter (hh : SymmetricStep k T) (hf : Clean F) (hs : Stops n F)
    {A : ℕ → ℝ} {B : ℝ} (ha : ∀ s, 0 < A s) (hb : 0 < B)
    (hr : ∀ s m : ℕ, 0 < m → returnTrace (T^[2*m]) s ≤ A s*B^(2*m))
    (m : ℕ) (hm : 0 < m) :
    iterSize k T n F m ^ 2 ≤ startCost A n F * (B^2)^m := by
  rw [← hh.diag hf hs,pairN_comm,pairN,startCost,sum_mul,← pow_mul]
  refine sum_le_sum fun s _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun D _ => ?_
  rw [regular_entry (hf s D).1,mul_sum,sum_mul]
  refine sum_le_sum fun x hx => ?_
  refine (hh.entry_le hf hs hx (2*m) s D).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (normN_pos ..)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (ha s).le,← pow_mul, Nat.mul_comm (2*m) 2]
  exact (hh.origin_le (2*m) s hx).trans (hr s (2*m) (by omega))

end DSWBlock.Plane

end

end zMomentSum

section zMomentLimit

/-! Taking roots removes the constants depending on the initial vector and the starting heights. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {V : ℕ → FamilyEnd K R}

lemma SymmetricStep.bound_of_growth (hh : SymmetricStep k T) (hf : Clean F) (hs : Stops n F)
    {B : ℝ} (hb : 0 < B) (C : ℝ)
    (he : ∀ m : ℕ, 0 < m → iterSize k T n F m ^ 2 ≤ C * (B^2)^m) :
    normN n (T F) ≤ B * normN n F := by
  have hd (m : ℕ) := normN_pos (n+m*k) (T^[m] F)
  have h := growth_ceiling (a:=fun m => iterSize k T n F m ^ 2)
    (sq_pos_of_pos hb) (fun _ => sq_nonneg _)
    (fun m => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) (hh.convex hf hs m) 2)
    (C*(B^2)^2) 0 (fun m => by
      rw [pow_zero,mul_one]
      refine (he (m+2) (by omega)).trans ?_
      rw [pow_add]
      have hnn := mul_nonneg (sq_nonneg B) (sq_nonneg (iterSize k T n F (m+1)))
      linarith only [hnn])
  rw [← mul_pow] at h
  have he' := le_of_sq_le_sq h (mul_nonneg hb.le (hd 0))
  simp only [iterSize,Function.iterate_one,Function.iterate_zero_apply,zero_mul,add_zero] at he'
  exact (normN_le_of_le (Nat.le_add_right _ _) _).trans he'

theorem SymmetricStep.bound (hh : SymmetricStep k T) (h : MomentLaw T L V)
    (hl : 0 < L) (ht : ∀ s, EvenReturns L V s) (hf : Clean F) (hs : Stops n F) :
    normN n (T F) ≤ 2*L * normN n F := by
  have he (B : ℝ) (hb : L < B) : normN n (T F) ≤ 2*B * normN n F := by
    choose A ha hx using fun s => ht s B hb
    have hp : 0 < 2*B := by have := hl.trans hb; positivity
    exact hh.bound_of_growth hf hs hp (startCost A n F)
      (hh.even_iter hf hs ha hp (fun s => trace_even_bound hh h (ha s) hl hb (hx s)))
  by_cases hz : normN n F = 0
  · simpa only [hz,mul_zero] using he (L+1) (by linarith)
  have hp := (normN_pos n F).lt_of_ne (Ne.symm hz)
  by_contra! hx
  let B := (normN n (T F) / (2*normN n F) + L)/2
  have hn : L < normN n (T F)/(2*normN n F) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hg : L < B := by unfold B; linarith
  have hx' := (lt_div_iff₀ (by positivity : 0 < 2*normN n F)).mp
    (show B < normN n (T F)/(2*normN n F) by unfold B; linarith)
  linarith only [hx',he B hg]

end DSWBlock.Plane

end

end zMomentLimit

section zReturnCount

/-! Trace of a matrix correspondence as a sum of projective fixed point counts. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

def UpperRate (L : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, L < B → ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, a m ≤ A*B^(2*m)

def lineSum (π : K[X] →+* R) (S : Finset (Arr K[X])) :=
  ∑ M ∈ S, deviation (M.map π)

lemma matrix_return {S : Finset (Arr K[X])} (hu : ∀ M ∈ S, IsUnit (π M.det))
    (hc : ∀ {F}, Clean F → Clean (T F))
    (hp : ∀ f : Vec R, T (pin s 1 f) s 1 = volume K s • ∑ M ∈ S, op π M f) :
    returnTrace T s = volume K s ^ 2 * lineSum π S := by
  have h (x : R×R) (hx : x ∈ prims R) :
      pairN (s+1) (T (origin K s x)) (origin K s x) =
        volume K s ^ 2 * ∑ M ∈ S, (op π M (pulse x) x).re := by
    rw [pairN_comm,origin_pair (hc (origin_clean hx s)),origin,hp,← Complex.coe_smul,
      PiLp.smul_apply,smul_eq_mul,eval_sum,Complex.re_ofReal_mul,Complex.re_sum,
      sq,mul_assoc]
  rw [returnTrace,sum_congr rfl h,← mul_sum,sum_comm]
  exact congrArg (volume K s ^ 2 * ·) (sum_congr rfl (fun M hm => pulse_trace (hu M hm)))

lemma matrix_rate {S : ℕ → Finset (Arr K[X])} {V : ℕ → FamilyEnd K R}
    (hu : ∀ m, ∀ M ∈ S m, IsUnit (π M.det))
    (hc : ∀ m {F}, Clean F → Clean (V (2*m) F))
    (hp : ∀ m (f : Vec R), V (2*m) (pin s 1 f) s 1 =
      volume K s • ∑ M ∈ S m, op π M f)
    (hr : UpperRate L (fun m => lineSum π (S m))) : EvenReturns L V s := by
  intro B hb
  obtain ⟨A,ha,h⟩ := hr B hb
  have := volume_pos K s
  refine ⟨volume K s ^ 2 * A,by positivity,?_⟩
  intro m
  rw [matrix_return (hu m) (hc m) (hp m),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h m) (sq_nonneg _)

end DSWBlock.Plane

end

end zReturnCount
