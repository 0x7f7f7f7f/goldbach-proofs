import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup049PulseBase
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zFiniteMotion

/-! Finite-place prime powers obey the trace recurrence at the square-root scale. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

lemma move_symmetric (hm : P.Monic) (hu : IsUnit (π P)) :
    SymmetricStep P.natDegree (move π P) where
  clean hf := hf.move π hu
  stops hs := hs.move π P
  adj hg hs ht := move_adj π hm hu hg hs ht
  frame D X := by
    funext s E
    simp only [move,atFrame,along,mul_assoc]
  add := move_add π P
  scale a X := by
    funext s D
    simp only [move,along,Pi.smul_apply,map_smul,smul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

lemma move_moments (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P)) :
    MomentLaw (move π P) (rootSize P) (fun j => move π (P^j)) where
  zero := by
    intro X _
    rw [pow_zero,move_coprime π hp (show ¬ P ∣ 1 from fun h => hp.not_isUnit (isUnit_of_dvd_one h)),
      one_mul]
  one := by rw [pow_one]
  succ := by
    intro X hx j
    rw [rootSize_sq]
    simpa only [one_mul] using move_power π hp hm hu 1 hx j

def finitePacket (P : K[X]) (s m : ℕ) :=
  framed (s+m*P.natDegree) (m*P.natDegree) s 0 (P^(2*m)) 1

def FiniteTrace (π : K[X] →+* R) (P : K[X]) : Prop :=
  ∀ s, UpperRate (rootSize P) fun m => lineSum π (finitePacket P s m)

omit [Fintype R] in
lemma packet_unit (hu : IsUnit (π P)) (s m : ℕ) :
    ∀ M ∈ finitePacket P s m, IsUnit (π M.det) := by
  intro M hm
  rw [(mem_bases.mp (mem_filter.mp hm).1).1,map_pow]
  exact hu.pow _

end DSWBlock.Plane

end

end zFiniteMotion

section zPrimeTrace

/-! A one-sided scalar fixed-line estimate at squares suffices for the full bound at a finite prime. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

omit [Fintype R] in
lemma move_identity_frame (π : K[X] →+* R) (P : K[X]) (s m : ℕ) (f : Vec R) :
    move π (P^(2*m)) (pin s 1 f) s 1 =
      volume K s • ∑ M ∈ finitePacket P s m, op π M f := by
  have he : drift s s (P^(2*m))=m*P.natDegree := by
    rw [drift,natDegree_pow,Nat.add_sub_cancel,Nat.mul_assoc]
    omega
  rw [pin_at,he]
  rfl

theorem FiniteTrace.prime (ht : FiniteTrace π P)
    (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P)) : PrimeBound π P := by
  have h (s : ℕ) : EvenReturns (rootSize P) (fun j => move π (P^j)) s := by
    apply matrix_rate (packet_unit hu s) _ (move_identity_frame π P s) (ht s)
    intro m X hx
    exact hx.move π (by rw [map_pow]; exact hu.pow _)
  intro n X hx hs
  exact (move_symmetric hm hu).bound (move_moments hp hm hu) (rootSize_pos P) h hx hs

end DSWBlock.Plane

end

end zPrimeTrace

section zSlowRate

/-! A linear factor is admissible in the one-sided exponential estimate. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

lemma slow_rate_aux {B : ℝ} (hL : 0 < L) (hb : L < B) (m : ℕ) :
    ((m:ℝ)+1)*L^m ≤ B/(B-L) * B^m := by
  have hh := sub_pos.mpr hb
  let a := (B-L)/L
  have ha : 0 < a := div_pos hh hL
  have he : 1+a=B/L := by unfold a; field_simp; ring
  have hf : B/(B-L)=(1+a)/a := by rw [he]; unfold a; field_simp
  have h := one_add_mul_le_pow (by linarith : -2 ≤ a) m
  have hx : ((m:ℝ)+1) ≤ B/(B-L) * (B/L)^m := by
    rw [hf,← he,div_mul_eq_mul_div,le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1+a by positivity),
      sq_nonneg a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg a)]
  rwa [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hL _)] at hx

lemma slow_rate {a : ℕ → ℝ} {C : ℝ} (hl : 0 < L) (hc : 0 ≤ C)
    (he : ∀ m, a m ≤ ((↑(2*m:ℕ):ℝ)+1)*L^(2*m)*C) : UpperRate L a := by
  intro B hb
  have hh := sub_pos.mpr hb
  have hp := hl.trans hb
  refine ⟨B/(B-L)*C+1,by positivity,?_⟩
  intro m
  have hx := mul_le_mul_of_nonneg_right (slow_rate_aux hl hb (2*m)) hc
  apply (he m).trans (hx.trans _)
  linarith only [pow_pos hp (2*m)]

end DSWBlock.Plane

end

end zSlowRate

section zPrimeReturns

/-! Necessity of the scalar growth rate at each finite prime. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

def returnMass (K R : Type) [Field K] [Fintype K] [CommRing R] [Fintype R] (s : ℕ) :=
  ∑ x ∈ prims R, normN (s+1) (origin K s x)^2

lemma PrimeBound.diagonal (h : PrimeBound π P) (hp : Irreducible P) (hm : P.Monic)
    (hu : IsUnit (π P)) (hf : Clean F) (hs : Stops n F) (j : ℕ) :
    pairN n (move π (P^j) F) F ≤ ((j:ℝ)+1) * rootSize P ^ j * normN n F ^ 2 := by
  let l := n+(1*P^j).natDegree
  have he : n ≤ l := Nat.le_add_right _ _
  have hx := move_power_bound (n:=l) (m:=j) hp hm hu h one_ne_zero
    (show ¬ P ∣ 1 from fun hd => hp.not_isUnit (isUnit_of_dvd_one hd))
    (isUnit_one.map π) hf hs le_rfl
  rw [one_mul] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_left (move_unit π isUnit_one F l)
    (by have := rootSize_pos P; positivity))
  rw [← hs.pair he,← hs.norm he,sq,← mul_assoc]
  exact (pairN_le ..).trans (mul_le_mul_of_nonneg_right hy (normN_pos _ _))

lemma PrimeBound.returns (h : PrimeBound π P) (hp : Irreducible P) (hm : P.Monic)
    (hu : IsUnit (π P)) (s m : ℕ) :
    lineSum π (finitePacket P s m) ≤
      ((↑(2*m:ℕ):ℝ)+1)*rootSize P^(2*m)*(returnMass K R s / volume K s ^ 2) := by
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (volume_pos K s)),mul_comm]
  have hf : ∀ {X}, Clean X → Clean (move π (P^(2*m)) X) :=
    fun {_} hx => hx.move π (by rw [map_pow]; exact hu.pow _)
  rw [← matrix_return (packet_unit hu s m) hf (move_identity_frame π P s m),
    returnTrace,returnMass,mul_sum]
  exact sum_le_sum fun x hx =>
    h.diagonal hp hm hu (origin_clean hx s) (origin_stops K s x) (2*m)

lemma PrimeBound.finiteTrace (h : PrimeBound π P) (hp : Irreducible P) (hm : P.Monic)
    (hu : IsUnit (π P)) : FiniteTrace π P := by
  intro s
  exact slow_rate (rootSize_pos P)
    (div_nonneg (sum_nonneg fun x _ => sq_nonneg _) (sq_nonneg _)) (h.returns hp hm hu s)

theorem finiteTrace_iff (hp : Irreducible P) (hm : P.Monic)
    (hu : IsUnit (π P)) : FiniteTrace π P ↔ PrimeBound π P :=
  ⟨fun h => h.prime hp hm hu,fun h => h.finiteTrace hp hm hu⟩

end DSWBlock.Plane

end

end zPrimeReturns

section zFarPacket

/-! Packets at infinity consist of determinant-one matrices with prescribed slack n. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}

def dropBy (s t n : ℕ) := (s+n-t)/2

def far (K : Type) [Field K] [Fintype K] (s t n : ℕ) :=
  if t+2*dropBy s t n=s+n then box (t+dropBy s t n) (dropBy s t n) s 0 (1:K[X]) else ∅

def lead (s t n : ℕ) (M : Arr K[X]) :=
  edge (t+dropBy s t n) (dropBy s t n) s 0 M

lemma far_iff : M ∈ far K s t n ↔ M.det=1 ∧ t+2*dropBy s t n=s+n ∧
    Shape (t+dropBy s t n) (dropBy s t n) s 0 M := by
  rw [far]
  split
  · rename_i h
    simp only [mem_box,h,true_and]
  · rename_i h
    simp [h]

lemma far_det (h : M ∈ far K s t n) : M.det=1 := (far_iff.mp h).1

lemma far_shape (h : M ∈ far K s t n) :
    Shape (t+dropBy s t n) (dropBy s t n) s 0 M := (far_iff.mp h).2.2

lemma far_deg (h : M ∈ far K s t n) :
    t+2*dropBy s t n=s+n ∧ s ≤ t+dropBy s t n ∧ t ≤ s+n ∧ s ≤ t+n := by
  obtain ⟨hd,he,hs⟩ := far_iff.mp h
  have := hs.bounds (by rw [hd]; exact one_ne_zero) (by omega) (by omega)
  omega

lemma far_mem (hm : M.det=1) (he : t+2*v=s+n) (hs : Shape (t+v) v s 0 M) :
    M ∈ far K s t n := by
  rw [far_iff,show dropBy s t n=v by unfold dropBy; omega]
  exact ⟨hm,he,hs⟩

lemma far_adj (h : M ∈ far K s t n) : M.adj ∈ far K t s n := by
  obtain ⟨he,hl,_,_⟩ := far_deg h
  have hs := far_shape h
  refine far_mem (v:=n-dropBy s t n) (by rw [det_adj,far_det h]) (by omega) ?_
  exact ⟨hs.d.mono (by omega),hs.b.neg.mono (by omega),
    hs.c.neg.mono (by omega),hs.a.mono (by omega)⟩

end DSWBlock.Infinity

end

end zFarPacket

section zFarCompose

/-! Composition adds slack. The leading matrix is singular at every positive slack. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}

def blank (K : Type) [Field K] : Arr K := ⟨0,0,0,0⟩

lemma far_zero (h : M ∈ far K s t 0) : t=s ∧ M ∈ autos K s 0 := by
  obtain ⟨he,_,_,_⟩ := far_deg h
  obtain ⟨hd,_,hm⟩ := far_iff.mp h
  rw [show t=s by omega,show dropBy s s 0=0 by unfold dropBy; omega,add_zero] at hm
  exact ⟨by omega,mem_autos.mpr ⟨hd,hm⟩⟩

lemma zero_far (h : M ∈ autos K s 0) : M ∈ far K s s 0 :=
  far_mem (v:=0) (mem_autos.mp h).1 (by omega) (mem_autos.mp h).2

lemma far_mul (ha : A ∈ far K u t m) (hb : B ∈ far K s u n) :
    A*B ∈ far K s t (n+m) ∧
    lead s t (n+m) (A*B) = lead u t m A * lead s u n B := by
  have hd : (A*B).det=1 := by rw [det_mul,far_det ha,far_det hb,one_mul]
  have e := (far_deg ha).1
  have f := (far_deg hb).1
  have h := (far_shape ha).shift (dropBy s u n)
  rw [zero_add,add_assoc] at h
  refine ⟨far_mem hd (by omega) (h.mul (far_shape hb)),?_⟩
  have he := edge_shift A (t+dropBy u t m) (dropBy u t m) u 0 (dropBy s u n)
  rw [zero_add,add_assoc] at he
  have hd' : dropBy s t (n+m)=dropBy u t m+dropBy s u n := by
    unfold dropBy at *
    omega
  rw [lead,hd',edge_mul h (far_shape hb),he]
  rfl

lemma lead_adj (h : M ∈ far K s t n) :
    lead t s n M.adj = (lead s t n M).adj := by
  have he := (far_deg h).1
  have hf := (far_deg (far_adj h)).1
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [lead,edge,adj,rim_neg] <;>
    first | exact rim_shift _ (by omega) | exact congrArg Neg.neg (rim_shift _ (by omega))

lemma lead_det (h : M ∈ far K s t (n+1)) : (lead s t (n+1) M).det = 0 := by
  have he := (far_deg h).1
  rw [lead,edge_det (far_shape h),far_det h]
  exact rim_lt (by rw [natDegree_one]; omega)

end DSWBlock.Infinity

end

end zFarCompose

section zFarLower

/-! A zero leading matrix is precisely the overlap with the packet two steps earlier. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}

omit [Fintype K] in
lemma lower_slot {p : K[X]} (h : Slot u s p) (he : rim u s p = 0) :
    Slot u (s+1) p := (h.low he).imp_right (by omega)

lemma lower_shape (h : M ∈ far K s t n) (he : lead s t n M = blank K) :
    Shape (t+dropBy s t n) (dropBy s t n) (s+1) 1 M := by
  have hs := far_shape h
  exact ⟨lower_slot hs.a (congrArg Arr.a he),lower_slot hs.b (congrArg Arr.b he),
    lower_slot hs.c (congrArg Arr.c he),lower_slot hs.d (congrArg Arr.d he)⟩

lemma lower_two (h : M ∈ far K s t n) (he : lead s t n M = blank K) : 2 ≤ n := by
  have hd := (lower_shape h he).det
  rw [far_det h] at hd
  have := (far_deg h).1
  rcases hd with h'|h'
  · exact (one_ne_zero h').elim
  omega

lemma lower_far (h : M ∈ far K s t (n+2)) (he : lead s t (n+2) M = blank K) :
    M ∈ far K s t n := by
  have hf := lower_shape h he
  have hg := (far_deg h).1
  have hh := hf.bounds (by rw [far_det h]; exact one_ne_zero) (by omega) (by omega)
  refine far_mem (v:=dropBy s t (n+2)-1) (far_det h) (by omega) ?_
  exact ⟨hf.a.mono (by omega),hf.b.mono (by omega),hf.c.mono (by omega),hf.d.mono (by omega)⟩

omit [Fintype K] in
lemma raise_slot {p : K[X]} (h : Slot u s p) : rim (u+1) s p = 0 := by
  rcases h with rfl|h
  · simp [rim]
  exact rim_lt (by omega)

lemma raise_far (h : M ∈ far K s t n) :
    M ∈ far K s t (n+2) ∧ lead s t (n+2) M = blank K := by
  have hm := far_shape h
  have he := (far_deg h).1
  have hd : dropBy s t (n+2)=dropBy s t n+1 := by unfold dropBy at *; omega
  rw [far_iff,lead,hd,← add_assoc]
  refine ⟨⟨far_det h,by omega,hm.a.mono (by omega),hm.b.mono (by omega),
    hm.c.mono (by omega),hm.d.mono (by omega)⟩,?_⟩
  exact Arr.ext (raise_slot hm.a) (raise_slot hm.b) (raise_slot hm.c) (raise_slot hm.d)

end DSWBlock.Infinity

end

end zFarLower

section zFarDirections

/-! Kernel directions of singular leading matrices. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}

def kills (L : Arr K) : Option K → Prop
  | none => L.a=0 ∧ L.c=0
  | some y => L.b=L.a*y ∧ L.d=L.c*y

omit [Fintype K] in
lemma kills_blank (x : Option K) : kills (blank K) x := by
  cases x <;> simp [kills,blank]

omit [Fintype K] in
lemma kills_unique {L : Arr K} (hd : L.det=0) (hn : L ≠ blank K) :
    ∃! x, kills L x := by
  rw [det,sub_eq_zero] at hd
  by_cases ha : L.a=0
  · by_cases hc : L.c=0
    · refine ⟨none,⟨ha,hc⟩,?_⟩
      intro y hy
      cases y with
      | none => rfl
      | some y =>
        simp only [kills,ha,hc,zero_mul] at hy
        exact (hn (Arr.ext ha hy.1 hc hy.2)).elim
    · have hb : L.b=0 := (mul_eq_zero.mp (by rw [← hd,ha,zero_mul] : L.b * L.c=0)).resolve_right hc
      refine ⟨some (L.d/L.c),⟨by rw [ha,hb,zero_mul],(mul_div_cancel₀ _ hc).symm⟩,?_⟩
      intro y hy
      cases y with
      | none => exact (hc hy.2).elim
      | some y => exact congrArg some ((eq_div_iff hc).mpr (by rw [mul_comm]; exact hy.2.symm))
  · refine ⟨some (L.b/L.a),⟨(mul_div_cancel₀ _ ha).symm,?_⟩,?_⟩
    · rw [← mul_div_assoc,eq_div_iff ha,mul_comm L.d,hd,mul_comm]
    intro y hy
    cases y with
    | none => exact (ha hy.1).elim
    | some y => exact congrArg some ((eq_div_iff ha).mpr (by rw [mul_comm]; exact hy.1.symm))

lemma one_kernel (h : M ∈ far K s t 1) : ∃! x, kills (lead s t 1 M) x :=
  kills_unique (lead_det (n:=0) h) fun he => by have := lower_two h he; omega

end DSWBlock.Infinity

end

end zFarDirections

section zFarStep

/-! A one-step representative for each projective direction, including the branch at height zero. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}

def nextH (s : ℕ) : Option K → ℕ
  | none => s+1
  | some _ => if s=0 then 1 else s-1

def first (s : ℕ) : Option K → Arr K[X]
  | none => 1
  | some y => if s=0 then ⟨0,-1,1,C y⟩ else upper (C y*X^s)

lemma first_mem (s : ℕ) (x : Option K) : first s x ∈ far K s (nextH s x) 1 := by
  cases x with
  | none =>
    rw [first,nextH]
    exact far_mem (v:=0) (det_one) rfl
      ⟨Or.inr (by simp),Or.inl rfl,Or.inl rfl,Or.inr (by simp)⟩
  | some y =>
    cases s with
    | zero =>
      simp only [first,nextH,↓reduceIte]
      exact far_mem (v:=0) (by simp [det]) rfl ⟨Or.inl rfl,Or.inr (by simp),
        Or.inr (by simp),Or.inr (by simp)⟩
    | succ s =>
      simp only [first,nextH,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      apply far_mem (v:=1) (by simp [det,upper]) (by omega)
      refine ⟨Or.inr (by simp [upper]),Or.inr ?_,Or.inl rfl,Or.inr (by simp [upper])⟩
      exact (Nat.add_zero _).le.trans
        (natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow,zero_add]))

omit [Fintype K] in
lemma first_lead (s : ℕ) (x : Option K) :
    lead s (nextH s x) 1 (first s x) = match x with
      | none => ⟨0,0,0,1⟩
      | some y => if s=0 then ⟨0,0,1,y⟩ else ⟨1,y,0,0⟩ := by
  cases x with
  | none =>
    have he : dropBy s (s+1) 1=0 := by unfold dropBy; omega
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [nextH,first,lead,edge,he,rim,Polynomial.coeff_one]
  | some y =>
    cases s with
    | zero => (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [nextH,first,lead,edge,dropBy,rim,Polynomial.coeff_one]
    | succ s =>
      have he : dropBy (s+1) s 1=1 := by unfold dropBy; omega
      (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [nextH,first,lead,edge,upper,he,rim,Polynomial.coeff_one,coeff_C_mul]

end DSWBlock.Infinity

end

end zFarStep

section zFarPeel

/-! Removing one step at infinity by testing the leading kernel. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}

omit [Fintype K] in
lemma first_test (s : ℕ) (L : Arr K) (x : Option K) :
    L * (lead s (nextH s x) 1 (first s x)).adj = blank K ↔ kills L x := by
  rw [first_lead]
  cases x with
  | none => simp [Arr.ext_iff,adj,blank,kills]
  | some y =>
    by_cases hs : s=0
    · simp [hs,Arr.ext_iff,adj,blank,kills,← sub_eq_add_neg,sub_eq_zero,eq_comm]
    simp [hs,Arr.ext_iff,adj,blank,kills,neg_add_eq_zero,eq_comm]

lemma undo_first (s : ℕ) (x : Option K) (M : Arr K[X]) :
    M * (first s x).adj * first s x = M := by
  rw [mul_assoc,adj_mul,far_det (first_mem s x),scalar_one,mul_one]

lemma redo_first (s : ℕ) (x : Option K) (M : Arr K[X]) :
    M * first s x * (first s x).adj = M := by
  rw [mul_assoc,mul_adj,far_det (first_mem s x),scalar_one,mul_one]

lemma peel_iff (x : Option K) :
    M * (first s x).adj ∈ far K (nextH s x) t n ↔
      M ∈ far K s t (n+1) ∧ kills (lead s t (n+1) M) x := by
  have hf := first_mem s x
  constructor
  · intro h
    have hm := (far_mul h hf).1
    rw [undo_first,Nat.add_comm 1] at hm
    refine ⟨hm,(first_test s _ _).mp ?_⟩
    have he := (far_mul hm (far_adj hf)).2
    rw [lead_adj hf,Nat.add_comm 1,(raise_far h).2] at he
    exact he.symm
  rintro ⟨hm,hk⟩
  obtain ⟨ha,he⟩ := far_mul hm (far_adj hf)
  rw [Nat.add_comm 1] at ha he
  apply lower_far ha
  rw [he,lead_adj hf]
  exact (first_test s _ _).mpr hk

end DSWBlock.Infinity

end

end zFarPeel

section zFarSum

/-! The leading kernel counts the branches. A blank leading matrix contributes q extra branches. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}

variable {E : Type} [AddCommMonoid E]

lemma peel_sum (s t n : ℕ) (x : Option K) (f : Arr K[X] → E) :
    ∑ B ∈ far K (nextH s x) t n, f (B*first s x) =
      ∑ M ∈ far K s t (n+1), if kills (lead s t (n+1) M) x then f M else 0 := by
  rw [← sum_filter]
  refine sum_bij' (fun B _ => B*first s x) (fun M _ => M*(first s x).adj) ?_ ?_
    (fun B _ => redo_first s x B) (fun M _ => undo_first s x M) (fun B _ => rfl)
  · intro B hb
    rw [mem_filter,← peel_iff,redo_first]
    exact hb
  · intro M hm
    exact (peel_iff x).mpr (mem_filter.mp hm)

omit [Fintype K] in
lemma unique_pick {L : Arr K} [Fintype K] (h : ∃! x, kills L x) (e : E) :
    (∑ x : Option K, if kills L x then e else 0) = e := by
  obtain ⟨a,ha,h⟩ := h
  rw [sum_eq_single_of_mem a (mem_univ _),ite_eq_left ha]
  exact fun x _ hn => ite_eq_right (fun hx => hn (h x hx))

lemma kernel_pick {L : Arr K} (hd : L.det=0) (e : E) :
    (∑ x : Option K, if kills L x then e else 0) =
      e + if L=blank K then Fintype.card K • e else 0 := by
  by_cases h : L=blank K
  · subst L
    simp only [kills_blank,↓reduceIte,sum_const,card_univ,Fintype.card_option,add_smul,
      one_smul]
    rw [add_comm]
  rw [ite_eq_right h,add_zero,unique_pick (kills_unique hd h)]

end DSWBlock.Infinity

end

end zFarSum

section zFarRec

/-! One-step and higher multiplicity formulas at each pair of heights. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}

variable {E : Type} [AddCommMonoid E]

lemma far_rec (s t n : ℕ) (f : Arr K[X] → E) :
    (∑ x : Option K, ∑ B ∈ far K (nextH s x) t (n+1), f (B*first s x)) =
      (∑ M ∈ far K s t (n+2), f M) + Fintype.card K • (∑ M ∈ far K s t n, f M) := by
  simp_rw [peel_sum]
  rw [sum_comm]
  have he (M : Arr K[X]) (hm : M ∈ far K s t (n+2)) :=
    kernel_pick (lead_det hm) (f M)
  rw [sum_congr rfl he,sum_add_distrib,← sum_filter]
  have h : (far K s t (n+2)).filter (fun M => lead s t (n+2) M = blank K) =
      far K s t n := by
    ext M
    rw [mem_filter]
    exact ⟨fun h => lower_far h.1 h.2,raise_far⟩
  rw [h,smul_sum]

lemma far_one (s t : ℕ) (f : Arr K[X] → E) :
    (∑ x : Option K, ∑ B ∈ far K (nextH s x) t 0, f (B*first s x)) =
      ∑ M ∈ far K s t 1, f M := by
  simp_rw [peel_sum]
  rw [sum_comm]
  exact sum_congr rfl fun M hm => unique_pick (one_kernel hm) (f M)

lemma far_stable (ha : A ∈ autos K s 0) (t n : ℕ) (f : Arr K[X] → E) :
    (∑ M ∈ far K s t n, f (M*A)) = ∑ M ∈ far K s t n, f M := by
  have hd := (mem_autos.mp ha).1
  refine sum_bij' (fun M _ => M*A) (fun M _ => M*A.adj) ?_ ?_ ?_ ?_ (fun M _ => rfl)
  · intro M hm
    simpa using (far_mul hm (zero_far ha)).1
  · intro M hm
    simpa using (far_mul hm (zero_far (adj_auto ha))).1
  · intro M _
    rw [mul_assoc,mul_adj,hd,scalar_one,mul_one]
  · intro M _
    rw [mul_assoc,adj_mul,hd,scalar_one,mul_one]

lemma far_autos (K : Type) [Field K] [Fintype K] (s : ℕ) :
    far K s s 0 = autos K s 0 :=
  Finset.ext fun _ => ⟨fun h => (far_zero h).2,zero_far⟩

end DSWBlock.Infinity

end

end zFarRec

section zInfinityMove

/-! The infinity correspondence on the same weighted height space as finite primes. It preserves the frame. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

def through (s t n : ℕ) (X : Vec R) : Vec R :=
  ∑ M ∈ far K s t n, op π M X

def travel (n : ℕ) (F : HeckeFamily K R) : HeckeFamily K R :=
  fun s D => ∑ t ∈ range (s+n+1), volume K t • through π s t n (F t D)

omit [Fintype R] in
lemma expand (n : ℕ) (F : HeckeFamily K R) (D : Arr K) (h : s+n < l) :
    travel π n F s D = ∑ t ∈ range l, volume K t • through π s t n (F t D) := by
  refine sum_subset (range_mono h) ?_
  intro t _ ht
  rw [through,sum_eq_zero,smul_zero]
  intro M hm
  exact (ht (mem_range.mpr (Nat.lt_succ_of_le (far_deg hm).2.2.1))).elim

omit [Fintype R] in
lemma truncate (hs : Stops l F) (n s : ℕ) (D : Arr K) :
    travel π n F s D = ∑ t ∈ range l, volume K t • through π s t n (F t D) := by
  rw [expand π n F D (show s+n < s+n+l+1 by omega)]
  symm
  apply sum_subset (range_mono (by omega))
  intro t _ ht
  simp [through,hs t (le_of_not_gt (mt mem_range.mpr ht))]

omit [Fintype R] in
lemma stops (hs : Stops l F) (n : ℕ) : Stops (l+n) (travel π n F) := by
  intro s h D
  refine sum_eq_zero fun t _ => ?_
  rw [through,sum_eq_zero,smul_zero]
  intro M hm
  have := (far_deg hm).2.2.2
  rw [hs t (by omega),map_zero]

lemma clean (hf : Clean F) (n : ℕ) : Clean (travel π n F) := by
  intro s D
  constructor
  · refine Regular.sum fun t _ => ?_
    rw [← Complex.coe_smul]
    exact Regular.smul (Regular.sum fun M _ => (hf _ _).1.op π M) _
  unfold travel through
  rw [map_sum]
  refine sum_eq_zero fun t _ => ?_
  rw [LinearMap.map_smul_of_tower,map_sum,sum_eq_zero,smul_zero]
  intro M hm
  rw [total_op π (by rw [far_det hm,dswRoot_map_one]; exact isUnit_one)]
  exact (hf _ _).2

end DSWBlock.Infinity

end

end zInfinityMove

section zInfinityAdj

/-! Adjugation preserves slack and reverses the endpoints of a packet. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

lemma through_adj {X Y : Vec R} (hy : hom Y) (s t n : ℕ) :
    ⟪through π s t n X,Y⟫_ℝ = ⟪X,through π t s n Y⟫_ℝ := by
  rw [through,through,sum_inner,inner_sum]
  refine sum_bij' (fun M _ => M.adj) (fun M _ => M.adj) (fun M hm => far_adj hm)
    (fun M hm => far_adj hm) (fun M _ => M.adj_adj) (fun M _ => M.adj_adj) ?_
  intro M hm
  exact op_real π (by rw [far_det hm,dswRoot_map_one]; exact isUnit_one) X hy

lemma travel_adj (hg : Clean G) (hs : Stops l F) (ht : Stops l G) (n : ℕ) :
    pairN l (travel π n F) G = pairN l F (travel π n G) := by
  unfold pairN
  simp_rw [mul_sum]
  rw [sum_comm, sum_comm (s:=range l) (t:=univ)]
  refine sum_congr rfl fun D _ => ?_
  simp_rw [truncate π hs n,truncate π ht n,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by
    rw [through_adj π (hg s D).1.scale,mul_left_comm]

lemma travel_symmetric (n : ℕ) : SymmetricStep n (travel π n) where
  clean hf := clean π hf _
  stops hs := stops π hs _
  adj hg hs ht := travel_adj π hg hs ht _
  frame _ _ := rfl
  add X Y := by
    funext s D
    simp only [travel,through,Pi.add_apply,map_add,sum_add_distrib,smul_add]
  scale a X := by
    funext s D
    simp only [travel,through,Pi.smul_apply,map_smul,smul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

end DSWBlock.Infinity

end

end zInfinityAdj

section zInfinityStationary

/-! The zero-step correspondence projects onto the spaces fixed by each height stabilizer. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Infinity
open Arr Plane
variable {K : Type} [Field K] [Fintype K] {A B M : Arr K[X]}
  {s t i j u v n m l : ℕ} {x : Option K}
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R) {F G : HeckeFamily K R}

def Stationary (F : HeckeFamily K R) :=
  ∀ s (A : Arr K[X]), A ∈ autos K s 0 → ∀ D, op π A (F s D) = F s D

omit [Fintype R] in
lemma travel_zero (F : HeckeFamily K R) (s : ℕ) (D : Arr K) :
    travel π 0 F s D = volume K s • ∑ A ∈ autos K s 0, op π A (F s D) := by
  rw [travel,sum_eq_single_of_mem s (mem_range.mpr (by omega)),through,far_autos]
  intro t _ ht
  rw [through,sum_eq_zero,smul_zero]
  intro M hm
  exact (ht (far_zero hm).1).elim

omit [Fintype R] in
lemma zero_fixed (hf : Stationary π F) : travel π 0 F = F := by
  funext s D
  rw [travel_zero,sum_congr rfl (fun A ha => hf s A ha D),sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,volume,invAut]
  simp only [inv_mul_cancel₀ (card_autos_pos K s 0).ne',one_smul]

omit [Fintype R] in
lemma stationary (F : HeckeFamily K R) (n : ℕ) : Stationary π (travel π n F) := by
  intro s A ha D
  rw [travel,map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [LinearMap.map_smul_of_tower,through,map_sum]
  simp_rw [← op_mul]
  rw [far_stable ha t n (fun M => op π M (F t D))]

omit [Field K] [Fintype K] in
lemma next_bound (s : ℕ) (x : Option K) : nextH s x ≤ s+1 := by
  cases x with
  | none => exact le_rfl
  | some x => rw [nextH]; split <;> omega

end DSWBlock.Infinity

end

end zInfinityStationary
