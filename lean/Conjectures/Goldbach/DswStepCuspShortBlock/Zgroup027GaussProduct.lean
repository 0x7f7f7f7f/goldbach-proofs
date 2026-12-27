import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup026Direction
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup004Arr

section zGaussProduct

/-! Diagonalizing a quadratic sum over all polynomials with two
prescribed endpoint coefficients. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {m : ℕ} {L : Dual K} {E : Frame K m}

def ends (m : ℕ) (a b : K) := C a + C b * X^(m+1)
def component (a b : K) (p : U K m) := ends m a b + X * p.val

def cross (L : Dual K) (a b : K) (p : U K m) := leftEnd L p*a + rightEnd L p*b

lemma lcmul (L : Dual K) (a : K) (p : K[X]) : L (C a * p) = a * L p := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

lemma ends_cross (L : Dual K) (a b : K) (p : U K m) :
    L (ends m a b * (X * p.val)) = cross L a b p := by
  rw [ends,add_mul,mul_assoc,map_add,lcmul,lcmul,cross,leftEnd,rightEnd]
  ring

lemma Orth.square (h : Orth L E) (p : U K m) :
    hankel L m p p = ∑ i, diag L E i*(E.repr p i)^2 := by
  calc
    _ = hankel L m p (∑ i, E.repr p i • E i) := by rw [E.sum_repr]
    _ = _ := by
      rw [map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul,h.entry,smul_eq_mul]; ring

lemma expand_cross (L : Dual K) (E : Frame K m) (a b : K) (p : U K m) :
    cross L a b p = ∑ i, cross L a b (E i)*E.repr p i := by
  change leftMap L m p*a + rightMap L m p*b = _
  conv_lhs => rw [← E.sum_repr p,map_sum,map_sum,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change _ = (leftMap L m (E i)*a + rightMap L m (E i)*b)*_
  ring

lemma Orth.expand (h : Orth L E) (a b : K) (p : U K m) :
    L ((component a b p)^2) = L ((ends m a b)^2) +
      ∑ i, (diag L E i*(E.repr p i)^2 + 2*cross L a b (E i)*E.repr p i) := by
  rw [sum_add_distrib,← h.square]
  simp_rw [mul_assoc (2:K) (cross L a b _)]
  rw [← mul_sum,← expand_cross,← ends_cross,hankel_apply,component]
  rw [show (ends m a b+X*p.val)^2 =
    (ends m a b)^2 + ((X*p.val)*(X*p.val) +
      (ends m a b*(X*p.val)+ends m a b*(X*p.val))) by ring]
  rw [map_add,map_add,map_add,two_mul]

variable {ψ : K → ℂ}

lemma char_zero (h : Good ψ) : ψ 0=1 := by
  have hn : ψ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [h.norm]; exact one_ne_zero)
  exact mul_left_cancel₀ hn (by rw [← h.add,zero_add,mul_one])

lemma char_prod (h : Good ψ) {ι : Type} (s : Finset ι) (f : ι → K) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [char_zero h]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,h.add,ih]

variable [Fintype K]

scoped instance uFintype (K : Type) [Field K] [Fintype K] (m : ℕ) : Fintype (U K m) :=
  Fintype.ofEquiv (Fin m → K) (degreeLTEquiv K m).symm.toEquiv

def unary (ψ : K → ℂ) (L : Dual K) (m : ℕ) (t a b : K) :=
  ∑ p : U K m, ψ (t * L ((component a b p)^2))

lemma Orth.product (h : Orth L E) (hψ : Good ψ) (t a b : K) :
    unary ψ L m t a b = ψ (t * L ((ends m a b)^2)) *
      ∏ i, oneDim ψ t (diag L E i) (cross L a b (E i)) := by
  simp only [unary,oneDim]
  rw [Fintype.prod_sum,mul_sum]
  refine Fintype.sum_equiv E.equivFun.toEquiv _ _ fun p => ?_
  rw [h.expand,mul_add,hψ.add,mul_sum,char_prod hψ]
  simp only [LinearEquiv.coe_toEquiv,Module.Basis.equivFun_apply]

end DSWBlock.Transfer

end

end zGaussProduct

section zPairWeight

/-! The scalar and the support in the product of two diagonalized
polynomial sums. A zero entry gives one extra factor of the signed size. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K] {m : ℕ} {L : Dual K} {E : Frame K m}
  {ψ : K → ℂ} {D : K}

def signed (D : K) := qSign K D * (Fintype.card K:ℂ)

lemma signed_sq (hd : D ≠ 0) : signed D ^ 2 = (Fintype.card K:ℂ)^2 := by
  rw [signed,mul_pow,qSign_sq hd,one_mul]

lemma pair_support (ho : Odd (Fintype.card K)) (hψ : Good ψ) (hd : D ≠ 0) (a b c : K) :
    oneDim ψ 1 c a * oneDim ψ (-D) c b =
      if c=0 → a=0 ∧ b=0 then
        (signed D * (if c=0 then signed D else 1)) * ψ (-(binorm D a b)/c)
      else 0 := by
  by_cases hc : c=0
  · subst c
    rw [zero_one ho hψ one_ne_zero,zero_one ho hψ (neg_ne_zero.mpr hd)]
    by_cases ha : a=0 <;> by_cases hb : b=0 <;>
      simp [ha,hb,char_zero hψ,← sq,signed_sq hd]
  simp only [hc,false_implies,ite_true,ite_false,mul_one]
  exact complete_pair ho hψ hc hd a b

def allowed (L : Dual K) (E : Frame K m) (a b u : K) :=
  FreeAt L E a u ∧ FreeAt L E b 0

omit [Fintype K] in
lemma allowed_iff (L : Dual K) (E : Frame K m) (a b u : K) :
    (∀ i ∈ (univ : Finset (Fin m)), diag L E i=0 →
      cross L a u (E i)=0 ∧ cross L b 0 (E i)=0) ↔ allowed L E a b u := by
  simp only [allowed,FreeAt,nulls,mem_filter,mem_univ,true_and,cross,forall_const,
    forall_and]

def reduction (L : Dual K) (E : Frame K m) (D a b u : K) :=
  ∑ i, -(binorm D (cross L a u (E i)) (cross L b 0 (E i))) / diag L E i

lemma mult_diag (ho : Odd (Fintype.card K)) (hψ : Good ψ) (hd : D ≠ 0)
    (L : Dual K) (E : Frame K m) (a b u : K) :
    (∏ i, oneDim ψ 1 (diag L E i) (cross L a u (E i)) *
      oneDim ψ (-D) (diag L E i) (cross L b 0 (E i))) =
    if allowed L E a b u then
      signed D ^ (m + (nulls L E).card) * ψ (reduction L E D a b u)
    else 0 := by
  simp_rw [pair_support ho hψ hd]
  rw [prod_ite_zero]
  simp only [allowed_iff]
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_ite,one_pow,mul_one,
    reduction,char_prod hψ,pow_add,nulls]

def binary (ψ : K → ℂ) (L : Dual K) (m : ℕ) (D a b u : K) :=
  unary ψ L m 1 a u * unary ψ L m (-D) b 0

lemma Orth.binary_eq (he : Orth L E) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (hd : D ≠ 0) (a b u : K) :
    binary ψ L m D a b u =
      if allowed L E a b u then signed D ^ (m + (nulls L E).card) *
        ψ (L ((ends m a u)^2) + (-D)*L ((ends m b 0)^2) + reduction L E D a b u)
      else 0 := by
  rw [binary,he.product hψ,he.product hψ,mul_mul_mul_comm,← prod_mul_distrib,
      mult_diag ho hψ hd,one_mul]
  split
  · rw [hψ.add,hψ.add]; ring
  rw [mul_zero]

end DSWBlock.Transfer

end

end zPairWeight

section zBinaryPhase

/-! The phase for fixed endpoints depends only on the three entries
of the Gram matrix of the endpoints. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] {m : ℕ} {L : Dual K} {E : Frame K m}

def first (L : Dual K) (E : Frame K m) :=
  L 1 - ∑ i, leftEnd L (E i)^2 / diag L E i

def last (L : Dual K) (E : Frame K m) :=
  L ((X^(m+1))^2) - ∑ i, rightEnd L (E i)^2 / diag L E i

def phase (L : Dual K) (E : Frame K m) (h a u : K) :=
  first L E * h + coupling L E * (2*a*u) + last L E * u^2

lemma ends_square (L : Dual K) (m : ℕ) (a u : K) :
    L ((ends m a u)^2) = a^2 * L 1 + 2*a*u * L (X^(m+1)) + u^2 * L ((X^(m+1))^2) := by
  have h : (ends m a u)^2 = C (a^2) * (1 : K[X]) +
      C (2*a*u) * X^(m+1) + C (u^2) * (X^(m+1))^2 := by
    simp only [ends,map_mul,map_pow,map_ofNat]
    ring
  rw [h,map_add,map_add,lcmul,lcmul,lcmul]

lemma reduction_eq (L : Dual K) (E : Frame K m) (D a b u : K) :
    reduction L E D a b u =
      -((∑ i, leftEnd L (E i)^2 / diag L E i) * binorm D a b +
        (∑ i, leftEnd L (E i)*rightEnd L (E i) / diag L E i) * (2*a*u) +
        (∑ i, rightEnd L (E i)^2 / diag L E i) * u^2) := by
  rw [reduction,sum_mul,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib,
    ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [binorm,cross,div_eq_mul_inv]
  ring

lemma phase_eq (L : Dual K) (E : Frame K m) (D a b u : K) :
    L ((ends m a u)^2) + (-D)*L ((ends m b 0)^2) + reduction L E D a b u =
      phase L E (binorm D a b) a u := by
  rw [ends_square,ends_square,reduction_eq,phase,first,coupling,last]
  simp only [binorm]
  ring

variable [Fintype K] {ψ : K → ℂ} {D : K}

lemma Orth.evaluate (he : Orth L E) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (hd : D ≠ 0) (a b u : K) :
    binary ψ L m D a b u =
      if allowed L E a b u then signed D ^ (m + (nulls L E).card) *
        ψ (phase L E (binorm D a b) a u)
      else 0 := by
  rw [he.binary_eq ho hψ hd,phase_eq]

end DSWBlock.Transfer

end

end zBinaryPhase

section zFourPhase

/-! The determinant is an orthogonal sum of two split binary forms. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] {m : ℕ} {L : Dual K} {E : Frame K m}

def assemble {R : Type} [CommRing R] (M : Arr R) : Arr R :=
  ⟨M.a+M.b, M.c+M.d, M.d-M.c, M.a-M.b⟩

lemma assemble_det {R : Type} [CommRing R] (M : Arr R) :
    (assemble M).det = binorm 1 M.a M.b + binorm 1 M.c M.d := by
  simp only [assemble,Arr.det,binorm]
  ring

def half (M : Arr K) := (M.a+M.d)/2
def dissect (M : Arr K) : Arr K :=
  ⟨half M,(M.a-M.d)/2,(M.b-M.c)/2,(M.b+M.c)/2⟩

def recombine (h : (2:K) ≠ 0) : Equiv.Perm (Arr K) where
  toFun := assemble
  invFun := dissect
  left_inv z := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [dissect,assemble,half] <;> field_simp <;> ring
  right_inv z := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [dissect,assemble,half] <;> field_simp <;> ring

def passes (L : Dual K) (E : Frame K m) (M : Arr K) :=
  allowed L E M.a M.b 1 ∧ allowed L E M.c M.d 0

lemma FreeAt.side {x y : K} (hn : ¬Inactive L E) (h : FreeAt L E x 1)
    (hy : FreeAt L E y 0) : y=0 := by
  by_contra hny
  apply hn
  intro i hi
  have he := hy i hi
  rw [mul_zero,add_zero] at he
  have ha := (mul_eq_zero.mp he).resolve_right hny
  exact ⟨ha,by simpa [ha] using h i hi⟩

lemma allowed_zero (L : Dual K) (E : Frame K m) : FreeAt L E 0 0 :=
  fun _ _ => by simp

lemma passes_iff (hn : ¬Inactive L E) (M : Arr K) :
    passes L E M ↔ FreeAt L E M.a 1 ∧ M.b=0 ∧ M.c=0 ∧ M.d=0 := by
  refine ⟨fun h => ⟨h.1.1,h.1.1.side hn h.1.2,h.1.1.side hn h.2.1,h.1.1.side hn h.2.2⟩,?_⟩
  rintro ⟨h,hb,hc,hd⟩
  simp only [passes,allowed,h,hb,hc,hd,allowed_zero,and_self]

variable [Fintype K] {ψ : K → ℂ}

def four (ψ : K → ℂ) (L : Dual K) (m : ℕ) (M : Arr K) :=
  binary ψ L m 1 M.a M.b 1 * binary ψ L m 1 M.c M.d 0

@[simp] lemma signed_one (K : Type) [Field K] [Fintype K] :
    signed (1:K) = (Fintype.card K:ℂ) := by simp [signed]

lemma Orth.four_eq (he : Orth L E) (ho : Odd (Fintype.card K)) (hψ : Good ψ) (M : Arr K) :
    four ψ L m M =
      if passes L E M then ((Fintype.card K:ℂ) ^ (m + (nulls L E).card))^2 *
        ψ (phase L E (assemble M).det M.a 1)
      else 0 := by
  rw [four,he.evaluate ho hψ one_ne_zero,he.evaluate ho hψ one_ne_zero,signed_one,passes]
  by_cases h : allowed L E M.a M.b 1
  · by_cases h' : allowed L E M.c M.d 0
    · simp only [h,h',ite_true,and_self]
      rw [mul_mul_mul_comm,← hψ.add,← sq,assemble_det]
      congr 2
      simp only [phase]
      ring
    simp [h']
  simp [h]

end DSWBlock.Transfer

end

end zFourPhase

section zTraceData

/-! Finite trace and scalar data and the two vanishing moments. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K] {h D : K} {f : Arr K → ℂ}

def Supported (h : K) (f : Arr K → ℂ) := ∀ M, M.det ≠ h → f M = 0

def tracePart (f : Arr K → ℂ) (a : K) :=
  ∑ M, if half M = a then f M else 0

def st (h : K) (M : Arr K) :=
  qSign K ((half M)^2-h) + (if M = Arr.scalar (half M) then (Fintype.card K:ℂ) else 0)

def Balanced (h : K) (f : Arr K → ℂ) :=
  Supported h f ∧ (∑ M, f M)=0 ∧ (∑ M, f M * st h M)=0

lemma trace_identity (f : Arr K → ℂ) (w : K → ℂ) :
    (∑ a, tracePart f a * w a) = ∑ M, f M * w (half M) := by
  simp only [tracePart,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

lemma trace_total (f : Arr K → ℂ) : ∑ a, tracePart f a = ∑ M, f M := by
  simpa using trace_identity f (fun _ => 1)

omit [Fintype K] in
lemma half_scalar (ht : (2:K) ≠ 0) (a : K) : half (Arr.scalar a)=a := by
  simp only [half,Arr.scalar]
  field_simp
  ring

lemma scalar_sum (ht : (2:K) ≠ 0) (f : Arr K → ℂ) :
    (∑ a, f (Arr.scalar a)) = ∑ M, if M=Arr.scalar (half M) then f M else 0 := by
  rw [← sum_filter]
  refine sum_nbij' Arr.scalar half
    (fun a _ => mem_filter.mpr ⟨mem_univ _,by rw [half_scalar ht]⟩)
    (fun _ _ => mem_univ _) (fun a _ => half_scalar ht a)
    (fun M hM => (mem_filter.mp hM).2.symm) (fun _ _ => rfl)

lemma st_sum (ht : (2:K) ≠ 0) (f : Arr K → ℂ) (h : K) :
    (∑ M, f M * st h M) = (∑ a, tracePart f a * qSign K (a^2-h)) +
      (∑ a, f (Arr.scalar a)) * (Fintype.card K:ℂ) := by
  rw [trace_identity,scalar_sum ht,sum_mul]
  simp only [st,mul_add,sum_add_distrib,ite_mul,mul_ite,zero_mul,mul_zero]

def fibre (D h : K) (f : Arr K → ℂ) (a b : K) :=
  if binorm D a b=h then
    (qSign K D * tracePart f a / (Fintype.card K:ℂ) + (if b=0 then f (Arr.scalar a) else 0)) / 2
  else 0

lemma fibre_scalar (hn : qSign K D = -1) (hf : Supported h f) (a : K) :
    fibre 1 h f a 0 + fibre D h f a 0 = f (Arr.scalar a) := by
  by_cases ha : a^2=h
  · simp [fibre,binorm,hn,ha]
    ring
  have hu : (Arr.scalar a).det ≠ h := by simpa [Arr.det,Arr.scalar,sq] using ha
  simp [fibre,binorm,ha,hf _ hu]

lemma q_nonzero (K : Type) [Field K] [Fintype K] : (Fintype.card K:ℂ) ≠ 0 :=
  by exact_mod_cast Fintype.card_ne_zero (α := K)

lemma count_binorm (ho : Odd (Fintype.card K)) (hd : D ≠ 0) (h a : K) :
    (∑ b, if binorm D a b=h then (1:ℂ) else 0) = 1+qSign K D*qSign K (a^2-h) := by
  have e (x : K) : a^2-x=h ↔ x=a^2-h := by constructor <;> intro hh <;> linear_combination -hh
  simp only [binorm,e]
  refine (square_sum ho hd (fun x => if x=a^2-h then (1:ℂ) else 0)).trans ?_
  rw [sum_eq_single_of_mem (a^2-h) (mem_univ _)]
  · simp
  exact fun x _ hx => by simp [hx]

end DSWBlock.Transfer

end

end zTraceData

section zFibreMatch

/-! Recovery of the trace from the two binary fibres and vanishing of
the component of each fibre at the trivial character. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K] {h D : K} {f : Arr K → ℂ}

omit [Fintype K] in
lemma Supported.unit (hf : Supported h f) (a : K) (ha : a^2 ≠ h) : f (Arr.scalar a)=0 :=
  hf _ (by simpa [Arr.det,Arr.scalar,sq] using ha)

lemma fibre_expand (hf : Supported h f) (D a b : K) :
    fibre D h f a b =
      ((if binorm D a b=h then (1:ℂ) else 0) *
        (qSign K D * tracePart f a / (Fintype.card K:ℂ)) +
        (if b=0 then f (Arr.scalar a) else 0))/2 := by
  by_cases he : binorm D a b=h
  · simp [fibre,he]
  by_cases hb : b=0
  · subst b
    have ha : a^2 ≠ h := by simpa [binorm] using he
    simp [fibre,he,hf.unit a ha]
  simp [fibre,he,hb]

lemma fibre_sum (ho : Odd (Fintype.card K)) (hd : D ≠ 0) (hf : Supported h f) (a : K) :
    ∑ b, fibre D h f a b =
      (qSign K D * tracePart f a + tracePart f a * qSign K (a^2-h) +
        f (Arr.scalar a) * (Fintype.card K:ℂ))/(2*(Fintype.card K:ℂ)) := by
  simp_rw [fibre_expand hf D a]
  rw [← sum_div,sum_add_distrib,← sum_mul,count_binorm ho hd]
  simp only [sum_ite_eq',mem_univ,ite_true]
  have hu := q_nonzero K
  field_simp
  linear_combination tracePart f a * qSign K (a^2-h) * qSign_sq hd

lemma Balanced.fibre_total (ho : Odd (Fintype.card K)) (hd : D ≠ 0) (hf : Balanced h f) :
    ∑ a, ∑ b, fibre D h f a b = 0 := by
  simp_rw [fibre_sum ho hd hf.1]
  rw [← sum_div,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,trace_total,
    hf.2.1,mul_zero,zero_add,← st_sum (two_ne ho),hf.2.2,zero_div]

lemma nonsquare_ne (hn : qSign K D = -1) : D ≠ 0 := by
  rintro rfl
  simp at hn

lemma fibre_pair (ho : Odd (Fintype.card K)) (hn : qSign K D = -1)
    (hf : Supported h f) (a : K) :
    (Fintype.card K:ℂ) * (∑ b, fibre 1 h f a b) +
      signed D * (∑ b, fibre D h f a b) = tracePart f a := by
  rw [fibre_sum ho one_ne_zero hf,fibre_sum ho (nonsquare_ne hn) hf,
    signed,qSign_one,hn]
  have hq := q_nonzero K
  field_simp
  ring

end DSWBlock.Transfer

end

end zFibreMatch

section zInactiveTest

/-! The tests of matrix and binary distributions against a polynomial
character when the radical imposes no endpoint constraints. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K] {h D : K} {f : Arr K → ℂ}
  {ψ : K → ℂ} {m : ℕ} {L : Dual K} {E : Frame K m}

def matrixTest (ψ : K → ℂ) (L : Dual K) (m : ℕ) (f : Arr K → ℂ) :=
  ∑ M, f (assemble M) * four ψ L m M

def binaryTest (ψ : K → ℂ) (L : Dual K) (m : ℕ) (D h : K) (f : Arr K → ℂ) :=
  ∑ a, ∑ b, fibre D h f a b * binary ψ L m D a b 1

def test (ψ : K → ℂ) (L : Dual K) (E : Frame K m) (h : K) (w : K → ℂ) :=
  ∑ a, w a * ψ (phase L E h a 1)

lemma Inactive.matrix (hi : Inactive L E) (he : Orth L E) (ho : Odd (Fintype.card K))
    (hψ : Good ψ) (hf : Supported h f) :
    matrixTest ψ L m f = ((Fintype.card K:ℂ) ^ (m + (nulls L E).card))^2 *
      test ψ L E h (tracePart f) := by
  rw [matrixTest,test,trace_identity,mul_sum]
  refine Fintype.sum_equiv (recombine (two_ne ho)) _ _ fun M => ?_
  have hp : passes L E M :=
    ⟨⟨hi.free _ _,hi.free _ _⟩,⟨hi.free _ _,hi.free _ _⟩⟩
  have ha : half (assemble M) = M.a := by
    have ht := two_ne ho
    simp only [half,assemble]
    field_simp
    ring
  rw [he.four_eq ho hψ,ite_eq_left hp,show recombine (two_ne ho) M=assemble M from rfl,ha]
  by_cases hd : (assemble M).det = h
  · rw [hd,mul_left_comm]
  simp [hf _ hd]

lemma Inactive.binary (hi : Inactive L E) (he : Orth L E) (ho : Odd (Fintype.card K))
    (hψ : Good ψ) (hd : D ≠ 0) (h : K) (f : Arr K → ℂ) :
    binaryTest ψ L m D h f = signed D ^ (m + (nulls L E).card) *
      test ψ L E h (fun a => ∑ b, fibre D h f a b) := by
  rw [binaryTest,test,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [he.evaluate ho hψ hd,ite_eq_left (show allowed L E a b 1 from ⟨hi.free _ _,hi.free _ _⟩)]
  by_cases hb : binorm D a b=h
  · rw [hb,mul_left_comm]
  simp [fibre,hb]

lemma test_zero (hc : coupling L E = 0) (ψ : K → ℂ) (h : K)
    {w : K → ℂ} (hw : ∑ a, w a=0) :
    test ψ L E h w = 0 := by
  simp only [test,phase,hc,zero_mul,add_zero,← sum_mul,hw,zero_mul]

lemma test_pair (ho : Odd (Fintype.card K)) (hn : qSign K D = -1)
    (hf : Supported h f) (ψ : K → ℂ) (L : Dual K) (E : Frame K m) :
    test ψ L E h (tracePart f) =
      (Fintype.card K:ℂ) * test ψ L E h (fun a => ∑ b, fibre 1 h f a b)
      + signed D * test ψ L E h (fun a => ∑ b, fibre D h f a b) := by
  rw [test,test,test,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc,← mul_assoc,← add_mul,fibre_pair ho hn hf]

end DSWBlock.Transfer

end

end zInactiveTest
