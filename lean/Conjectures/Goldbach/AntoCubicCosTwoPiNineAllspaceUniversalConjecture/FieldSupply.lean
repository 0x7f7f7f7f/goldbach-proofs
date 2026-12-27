import Mathlib
import Conjectures.Goldbach.AntoCubicFeightInertEightyoneAndOnesixnineNorm
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MixedOrbitWindow
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Geometry
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Units

section

/-!
# The explicit discriminant 81 norm and its symmetries

Coordinates are taken in the basis (1,t,t²) with t³=3t+1. All
identities here are integral. An edge with any unit multiple of the given
displacement suffices to recover the original coordinates.
-/

namespace Cubic81

abbrev Triple := ℤ × ℤ × ℤ

def normForm (v : Triple) : ℤ :=
  let a := v.1
  let b := v.2.1
  let d := v.2.2
  a^3 + 6*a^2*d - 3*a*b^2 - 3*a*b*d + 9*a*d^2 +
    b^3 - 3*b*d^2 + d^3

def good (v : Triple) := (normForm v).natAbs.Prime

def one : Triple := (1,0,0)

def prod (x y : Triple) : Triple :=
  let (a,b,c) := x
  let (d,e,f) := y
  (a*d+b*f+c*e,
   a*e+b*d+3*b*f+3*c*e+c*f,
   a*f+b*e+c*d+3*c*f)

def rotate (x : Triple) : Triple :=
  (x.1 - 2*x.2.1 + 2*x.2.2, -x.2.1 - x.2.2, x.2.1)

def inverseNumerator (x : Triple) : Triple :=
  let (a,b,c) := x
  ((a+3*c)^2-(3*b+c)*b, (3*b+c)*c-b*(a+3*c), b^2-c*(a+3*c))

@[simp] lemma norm_one : normForm one = 1 := by decide

@[simp] lemma norm_neg (x : Triple) : normForm (-x) = -normForm x := by
  simp only [normForm, Prod.fst_neg, Prod.snd_neg]
  ring

theorem good_neg (x : Triple) : good (-x) ↔ good x := by simp [good]

@[simp] lemma rotate_cube (x : Triple) : rotate (rotate (rotate x)) = x := by
  ext <;> simp only [rotate] <;> ring

@[simp] theorem norm_rotate (x : Triple) : normForm (rotate x) = normForm x := by
  simp only [rotate,normForm]
  ring

theorem rotate_add (x y : Triple) : rotate (x+y) = rotate x + rotate y := by
  ext <;> simp only [rotate, Prod.fst_add, Prod.snd_add] <;> ring

@[simp] lemma one_prod (x : Triple) : prod one x = x := by
  rcases x with ⟨a,b,c⟩
  simp [prod,one]

lemma prod_comm (x y : Triple) : prod x y = prod y x := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  ext <;> simp only [prod] <;> ring

lemma prod_assoc (x y z : Triple) : prod (prod x y) z = prod x (prod y z) := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  rcases z with ⟨g,h,i⟩
  ext <;> simp only [prod] <;> ring

lemma prod_sub (u x y : Triple) : prod u (x-y) = prod u x - prod u y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  rcases u with ⟨g,h,i⟩
  ext <;> simp only [prod, Prod.mk_sub_mk] <;> ring

set_option maxHeartbeats 1200000 in
theorem norm_prod (x y : Triple) : normForm (prod x y) = normForm x * normForm y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  simp only [prod,normForm]
  ring

theorem inv_num (x : Triple) :
    prod (inverseNumerator x) x = (normForm x,0,0) := by
  rcases x with ⟨a,b,c⟩
  ext <;> simp only [prod,normForm,inverseNumerator] <;> ring

theorem inverse_exists {x : Triple} (hx : (normForm x).natAbs = 1) :
    ∃ y, prod y x = one ∧ (normForm y).natAbs = 1 := by
  suffices ∃ y, prod y x = one by
    obtain ⟨y,hy⟩ := this
    have h := congrArg (fun u => (normForm u).natAbs) hy
    exact ⟨y,hy,by simpa [norm_prod,Int.natAbs_mul,hx] using h⟩
  rcases Int.natAbs_eq_iff.mp hx with h|h
  · exact ⟨inverseNumerator x, by rw [inv_num,h]; rfl⟩
  · refine ⟨prod (-one) (inverseNumerator x), ?_⟩
    rw [prod_assoc,inv_num,h]
    decide

def Hit (z : Triple) : Prop := ∃ x y : Triple, good x ∧ good y ∧ x+y=z

lemma resp_rotate {z : Triple} (h : Hit z) : Hit (rotate z) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  exact ⟨rotate x,rotate y,by simpa [good] using hx,by simpa [good] using hy,
    (rotate_add x y).symm⟩

lemma prod_good {u x : Triple} (hu : (normForm u).natAbs = 1)
    (hx : good x) : good (prod u x) := by
  simpa [good,norm_prod,Int.natAbs_mul,hu] using hx

theorem hit_of_edge {u x y z : Triple} (hu : (normForm u).natAbs = 1)
    (hx : good x) (hy : good y) (hd : x-y=prod u z) : Hit z := by
  obtain ⟨v,hv,hn⟩ := inverse_exists hu
  refine ⟨prod v x, -(prod v y), prod_good hn hx,
    (good_neg _).mpr (prod_good hn hy), ?_⟩
  rw [← sub_eq_add_neg, ← prod_sub, hd, ← prod_assoc, hv, one_prod]

theorem hit_zero : Hit 0 := by
  let x : Triple := (-1,1,0)
  have h : good x := by unfold x good; decide +kernel
  exact ⟨x,-x,h,(good_neg _).mpr h,add_neg_cancel x⟩

theorem frozen_iff : (by
  classical
  exact
    let nm81 : ℤ → ℤ → ℤ → ℤ := fun a b c =>
      a ^ 3 + 6 * a ^ 2 * c - 3 * a * b ^ 2 - 3 * a * b * c + 9 * a * c ^ 2 +
      b ^ 3 - 3 * b * c ^ 2 + c ^ 3
    ∀ u v w : ℤ,
      ∃ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ,
        (nm81 a₁ b₁ c₁).natAbs.Prime ∧ (nm81 a₂ b₂ c₂).natAbs.Prime ∧
        a₁ + a₂ = u ∧ b₁ + b₂ = v ∧ c₁ + c₂ = w) ↔ ∀ z : Triple, Hit z := by
  constructor
  · rintro h ⟨a,b,c⟩
    obtain ⟨d,e,f,g,j,k,h₁,h₂,h₃,h₄,h₅⟩ := h a b c
    exact ⟨(d,e,f),(g,j,k),h₁,h₂,Prod.ext h₃ (Prod.ext h₄ h₅)⟩
  · intro h
    dsimp only
    intro a b c
    obtain ⟨⟨d,e,f⟩,⟨g,j,k⟩,h₁,h₂,h₃⟩ := h (a,b,c)
    exact ⟨d,e,f,g,j,k,h₁,h₂, congrArg Prod.fst h₃,congrArg (fun x => x.2.1) h₃,
      congrArg (fun x => x.2.2) h₃⟩

end Cubic81

end

section

/-!
# Elementary real embeddings

The verified parity lemma for the two cubics gives a descent at 2.
With this descent the determinant formula gives separation in the real
embeddings without a choice of integral basis or regulator.
-/

namespace Cubic81
open Finset
noncomputable section

theorem norm_vanish (a b c : ℤ) (h : normForm (a,b,c) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have he : Even a ∧ Even b ∧ Even c := by
    by_contra hn
    have ho : Odd (normForm (a,b,c)) :=
      (Conjectures.Goldbach.AntoCubicFeightInertEightyoneAndOnesixnineNorm.1 a b c).mp hn
    simp [h] at ho
  by_cases hz : a = 0 ∧ b = 0 ∧ c = 0
  · exact hz
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ := he
  have heq : normForm (x+x,y+y,z+z) = 8*normForm (x,y,z) := by
    simp only [normForm]
    ring
  have h' : normForm (x,y,z) = 0 := by rw [heq] at h; omega
  obtain ⟨hx,hy,hz'⟩ := norm_vanish x y z h'
  simp [hx,hy,hz']
termination_by a.natAbs+b.natAbs+c.natAbs
decreasing_by omega

theorem norm_ne {x : Triple} (hx : x ≠ 0) : normForm x ≠ 0 := by
  rcases x with ⟨a,b,c⟩
  intro h
  obtain ⟨rfl,rfl,rfl⟩ := norm_vanish a b c h
  exact hx rfl

theorem norm_identity (x : Triple) :
    prod x (prod (rotate x) (rotate (rotate x))) = (normForm x,0,0) := by
  rcases x with ⟨a,b,c⟩
  ext <;> simp only [prod,rotate,normForm] <;> ring

theorem exists_root : ∃ t : ℝ, 1 < t ∧ t < 2 ∧ t^3 = 3*t+1 := by
  let g := fun t : ℝ => t^3 - (3*t+1)
  have h : Continuous g := by unfold g; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    h.continuousOn (show (0:ℝ) ∈ Set.Icc (g 1) (g 2) by norm_num [g])
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_,sub_eq_zero.mp he⟩
  · rintro rfl
    norm_num [g] at he
  · rintro rfl
    norm_num [g] at he

def ev (t : ℝ) : Triple →+ ℝ where
  toFun x := x.1 + x.2.1*t + x.2.2*t^2
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring

lemma ev_mul {t : ℝ} (h : t^3 = 3*t+1) (x y : Triple) :
    ev t (prod x y) = ev t x * ev t y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  change (((a*d+b*f+c*e:ℤ):ℝ) + ((a*e+b*d+3*b*f+3*c*e+c*f:ℤ):ℝ)*t +
    ((a*f+b*e+c*d+3*c*f:ℤ):ℝ)*t^2) =
    ((a:ℝ)+b*t+c*t^2)*((d:ℝ)+e*t+f*t^2)
  push_cast
  linear_combination -((c:ℝ)*f*t+b*f+c*e) * h

def rotation : Triple →+ Triple where
  toFun := rotate
  map_zero' := by decide
  map_add' := rotate_add

lemma rotate_prod (x y : Triple) : rotate (prod x y) = prod (rotate x) (rotate y) := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  ext <;> simp only [rotate,prod] <;> ring

def realPlaces (t : ℝ) : Fin 3 → (Triple →+ ℝ) :=
  ![ev t, (ev t).comp rotation, (ev t).comp (rotation.comp rotation)]

theorem places_mul {t : ℝ} (h : t^3 = 3*t+1) (i : Fin 3) (x y : Triple) :
    realPlaces t i (prod x y) = realPlaces t i x * realPlaces t i y := by
  fin_cases i
  · exact ev_mul h _ _
  · change ev t (rotate (prod x y)) = ev t (rotate x) * ev t (rotate y)
    rw [rotate_prod, ev_mul h]
  · change ev t (rotate (rotate (prod x y))) =
      ev t (rotate (rotate x)) * ev t (rotate (rotate y))
    rw [rotate_prod,rotate_prod,ev_mul h]

theorem places_prod {t : ℝ} (h : t^3 = 3*t+1) (x : Triple) :
    ∏ i : Fin 3, realPlaces t i x = (normForm x : ℝ) := by
  rw [Fin.prod_univ_three, mul_assoc]
  change ev t x * (ev t (rotate x) * ev t (rotate (rotate x))) = _
  rw [← ev_mul h, ← ev_mul h, norm_identity]
  simp [ev]

theorem places_separate {t : ℝ} (h : t^3 = 3*t+1) {x y : Triple} (hne : x ≠ y) :
    1 ≤ ∏ i : Fin 3, |realPlaces t i x - realPlaces t i y| := by
  simp only [← map_sub, ← Finset.abs_prod,places_prod h]
  exact_mod_cast Int.one_le_abs (norm_ne (sub_ne_zero.mpr hne))

theorem places_unit {t : ℝ} (h : t^3 = 3*t+1) {x : Triple}
    (hx : (normForm x).natAbs = 1) : ∏ i : Fin 3, |realPlaces t i x| = 1 := by
  rw [← Finset.abs_prod,places_prod h]
  rcases Int.natAbs_eq_iff.mp hx with h'|h' <;> simp [h']

end
end Cubic81

end

section

/-!
# The cubic field of discriminant 81

We use the index test for the integral basis, as in
AgfHighdegShanksSevenMitsuiTpTernaryTheorem.Field by ntzhouhao-code
(0604f04eac7df65ecae2b0e2aa01dd44720372df, Apache 2.0).
Here the multiplication matrix gives the integral trace pairing directly.
Its determinant also rules out complex places by the sign formula.
-/

open Polynomial NumberField Module
open scoped Classical

noncomputable section

namespace Cubic81.Field

def f : ℤ[X] := X^3 - (C 3 * X + 1)
def fq : ℚ[X] := f.map (algebraMap ℤ ℚ)

lemma f_monic : f.Monic := by
  apply (monic_X_pow 3).sub_of_left
  compute_degree!

lemma degree_f : f.natDegree = 3 := by
  unfold f
  compute_degree!

lemma fq_monic : fq.Monic := f_monic.map _

lemma degree_fq : fq.natDegree = 3 := by rw [fq, f_monic.natDegree_map, degree_f]

lemma irreducible_f : Irreducible f := by
  let φ := Int.castRingHom (ZMod 2)
  have hm := f_monic.map φ
  have hd : (f.map φ).natDegree = 3 := by rw [f_monic.natDegree_map, degree_f]
  apply f_monic.irreducible_of_irreducible_map φ
  refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) (by omega)).mpr ?_
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  have he := (Polynomial.mem_roots hm.ne_zero).mp ha
  simp only [IsRoot, f, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
    eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one] at he
  fin_cases a <;> revert he <;> decide

instance : Fact (Irreducible fq) :=
  ⟨(f_monic.irreducible_iff_irreducible_map_fraction_map).mp irreducible_f⟩

abbrev K := AdjoinRoot fq
abbrev O := 𝓞 K
def t : K := AdjoinRoot.root fq

theorem rank : finrank ℚ K = 3 := by
  rw [(AdjoinRoot.powerBasis fq_monic.ne_zero).finrank,AdjoinRoot.powerBasis_dim,degree_fq]

theorem cube : t^3 = 3*t+1 := by
  have h : aeval t fq = 0 := by rw [aeval_def]; exact AdjoinRoot.eval₂_root _
  simp only [fq, f, Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,
    map_pow,map_add,map_mul,map_sub,aeval_X,aeval_C,map_one] at h
  simp only [map_ofNat] at h
  exact sub_eq_zero.mp h

def root : O := ⟨t, f, f_monic, by
  simp [f, cube]⟩

theorem root_cube : root^3 = 3*root+1 := by
  apply FaithfulSMul.algebraMap_injective O K
  simp only [map_pow,map_add,map_mul,map_ofNat,map_one]
  exact cube

def basisQ : Basis (Fin 3) ℚ K :=
  (AdjoinRoot.powerBasis fq_monic.ne_zero).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis_dim,degree_fq]))

lemma basisQ_apply (i : Fin 3) : basisQ i = t^(i:ℕ) := by
  rw [basisQ, Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  rfl

def compMatrix : Matrix (Fin 3) (Fin 3) ℚ := !![0,0,1; 1,0,3; 0,1,0]

lemma mul_matrix : Algebra.leftMulMatrix basisQ t = compMatrix := by
  have h0 : t * basisQ 0 = basisQ 1 := by simp [basisQ_apply]
  have h1 : t * basisQ 1 = basisQ 2 := by simp [basisQ_apply,pow_two]
  have h2 : t * basisQ 2 = basisQ 0 + (3:ℚ) • basisQ 1 := by
    simp [basisQ_apply,Algebra.smul_def]
    linear_combination cube
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases i <;> fin_cases j <;>
    simp [h0,h1,h2,compMatrix,Basis.repr_self]

def powers (i : Fin 3) : O := root^(i:ℕ)

lemma tr_pow (i j : Fin 3) :
    (Algebra.trace ℤ O (powers i * powers j) : ℚ) =
      (compMatrix^((i:ℕ)+(j:ℕ))).trace := by
  rw [Algebra.coe_trace_int, Algebra.trace_eq_matrix_trace basisQ]
  change (Algebra.leftMulMatrix basisQ
    (algebraMap O K (root^(i:ℕ) * root^(j:ℕ)))).trace = _
  rw [← pow_add, map_pow, map_pow]
  change ((Algebra.leftMulMatrix basisQ t)^_).trace = _
  rw [mul_matrix]

lemma tr_pair :
    Algebra.traceMatrix ℤ powers = !![3,0,6; 0,6,3; 6,3,18] := by
  ext i j
  rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply]
  apply Int.cast_injective (α:=ℚ)
  rw [tr_pow]
  fin_cases i <;> fin_cases j <;> norm_num [compMatrix, Matrix.trace,
    Matrix.diag_apply, Fin.sum_univ_three, Matrix.mul_apply, Matrix.one_apply, pow_succ]

lemma discr_power : Algebra.discr ℤ powers = 81 := by
  rw [Algebra.discr,tr_pair,Matrix.det_fin_three]
  norm_num

def basisZ : Basis (Fin 3) ℤ O :=
  (RingOfIntegers.basis K).reindex
    (Fintype.equivFinOfCardEq (by rw [← finrank_eq_card_basis (RingOfIntegers.basis K),
      RingOfIntegers.rank,rank]))

lemma index_formula : (81:ℤ) = (basisZ.toMatrix powers).det ^ 2 * NumberField.discr K := by
  rw [← NumberField.discr_eq_discr K basisZ, ← Algebra.discr_of_matrix_vecMul,
      Basis.toMatrix_map_vecMul,discr_power]

instance real_field : IsTotallyReal K := by
  apply NumberField.nrComplexPlaces_eq_zero_iff.mp
  have hc := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hs := NumberField.sign_discr K
  have hd : 0 < NumberField.discr K := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (basisZ.toMatrix powers).det) h
    rw [← index_formula] at hn
    norm_num at hn
  rw [rank] at hc
  by_contra hn
  rw [show InfinitePlace.nrComplexPlaces K = 1 by omega] at hs
  norm_num [Int.sign_eq_one_of_pos hd] at hs

lemma index_one : (basisZ.toMatrix powers).det ^ 2 = 1 := by
  let n := (basisZ.toMatrix powers).det
  have hm := NumberField.abs_discr_ge' K
  rw [rank, IsTotallyReal.nrComplexPlaces_eq_zero] at hm
  have hb : (20 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by norm_num at hm ⊢; linarith
  have hl : (20 : ℤ) ≤ |NumberField.discr K| := by exact_mod_cast hb
  have he : (81:ℤ) = n ^ 2 * |NumberField.discr K| := by
    simpa [n,abs_mul,abs_sq] using congrArg abs index_formula
  have hs : n^2 ≤ 4 := by nlinarith
  have h₁ : -2 ≤ n := by nlinarith
  have h₂ : n ≤ 2 := by nlinarith
  change n^2=1
  interval_cases n <;> norm_num at * <;> omega

theorem discr : NumberField.discr K = 81 := by
  simpa [index_one] using index_formula.symm

def integral : Basis (Fin 3) ℤ O :=
  basisZ.map ((basisZ.toMatrix powers).toLinearEquiv basisZ
    (Int.isUnit_iff.mpr (sq_eq_one_iff.mp index_one)))

lemma integral_apply (i : Fin 3) : integral i = root^(i:ℕ) := by
  rw [integral,Basis.map_apply, Matrix.toLinearEquiv_apply,Matrix.toLin_self]
  exact basisZ.sum_repr _

def ofTriple : Triple →+ O where
  toFun v := v.1 + v.2.1 * root + v.2.2 * root^2
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring

lemma ofTriple_def (a b c : ℤ) :
    ofTriple (a,b,c) = (a:O) + b * root + c * root^2 := rfl

lemma ofTriple_mul (x y : Triple) : ofTriple (prod x y) = ofTriple x * ofTriple y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  simp only [prod,ofTriple_def]
  push_cast
  linear_combination -((c:O)*f*root+b*f+c*e)*root_cube

lemma ofTriple_one : ofTriple one = 1 := by simp [one,ofTriple_def]

set_option maxHeartbeats 800000 in
lemma norm_eq (v : Triple) : Algebra.norm ℤ (ofTriple v) = normForm v := by
  rcases v with ⟨a,b,c⟩
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int,Algebra.norm_eq_matrix_det basisQ]
  change (Algebra.leftMulMatrix basisQ (algebraMap O K (ofTriple (a,b,c)))).det = _
  simp only [ofTriple_def,map_add,map_pow,map_mul,map_intCast]
  rw [show algebraMap O K root = t from rfl, mul_matrix, Matrix.det_fin_three]
  simp [Matrix.mul_apply,Matrix.intCast_apply, pow_two, compMatrix,normForm]
  ring

lemma ofTriple_inj : Function.Injective ofTriple := by
  intro x y h
  by_contra hne
  apply norm_ne (sub_ne_zero.mpr hne)
  rw [← norm_eq,map_sub,h,sub_self,Algebra.norm_zero]

lemma ofTriple_onto : Function.Surjective ofTriple := by
  intro x
  let c := integral.repr x
  refine ⟨(c 0,c 1,c 2),?_⟩
  have hx := integral.sum_repr x
  rw [Fin.sum_univ_three] at hx
  simpa [c,ofTriple_def,integral_apply,zsmul_eq_mul] using hx

def coords : Triple ≃+ O :=
  AddEquiv.ofBijective ofTriple ⟨ofTriple_inj, ofTriple_onto⟩

lemma absNorm_ne_two (I : Ideal O) (hI : I.IsPrime) : I.absNorm ≠ 2 := by
  intro h
  let R := O ⧸ I
  let _ : I.IsPrime := hI
  have hc : Nat.card R = 2 := (Ideal.absNorm_eq_natCard I).symm.trans h
  obtain ⟨x,y,hxy,he⟩ := Nat.card_eq_two_iff.mp hc
  have hall (z : R) : z=x ∨ z=y := by
    have hmem : z ∈ ({x,y} : Set R) := by rw [he]; exact Set.mem_univ _
    simpa using hmem
  have hal (z : R) : z=0 ∨ z=1 := by
    have h0 := hall 0
    have h1 := hall 1
    have hz := hall z
    have hn : (0:R) ≠ 1 := zero_ne_one
    grind
  have h2 : (1:R)+1=0 := (hal (1+1)).resolve_right (by simp)
  have h3 : (3:R)=1 := by rw [show (3:R)=1+1+1 by ring,h2,zero_add]
  have ht := congrArg (Ideal.Quotient.mk I) root_cube
  simp only [map_pow,map_add,map_mul,map_ofNat,map_one] at ht
  rw [h3,one_mul] at ht
  rcases hal (Ideal.Quotient.mk I root) with h|h <;> rw [h] at ht <;> simp [h2] at ht

instance principal_ring : IsPrincipalIdealRing O := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hp hle
  rw [rank, IsTotallyReal.nrComplexPlaces_eq_zero, discr] at hle
  have hb : ((I : Ideal O).absNorm:ℝ) < 3 := by
    apply hle.trans_lt
    norm_num [Nat.factorial,show Real.sqrt 81=9 by norm_num]
  have hm : (I : Ideal O).absNorm < 3 := by exact_mod_cast hb
  let _ : (I : Ideal O).IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero I)
  obtain ⟨q,n,hn,_,hq,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow (I : Ideal O)
  have hgt : 1 < (I : Ideal O).absNorm := he.symm ▸ one_lt_pow₀ hq.one_lt hn.ne'
  exact ((absNorm_ne_two _ hp) (by omega)).elim

theorem class_one : classNumber K = 1 := NumberField.classNumber_eq_one_iff.mpr principal_ring

end Cubic81.Field

end
end

section

open NumberField Finset CMGold Filter
open scoped Classical nonZeroDivisors
noncomputable section

namespace Cubic81.Supply
open Cubic81.Field

abbrev nval (v : Triple) := (normForm v).natAbs
def mass (v : Triple) : ℝ := nval v

lemma nrm_eq (v : Triple) : nrm (ofTriple v) = nval v := by rw [nrm,norm_eq]

lemma height_iff {v : Triple} {R : ℝ} :
    ‖v‖ ≤ R ↔ |(v.1:ℝ)| ≤ R ∧ |(v.2.1:ℝ)| ≤ R ∧ |(v.2.2:ℝ)| ≤ R := by
  simp [Prod.norm_def,Int.norm_eq_abs]

def side (R : ℝ) : Finset ℤ := Icc (-⌊R⌋) ⌊R⌋
def box3 (R : ℝ) : Finset Triple := side R ×ˢ side R ×ˢ side R

lemma side_mem {z : ℤ} {R : ℝ} : z ∈ side R ↔ |(z:ℝ)| ≤ R := by
  rw [side,mem_Icc,abs_le,neg_le,neg_le (a:=R),← Int.cast_neg,Int.le_floor,Int.le_floor]

lemma box_mem {v : Triple} {R : ℝ} : v ∈ box3 R ↔ ‖v‖ ≤ R := by
  simp only [box3, mem_product, side_mem, height_iff]

lemma side_card {R : ℝ} (hR : 0 ≤ R) : ((side R).card:ℝ) = 2*⌊R⌋+1 := by
  have h := Int.floor_nonneg.mpr hR
  rw [side, ← Int.cast_natCast, Int.card_Icc_of_le _ _ (by omega)]
  push_cast
  ring

lemma box_card {R : ℝ} (hR : 0 ≤ R) : ((box3 R).card:ℝ) = (2*⌊R⌋+1)^3 := by
  simp only [box3,card_product,Nat.cast_mul,side_card hR]
  ring

lemma emb_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Triple, ‖emb (ofTriple v)‖ ≤ C * ‖v‖ := by
  let A := ht (1:O) + ht root + ht (root^2)
  have hA : 0 ≤ A := add_nonneg (add_nonneg (ht_nonneg _) (ht_nonneg _)) (ht_nonneg _)
  refine ⟨1+geoConst K*A, le_add_of_nonneg_right (mul_nonneg (geoConst_pos _).le hA),?_⟩
  rintro ⟨a,b,c⟩
  let v : Triple := (a,b,c)
  have hh := (@height_iff v ‖v‖).mp le_rfl
  have he : ofTriple v = a • (1:O) + b • root + c • root^2 := by
    simp [v,ofTriple_def,zsmul_eq_mul]
  refine (norm_emb_le (ofTriple v)).trans ?_
  have hw : ht (ofTriple v) ≤ ‖v‖*A := by
    rw [he]
    refine (ht_add_le _ _).trans ((add_le_add_left (ht_add_le _ _) _).trans ?_)
    rw [ht_zsmul,ht_zsmul,ht_zsmul]
    unfold A
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hh.1 (ht_nonneg _))
      (mul_le_mul_of_nonneg_right hh.2.1 (ht_nonneg _)))
      (mul_le_mul_of_nonneg_right hh.2.2 (ht_nonneg _))
  refine (mul_le_mul_of_nonneg_left hw (geoConst_pos K).le).trans ?_
  nlinarith only [norm_nonneg v]

lemma emb_lower : ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Triple, ‖v‖ ≤ C * ‖emb (ofTriple v)‖ := by
  let b := RingOfIntegers.basis K
  let A := ∑ i, ‖coords.symm (b i)‖
  have hA : 0 ≤ A := sum_nonneg (fun i _ => norm_nonneg _)
  refine ⟨1+geoConst K*A, le_add_of_nonneg_right (mul_nonneg (geoConst_pos _).le hA),?_⟩
  intro v
  have h : v = ∑ i, coord (ofTriple v) i • coords.symm (b i) := by
    have he := congrArg coords.symm (sum_coord_basis (ofTriple v))
    rw [map_sum] at he
    simp only [map_zsmul,show ofTriple v = coords v from rfl,AddEquiv.symm_apply_apply] at he
    exact he.symm
  calc
    ‖v‖ ≤ ∑ i, ‖coord (ofTriple v) i • coords.symm (b i)‖ := by
      exact (congrArg norm h).le.trans (norm_sum_le _ _)
    _ ≤ ∑ i, geoConst K * ‖emb (ofTriple v)‖ * ‖coords.symm (b i)‖ := by
      apply sum_le_sum
      intro i _
      apply (norm_zsmul_le _ _).trans
      rw [Int.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((abs_coord_le_ht _ _).trans (ht_le_norm_emb _))
        (norm_nonneg _)
    _ ≤ (1+geoConst K*A) * ‖emb (ofTriple v)‖ := by
      rw [← Finset.mul_sum]
      unfold A
      nlinarith only [norm_nonneg (emb (ofTriple v))]

theorem coordinates_bound : ∃ C : ℝ, 1 ≤ C ∧
    (∀ v : Triple, ‖emb (ofTriple v)‖ ≤ C * ‖v‖) ∧
    (∀ v : Triple, ‖v‖ ≤ C * ‖emb (ofTriple v)‖) ∧
    (∀ v : Triple, mass v ≤ (C * ‖v‖)^3) := by
  obtain ⟨a,ha,hx⟩ := emb_upper
  obtain ⟨b,_,hy⟩ := emb_lower
  have hu (v : Triple) : ‖emb (ofTriple v)‖ ≤ max a b*‖v‖ :=
    (hx v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨max a b,ha.trans (le_max_left ..),hu,
    fun v => (hy v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)),?_⟩
  intro v
  have hn := nrm_le_norm_emb (ofTriple v)
  rw [nrm_eq,deg_eq,rank] at hn
  exact hn.trans (pow_le_pow_left₀ (norm_nonneg _) (hu v) _)


/-- The affine coordinate interval containing the first coordinates in one strip. -/
private lemma strip_count {g : Triple →+ ℝ}
    (hg : ∀ a : ℤ, g (a,0,0) = (a:ℝ)) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    (((box3 R).filter fun x => |g x| ≤ L).card : ℝ) ≤ (2*R+1)^2 * (2*L+1) := by
  let S := (box3 R).filter fun x => |g x| ≤ L
  let F := fun p : ℤ × ℤ => S.filter (fun x => x.2 = p)
  have hcount (p : ℤ × ℤ) : ((F p).card:ℝ) ≤ 2*L+1 := by
    let r := g (0,p)
    let I : Finset ℤ := Icc ⌈-L-r⌉ ⌊L-r⌋
    have hc : (F p).card ≤ I.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro x hx
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
        have hb := abs_le.mp (mem_filter.mp h₁).2
        have he : g x = x.1+r := by
          rw [← hg,show r=g (0,p) from rfl,← map_add,←h₂]
          change g x = g ((x.1,(0:ℤ × ℤ)) + (0,x.2))
          simp
        rw [he] at hb
        unfold I
        rw [mem_coe, mem_Icc, Int.ceil_le,Int.le_floor]
        constructor <;> linarith
      · intro a ha b hb hab
        exact Prod.ext hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    refine (Nat.cast_le.mpr hc).trans ?_
    unfold I
    rw [Int.card_Icc,← Int.cast_natCast]
    rcases le_total (0:ℤ) (⌊L-r⌋+1-⌈-L-r⌉) with h|h
    · rw [Int.toNat_of_nonneg h]
      push_cast
      linarith [Int.floor_le (L-r),Int.le_ceil (-L-r)]
    rw [Int.toNat_of_nonpos h]
    positivity
  let P := side R ×ˢ side R
  have he : ∑ p ∈ P, (F p).card = S.card := by
    symm
    apply card_eq_sum_card_fiberwise (s:=S) (f:=Prod.snd) (t:=P)
    intro x hx
    exact (mem_product.mp (mem_filter.mp hx).1).2
  change (S.card:ℝ) ≤ _
  rw [←he, Nat.cast_sum]
  refine (sum_le_sum (fun p _ => hcount p)).trans ?_
  unfold P
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,side_card hR,←pow_two]
  have hf : (0:ℝ) ≤ ⌊R⌋ := by exact_mod_cast Int.floor_nonneg.mpr hR
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith only [Int.floor_le R]) 2) (by positivity)

def low (R X : ℝ) : Finset Triple := (box3 R).filter fun x => mass x ≤ X

theorem low_card {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    ((low R (L^3)).card:ℝ) ≤ 3 * ((2*R+1)^2 * (2*L+1)) := by
  obtain ⟨t,_,_,ht⟩ := exists_root
  let A := fun i : Fin 3 => (box3 R).filter fun x => |realPlaces t i x| ≤ L
  have hs : low R (L^3) ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    have he : ∏ i, |realPlaces t i x| = mass x := by
      rw [←Finset.abs_prod,places_prod ht,mass,nval,Nat.cast_natAbs,Int.cast_abs]
    have hn : ∃ i, |realPlaces t i x| ≤ L := by
      by_contra! h
      have hh : L^3 < ∏ i, |realPlaces t i x| := by
        rw [Fin.prod_univ_three,pow_succ,pow_two]
        exact mul_lt_mul'' (mul_lt_mul'' (h 0) (h 1) hL hL) (h 2) (mul_nonneg hL hL) hL
      exact (he ▸ hh).not_ge h₂
    obtain ⟨i,hi⟩ := hn
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨h₁,hi⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have ha (i : Fin 3) : ((A i).card:ℝ) ≤ (2*R+1)^2 * (2*L+1) := by
    apply strip_count _ hR hL
    intro a
    fin_cases i <;> simp [realPlaces,ev,rotation,rotate]
  simpa using (sum_le_sum (s:=univ) (fun i _ => ha i))

def modulus (m : ℕ) := Ideal.span {(m:O)}
def phiK (m : ℕ) := Nat.card (O ⧸ modulus m)ˣ

def congruent (m : ℕ) (x a : Triple) :=
  (m:ℤ) ∣ x.1-a.1 ∧ (m:ℤ) ∣ x.2.1-a.2.1 ∧ (m:ℤ) ∣ x.2.2-a.2.2

theorem modulus_ne {m : ℕ} (hm : 0 < m) : modulus m ≠ 0 :=
  spanI_eq_zero.not.mpr (Nat.cast_ne_zero.mpr hm.ne')

lemma mod_eq (m : ℕ) (x a : Triple) :
    Ideal.Quotient.mk (modulus m) (ofTriple x) =
      Ideal.Quotient.mk (modulus m) (ofTriple a) ↔ congruent m x a := by
  rw [Ideal.Quotient.eq,modulus,Ideal.mem_span_singleton,← map_sub]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨⟨b,c,d⟩,rfl⟩ := ofTriple_onto y
    rw [← nsmul_eq_mul,← map_nsmul] at hy
    have h := ofTriple_inj hy
    refine ⟨⟨b,?_⟩,⟨c,?_⟩,⟨d,?_⟩⟩
    · simpa [nsmul_eq_mul] using congrArg Prod.fst h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.2.1) h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.2.2) h
  · rintro ⟨⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩
    refine ⟨ofTriple (b,c,d),?_⟩
    rw [← nsmul_eq_mul,← map_nsmul]
    apply congrArg ofTriple
    ext <;> simp [hb,hc,hd]

lemma isUnit_residue {m : ℕ} {a : Triple} (hc : Nat.Coprime (nval a) m) :
    IsUnit (Ideal.Quotient.mk (modulus m) (ofTriple a)) := by
  have hd : ofTriple a ∣ ((normForm a:ℤ):O) := by
    refine ⟨ofTriple (inverseNumerator a),?_⟩
    rw [mul_comm,← ofTriple_mul,inv_num]
    simp [ofTriple_def]
  have h : IsCoprime (normForm a) (m:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [nval] using hc
  have h' : IsCoprime (ofTriple a) (m:O) :=
    IsCoprime.of_isCoprime_of_dvd_left (by simpa using h.intCast (R:=O)) hd
  have h'' := h'.map (Ideal.Quotient.mk (modulus m))
  rw [show Ideal.Quotient.mk (modulus m) (m:O) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))] at h''
  exact isCoprime_zero_right.mp h''

def countSet (m : ℕ) (a : Triple) (R : ℝ) :=
  (box3 R).filter (fun v => good v ∧ congruent m v a)

end Cubic81.Supply

end
end

section

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace Cubic81.Supply
open Cubic81.Field

def direction (v : Triple) := normDir (emb (ofTriple v))
def principal (v : Triple) : Ideal O := spanI (ofTriple v)
def associate (I : Ideal O) (u : Oˣ) := coords.symm (gen I * (u:O))

lemma principal_abs (v : Triple) : (principal v).absNorm = nval v := by
  rw [principal,absNorm_spanI,nrm_eq]

lemma of_associate (I : Ideal O) (u : Oˣ) :
    ofTriple (associate I u) = gen I * (u:O) := coords.apply_symm_apply _

lemma principal_assoc (I : Ideal O) (u : Oˣ) : principal (associate I u) = I := by
  rw [principal,spanI_eq_iff_exists_unit]
  exact ⟨u,of_associate I u⟩

lemma assoc_inj (I : Ideal O) (h : I ≠ 0) : Function.Injective (associate I) := by
  intro u v huv
  have hh := congrArg ofTriple huv
  rw [of_associate,of_associate] at hh
  exact Units.ext (mul_left_cancel₀ (gen_ne_zero h) hh)

lemma direction_assoc {I : Ideal O} (hi : I ≠ 0) (u : Oˣ) :
    direction (associate I u) = emb (u:O) * normDir (emb (gen I)) := by
  rw [direction,of_associate,mul_comm,emb_mul,normDir_unit (emb_ne_zero (gen_ne_zero hi))]

/-- Pass from ideal generators and units to a bounded sum of points in the integral basis. -/
lemma sum_associates (S : Finset Triple) (A : Finset (Ideal O)) (f : Triple → ℂ)
    (hn : ∀ I ∈ A, I ≠ 0)
    (hs : ∀ v : Triple, principal v ∈ A → f v ≠ 0 → v ∈ S) :
    (∑ I ∈ A, ∑ᶠ u : Oˣ, f (associate I u)) = ∑ v ∈ S with principal v ∈ A, f v := by
  rw [← sum_fiberwise_of_maps_to (s:=S.filter (fun v => principal v ∈ A))
    (g:=principal) (t:=A) (fun _ h => (mem_filter.mp h).2)]
  refine sum_congr rfl (fun I hi => ?_)
  let B := (S.filter (fun v => principal v ∈ A)).filter (fun v => principal v = I)
  have hin := (assoc_inj I (hn I hi)).injOn (s:=associate I ⁻¹' (B:Set Triple))
  rw [finsum_eq_sum_of_support_subset _ (s:=B.preimage (associate I) hin) ?_]
  · apply Finset.sum_preimage
    intro v hv hbad
    have he := (mem_filter.mp hv).2
    obtain ⟨u,hu⟩ := spanI_eq_iff_exists_unit.mp he
    exact (hbad ⟨u,ofTriple_inj ((of_associate _ _).trans hu.symm)⟩).elim
  · intro u hu
    rw [mem_coe,mem_preimage]
    have he : principal (associate I u) ∈ A := by rwa [principal_assoc]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs _ he hu,he⟩,principal_assoc _ _⟩

lemma principal_window {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (v : Triple) :
    principal v ∈ classWindow 1 X Y ↔ X < mass v ∧ mass v ≤ Y := by
  rw [mem_classWindow hx hy, principal_abs]
  refine and_iff_right ?_
  rw [map_one,inv_one]
  by_cases h : principal v = 0
  · simp [idealClass,h]
  rw [idealClass_eq h,ClassGroup.mk0_eq_one_iff]
  exact inferInstance

lemma generated : HasGenerators (1 : (Ideal O)⁰) gen := by
  intro I _ _
  change I * 1 = spanI (gen I)
  rw [mul_one,spanI_gen]

def weightConstant (m : ℕ) := (dedekindZeta_residue K)⁻¹ / (phiK m:ℝ)

lemma quot_finite {m : ℕ} (hm : 0 < m) : Finite (O ⧸ modulus m) :=
  (Ideal.finiteQuotientOfFreeOfNeBot (modulus m) (modulus_ne hm))

lemma weightConstant_pos {m : ℕ} (hm : 0 < m) : 0 < weightConstant m := by
  have := quot_finite hm
  have hp : 0 < phiK m := Nat.card_pos
  exact div_pos (inv_pos.mpr (dedekindZeta_residue_pos K)) (by positivity)

def window (R X Y : ℝ) : Finset Triple := (box3 R).filter fun v => X < mass v ∧ mass v ≤ Y
def primeWindow (m : ℕ) (a : Triple) (R X Y : ℝ) :=
  (window R X Y).filter fun v => good v ∧ congruent m v a

lemma window_mem {v : Triple} {R X Y : ℝ} :
    v ∈ window R X Y ↔ ‖v‖ ≤ R ∧ X < mass v ∧ mass v ≤ Y := by
  rw [window,mem_filter,box_mem]

lemma primeWindow_mem {m : ℕ} {a v : Triple} {R X Y : ℝ} :
    v ∈ primeWindow m a R X Y ↔ (‖v‖ ≤ R ∧ X < mass v ∧ mass v ≤ Y) ∧
      good v ∧ congruent m v a := by
  rw [primeWindow,mem_filter,window_mem]

lemma window_nonzero {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (I : Ideal O) (hi : I ∈ classWindow 1 X Y) : I ≠ 0 := by
  intro h
  have h' := (mem_classWindow hx hy |>.mp hi).2.1
  simp [h,hx.not_gt] at h'

def archCast (F : Arch K → ℝ) := fun x => (F x:ℂ)

lemma estimate_rewrite {m : ℕ} {a : Triple} {R X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    {u : (O ⧸ modulus m)ˣ}
    (hu : u.val = Ideal.Quotient.mk (modulus m) (ofTriple a))
    {F : Arch K → ℝ} (hs : ∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 → ‖v‖ ≤ R) :
    (∑ I ∈ classWindow 1 X Y with I.absNorm.Prime, orbitResidue u (archCast F) (gen I)) -
      primeFactor (modulus m) * ∑ I ∈ classWindow 1 X Y,
        orbitSum (archCast F) (gen I)/(Real.log I.absNorm:ℂ) =
    (((∑ v ∈ primeWindow m a R X Y, F (direction v)) -
      weightConstant m * ∑ v ∈ window R X Y, F (direction v)/Real.log (mass v) : ℝ):ℂ) := by
  let A := classWindow (1 : (Ideal O)⁰) X Y
  let p := fun v => if good v ∧ congruent m v a then (F (direction v):ℂ) else 0
  let q := fun v => ((F (direction v)/Real.log (mass v):ℝ):ℂ)
  have hwin (v : Triple) : principal v ∈ A ↔ X < mass v ∧ mass v ≤ Y :=
    principal_window hx hy v
  have hs' (v : Triple) (hv : principal v ∈ A) (h : F (direction v) ≠ 0) :
      v ∈ box3 R := box_mem.mpr (hs _ ((hwin v).mp hv).1 ((hwin v).mp hv).2 h)
  have hp : (∑ I ∈ A with I.absNorm.Prime, orbitResidue u (archCast F) (gen I)) =
      ∑ I ∈ A, ∑ᶠ j : Oˣ, p (associate I j) := by
    rw [sum_filter]
    refine sum_congr rfl (fun I hi => ?_)
    have hI := window_nonzero hx hy I hi
    by_cases hpr : I.absNorm.Prime
    · rw [ite_eq_left hpr,orbitResidue]
      apply finsum_congr
      intro j
      have hgv : good (associate I j) := by
        change (nval _).Prime
        rwa [← principal_abs,principal_assoc]
      simp only [p,hgv,true_and,←mod_eq,of_associate,hu,direction_assoc hI,archCast]
    · rw [ite_eq_right hpr]
      have hh (j : Oˣ) : ¬ good (associate I j) := by
        change ¬ (nval _).Prime
        rwa [← principal_abs,principal_assoc]
      simp [p,hh]
  have hq : (∑ I ∈ A, orbitSum (archCast F) (gen I)/(Real.log I.absNorm:ℂ)) =
      ∑ I ∈ A, ∑ᶠ j : Oˣ, q (associate I j) := by
    refine sum_congr rfl (fun I hi => ?_)
    have hI := window_nonzero hx hy I hi
    rw [orbitSum,div_eq_mul_inv,finsum_mul]
    apply finsum_congr
    intro j
    simp only [q,mass,←principal_abs,principal_assoc,direction_assoc hI,archCast,
      div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
  have he : ((box3 R).filter fun v => principal v ∈ A) = window R X Y := by
    ext v
    rw [mem_filter,hwin,window,mem_filter]
  rw [hp,hq,sum_associates (box3 R) A p (window_nonzero hx hy) ?_,
    sum_associates (box3 R) A q (window_nonzero hx hy) ?_,he]
  · rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_sum,primeWindow,
      sum_filter]
    simp only [p,q,primeFactor,weightConstant,phiK,Complex.ofReal_div,Complex.ofReal_natCast]
  · intro v hv h
    apply hs' v hv
    intro hz
    simp [q,hz] at h
  · intro v hv h
    apply hs' v hv
    intro hz
    simp [p,hz] at h


def Accurate (m B : ℕ) : Prop :=
  ∀ (a : Triple), Nat.Coprime (nval a) m → ∀ X Y R : ℝ, (B:ℝ) ≤ X → X ≤ Y →
    ∀ F : Arch K → ℝ, ShellWeight (archCast F) ((Real.log B)^4) →
    (∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 → ‖v‖ ≤ R) →
    |(∑ v ∈ primeWindow m a R X Y, F (direction v)) -
      weightConstant m * ∑ v ∈ window R X Y, F (direction v)/Real.log (mass v)| ≤
      Y / (Real.log B)^2

theorem accurate_eventually {m : ℕ} (hm : 0 < m) : ∀ᶠ B in atTop, Accurate m B := by
  have hp := prime_orbit_window K 1 (by norm_num) 2 4 (by norm_num) (by norm_num)
  have ht := (tendsto_pow_atTop (n:=4) (by decide : 4≠0)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hp, ht.eventually_ge_atTop (modulus m).absNorm] with B hb hd
  intro a ha X Y R hx hy F hF hs
  obtain ⟨u,hu⟩ := isUnit_residue ha
  have h := hb X Y (by simpa using hx) hy (modulus m) (modulus_ne hm) (by simpa using hd)
    (J:=1) (show IsCoprime (1:Ideal O) _ from isCoprime_one_left) generated u (archCast F) (by simpa using hF)
  have hx' := (Nat.cast_nonneg B).trans hx
  have hy' := hx'.trans hy
  rw [estimate_rewrite hx' hy' hu hs,Complex.norm_real,Real.norm_eq_abs] at h
  simpa using h

end Cubic81.Supply

end
end

section

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace Cubic81.Supply
open Cubic81.Field

/-!
The direction cutoffs use the distance to the normalized points of an
inner cube. This is a coordinate version of the shell idea in
Maynard2020IncompleteNormFormsAsymptotic4k.GridShell by sudaoer
(f4ef75465d2f098184841c6659f81293635ed421, Apache 2.0).
-/

private lemma smooth_cut {T : ℝ} (hT : 1 ≤ T) (S : Set (Arch K))
    (hs : ∀ y ∈ S, ‖y‖ + 1 ≤ T) :
    ∃ F : Arch K → ℝ, ShellWeight (archCast F) T ∧ (∀ x, F x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x ∈ S, F x = 1) ∧ (∀ x, F x ≠ 0 → ∃ y ∈ S, ‖x-y‖ < 1/T) := by
  have hp := zero_lt_one.trans_le hT
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    refine ⟨fun _ => 0,⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> simp [archCast,hp.le]
    exact fun x y => mul_nonneg hp.le (norm_nonneg _)
  let F := fun z => max (1-T*Metric.infDist z S) 0
  have hn x : F x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_right _ _,max_le (sub_le_self _ (mul_nonneg hp.le Metric.infDist_nonneg)) zero_le_one⟩
  have ha (x) (hx : F x ≠ 0) : ∃ y ∈ S, ‖x-y‖ < 1/T := by
    have hpos := lt_of_le_of_ne (hn x).1 (Ne.symm hx)

    have hh : Metric.infDist x S < 1/T := by
      rw [lt_div_iff₀ hp,mul_comm]
      exact sub_pos.mp ((lt_max_iff.mp hpos).resolve_right (lt_irrefl _))
    simpa [dist_eq_norm] using (Metric.infDist_lt_iff h).mp hh
  refine ⟨F,⟨?_,?_,?_⟩,hn,?_,ha⟩
  · intro x hx
    suffices F x = 0 by simp [archCast,this]
    by_contra he
    obtain ⟨y,hy,hd⟩ := ha x he
    linarith only [hx,hd,div_le_self zero_le_one hT,hs y hy,norm_sub_norm_le x y]
  · intro x
    rw [archCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn x).1]
    exact (hn x).2.trans hT
  · intro x y
    simp only [archCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hd : |Metric.infDist y S - Metric.infDist x S| ≤ ‖x-y‖ := by
      simpa [Real.dist_eq,dist_eq_norm,abs_sub_comm] using
        (Metric.lipschitz_infDist_pt S).dist_le_mul x y
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hd hp.le
  · intro x hx
    simp [F,Metric.infDist_zero_of_mem hx]

private def rad (v : Triple) : ℝ := (mass v)^(1/(3:ℝ))

private lemma rad_nonneg (v : Triple) : 0 ≤ rad v :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma rad_pow (v : Triple) : rad v^3 = mass v := by
  simpa [rad, one_div] using Real.rpow_inv_natCast_pow (x:=mass v)
    (n:=3) (Nat.cast_nonneg _) (by decide)

private lemma reconstruct {v : Triple} (hv : 0 < mass v) :
    rad v • direction v = emb (ofTriple v) := by
  have hh : ofTriple v ≠ 0 := nrm_eq_zero.not.mp (by
    rw [nrm_eq]; exact Nat.ne_of_gt (Nat.cast_pos.mp hv))
  have hr : 0 < rad v := Real.rpow_pos_of_pos hv _
  rw [direction,normDir_emb hh,deg_eq,rank,nrm_eq,Nat.cast_ofNat]
  exact smul_inv_smul₀ hr.ne' _

private lemma norm_reconstruct {v : Triple} (hv : 0 < mass v) :
    rad v * ‖direction v‖ = ‖emb (ofTriple v)‖ := by
  rw [← norm_smul_of_nonneg (rad_nonneg _), reconstruct hv]

private lemma radii_close {δ X Y : ℝ} (hδ : 0 < δ) (hYX : Y ≤ (1+δ)*X)
    {v w : Triple} (hv : mass v ≤ Y) (hw : X < mass w) :
    rad v ≤ (1+δ)*rad w := by
  have hd := le_add_of_nonneg_right (a:=(1:ℝ)) hδ.le
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (mul_nonneg (by positivity) (rad_nonneg _))
  rw [rad_pow,mul_pow,rad_pow]
  refine (hv.trans hYX).trans ?_
  exact (mul_le_mul_of_nonneg_left hw.le (zero_le_one.trans hd)).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide : (3:ℕ) ≠ 0)) (Nat.cast_nonneg _))

private lemma arch_close {δ X Y B C : ℝ} (hδ : 0 < δ) (hX : 0 ≤ X)
    (hYX : Y ≤ (1+δ)*X) (hY : Y ≤ (C*B)^3) (hu : 0 ≤ C*B)
    {v w : Triple} (hv : X < mass v ∧ mass v ≤ Y) (hw : X < mass w ∧ mass w ≤ Y)
    (hs : ‖emb (ofTriple w)‖ ≤ C*B) (hd : ‖direction v - direction w‖ ≤ δ) :
    ‖emb (ofTriple v) - emb (ofTriple w)‖ ≤ 2*δ*(C*B) := by
  have hr : rad v ≤ C*B := le_of_pow_le_pow_left₀ (n:=3) (by decide) hu
    ((rad_pow _).le.trans (hv.2.trans hY))
  have hn : |rad v - rad w| ≤ δ * rad w := by
    have h1 := radii_close hδ hYX hv.2 hw.1
    have h2 := radii_close hδ hYX hw.2 hv.1
    rw [abs_sub_le_iff]
    refine ⟨by linarith,?_⟩
    rcases le_total (rad v) (rad w) with h|h
    · linarith only [h2,mul_le_mul_of_nonneg_left h hδ.le]
    linarith only [h,mul_nonneg hδ.le (rad_nonneg w)]
  have he : emb (ofTriple v) - emb (ofTriple w) =
      rad v • (direction v - direction w) + (rad v-rad w) • direction w := by
    rw [smul_sub,sub_smul,reconstruct (hX.trans_lt hv.1),reconstruct (hX.trans_lt hw.1)]
    abel
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_smul_of_nonneg (rad_nonneg _),norm_smul,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul hr hd (norm_nonneg _) hu)
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))).trans ?_
  rw [mul_assoc δ,norm_reconstruct (hX.trans_lt hw.1)]
  linarith only [mul_le_mul_of_nonneg_left hs hδ.le]

structure Geometry (C : ℝ) : Prop where
  ge : 1 ≤ C
  upper : ∀ v : Triple, ‖emb (ofTriple v)‖ ≤ C * ‖v‖
  lower : ∀ v : Triple, ‖v‖ ≤ C * ‖emb (ofTriple v)‖
  massLe : ∀ v : Triple, mass v ≤ (C * ‖v‖)^3

theorem geometry_exists : ∃ C : ℝ, Geometry C := by
  obtain ⟨c,h1,h2,h3,h4⟩ := coordinates_bound
  exact ⟨c,h1,h2,h3,h4⟩

theorem cutoff {C δ X Y B R T u : ℝ} (c : Geometry C)
    (hδ : 0 < δ) (hb : 0 < B) (hu : 0 < u) (hT : C*u+1 ≤ T) (ht : 1/T ≤ δ)
    (hX : (B/u)^3 ≤ X) (hYX : Y ≤ (1+δ)*X) (hY : Y ≤ (C*B)^3) (hR : R ≤ B) :
    ∃ F : Arch K → ℝ, ShellWeight (archCast F) T ∧ (∀ x, F x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ v ∈ window R X Y, F (direction v) = 1) ∧
      (∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 → ‖v‖ ≤ R + 2*C^2*δ*B) := by
  have hc := zero_lt_one.trans_le c.ge
  let S := direction '' (↑(window R X Y) : Set Triple)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hs (z) (hz : z ∈ S) : ‖z‖+1 ≤ T := by
    obtain ⟨v,hv,rfl⟩ := hz
    obtain ⟨hv,hn,_⟩ := window_mem.mp hv
    have hr : B/u ≤ rad v := le_of_pow_le_pow_left₀ (n:=3) (by decide) (rad_nonneg _)
      (hX.trans (hn.le.trans (rad_pow _).ge))
    apply le_trans _ hT
    apply add_le_add_left
    apply le_of_mul_le_mul_left _ (div_pos hb hu)
    rw [show B/u*(C*u)=C*B by field_simp]
    exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans
      ((norm_reconstruct (hx.trans hn)).le.trans ((c.upper v).trans
        (mul_le_mul_of_nonneg_left (hv.trans hR) hc.le)))
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := smooth_cut (by linarith [mul_pos hc hu]) S hs
  refine ⟨F,hF,h₁,fun x hx => h₂ _ ⟨x,hx,rfl⟩,?_⟩
  intro x lx ux hfx
  obtain ⟨z,⟨y,hy,rfl⟩,hd⟩ := h₃ _ hfx
  obtain ⟨hy,hw⟩ := window_mem.mp hy
  have ha := arch_close hδ hx.le hYX hY (mul_nonneg hc.le hb.le) ⟨lx,ux⟩ hw
    ((c.upper y).trans (mul_le_mul_of_nonneg_left (hy.trans hR) hc.le)) (hd.le.trans ht)
  have hh := c.lower (x-y)
  rw [map_sub,emb_sub] at hh
  linarith only [hy,norm_sub_norm_le x y,hh,mul_le_mul_of_nonneg_left ha hc.le]

end Cubic81.Supply

end
end

section

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace Cubic81.Supply
open Cubic81.Field

lemma win_sub {X Y R T : ℝ} (h : R ≤ T) : window R X Y ⊆ window T X Y := by
  intro x hx
  obtain ⟨ha,hb⟩ := window_mem.mp hx
  exact window_mem.mpr ⟨ha.trans h,hb⟩

lemma prime_sub {m : ℕ} {a : Triple} {X Y R T : ℝ} (h : R ≤ T) :
    primeWindow m a R X Y ⊆ primeWindow m a T X Y := by
  intro x hx
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨win_sub h ha,hb⟩

def Bracket (m : ℕ) (a : Triple) (R T L U X Y E : ℝ) : Prop :=
  ((primeWindow m a R X Y).card:ℝ) ≤
      weightConstant m / Real.log L * (window T X Y).card + E ∧
    weightConstant m / Real.log U * (window R X Y).card ≤
      (primeWindow m a T X Y).card + E

lemma one_shell {m B : ℕ} {a : Triple} (hm : 0 < m) (ha : Nat.Coprime (nval a) m)
    (hacc : Accurate m B) {R T L U X Y : ℝ} (hRT : R ≤ T)
    (hBL : (B:ℝ) ≤ L) (hL : 1 < L) (hX : L ≤ X) (hXY : X ≤ Y) (hY : Y ≤ U)
    {F : Arch K → ℝ} (hF : ShellWeight (archCast F) ((Real.log B)^4))
    (hf : ∀ x, F x ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ v ∈ window R X Y, F (direction v) = 1)
    (ht : ∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 → ‖v‖ ≤ T) :
    Bracket m a R T L U X Y (Y / (Real.log B)^2) := by
  have hw := abs_le.mp (hacc a ha X Y T (hBL.trans hX) hXY F hF ht)
  have h₁ : ((primeWindow m a R X Y).card:ℝ) ≤
      ∑ v ∈ primeWindow m a T X Y, F (direction v) := by
    calc
      _ = ∑ v ∈ primeWindow m a R X Y, F (direction v) := by
        rw [sum_congr (s₁:=primeWindow m a R X Y) rfl (g:=fun _ => (1:ℝ))
          (fun v hv => hr v (mem_filter.mp hv).1)]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (prime_sub hRT)
        (fun _ _ _ => (hf _).1)
  have h₂ : (∑ v ∈ primeWindow m a T X Y, F (direction v)) ≤
      (primeWindow m a T X Y).card := by
    simpa using sum_le_sum (s:=primeWindow m a T X Y) (fun v _ => (hf (direction v)).2)
  have hn (v : Triple) (hv : v ∈ window T X Y) : L < mass v :=
    hX.trans_lt (window_mem.mp hv).2.1
  have h₃ : (∑ v ∈ window T X Y, F (direction v)/Real.log (mass v)) ≤
      (window T X Y).card * (1/Real.log L) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum (fun v hv => ?_)
    exact div_le_div₀ zero_le_one (hf _).2 (Real.log_pos hL)
      (Real.log_le_log (zero_lt_one.trans hL) (hn _ hv).le)
  have h₄ : (window R X Y).card * (1/Real.log U) ≤
      ∑ v ∈ window T X Y, F (direction v)/Real.log (mass v) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (b:=∑ v ∈ window R X Y, F (direction v)/Real.log (mass v)) ?_
      (sum_le_sum_of_subset_of_nonneg (win_sub hRT) ?_)
    · refine sum_le_sum (fun v hv => ?_)
      rw [hr v hv]
      have hl := hL.trans (hn _ (win_sub hRT hv))
      exact one_div_le_one_div_of_le (Real.log_pos hl)
        (Real.log_le_log (zero_lt_one.trans hl) ((window_mem.mp hv).2.2.trans hY))
    · intro v hv _
      exact div_nonneg (hf _).1 (Real.log_nonneg (hL.trans (hn _ hv)).le)
  have hc := weightConstant_pos hm
  have he (r b : ℝ) : weightConstant m / r * b = weightConstant m * (b * (1 / r)) := by ring
  constructor
  · rw [he]
    linarith only [h₁,hw.2,mul_le_mul_of_nonneg_left h₃ hc.le]
  rw [he]
  linarith only [h₂,hw.1,mul_le_mul_of_nonneg_left h₄ hc.le]

lemma window_add {X Y Z : ℝ} (hx : X ≤ Z) (hy : Z ≤ Y) (R : ℝ) :
    ((window R X Y).card:ℝ) = (window R X Z).card + (window R Z Y).card := by
  have h : window R X Y = window R X Z ∪ window R Z Y := by
    ext v
    simp only [window_mem,mem_union]
    grind
  have hd : Disjoint (window R X Z) (window R Z Y) :=
    disjoint_left.mpr fun _ hv hw => ((window_mem.mp hw).2.1.not_ge (window_mem.mp hv).2.2)
  rw [h, card_union_of_disjoint hd, Nat.cast_add]

lemma prime_add {X Y Z : ℝ} (hx : X ≤ Z) (hy : Z ≤ Y) (m : ℕ) (a : Triple) (R : ℝ) :
    ((primeWindow m a R X Y).card:ℝ) =
      (primeWindow m a R X Z).card + (primeWindow m a R Z Y).card := by
  have h : primeWindow m a R X Y = primeWindow m a R X Z ∪ primeWindow m a R Z Y := by
    ext v
    simp only [primeWindow_mem,mem_union]
    grind
  have hd : Disjoint (primeWindow m a R X Z) (primeWindow m a R Z Y) :=
    disjoint_left.mpr fun _ hv hw =>
      ((primeWindow_mem.mp hw).1.2.1.not_ge (primeWindow_mem.mp hv).1.2.2)
  rw [h, card_union_of_disjoint hd, Nat.cast_add]

variable {m : ℕ} {a : Triple} {R T L U X Y Z E D : ℝ}

lemma Bracket.weaken (h : Bracket m a R T L U X Y E) (hED : E ≤ D) :
    Bracket m a R T L U X Y D :=
  ⟨h.1.trans (add_le_add_right hED _),h.2.trans (add_le_add_right hED _)⟩

lemma Bracket.append (hx : X ≤ Z) (hy : Z ≤ Y)
    (h₁ : Bracket m a R T L U X Z E) (h₂ : Bracket m a R T L U Z Y D) :
    Bracket m a R T L U X Y (E+D) := by
  rw [Bracket,prime_add hx hy,prime_add hx hy,window_add hx hy,window_add hx hy]
  constructor <;> linarith only [h₁.1,h₂.1,h₁.2,h₂.2]

lemma sum_shells {δ F : ℝ} (hL : 0 < L) (hU : L ≤ U) (hδ : 0 < δ)
    (hh : ∀ X Y, L ≤ X → X ≤ Y → Y ≤ U → Y ≤ (1+δ)*X →
        Bracket m a R T L U X Y (Y/F^2)) :
    Bracket m a R T L U L U ((1+δ)/δ*U/F^2) := by
  have hd : 1 < 1+δ := by linarith
  have hd' := zero_lt_one.trans hd
  have he (Y : ℝ) (hl : L ≤ Y) (hu : Y ≤ U) (hy : Y ≤ (1+δ)*L) :
      Bracket m a R T L U L Y ((1+δ)/δ*Y/F^2) := by
    apply (hh L Y le_rfl hl hu hy).weaken
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (hL.le.trans hl) ((one_le_div hδ).mpr (by linarith))) (sq_nonneg _)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (U/L) hd
  suffices ∀ Y, L ≤ Y → Y ≤ U → Y ≤ (1+δ)^n*L →
      Bracket m a R T L U L Y ((1+δ)/δ*Y/F^2) from
    this U hU le_rfl ((div_lt_iff₀ hL).mp hn).le
  clear hn
  induction n with
  | zero =>
    intro Y hl hu hy
    rw [pow_zero,one_mul] at hy
    exact he _ hl hu (hy.trans (le_mul_of_one_le_left hL.le hd.le))
  | succ n ih =>
    intro Y hl hu hy
    by_cases h : Y ≤ (1+δ)*L
    · exact he _ hl hu h
    let Z := Y/(1+δ)
    have hz : L ≤ Z := (le_div_iff₀ hd').mpr (by rw [mul_comm]; exact (lt_of_not_ge h).le)
    have hyz : Z ≤ Y := div_le_self (hL.le.trans hl) hd.le
    have h' : Z ≤ (1+δ)^n*L := by
      rw [pow_succ] at hy
      exact (div_le_iff₀ hd').mpr (by linarith)
    have hs : Y = (1+δ)*Z := (mul_div_cancel₀ _ hd'.ne').symm
    have hc := Bracket.append hz hyz (ih Z hz (hyz.trans hu) h') (hh Z Y hz hyz hu hs.le)
    apply hc.weaken
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [show (1+δ)/δ*Z + Y = (1+δ)/δ*Y by unfold Z; field_simp]


def lowerCut (B : ℝ) := (B / (Real.log B)^2)^3
def upperCut (C B : ℝ) := (C * B)^3
def margin (C ε : ℝ) := ε / (2*C^2)
def shellCost (C ε B : ℝ) :=
  (1+margin C ε)/margin C ε * upperCut C B / (Real.log B)^2

structure Ready (m B : ℕ) (C ε : ℝ) : Prop where
  large : 1 < (B:ℝ)
  log : 1 ≤ Real.log B
  edge : (B:ℝ) ≤ lowerCut B
  support : C*(Real.log B)^2 + 1 ≤ (Real.log B)^4
  width : 1/(Real.log B)^4 ≤ margin C ε
  accurate : Accurate m B

variable {C ε : ℝ} {B : ℕ}

theorem all_shells (hc : Geometry C) (he : 0 < ε) (hm : 0 < m)
    (hb : Ready m B C ε) (ha : Nat.Coprime (nval a) m)
    (hR : R ≤ B) (hT : R + ε*B ≤ T) :
    Bracket m a R T (lowerCut B) (upperCut C B) (lowerCut B) (upperCut C B)
      (shellCost C ε B) := by
  have hB := zero_lt_one.trans hb.large
  have hl := zero_lt_one.trans_le hb.log
  have hl' := hb.large.trans_le hb.edge
  have hC := zero_lt_one.trans_le hc.ge
  have hx : lowerCut B ≤ upperCut C B := by
    exact pow_le_pow_left₀ (by positivity)
      ((div_le_self hB.le (one_le_pow₀ hb.log)).trans (le_mul_of_one_le_left hB.le hc.ge)) _
  have hd : 0 < margin C ε := div_pos he (by positivity)
  apply sum_shells (zero_lt_one.trans hl') hx hd
  intro X Y hX hXY hY hw
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := cutoff hc hd hB (sq_pos_of_pos hl)
    hb.support hb.width hX hw hY hR
  have hRT := (le_add_of_nonneg_right (a:=R) (mul_nonneg he.le hB.le)).trans hT
  refine one_shell hm ha hb.accurate hRT hb.edge hl' hX hXY hY hF h₁ h₂ ?_
  intro v hv hv' h
  have hs := h₃ v hv hv' h
  rw [margin,mul_div_cancel₀ _ (by positivity : (2:ℝ)*C^2 ≠ 0)] at hs
  exact hs.trans hT

lemma box_partition (hc : Geometry C) (hr : R ≤ (B:ℝ)) :
    ((box3 R).card:ℝ) ≤ (window R (lowerCut B) (upperCut C B)).card +
      (low B (lowerCut B)).card := by
  suffices box3 R ⊆ window R (lowerCut B) (upperCut C B) ∪ low B (lowerCut B) by
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  intro v hv
  have h := (box_mem.mp hv).trans hr
  rcases lt_or_ge (lowerCut B) (mass v) with h₁|h₁
  · have hh := (hc.massLe v).trans (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hc.ge) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h (zero_le_one.trans hc.ge)) 3)
    exact mem_union_left _ (mem_filter.mpr ⟨hv,h₁,hh⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨box_mem.mpr h,h₁⟩)

lemma prime_partition (hc : Geometry C) :
    ((countSet m a B).card:ℝ) ≤ (primeWindow m a B (lowerCut B) (upperCut C B)).card +
      (low B (lowerCut B)).card := by
  suffices countSet m a B ⊆ primeWindow m a B (lowerCut B) (upperCut C B) ∪ low B (lowerCut B) by
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  intro v hv
  obtain ⟨hv,hp⟩ := mem_filter.mp hv
  rcases lt_or_ge (lowerCut B) (mass v) with h₁|h₁
  · have hh := (hc.massLe v).trans (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hc.ge) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (box_mem.mp hv) (zero_le_one.trans hc.ge)) 3)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hv,h₁,hh⟩,hp⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hv,h₁⟩)

lemma prime_le_count (m : ℕ) (a : Triple) (R X Y : ℝ) :
    ((primeWindow m a R X Y).card:ℝ) ≤ (countSet m a R).card := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hv,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1,hp⟩

theorem global_lower (hc : Geometry C) (he : 0 < ε) (hm : 0 < m)
    (hb : Ready m B C ε) (ha : Nat.Coprime (nval a) m) :
    weightConstant m / Real.log (upperCut C B) *
        (((box3 ((1-ε)*B)).card:ℝ) - (low B (lowerCut B)).card) - shellCost C ε B ≤
        (countSet m a B).card := by
  have hB := zero_lt_one.trans hb.large
  have hr : (1-ε)*B ≤ B := by linarith [mul_pos he hB]
  have h := (all_shells hc he hm hb ha hr (T:=B) (by linarith)).2
  have hu : 1 < upperCut C B :=
    one_lt_pow₀ (one_lt_mul_of_le_of_lt hc.ge hb.large) (by decide)
  have hc' := div_pos (weightConstant_pos hm) (Real.log_pos hu)
  linarith only [h,prime_le_count m a B (lowerCut B) (upperCut C B),
    mul_le_mul_of_nonneg_left (box_partition hc hr) hc'.le]

theorem global_upper (hc : Geometry C) (he : 0 < ε) (hm : 0 < m)
    (hb : Ready m B C ε) (ha : Nat.Coprime (nval a) m) :
    ((countSet m a B).card:ℝ) ≤ weightConstant m / Real.log (lowerCut B) *
      (box3 ((1+ε)*B)).card + shellCost C ε B + (low B (lowerCut B)).card := by
  have h := (all_shells hc he hm hb ha (R:=B) le_rfl (T:=(1+ε)*B) (by linarith)).1
  have hx : ((window ((1+ε)*B) (lowerCut B) (upperCut C B)).card:ℝ) ≤
      (box3 ((1+ε)*B)).card := Nat.cast_le.mpr (card_filter_le _ _)
  have hp := div_pos (weightConstant_pos hm) (Real.log_pos (hb.large.trans_le hb.edge))
  exact (prime_partition hc).trans (add_le_add_left
    (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx hp.le) _)) _)

end Cubic81.Supply

end
end

section

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace Cubic81.Supply
open Cubic81.Field

open Real

private theorem nat_goes : Tendsto (fun B : ℕ => (B:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem log_goes : Tendsto (fun B : ℕ => log B) atTop atTop :=
  tendsto_log_atTop.comp nat_goes

theorem lower_log_limit :
    Tendsto (fun B : ℕ => log (lowerCut B)/log B) atTop (𝓝 3) := by
  have hh : Tendsto (fun B : ℕ => log (log B)/log B) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_goes
  have hh' : Tendsto (fun B : ℕ => 3 - 6 * (log (log B)/log B)) atTop (𝓝 (3-6*0)) :=
    tendsto_const_nhds.sub (hh.const_mul _)
  rw [mul_zero,sub_zero] at hh'
  apply hh'.congr'
  filter_upwards [nat_goes.eventually (eventually_gt_atTop 1)] with B hb
  have hp := zero_lt_one.trans hb
  have hl := log_pos hb
  rw [lowerCut, log_pow, log_div hp.ne' (sq_pos_of_pos hl).ne', log_pow]
  push_cast
  field_simp
  ring

theorem upper_log_limit {C : ℝ} (hc : 0 < C) :
    Tendsto (fun B : ℕ => log (upperCut C B)/log B) atTop (𝓝 3) := by
  have hh : Tendsto (fun B : ℕ => log C/log B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_goes
  have hh' : Tendsto (fun B : ℕ => 3 + 3 * (log C/log B)) atTop (𝓝 (3+3*0)) :=
    tendsto_const_nhds.add (hh.const_mul _)
  rw [mul_zero,add_zero] at hh'
  apply hh'.congr'
  filter_upwards [nat_goes.eventually (eventually_gt_atTop 1)] with B hb
  have hl := log_pos hb
  rw [upperCut, log_pow, log_mul hc.ne' (zero_lt_one.trans hb).ne']
  push_cast
  field_simp
  ring

theorem ready_eventually {C ε : ℝ} {m : ℕ} (hc : Geometry C) (he : 0 < ε)
    (hm : 0 < m) : ∀ᶠ B in atTop, Ready m B C ε := by
  have hd : 0 < margin C ε := by
    have hp := zero_lt_one.trans_le hc.ge
    unfold margin
    positivity
  have hsq := (tendsto_pow_atTop (n:=2) (by decide : 2≠0)).comp log_goes
  have hfo := (tendsto_pow_atTop (n:=4) (by decide : 4≠0)).comp log_goes
  have ht : Tendsto (fun B : ℕ => 1/(log B)^4) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hfo
  filter_upwards [accurate_eventually hm, nat_goes.eventually (eventually_gt_atTop 1),
    log_goes.eventually_ge_atTop 1, hsq.eventually_ge_atTop (C+1),
    (tendsto_order.mp lower_log_limit).1 1 (by norm_num),
    (tendsto_order.mp ht).2 _ hd] with B ha hb h1 h2 h3 h4
  refine ⟨hb,h1,?_,?_,h4.le,ha⟩
  · have hl := zero_lt_one.trans_le h1
    have hp := zero_lt_one.trans hb
    apply (log_le_log_iff hp (by unfold lowerCut; positivity)).mp
    simpa using ((lt_div_iff₀ hl).mp h3).le
  · change C + 1 ≤ log B ^ 2 at h2
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (log B)),one_le_pow₀ h1 (n:=2)]

def boxMass (r : ℝ) (B : ℕ) : ℝ := (box3 (r*B)).card / (B:ℝ)^3
def lowMass (B : ℕ) : ℝ := (low B (lowerCut B)).card / (B:ℝ)^3

theorem boxMass_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (boxMass r) atTop (𝓝 ((2*r)^3)) := by
  have hh : Tendsto (fun B : ℕ => (⌊r*(B:ℝ)⌋₊:ℝ)/B) atTop (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hr).comp nat_goes
  have ht : Tendsto (fun B : ℕ => (B:ℝ)⁻¹) atTop (𝓝 0) := nat_goes.inv_tendsto_atTop
  have hw := ((hh.const_mul 2).add ht).pow 3
  rw [add_zero] at hw
  apply hw.congr'
  filter_upwards [nat_goes.eventually (eventually_gt_atTop 0)] with B hb
  have hp := mul_nonneg hr hb.le
  rw [boxMass,box_card hp, ← Int.natCast_floor_eq_floor hp, Int.cast_natCast]
  field_simp

theorem low_log_limit :
    Tendsto (fun B : ℕ => lowMass B * log B) atTop (𝓝 0) := by
  have hi : Tendsto (fun B : ℕ => (B:ℝ)⁻¹) atTop (𝓝 0) := nat_goes.inv_tendsto_atTop
  have hj : Tendsto (fun B : ℕ => 2/log B) atTop (𝓝 0) := tendsto_const_nhds.div_atTop log_goes
  have hk : Tendsto (fun B : ℕ => log B/B) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp nat_goes
  have hu := ((((hi.const_add 2).pow 2).const_mul 3).mul (hj.add hk))
  rw [add_zero,add_zero,mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [log_goes.eventually_ge_atTop 0] with B hB
    unfold lowMass
    positivity
  filter_upwards [nat_goes.eventually (eventually_gt_atTop 1)] with B hb
  have hl := log_pos hb
  have hp := zero_lt_one.trans hb
  have hd := low_card hp.le (show 0 ≤ (B:ℝ)/(log B)^2 by positivity)
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hd (pow_nonneg hp.le 3)) hl.le).trans_eq ?_
  field_simp

theorem lowMass_limit : Tendsto lowMass atTop (𝓝 0) := by
  apply (low_log_limit.div_atTop log_goes).congr'
  filter_upwards [log_goes.eventually (eventually_gt_atTop 0)] with B hB
  exact mul_div_cancel_right₀ _ hB.ne'

theorem cost_limit (C ε : ℝ) :
    Tendsto (fun B : ℕ => shellCost C ε B * log B / (B:ℝ)^3) atTop (𝓝 0) := by
  have h : Tendsto (fun B : ℕ => ((1+margin C ε)/margin C ε*C^3)/log B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_goes
  apply h.congr'
  filter_upwards [nat_goes.eventually (eventually_gt_atTop 1)] with B hb
  have hl := log_pos hb
  have hp := zero_lt_one.trans hb
  rw [shellCost,upperCut,mul_pow]
  field_simp


def scaledCount (m : ℕ) (a : Triple) (B : ℕ) :=
  ((countSet m a B).card:ℝ) * log B / (B:ℝ)^3

def density := 8 / (3 * dedekindZeta_residue K)

lemma density_pos : 0 < density :=
  div_pos (by norm_num) (mul_pos (by norm_num) (dedekindZeta_residue_pos K))

lemma density_formula (m : ℕ) :
    density / phiK m = weightConstant m / 3 * (2:ℝ)^3 := by
  unfold density weightConstant
  rw [div_mul_eq_div_div,div_eq_mul_inv (8:ℝ) 3]
  simp only [div_eq_mul_inv]
  ring

private def leftApprox (m : ℕ) (C ε : ℝ) (B : ℕ) :=
  weightConstant m / (log (upperCut C B)/log B) *
    (boxMass (1-ε) B - lowMass B) - shellCost C ε B * log B / (B:ℝ)^3

private def rightApprox (m : ℕ) (C ε : ℝ) (B : ℕ) :=
  weightConstant m / (log (lowerCut B)/log B) *
    boxMass (1+ε) B + shellCost C ε B * log B / (B:ℝ)^3 + lowMass B * log B

private theorem approx_bounds {m B : ℕ} {C ε : ℝ} (hc : Geometry C) (he : 0 < ε)
    (hm : 0 < m) (hb : Ready m B C ε) {a : Triple} (ha : Nat.Coprime (nval a) m) :
    leftApprox m C ε B ≤ scaledCount m a B ∧ scaledCount m a B ≤ rightApprox m C ε B := by
  have hB := zero_lt_one.trans hb.large
  have hl := log_pos hb.large
  constructor
  · unfold scaledCount
    refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (global_lower hc he hm hb ha) hl.le) (by positivity : (0:ℝ) ≤ (B:ℝ)^3))
    rw [leftApprox,div_div_eq_mul_div,boxMass,lowMass]
    apply le_of_eq
    ring
  · unfold scaledCount
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (global_upper hc he hm hb ha) hl.le) (by positivity : (0:ℝ) ≤ (B:ℝ)^3)) ?_
    rw [rightApprox,div_div_eq_mul_div,boxMass,lowMass]
    apply le_of_eq
    ring

private theorem left_limit (m : ℕ) {C ε : ℝ} (hc : 0 < C) (he : ε ≤ 1) :
    Tendsto (leftApprox m C ε) atTop (𝓝 (weightConstant m / 3 * (2*(1-ε))^3)) := by
  have ht := ((tendsto_const_nhds (x:=weightConstant m)).div
    (upper_log_limit hc) (by norm_num)).mul ((boxMass_limit (sub_nonneg.mpr he)).sub lowMass_limit)
  simpa only [sub_zero,Pi.div_apply] using! ht.sub (cost_limit C ε)

private theorem right_limit (m : ℕ) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (rightApprox m C ε) atTop (𝓝 (weightConstant m / 3 * (2*(1+ε))^3)) := by
  have ht := ((tendsto_const_nhds (x:=weightConstant m)).div
    lower_log_limit (by norm_num)).mul (boxMass_limit (show 0 ≤ 1+ε by positivity))
  simpa only [add_zero,Pi.div_apply] using! (ht.add (cost_limit C ε)).add low_log_limit

/-- The prime count in the original integral power basis, uniformly over all
invertible residue classes of any one fixed positive integer modulus. -/
theorem uniform_density {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ B : ℕ in atTop, ∀ a : Triple, Nat.Coprime (nval a) m →
      |scaledCount m a B - density / phiK m| < η := by
  obtain ⟨C,hC⟩ := geometry_exists
  have hc := zero_lt_one.trans_le hC.ge
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun ε : ℝ => weightConstant m / 3 * (2*(1-ε))^3)
      (𝓝[>] 0) (𝓝 (density / phiK m)) := by
    rw [density_formula]
    simpa using ((((tendsto_const_nhds (x:=(1:ℝ))).sub hi).const_mul 2).pow 3).const_mul
      (weightConstant m / 3)
  have hr : Tendsto (fun ε : ℝ => weightConstant m / 3 * (2*(1+ε))^3)
      (𝓝[>] 0) (𝓝 (density / phiK m)) := by
    rw [density_formula]
    simpa using ((((tendsto_const_nhds (x:=(1:ℝ))).add hi).const_mul 2).pow 3).const_mul
      (weightConstant m / 3)
  have hlo := (tendsto_order.mp hl).1 (density / phiK m - η) (by linarith)
  have hhi := (tendsto_order.mp hr).2 (density / phiK m + η) (by linarith)
  have hup : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,⟨⟨hε,hε'⟩,h₁⟩,h₂⟩ := (((hpos.and hup).and hlo).and hhi).exists
  filter_upwards [ready_eventually hC hε hm, (tendsto_order.mp (left_limit m hc hε')).1 _ h₁,
    (tendsto_order.mp (right_limit m C hε)).2 _ h₂] with B hb hb₁ hb₂
  intro a ha
  obtain ⟨hla,hra⟩ := approx_bounds hC hε hm hb ha
  rw [abs_lt]
  constructor <;> linarith only [hb₁,hb₂,hla,hra]

theorem density_limit {m : ℕ} (hm : 0 < m) {a : Triple} (ha : Nat.Coprime (nval a) m) :
    Tendsto (scaledCount m a) atTop (𝓝 (density / phiK m)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [uniform_density hm hη] with B hb
  rw [Real.dist_eq]
  exact hb a ha

end Cubic81.Supply

end
end

section

/-!
# A finite Fourier criterion for the entire additive problem

The unit multiplier is normalized by its own number of terms. Frequencies
use normalized counting measure. Orthogonality below follows the method
of @zhengjieji (Seven, 108bb05fa) and quietsmile (Twenty.Edges,
d6fe13e967b69cbc23e3322f255bc9fac22f90ec), Apache 2.0. Here we use one
indicator, any finite set of unit differences, and the actual cubic norm.
-/

namespace Cubic81.Edge

open Finset Supply
open scoped Classical ComplexConjugate BigOperators
noncomputable section

abbrev Grid (N : ℕ) := ZMod N × ZMod N × ZMod N

def reduce (N : ℕ) : Triple →+ Grid N where
  toFun x := (x.1,x.2.1,x.2.2)
  map_zero' := by simp
  map_add' := by intro x y; simp

lemma small_eq_zero {N : ℕ} {x : Triple} (hx : ‖x‖ < (N : ℝ)) (he : reduce N x = 0) :
    x = 0 := by
  have hk (u : ℤ) (hu : ‖u‖ < (N : ℝ)) (hz : (u : ZMod N) = 0) : u = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    simp only [Int.norm_eq_abs] at hu
    have hn : |u| < (N:ℤ) := by exact_mod_cast hu
    rw [abs_lt] at hn
    omega
  simp only [Prod.norm_def,max_lt_iff] at hx
  exact Prod.ext (hk _ hx.1 (congrArg Prod.fst he))
    (Prod.ext (hk _ hx.2.1 (congrArg (fun a => a.2.1) he))
      (hk _ hx.2.2 (congrArg (fun a => a.2.2) he)))

variable {N : ℕ} [NeZero N]

abbrev Freq (N : ℕ) := AddChar (Grid N) ℂ

def wave (P : Finset Triple) (ξ : Freq N) : ℂ := ∑ x ∈ P, ξ (reduce N x)

def symbol (z : Triple) (U : Finset Triple) (ξ : Freq N) : ℝ :=
  𝔼 u ∈ U, (ξ (reduce N (prod u z))).re

def score (N : ℕ) [NeZero N] (P U : Finset Triple) (z : Triple) : ℝ :=
  𝔼 ξ : Freq N, symbol z U ξ * ‖wave P ξ‖^2

lemma correlation (P : Finset Triple) (d : Triple) :
    (𝔼 ξ : Freq N, (ξ (reduce N d)).re * ‖wave P ξ‖^2) =
     ∑ x ∈ P, ∑ y ∈ P, if reduce N (x+d-y) = 0 then (1:ℝ) else 0 := by
  have he (ξ : Freq N) :
      (ξ (reduce N d)).re * ‖wave P ξ‖^2 =
      (wave P ξ * conj (wave P ξ) * ξ (reduce N d)).re := by
    rw [Complex.mul_conj, Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq,mul_comm]
  have hp (ξ : Freq N) (x y : Triple) :
      ξ (reduce N x) * conj (ξ (reduce N y)) * ξ (reduce N d) =
        ξ (reduce N (x+d-y)) := by
    rw [map_sub,map_add,AddChar.map_sub_eq_div,AddChar.map_add_eq_mul,
      div_eq_mul_inv,AddChar.inv_apply_eq_conj]
    ring
  simp_rw [he]
  rw [← Complex.re_expect]
  unfold wave
  simp_rw [map_sum,sum_mul,mul_sum,sum_mul,hp]
  rw [expect_sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [expect_sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro y _
  rw [AddChar.expect_apply_eq_ite]
  split <;> simp

theorem score_eq (P U : Finset Triple) (z : Triple) :
    score N P U z = 𝔼 u ∈ U, ∑ x ∈ P, ∑ y ∈ P,
      if reduce N (x+prod u z-y) = 0 then (1:ℝ) else 0 := by
  unfold score symbol
  simp_rw [expect_mul]
  rw [expect_comm]
  exact expect_congr rfl fun u _ => correlation P (prod u z)

theorem parseval {P : Finset Triple} {B : ℝ}
    (hp : ∀ x ∈ P, ‖x‖ ≤ B) (hn : 2*B < (N:ℝ)) :
    (𝔼 ξ : Freq N, ‖wave P ξ‖^2) = (P.card : ℝ) := by
  have h := correlation (N := N) P 0
  simp only [map_zero, AddChar.map_zero_eq_one, Complex.one_re, one_mul, add_zero] at h
  have hxy (x : Triple) (hx : x ∈ P) (y : Triple) (hy : y ∈ P) :
      reduce N (x-y) = 0 ↔ y=x := by
    constructor
    · intro hz
      have hlt : ‖x-y‖ < (N:ℝ) :=
        (norm_sub_le x y).trans_lt (by linarith [hp x hx,hp y hy])
      exact (sub_eq_zero.mp (small_eq_zero hlt hz)).symm
    · rintro rfl
      simp
  rw [h]
  calc
    _ = ∑ _ ∈ P, (1:ℝ) := by
      apply sum_congr rfl
      intro x hx
      rw [sum_congr rfl (g := fun y => if y=x then (1:ℝ) else 0)
        (fun y hy => by simp only [hxy x hx y hy])]
      simp [hx]
    _ = _ := by simp

theorem hit_of_score {P U : Finset Triple} {z : Triple} {B : ℝ}
    (hp : ∀ x ∈ P, good x ∧ ‖x‖ ≤ B)
    (hu : ∀ u ∈ U, (normForm u).natAbs = 1 ∧ ‖prod u z‖ ≤ B)
    (hn : 3*B < (N:ℝ)) (h : 0 < score N P U z) : Hit z := by
  by_contra hbad
  have hz (u : Triple) (hu' : u ∈ U) (x : Triple) (hx : x ∈ P)
      (y : Triple) (hy : y ∈ P) : reduce N (x+prod u z-y) ≠ 0 := by
    intro he
    have hlt : ‖x+prod u z-y‖ < (N:ℝ) := by
      apply (norm_sub_le _ _).trans_lt
      linarith [(hp x hx).2,(hp y hy).2,(hu u hu').2,norm_add_le x (prod u z)]
    have heq := sub_eq_zero.mp (small_eq_zero hlt he)
    exact hbad (hit_of_edge (hu u hu').1 (hp y hy).1 (hp x hx).1 (heq ▸ by abel))
  have he : score N P U z = 0 := by
    rw [score_eq]
    rw [expect_eq_sum_div_card]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    exact sum_eq_zero fun u h₁ => sum_eq_zero fun x h₂ => sum_eq_zero fun y h₃ =>
      ite_eq_right (hz u h₁ x h₂ y h₃)
  exact (ne_of_gt h) he

theorem hit_box {P U : Finset Triple} {z : Triple} {B : ℕ}
    (hp : P ⊆ countSet 1 0 B)
    (hu : ∀ u ∈ U, (normForm u).natAbs = 1 ∧ ‖prod u z‖ ≤ (B:ℝ))
    (hn : 3*B < N) (h : 0 < score N P U z) : Hit z := by
  apply hit_of_score (P := P) (U := U) _ hu (by exact_mod_cast hn) h
  intro x hx
  obtain ⟨h₁,h₂,_⟩ := mem_filter.mp (hp hx)
  exact ⟨h₂,box_mem.mp h₁⟩

end
end Cubic81.Edge

end

section

/-!
Uniform boundary estimates for the coefficient box.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic81.Supply

theorem cube_card (T : ℕ) : ((box3 T).card:ℝ) = (2*(T:ℝ)+1)^3 := by
  rw [box_card (Nat.cast_nonneg T)]
  simp

theorem cube_subset {U T : ℕ} (h : U ≤ T) : box3 U ⊆ box3 T := by
  intro x hx
  exact box_mem.mpr ((box_mem.mp hx).trans (Nat.cast_le.mpr h))

lemma cube_dif {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    x^3-y^3 ≤ 3*x^2*(x-y) := by
  have hx := hy.trans hxy
  have e : 3*x^2*(x-y)-(x^3-y^3) = (2*x+y)*(x-y)^2 := by ring
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (by positivity) (sq_nonneg (x-y)))

lemma cube_loss (T D : ℕ) :
    ((box3 T).card:ℝ) - (box3 ((T-D:ℕ):ℝ)).card ≤ 6 * (2*(T:ℝ)+1)^2 * D := by
  rw [cube_card,cube_card]
  refine (cube_dif (by positivity) (by gcongr; exact Nat.sub_le _ _)).trans ?_
  have hi : (2*(T:ℝ)+1) - (2*((T-D:ℕ):ℝ)+1) ≤ 2*(D:ℝ) := by
    have hs : (T:ℝ) ≤ ((T-D:ℕ):ℝ)+D := by exact_mod_cast show T ≤ T-D+D by omega
    linarith
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 3 * (2*(T:ℝ)+1)^2)).trans
  exact le_of_eq (by ring)

theorem box_escape (T D : ℕ) (h : Triple) (hh : ‖h‖ ≤ (D:ℝ)) :
    (((box3 T).filter fun x => x+h ∉ box3 T).card:ℝ) ≤ 6 * (2*(T:ℝ)+1)^2 * D := by
  by_cases ht : D ≤ T
  · have hsub : ((box3 T).filter fun x => x+h ∉ box3 T) ⊆
        box3 T \ box3 ((T-D:ℕ):ℝ) := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨ha, fun he => hb (box_mem.mpr ?_)⟩
      apply (norm_add_le _ _).trans
      have hx' := box_mem.mp he
      rw [Nat.cast_sub ht] at hx'
      linarith
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [card_sdiff_of_subset (cube_subset (Nat.sub_le T D)),
      Nat.cast_sub (card_le_card (cube_subset (Nat.sub_le T D)))]
    exact cube_loss T D
  · refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [cube_card]
    have ht' : T + 1 ≤ D := by omega
    have h1 : (T:ℝ)+1 ≤ D := by exact_mod_cast ht'
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (show 2*(T:ℝ)+1 ≤ 6*D by
      linarith [Nat.cast_nonneg (α:=ℝ) D]) (sq_nonneg (2*(T:ℝ)+1))]

end Cubic81.Supply

end
end

section

/-!
Coordinate models of the residue rings and reductions from a larger period.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic81.Residue

open Edge Supply Cubic81.Field

abbrev Ring (m : ℕ) := O ⧸ modulus m

def res (m : ℕ) : Triple →+ Ring m :=
  (Ideal.Quotient.mk (modulus m)).toAddMonoidHom.comp ofTriple

lemma res_mul (m : ℕ) (x y : Triple) : res m (prod x y) = res m x * res m y := by
  change Ideal.Quotient.mk (modulus m) (ofTriple (prod x y)) = _
  rw [ofTriple_mul, map_mul]
  rfl

lemma res_onto (m : ℕ) : Function.Surjective (res m) :=
  Ideal.Quotient.mk_surjective.comp ofTriple_onto

lemma res_eq (m : ℕ) (x y : Triple) : res m x = res m y ↔ congruent m x y := mod_eq m x y

lemma reduce_eq (N : ℕ) (x y : Triple) : reduce N x = reduce N y ↔ congruent N x y := by
  have h (a b : ℤ) : (a:ZMod N) = b ↔ (N:ℤ) ∣ a-b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  simp only [reduce, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq, h, congruent]

variable {N m : ℕ} [NeZero N]

def lift (v : Grid N) : Triple := (v.1.val, v.2.1.val, v.2.2.val)

theorem lift_eq (v : Grid N) : reduce N (lift v) = v := by
  simp [reduce, lift]

lemma reduce_onto (N : ℕ) [NeZero N] : Function.Surjective (reduce N) :=
  fun v => ⟨lift v, lift_eq v⟩

lemma grid_card (N : ℕ) [NeZero N] : Fintype.card (Grid N) = N^3 := by
  simp only [Grid,Fintype.card_prod,ZMod.card]
  ring

omit [NeZero N] in
lemma descends (h : m ∣ N) {x y : Triple} (he : reduce N x = reduce N y) :
    res m x = res m y := by
  obtain ⟨a,b,c⟩ := (reduce_eq N x y).mp he
  have hd : (m:ℤ) ∣ (N:ℤ) := by exact_mod_cast h
  exact (res_eq _ _ _).mpr ⟨hd.trans a, hd.trans b, hd.trans c⟩

def project (h : m ∣ N) : Grid N →+ Ring m where
  toFun v := res m (lift v)
  map_zero' := by
    rw [← map_zero (res m)]
    apply descends h
    rw [lift_eq, map_zero]
  map_add' v w := by
    rw [← map_add]
    apply descends h
    rw [lift_eq, map_add, lift_eq, lift_eq]

theorem project_reduce (h : m ∣ N) (x : Triple) : project h (reduce N x) = res m x :=
  descends h (lift_eq _)

lemma project_comp (h : m ∣ N) : (project h).comp (reduce N) = res m :=
  AddMonoidHom.ext (project_reduce h)

lemma project_onto (h : m ∣ N) : Function.Surjective (project h) := by
  intro x
  obtain ⟨v, rfl⟩ := res_onto m x
  exact ⟨reduce N v, project_reduce h v⟩

def equiv (N : ℕ) [NeZero N] : Grid N ≃+ Ring N :=
  AddEquiv.ofBijective (project (dvd_refl N)) ⟨by
    intro v w he
    obtain ⟨x, rfl⟩ := reduce_onto N v
    obtain ⟨y, rfl⟩ := reduce_onto N w
    rw [project_reduce, project_reduce] at he
    exact (reduce_eq N x y).mpr ((res_eq _ _ _).mp he), project_onto _⟩

lemma ring_card (N : ℕ) [NeZero N] : Nat.card (Ring N) = N ^ 3 := by
  rw [Nat.card_congr (equiv N).symm.toEquiv]
  exact (Nat.card_eq_fintype_card).trans (grid_card N)

lemma finite (N : ℕ) [NeZero N] : Finite (Ring N) :=
  Finite.of_equiv (Grid N) (equiv N).toEquiv

end Cubic81.Residue

end
end

section

/-!
Unit symmetries on the actual Cartesian grid.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic81.Residue

open Edge Supply

def multiplyBy {A : Type*} [CommRing A] (u : Aˣ) : A ≃+ A where
  toFun x := (u:A) * x
  invFun x := (↑(u⁻¹):A) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ x y

variable (N : ℕ) [NeZero N] {g : Triple}

omit [NeZero N] in
theorem unitRes (hg : (normForm g).natAbs = 1) : IsUnit (res N g) := by
  apply isUnit_residue
  rw [nval,hg]
  exact Nat.coprime_one_left _

def unitAction (hg : (normForm g).natAbs = 1) : Grid N ≃+ Grid N :=
  ((equiv N).trans (multiplyBy (unitRes N hg).unit)).trans (equiv N).symm

lemma equiv_reduce (x : Triple) : equiv N (reduce N x) = res N x :=
  project_reduce (dvd_refl N) x

theorem unitAction_reduce (hg : (normForm g).natAbs = 1) (x : Triple) :
    unitAction N hg (reduce N x) = reduce N (prod g x) := by
  apply (equiv N).injective
  rw [unitAction, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, AddEquiv.trans_apply,
    equiv_reduce,equiv_reduce,res_mul]
  rfl

theorem unitAction_injective (hg : (normForm g).natAbs = 1) (x y : Triple) :
    reduce N (prod g x) = reduce N (prod g y) ↔ reduce N x = reduce N y := by
  rw [← unitAction_reduce N hg, ← unitAction_reduce N hg]
  exact (unitAction N hg).injective.eq_iff

end Cubic81.Residue

end
end
