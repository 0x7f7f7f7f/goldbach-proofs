import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.MatrixGroup

/- 有限群作用下的对称型、极化与各 Levi 李中心。 -/

namespace LiuWeyl

noncomputable section
namespace WY
open WG Polynomial

variable {k : Type} [Field k] {n : ℕ}

abbrev Coeff (k : Type) (n : ℕ) := IX n → IX n → k

def pair (b : Coeff k n) (x y : M k n) : k :=
  ∑ i : IX n, ∑ j : IX n, b i j * x i.1 i.2 * y j.1 j.2

theorem pair_add_left (b : Coeff k n) (x y z : M k n) :
    pair b (x+y) z = pair b x z + pair b y z := by
  simp only [pair, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem pair_add_right (b : Coeff k n) (x y z : M k n) :
    pair b x (y+z) = pair b x y + pair b x z := by
  simp only [pair, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem pair_sym (b : Coeff k n) (x y : M k n) :
    pair (fun i j => b i j + b j i) x y = pair b x y + pair b y x := by
  simp only [pair, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

def ray (x : M k n) : P k n →ₐ[k] k[X] :=
  ev (Matrix.of (fun i j => C (x i j) * X))

theorem ray_eval (x : M k n) (f : P k n) (c : k) :
    Polynomial.eval c (ray x f) = MvPolynomial.eval (coords (c • x)) f := by
  have he : (Matrix.of (fun i j => C (x i j) * X)).map (aeval c) = c • x := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, Matrix.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [ray, ← Polynomial.coe_aeval_eq_eval, WG.ev_map, he, WG.ev_self]

theorem ray_form (f : P k n) :
    ∃ (l : IX n → k) (b : Coeff k n), ∀ x : M k n,
      (ray x f).coeff 1 = ∑ i, l i * coords x i ∧
      (ray x f).coeff 2 = pair b x x := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, 0, fun x => ?_⟩
    simp [ray, WG.ev, pair]
  | add f g hf hg =>
    obtain ⟨l,b,h⟩ := hf
    obtain ⟨l',b',h'⟩ := hg
    refine ⟨l+l', b+b', fun x => ?_⟩
    simp only [map_add, coeff_add, (h x).1, (h x).2, (h' x).1, (h' x).2,
      pair, Pi.add_apply, add_mul, Finset.sum_add_distrib, and_self]
  | mul_X f i hf =>
    obtain ⟨l,b,h⟩ := hf
    refine ⟨(fun j => if j = i then MvPolynomial.eval (coords (0 : M k n)) f else 0),
      (fun j r => if r = i then l j else 0), fun x => ?_⟩
    have hi : ray x (MvPolynomial.X i) = C (coords x i) * X := by
      simp [ray, WG.ev, coords]
    have hz : (ray x f).coeff 0 = MvPolynomial.eval (coords (0 : M k n)) f := by
      rw [coeff_zero_eq_eval_zero, ray_eval, zero_smul]
    rw [map_mul, hi, ← mul_assoc, coeff_mul_X _ 0, coeff_mul_X _ 1,
      coeff_mul_C, coeff_mul_C, hz, (h x).1]
    simp [pair, coords, Finset.sum_mul, ite_mul]

def qterm (f : P k n) (x : M k n) : k := (ray x f).coeff 2

theorem qterm_pair (f : P k n) :
    ∃ b : Coeff k n, (∀ x y, pair b x y = pair b y x) ∧
      ∀ x y, pair b x y = qterm f (x+y) - qterm f x - qterm f y := by
  obtain ⟨l,b,hb⟩ := ray_form f
  refine ⟨fun i j => b i j + b j i, fun x y => ?_, fun x y => ?_⟩
  · rw [pair_sym, pair_sym, add_comm]
  · unfold qterm
    rw [pair_sym, (hb (x+y)).2, (hb x).2, (hb y).2,
      pair_add_left, pair_add_right, pair_add_right]
    ring

theorem qterm_eq [Infinite k] {f g : P k n} {x y : M k n}
    (he : ∀ c : k, MvPolynomial.eval (coords (c • x)) f = MvPolynomial.eval (coords (c • y)) g) :
    qterm f x = qterm g y := by
  have h : ray x f = ray y g := Polynomial.funext fun c => by rw [ray_eval, ray_eval, he]
  rw [qterm, qterm, h]

end WY
end

noncomputable section
namespace WY.IntForm
open Matrix

abbrev IM (ι : Type) := Matrix ι ι ℤ
abbrev PM (p : ℕ) (ι : Type) := Matrix ι ι (ZMod p)
variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Group Γ] {p : ℕ}

def red (p : ℕ) : IM ι →+* PM p ι := (Int.castRingHom (ZMod p)).mapMatrix

theorem red_apply (p : ℕ) (A : IM ι) (i j : ι) : red p A i j = (A i j : ZMod p) := rfl

theorem red_transpose (p : ℕ) (A : IM ι) : red p Aᵀ = (red p A)ᵀ := rfl

theorem red_det (p : ℕ) (A : IM ι) : (red p A).det = (A.det : ZMod p) :=
  ((Int.castRingHom (ZMod p)).map_det A).symm

theorem red_smul (p : ℕ) (a : ℤ) (A : IM ι) :
    red p (a • A) = (a : ZMod p) • red p A := by
  ext i j
  change ((a * A i j : ℤ) : ZMod p) = (a : ZMod p) * (A i j : ZMod p)
  rw [Int.cast_mul]

theorem red_p (p : ℕ) (A : IM ι) : red p ((p : ℤ) • A) = 0 := by
  rw [red_smul, Int.cast_natCast, ZMod.natCast_self, zero_smul]

theorem red_surjective (p : ℕ) [NeZero p] (A : PM p ι) :
    ∃ B : IM ι, red p B = A := by
  refine ⟨Matrix.of fun i j => ((A i j).val : ℤ), ?_⟩
  ext i j
  rw [red_apply, of_apply, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem red_zero {A : IM ι} (h : red p A = 0) :
    ∃ B : IM ι, A = (p : ℤ) • B := by
  have hdiv (i j : ι) : (p : ℤ) ∣ A i j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← red_apply, h]
    rfl
  choose b hb using hdiv
  refine ⟨Matrix.of b, ?_⟩
  ext i j
  exact hb i j

omit [Fintype ι] [DecidableEq ι] in
theorem p_cancel [hp : Fact p.Prime] {A B : IM ι} (h : (p : ℤ) • A = (p : ℤ) • B) :
    A = B := by
  ext i j
  have he := congrArg (fun X : IM ι => X i j) h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.out.ne_zero) he

def Good (ρ : Γ →* IM ι) (B : IM ι) : Prop :=
  Bᵀ = B ∧ ∀ g : Γ, (ρ g)ᵀ * B * ρ g = B

def Equivariance (ρ : Γ →* IM ι) (P : IM ι) : Prop :=
  ∀ g : Γ, Commute P (ρ g)

variable {ρ : Γ →* IM ι} {A B P : IM ι}

theorem Good.add (ha : Good ρ A) (hb : Good ρ B) : Good ρ (A+B) := by
  refine ⟨by rw [transpose_add, ha.1, hb.1], fun g => ?_⟩
  rw [mul_add, add_mul, ha.2, hb.2]

theorem Good.divide [Fact p.Prime] (ha : Good ρ ((p : ℤ) • A)) : Good ρ A := by
  refine ⟨p_cancel (p := p) ?_, fun g => p_cancel (p := p) ?_⟩
  · simpa only [transpose_smul] using ha.1
  · simpa only [Matrix.mul_smul, Matrix.smul_mul] using ha.2 g

theorem Good.pull (hb : Good ρ B) (he : Equivariance ρ P) : Good ρ (Pᵀ * B * P) := by
  refine ⟨by rw [transpose_mul, transpose_mul, transpose_transpose, hb.1, mul_assoc], fun g => ?_⟩
  have ht : (ρ g)ᵀ * Pᵀ = Pᵀ * (ρ g)ᵀ := by
    rw [← transpose_mul, (he g).eq, transpose_mul]
  calc
    _ = ((ρ g)ᵀ * Pᵀ) * B * (P * ρ g) := by simp only [mul_assoc]
    _ = Pᵀ * ((ρ g)ᵀ * B * ρ g) * P := by
      rw [ht, (he g).eq]
      simp only [mul_assoc]
    _ = _ := by rw [hb.2]

theorem Good.red (hb : Good ρ B) (p : ℕ) (g : Γ) :
    (IntForm.red p (ρ g))ᵀ * IntForm.red p B * IntForm.red p (ρ g) = IntForm.red p B := by
  rw [← red_transpose, ← map_mul, ← map_mul, hb.2]

end WY.IntForm
end

noncomputable section
namespace WY.IntForm
open Matrix

variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Group Γ] {p : ℕ} [hp : Fact p.Prime]

def Best (ρ : Γ →* IM ι) (p : ℕ) (B : IM ι) : Prop :=
  Good ρ B ∧ B.det ≠ 0 ∧
    ∀ B' : IM ι, Good ρ B' → B'.det ≠ 0 → padicValInt p B.det ≤ padicValInt p B'.det

theorem best_exists (ρ : Γ →* IM ι) (p : ℕ) (h : ∃ B, Good ρ B ∧ B.det ≠ 0) :
    ∃ B, Best ρ p B := by
  classical
  let P := fun m : ℕ => ∃ B, Good ρ B ∧ B.det ≠ 0 ∧ padicValInt p B.det = m
  have hex : ∃ m, P m := by
    obtain ⟨B, hb, hB⟩ := h
    exact ⟨_, B, hb, hB, rfl⟩
  obtain ⟨B, hb, hB, hm⟩ := Nat.find_spec hex
  refine ⟨B, hb, hB, fun B' hb' hB' => ?_⟩
  rw [hm]
  exact Nat.find_min' hex ⟨B', hb', hB', rfl⟩

theorem determinant_step {T D U B B' : IM ι} (ht : T * D = (p : ℤ) • U)
    (hb : Tᵀ * B * T = (p : ℤ) • ((p : ℤ) • B')) :
    D.det * D.det * B'.det = U.det * U.det * B.det := by
  have ht' := congrArg Matrix.det ht
  have hb' := congrArg Matrix.det hb
  simp only [det_mul, det_smul, det_transpose] at ht' hb'
  let a := (p : ℤ) ^ Fintype.card ι
  have ha : a ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
  apply mul_left_cancel₀ (mul_ne_zero ha ha)
  calc
    _ = D.det * D.det * (a * (a * B'.det)) := by ac_rfl
    _ = T.det * D.det * (T.det * D.det) * B.det := by
      dsimp only [a]
      rw [← hb']
      ac_rfl
    _ = _ := by rw [ht']; dsimp only [a]; ac_rfl

theorem strict_decrease {d u b b' : ℤ}
    (hd : (d : ZMod p) = 0) (hu : (u : ZMod p) ≠ 0)
    (hb : b ≠ 0) (he : d * d * b' = u * u * b) :
    b' ≠ 0 ∧ padicValInt p b' < padicValInt p b := by
  have hu' : u ≠ 0 := fun h => hu (by rw [h, Int.cast_zero])
  have hh : d * d * b' ≠ 0 := he.symm ▸ mul_ne_zero (mul_ne_zero hu' hu') hb
  obtain ⟨hdd, hb'⟩ := mul_ne_zero_iff.mp hh
  have hd' := (mul_ne_zero_iff.mp hdd).1
  have hval := congrArg (padicValInt p) he
  rw [padicValInt.mul hdd hb', padicValInt.mul hd' hd',
    padicValInt.mul (mul_ne_zero hu' hu') hb, padicValInt.mul hu' hu'] at hval
  have hzero : padicValInt p u = 0 :=
    padicValInt.eq_zero_of_not_dvd (fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr h))
  have hone : 1 ≤ padicValInt p d := by
    apply Or.resolve_left ((padicValInt_dvd_iff 1 d).mp ?_) hd'
    rw [pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd
  exact ⟨hb', by omega⟩

theorem Best.obstruction {ρ : Γ →* IM ι} {B T D U B' : IM ι} (h : Best ρ p B)
    (hT : Equivariance ρ T) (ht : T * D = (p : ℤ) • U)
    (hb : Tᵀ * B * T = (p : ℤ) • ((p : ℤ) • B'))
    (hd : (red p D).det = 0) (hu : (red p U).det ≠ 0) : False := by
  rw [red_det] at hd hu
  obtain ⟨h₁, h₂⟩ := strict_decrease hd hu h.2.1 (determinant_step ht hb)
  have hh := h.1.pull hT
  rw [hb] at hh
  exact (not_lt_of_ge (h.2.2 _ hh.divide.divide h₁)) h₂

end WY.IntForm
end

noncomputable section
namespace WY.IntForm
open Matrix

variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Group Γ] {p : ℕ}
  {ρ : Γ →* IM ι} {Q B A F : IM ι}

def step (p : ℕ) (Q : IM ι) : IM ι := Q * Q + (p : ℤ) • 1

theorem step_equivariant (h : Equivariance ρ Q) (p : ℕ) : Equivariance ρ (step p Q) := by
  intro g
  change step p Q * ρ g = ρ g * step p Q
  have hh := ((h g).mul_left (h g)).eq
  simp only [step, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, hh]

theorem step_red (p : ℕ) (Q : IM ι) : red p (step p Q) = red p Q * red p Q := by
  rw [step, map_add, red_p, add_zero, map_mul]

theorem complement_red (hq : red p Q * red p Q = red p Q) :
    red p (step p (1-Q)) = 1 - red p Q := by
  rw [step_red, map_sub, map_one, sub_mul, one_mul, mul_sub, mul_one, hq, sub_self, sub_zero]

theorem step_product (hq : red p Q * red p Q = red p Q) :
    ∃ U : IM ι, step p Q * step p (1-Q) = (p : ℤ) • U ∧ red p U = 1 := by
  have hh : red p (Q * (1-Q)) = 0 := by
    rw [map_mul, map_sub, map_one, mul_sub, mul_one, hq, sub_self]
  obtain ⟨E, he⟩ := red_zero hh
  have hc : Commute Q (1-Q) := by
    change Q * (1-Q) = (1-Q) * Q
    rw [mul_sub, sub_mul, one_mul, mul_one]
  have hs : Q * Q * ((1-Q)*(1-Q)) = (p : ℤ) • ((p : ℤ) • (E*E)) := by
    rw [← sq, ← sq, ← hc.mul_pow, he, sq, Matrix.smul_mul, Matrix.mul_smul]
  refine ⟨(p : ℤ) • (E*E) + Q*Q + step p (1-Q), ?_, ?_⟩
  · conv_lhs => lhs; unfold step
    rw [add_mul, Matrix.smul_mul, one_mul, smul_add, smul_add]
    rw [step, mul_add, hs, Matrix.mul_smul, mul_one]
  · rw [map_add, map_add, red_p, zero_add, map_mul, hq, complement_red hq, add_sub_cancel]

theorem complement_singular [Fact p.Prime] (hq : red p Q * red p Q = red p Q)
    (hn : red p Q ≠ 0) : (red p (step p (1-Q))).det = 0 := by
  rw [complement_red hq]
  by_contra hu
  have hh : (1 - red p Q) * red p Q = 0 := by rw [sub_mul, one_mul, hq, sub_self]
  apply hn
  exact (Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hu)).symm.trans
    (by rw [hh, mul_zero])

theorem step_pull (hb : Bᵀ = B) (ha : B * Q = (p : ℤ) • A)
    (hf : Qᵀ * A = (p : ℤ) • F) :
    ∃ B' : IM ι, (step p Q)ᵀ * B * step p Q = (p : ℤ) • ((p : ℤ) • B') := by
  have hat : Qᵀ * B = (p : ℤ) • Aᵀ := by
    simpa only [transpose_mul, hb, transpose_smul] using congrArg Matrix.transpose ha
  have hbt : B * step p Q = (p : ℤ) • (A * Q + B) := by
    rw [step, mul_add, ← mul_assoc, ha, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_add]
  have hbq : Qᵀ * (A*Q+B) = (p : ℤ) • (F * Q + Aᵀ) := by
    rw [mul_add, ← mul_assoc, hf, hat, Matrix.smul_mul, smul_add]
  refine ⟨Qᵀ * (F * Q + Aᵀ) + (A*Q+B), ?_⟩
  rw [mul_assoc, hbt, Matrix.mul_smul, step, transpose_add, transpose_mul, transpose_smul,
    transpose_one, add_mul, mul_assoc, hbq, Matrix.mul_smul, Matrix.smul_mul, one_mul]
  simp only [smul_add]

end WY.IntForm
end

noncomputable section
namespace WY.IntForm
open Matrix

variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Group Γ] {p : ℕ}
  {ρ : Γ →* IM ι} {B P Q C : IM ι}

structure Lift (ρ : Γ →* IM ι) (p : ℕ) (B P : IM ι) : Prop where
  equi : Equivariance ρ P
  zero : red p B * red p P = 0
  fixes : ∀ Y : PM p ι, red p B * Y = 0 → red p P * Y = Y

theorem Lift.square (hp : Lift ρ p B P) : red p P * red p P = red p P :=
  hp.fixes _ hp.zero

theorem Lift.ne_zero [Fact p.Prime] (hp : Lift ρ p B P) (hs : (red p B).det = 0) :
    red p P ≠ 0 := by
  obtain ⟨v, hv, hv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  let Y : PM p ι := Matrix.of fun i _ => v i
  have hY : red p B * Y = 0 := by
    ext i j
    exact congrFun hv₀ i
  intro he
  have hh := hp.fixes Y hY
  rw [he, zero_mul] at hh
  exact hv (funext fun i => congrArg (fun Z : PM p ι => Z i i) hh.symm)

theorem Lift.transpose_zero (hp : Lift ρ p B P) (hb : Good ρ B) :
    (red p P)ᵀ * red p B = 0 := by
  have he := congrArg Matrix.transpose hp.zero
  rw [transpose_mul, Matrix.transpose_zero, ← red_transpose p B, hb.1] at he
  exact he

theorem Lift.divide [Fact p.Prime] (hp : Lift ρ p B P) (hb : Good ρ B) :
    ∃ C : IM ι, Good ρ C ∧ Pᵀ * B * P = (p : ℤ) • C ∧
      (red p P)ᵀ * red p C = red p C := by
  obtain ⟨A, ha⟩ := red_zero (show red p (B*P) = 0 by rw [map_mul, hp.zero])
  have hc : Pᵀ * B * P = (p : ℤ) • (Pᵀ * A) := by
    rw [mul_assoc, ha, Matrix.mul_smul]
  refine ⟨Pᵀ * A, ?_, hc, ?_⟩
  · have hh := hb.pull hp.equi
    rw [hc] at hh
    exact hh.divide
  · rw [map_mul, red_transpose, ← mul_assoc, ← transpose_mul, hp.square]

theorem Lift.split_zero (hp : Lift ρ p B P) (hb : Good ρ B)
    (hc : (red p P)ᵀ * red p C = red p C) (hq : Lift ρ p (B+C) Q) :
    red p B * red p Q = 0 ∧ red p C * red p Q = 0 := by
  have hq₀ := hq.zero
  rw [map_add, add_mul] at hq₀
  have hh := congrArg (fun Y : PM p ι => (red p P)ᵀ * Y) hq₀

  rw [mul_add, ← mul_assoc, hp.transpose_zero hb, zero_mul, zero_add,
    ← mul_assoc, hc, mul_zero] at hh
  rw [hh, add_zero] at hq₀
  exact ⟨hq₀, hh⟩

theorem Lift.twice [Fact p.Prime] (hp : Lift ρ p B P) (hb : Good ρ B)
    (he : Pᵀ * B * P = (p : ℤ) • C) (hc : (red p P)ᵀ * red p C = red p C)
    (hq : Lift ρ p (B+C) Q) :
    ∃ A F : IM ι, B * Q = (p : ℤ) • A ∧ Qᵀ * A = (p : ℤ) • F := by
  obtain ⟨hbq, hcq⟩ := hp.split_zero hb hc hq
  obtain ⟨A, ha⟩ := red_zero (show red p (B*Q) = 0 by rw [map_mul, hbq])
  have hpq := hp.fixes _ hbq
  obtain ⟨E, he'⟩ := red_zero (show red p (P * Q - Q) = 0 by
    rw [map_sub, map_mul, hpq, sub_self])
  have hsum : C * Q = Pᵀ * A + Pᵀ * B * E := by
    apply p_cancel (p := p)
    calc
      _ = Pᵀ * B * (P*Q) := by rw [← mul_assoc, he, Matrix.smul_mul]
      _ = Pᵀ * B * (Q + (p : ℤ) • E) := by rw [← he', add_sub_cancel]
      _ = _ := by rw [mul_add, mul_assoc, ha, Matrix.mul_smul, Matrix.mul_smul, smul_add]
  have hpa : (red p P)ᵀ * red p A = 0 := by
    have hh := congrArg (red p) hsum
    rw [map_mul, hcq, map_add, map_mul, map_mul, map_mul, red_transpose,
      hp.transpose_zero hb, zero_mul, add_zero] at hh
    exact hh.symm
  have hqa : red p (Qᵀ * A) = 0 := by
    rw [map_mul, red_transpose]
    calc
      _ = (red p P * red p Q)ᵀ * red p A := by rw [hpq]
      _ = 0 := by rw [transpose_mul, mul_assoc, hpa, mul_zero]
  obtain ⟨F, hf⟩ := red_zero hqa
  exact ⟨A, F, ha, hf⟩

end WY.IntForm
end

noncomputable section
namespace WY.IntForm
open Matrix

variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Group Γ] {p : ℕ}
  {ρ : Γ →* IM ι} {B : IM ι}

theorem project [Fact p.Prime] (A : PM p ι) :
    ∃ P : PM p ι, A * P = 0 ∧ ∀ Y : PM p ι, A * Y = 0 → P * Y = Y := by
  let R := LinearMap.ker A.toLin'
  obtain ⟨L, hl⟩ := R.exists_isCompl
  refine ⟨LinearMap.toMatrix' (R.projection L hl), ?_, ?_⟩
  · apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    exact Submodule.projection_apply_mem hl v
  · intro Y hy
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    apply Submodule.projection_apply_of_mem_left hl
    change A *ᵥ (Y *ᵥ v) = 0
    rw [mulVec_mulVec, hy, zero_mulVec]

theorem Good.covariance (hb : Good ρ B) (g : Γ) :
    B * ρ g = (ρ g⁻¹)ᵀ * B := by
  symm
  calc
    _ = (ρ g⁻¹)ᵀ * ((ρ g)ᵀ * B * ρ g) := by rw [hb.2]
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← transpose_mul, ← map_mul, mul_inv_cancel,
        map_one, transpose_one, one_mul]

theorem Good.stable (hb : Good ρ B) (g : Γ) {Y : PM p ι} (hy : IntForm.red p B * Y = 0) :
    IntForm.red p B * (IntForm.red p (ρ g) * Y) = 0 := by
  rw [← mul_assoc, ← map_mul, hb.covariance, map_mul, mul_assoc, hy, mul_zero]

variable [Fintype Γ]

def reynolds (ρ : Γ →* IM ι) (A : IM ι) : IM ι := ∑ g, ρ g * A * ρ g⁻¹

theorem reynolds_equivariant (ρ : Γ →* IM ι) (A : IM ι) :
    Equivariance ρ (reynolds ρ A) := by
  intro g
  change (∑ u, ρ u * A * ρ u⁻¹) * ρ g = ρ g * ∑ u, ρ u * A * ρ u⁻¹
  rw [Matrix.sum_mul, Matrix.mul_sum]
  calc
    _ = ∑ u, ρ (g*u) * A * ρ (g*u)⁻¹ * ρ g :=
      (Equiv.sum_comp (Equiv.mulLeft g) (fun u => ρ u * A * ρ u⁻¹ * ρ g)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [show (g*u)⁻¹ = u⁻¹*g⁻¹ by simp, map_mul, map_mul]
      simp only [mul_assoc]
      rw [← map_mul ρ g⁻¹ g, inv_mul_cancel, map_one, mul_one]

theorem lift_exists [Fact p.Prime] (hΓ : ¬ p ∣ Nat.card Γ) (hb : Good ρ B) :
    ∃ P : IM ι, Lift ρ p B P := by
  obtain ⟨Y, hy, hy'⟩ := project (red p B)
  obtain ⟨A, ha⟩ := red_surjective p Y
  have hcard : (Fintype.card Γ : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, ← Nat.card_eq_fintype_card]
    exact hΓ
  let a : ℤ := (((Fintype.card Γ : ZMod p)⁻¹).val : ℤ)
  have ha' : (a : ZMod p) * (Fintype.card Γ : ZMod p) = 1 := by
    rw [show (a : ZMod p) = (Fintype.card Γ : ZMod p)⁻¹ from by
      simp only [a, Int.cast_natCast, ZMod.natCast_zmod_val], inv_mul_cancel₀ hcard]
  refine ⟨a • reynolds ρ A, ?_, ?_, ?_⟩
  · intro g
    change (a • reynolds ρ A) * ρ g = ρ g * (a • reynolds ρ A)
    rw [Matrix.smul_mul, Matrix.mul_smul, (reynolds_equivariant ρ A g).eq]
  · rw [red_smul, Matrix.mul_smul, reynolds, map_sum, Matrix.mul_sum]
    suffices (∑ g, red p B * red p (ρ g * A * ρ g⁻¹)) = 0 by rw [this, smul_zero]
    apply Finset.sum_eq_zero
    intro g _
    rw [map_mul, map_mul, ha, ← mul_assoc, hb.stable g hy, zero_mul]
  · intro X hx
    have hh (g : Γ) : red p (ρ g * A * ρ g⁻¹) * X = X := by
      rw [map_mul, map_mul, ha, mul_assoc, mul_assoc, hy' _ (hb.stable g⁻¹ hx),
        ← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_mul]
    rw [red_smul, Matrix.smul_mul, reynolds, map_sum, Matrix.sum_mul]
    simp only [hh, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod p), smul_smul, ha', one_smul]

end WY.IntForm
end

noncomputable section
namespace WY.IntForm
open Matrix

variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Group Γ] [Fintype Γ]

theorem start_exists (ρ : Γ →* IM ι) : ∃ B, Good ρ B ∧ B.det ≠ 0 := by
  refine ⟨∑ g : Γ, (ρ g)ᵀ * ρ g, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.transpose_sum]
    simp only [transpose_mul, transpose_transpose]
  · intro g
    rw [Matrix.mul_sum, Matrix.sum_mul]
    calc
      _ = ∑ u, (ρ (u*g))ᵀ * ρ (u*g) := by
        apply Finset.sum_congr rfl
        intro u _
        simp only [map_mul, transpose_mul, mul_assoc]
      _ = _ := Equiv.sum_comp (Equiv.mulRight g) (fun u => (ρ u)ᵀ * ρ u)
  · intro h
    obtain ⟨v, hv, hv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have he : (∑ g, (ρ g *ᵥ v) ⬝ᵥ (ρ g *ᵥ v)) = 0 := by
      calc
        _ = v ⬝ᵥ ((∑ g : Γ, (ρ g)ᵀ * ρ g) *ᵥ v) := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
          apply Finset.sum_congr rfl
          intro g _
          rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
        _ = 0 := by rw [hv₀, dotProduct_zero]
    have hn : ∀ g ∈ (Finset.univ : Finset Γ), 0 ≤ (ρ g *ᵥ v) ⬝ᵥ (ρ g *ᵥ v) := by
      intro g _
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp he 1 (Finset.mem_univ _)
    rw [map_one, one_mulVec] at hz
    exact hv (dotProduct_self_eq_zero.mp hz)

end WY.IntForm
end

noncomputable section
namespace WY.IntForm
open Matrix

variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Group Γ] [Fintype Γ]
  {p : ℕ} [Fact p.Prime]

theorem reduced_exists (ρ : Γ →* IM ι) (hΓ : ¬ p ∣ Nat.card Γ) :
    ∃ B : IM ι, Good ρ B ∧ (red p B).det ≠ 0 := by
  obtain ⟨B, hb⟩ := best_exists ρ p (start_exists ρ)
  obtain ⟨P, hp⟩ := lift_exists hΓ hb.1
  obtain ⟨C, hc, he, hpc⟩ := hp.divide hb.1
  have ha := hb.1.add hc
  refine ⟨B+C, ha, ?_⟩
  intro hs
  obtain ⟨Q, hq⟩ := lift_exists hΓ ha
  obtain ⟨A, F, hA, hF⟩ := hp.twice hb.1 he hpc hq
  obtain ⟨U, ht, hu⟩ := step_product hq.square
  obtain ⟨B', hb'⟩ := step_pull hb.1.1 hA hF
  exact hb.obstruction (step_equivariant hq.equi p) ht hb'
    (complement_singular hq.square (hq.ne_zero hs)) (by rw [hu, det_one]; exact one_ne_zero)

def castM (k : Type) [Field k] : IM ι →+* Matrix ι ι k :=
  (Int.castRingHom k).mapMatrix

theorem invariant_form (k : Type) [Field k] [CharP k p] (ρ : Γ →* IM ι)
    (hΓ : ¬ p ∣ Nat.card Γ) :
    ∃ A : Matrix ι ι k, Aᵀ = A ∧ A.det ≠ 0 ∧
      ∀ g : Γ, (castM k (ρ g))ᵀ * A * castM k (ρ g) = A := by
  obtain ⟨B, hb, hu⟩ := reduced_exists ρ hΓ
  have hcast (A : IM ι) : (castM k A)ᵀ = castM k Aᵀ := rfl
  refine ⟨castM k B, by rw [hcast, hb.1], ?_, fun g => ?_⟩
  · have hd : (castM k B).det = (B.det : k) := ((Int.castRingHom k).map_det B).symm
    rw [hd, Ne, CharP.intCast_eq_zero_iff k p]
    rw [red_det, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hu
    exact hu
  · rw [hcast, ← map_mul, ← map_mul, hb.2]

end WY.IntForm
end

noncomputable section
namespace WY
open Matrix

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G}

abbrev coSpace (G : Set (M k n)) := Submodule.span k (Set.range (coVec (G := G)))

theorem co_retract [IsAlgClosed k] (h : GroupData G) :
    ∃ P : (Fin n → ℤ) →ₗ[ℤ] coSubmodule h, ∀ w : coSubmodule h, P w.val = w := by
  let L := coSubmodule h
  have : Module.Free ℤ ((Fin n → ℤ) ⧸ L) := WG.co_free h
  obtain ⟨r, hr⟩ := Module.projective_lifting_property L.mkQ LinearMap.id L.mkQ_surjective
  let f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := LinearMap.id - r.comp L.mkQ
  have hf (x : Fin n → ℤ) : f x ∈ L := by
    have hh : L.mkQ (r (L.mkQ x)) = L.mkQ x := DFunLike.congr_fun hr (L.mkQ x)
    change x - r (L.mkQ x) ∈ L
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hh, sub_self]
  refine ⟨f.codRestrict L hf, fun w => Subtype.ext ?_⟩
  have hw : L.mkQ w.val = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact w.property
  change w.val - r (L.mkQ w.val) = w.val
  rw [hw, map_zero, sub_zero]

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι]

def intRep [Infinite k] (e : coSubmodule h ≃ₗ[ℤ] (ι → ℤ)) :
    ↥(WG h) →* IntForm.IM ι where
  toFun σ := LinearMap.toMatrix'
    (e.toLinearMap.comp ((actLinear σ).comp e.symm.toLinearMap))
  map_one' := by
    apply Matrix.mulVec_injective
    funext v
    rw [LinearMap.toMatrix'_mulVec, one_mulVec]
    change e (act (1 : ↥(WG h)) (e.symm v)) = v
    exact (congrArg e (act_one (h := h) (e.symm v))).trans (e.apply_symm_apply v)
  map_mul' := by
    intro σ τ
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec]
    simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact congrArg e (act_mul σ τ (e.symm v))

theorem intRep_apply [Infinite k] (e : coSubmodule h ≃ₗ[ℤ] (ι → ℤ))
    (σ : ↥(WG h)) (w : Co G) :
    intRep e σ *ᵥ e w = e (act σ w) := by
  change LinearMap.toMatrix'
    (e.toLinearMap.comp ((actLinear σ).comp e.symm.toLinearMap)) *ᵥ e w = _
  rw [LinearMap.toMatrix'_mulVec]
  exact congrArg (fun u => e (actLinear σ u)) (e.symm_apply_apply w)

def vecCast (k : Type) [Field k] (v : ι → ℤ) : ι → k := fun i => (v i : k)

def linearCast (k : Type) [Field k] (f : (ι → ℤ) →ₗ[ℤ] (ι' → ℤ)) :
    Matrix ι' ι k := (LinearMap.toMatrix' f).map (Int.castRingHom k)

omit [DecidableEq ι] in
theorem map_mulVec_int (k : Type) [Field k] (A : Matrix ι' ι ℤ) (v : ι → ℤ) :
    A.map (Int.castRingHom k) *ᵥ vecCast k v = vecCast k (A *ᵥ v) := by
  funext i
  exact ((Int.castRingHom k).map_mulVec A v i).symm

theorem linearCast_apply (k : Type) [Field k] (f : (ι → ℤ) →ₗ[ℤ] (ι' → ℤ)) (v : ι → ℤ) :
    linearCast k f *ᵥ vecCast k v = vecCast k (f v) := by
  rw [linearCast, map_mulVec_int, LinearMap.toMatrix'_mulVec]

theorem castM_apply (k : Type) [Field k] (A : IntForm.IM ι) (v : ι → ℤ) :
    IntForm.castM k A *ᵥ vecCast k v = vecCast k (A *ᵥ v) :=
  map_mulVec_int k A v

theorem co_matrix [IsAlgClosed k] (e : coSubmodule h ≃ₗ[ℤ] (ι → ℤ)) :
    ∃ R : Matrix ι (Fin n) k,
      (∀ w : Co G, R *ᵥ coVec w = vecCast k (e w)) ∧
      (∀ x ∈ coSpace G, R *ᵥ x = 0 → x = 0) ∧
      (∀ σ : ↥(WG h), ∀ x ∈ coSpace G,
        R *ᵥ fieldAct σ x = IntForm.castM k (intRep e σ) *ᵥ (R *ᵥ x)) := by
  obtain ⟨P, hP⟩ := co_retract h
  let R := linearCast k (e.toLinearMap.comp P)
  let S := linearCast k ((coSubmodule h).subtype.comp e.symm.toLinearMap)
  have hr (w : Co G) : R *ᵥ coVec w = vecCast k (e w) := by
    change R *ᵥ vecCast k w.val = _
    unfold R
    rw [linearCast_apply, LinearMap.comp_apply, hP w]
    rfl
  have hs (x : Fin n → k) (hx : x ∈ coSpace G) : S *ᵥ (R *ᵥ x) = x := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      rw [hr]
      unfold S
      rw [linearCast_apply, LinearMap.comp_apply]
      exact congrArg (fun u => vecCast k ((coSubmodule h).subtype u)) (e.symm_apply_apply w)
    | zero => rw [mulVec_zero, mulVec_zero]
    | add x y _ _ hx hy => rw [mulVec_add, mulVec_add, hx, hy]
    | smul a x _ hx => rw [mulVec_smul, mulVec_smul, hx]
  refine ⟨R, hr, fun x hx he => ?_, fun σ x hx => ?_⟩
  · simpa only [he, mulVec_zero] using (hs x hx).symm
  · induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      change R *ᵥ coVec (act σ w) = _
      rw [hr, hr, castM_apply, intRep_apply]
    | zero => rw [map_zero, mulVec_zero, mulVec_zero]
    | add x y _ _ hx hy => rw [map_add, mulVec_add, mulVec_add, mulVec_add, hx, hy]
    | smul a x _ hx => rw [map_smul, mulVec_smul, mulVec_smul, mulVec_smul, hx]

end WY
end

noncomputable section
namespace WY
open Matrix

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G}
  {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem form_pull_apply (A : Matrix ι ι k) (R : Matrix ι ι' k) (x y : ι' → k) :
    x ⬝ᵥ ((Rᵀ * A * R) *ᵥ y) = (R *ᵥ x) ⬝ᵥ (A *ᵥ (R *ᵥ y)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

variable [DecidableEq ι]

omit [Fintype ι] in
theorem vecCast_single (k : Type) [Field k] (i : ι) :
    vecCast k (Pi.single i 1) = Pi.single i 1 := by
  funext j
  simp [vecCast, Pi.single_apply]

theorem tor_form_aux [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hp : ¬ p ∣ Nat.card ↥(W G)) (e : coSubmodule h ≃ₗ[ℤ] (ι → ℤ)) :
    ∃ B : M k n, Bᵀ = B ∧
      (∀ x ∈ coSpace G, (∀ y ∈ coSpace G, x ⬝ᵥ (B *ᵥ y) = 0) → x = 0) ∧
      (∀ σ : ↥(WG h), ∀ x ∈ coSpace G, ∀ y ∈ coSpace G,
        fieldAct σ x ⬝ᵥ (B *ᵥ fieldAct σ y) = x ⬝ᵥ (B *ᵥ y)) := by
  classical
  have := wg_finite h
  let _ := Fintype.ofFinite ↥(WG h)
  obtain ⟨R, hr, hr₀, hrσ⟩ := co_matrix e
  obtain ⟨A, ha, ha₀, haσ⟩ :=
    IntForm.invariant_form k (intRep e) (show ¬ p ∣ Nat.card ↥(WG h) by rwa [wg_card])
  refine ⟨Rᵀ * A * R, ?_, ?_, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, ha, Matrix.mul_assoc]
  · intro x hx hxy
    apply hr₀ x hx
    apply Matrix.mulVec_injective_of_det_ne_zero ha₀
    rw [mulVec_zero]
    funext i
    let w : Co G := e.symm (Pi.single i 1)
    have hy := hxy (coVec w) (Submodule.subset_span (Set.mem_range_self w))
    have hw : e w = Pi.single i 1 := e.apply_symm_apply _
    rw [form_pull_apply, hr, hw, vecCast_single, dotProduct_mulVec, dotProduct_single_one] at hy
    rw [← vecMul_transpose, ha]
    exact hy
  · intro σ x hx y hy
    rw [form_pull_apply, form_pull_apply, hrσ σ x hx, hrσ σ y hy, ← form_pull_apply, haσ]

theorem tor_form [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (h : GroupData G) (hp : ¬ p ∣ Nat.card ↥(W G)) :
    ∃ B : M k n, Bᵀ = B ∧
      (∀ x ∈ coSpace G, (∀ y ∈ coSpace G, x ⬝ᵥ (B *ᵥ y) = 0) → x = 0) ∧
      (∀ σ : ↥(WG h), ∀ x ∈ coSpace G, ∀ y ∈ coSpace G,
        fieldAct σ x ⬝ᵥ (B *ᵥ fieldAct σ y) = x ⬝ᵥ (B *ᵥ y)) :=
  tor_form_aux hp (Module.finBasis ℤ (coSubmodule h)).equivFun

end WY
end

noncomputable section
namespace WY
open WG Matrix

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

def vec (x : M k n) : Fin n → k := fun i => x i i

theorem vec_diagonal (u : Fin n → k) : vec (diagonal u) = u := by
  ext i
  simp [vec]

theorem diagonal_diag (u : Fin n → k) : WY.diag (diagonal u) := by
  intro i j he
  simp [he]

theorem d_symm (A : M k n) (hA : Aᵀ = A) (u v : Fin n → k) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

def diagCoeff (A : M k n) : Coeff k n := fun i j =>
  if i.1 = i.2 then if j.1 = j.2 then A i.1 j.1 else 0 else 0

theorem diagCoeff_apply (A : M k n) (x y : M k n) :
    pair (diagCoeff A) x y = vec x ⬝ᵥ (A *ᵥ vec y) := by
  simp only [pair, diagCoeff, Fintype.sum_prod_type, ite_mul, zero_mul,
    vec, dotProduct, mulVec, Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.ite_sum_zero]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def diagQ (A : M k n) : P k n :=
  ∑ i : Fin n, ∑ j : Fin n,
    MvPolynomial.C (A i j) * MvPolynomial.X (i,i) * MvPolynomial.X (j,j)

theorem diagQ_apply (A : M k n) (x : M k n) :
    MvPolynomial.eval (coords x) (diagQ A) = vec x ⬝ᵥ (A *ᵥ vec x) := by
  simp only [diagQ, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    coords, vec, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem qterm_diagQ [Infinite k] (A : M k n) (x : M k n) :
    qterm (diagQ A) x = vec x ⬝ᵥ (A *ᵥ vec x) := by
  have he : ray x (diagQ A) = Polynomial.C (vec x ⬝ᵥ (A *ᵥ vec x)) * Polynomial.X ^ 2 := by
    apply Polynomial.funext
    intro c
    have hs : vec (c • x) = c • vec x := rfl
    rw [ray_eval, diagQ_apply, hs, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  rw [qterm, he, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]

theorem polar_diagQ [Infinite k] (A : M k n) (hA : Aᵀ = A) (x y : M k n) :
    qterm (diagQ A) (x+y) - qterm (diagQ A) x - qterm (diagQ A) y =
      2 * (vec x ⬝ᵥ (A *ᵥ vec y)) := by
  have hxy : vec (x+y) = vec x + vec y := rfl
  rw [qterm_diagQ, qterm_diagQ, qterm_diagQ, hxy, mulVec_add, add_dotProduct,
    dotProduct_add, dotProduct_add, d_symm A hA (vec y) (vec x)]
  ring

def weyl (h : GroupData G) (g : Norm G) : ↥(WY.WG h) := ⟨onT h g,⟨g,rfl⟩⟩

theorem coSpace_normal [Infinite k] (h : GroupData G) (g : Norm G)
    {x : Fin n → k} (hx : x ∈ coSpace G) :
    g.val * diagonal x * g.val⁻¹ = diagonal (fieldAct (weyl h g) x) := by
  have he (i j : Fin n) (hne : g.val i j ≠ 0) : fieldAct (weyl h g) x i = x j := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w,rfl⟩ := hy
      have hcoord : w.val (coord (weyl h g) i) = w.val j := by
        apply zpow_eq_ext (k:=k)
        intro c
        have e := WG.normal_coord h g (coPt w c) i j hne
        simpa only [coPt, pt, diagonal_apply_eq, weyl] using e
      rw [fieldAct_apply, coVec, coVec, hcoord]
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, Pi.add_apply, Pi.add_apply, hu, hv]
    | smul a u _ hu => rw [map_smul, Pi.smul_apply, Pi.smul_apply, hu]
  have hm : g.val * diagonal x = diagonal (fieldAct (weyl h g) x) * g.val := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hzero : g.val i j = 0
    · rw [hzero, zero_mul, mul_zero]
    rw [he i j hzero, mul_comm]
  rw [hm, Matrix.mul_nonsing_inv_cancel_right _ _ (h.det g.property.1)]

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ}

def torLie (G : Set (M k n)) (x : M k n) := lie G x ∧ diag x

def leviLie (G : Set (M k n)) (w : Fin n → ℤ) (x : M k n) := lie G x ∧ block w x

def centerLie (G : Set (M k n)) (w : Fin n → ℤ) (x : M k n) :=
  leviLie G w x ∧ ∀ y, leviLie G w y → Commute x y

def InvPair (G : Set (M k n)) (b : Coeff k n) :=
  ∀ x y, lie G x → lie G y → pair b x y = pair b y x ∧
    ∀ g ∈ G, pair b (g*x*g⁻¹) (g*y*g⁻¹) = pair b x y

def Perfect (b : Coeff k n) (U : M k n → Prop) :=
  ∀ x, U x → (∀ y, U y → pair b x y = 0) → x = 0

def RootNonzero (G : Set (M k n)) :=
  ∀ y, lie G y → ∀ i j, i ≠ j → y i j ≠ 0 → ∃ w, co G w ∧ (w i : k) ≠ (w j : k)

def RootReflection (G : Set (M k n)) :=
  ∀ y, lie G y → ∀ i j, i ≠ j → y i j ≠ 0 →
    ∃ g, normal G g ∧ ∀ w, co G w → ((∀ c : kˣ, Commute g (pt w c)) ↔ w i = w j)

def InvPoly (S V : M k n → Prop) (f : P k n) :=
  ∀ g x, S g → V x → MvPolynomial.eval (coords (g*x*g⁻¹)) f = MvPolynomial.eval (coords x) f

def Restrict (G : Set (M k n)) :=
  ∀ w, co G w →
    let L := fun x => x ∈ G ∧ block w x
    let N := fun g => L g ∧ normal G g
    (∀ f, InvPoly L (leviLie G w) f → (∀ x, torLie G x → MvPolynomial.eval (coords x) f = 0) →
      ∀ x, leviLie G w x → MvPolynomial.eval (coords x) f = 0) ∧
    ∀ f, InvPoly N (torLie G) f → ∃ a, InvPoly L (leviLie G w) a ∧
      ∀ x, torLie G x → MvPolynomial.eval (coords x) a = MvPolynomial.eval (coords x) f

variable {G : Set (M k n)}

theorem Restrict.extend (h : GroupData G) (hr : Restrict G) (f : P k n)
    (hf : InvPoly (normal G) (torLie G) f) :
    ∃ a : P k n, InvPoly (· ∈ G) (lie G) a ∧
      ∀ x, torLie G x → MvPolynomial.eval (coords x) a = MvPolynomial.eval (coords x) f := by
  have bl (x : M k n) : block 0 x := fun _ _ he => (he rfl).elim
  obtain ⟨a,ha,e⟩ := (hr 0 h.co_zero).2 f (fun g x hg hx => hf g x hg.2 hx)
  exact ⟨a,fun g x hg hx => ha g x ⟨hg,bl g⟩ ⟨hx,bl x⟩,e⟩

theorem torLie.add {x y : M k n} (hx : torLie G x) (hy : torLie G y) :
    torLie G (x+y) :=
  ⟨lie_plus hx.1 hy.1, fun i j he => by rw [Matrix.add_apply, hx.2 i j he, hy.2 i j he, zero_add]⟩

theorem torLie.smul (h : GroupData G) {x : M k n} (hx : torLie G x) (a : k) :
    torLie G (a • x) :=
  ⟨lie_scale h hx.1 a, fun i j he => by rw [Matrix.smul_apply, hx.2 i j he, smul_zero]⟩

theorem inv_qterm [Infinite k] (h : GroupData G) (f : P k n)
    (hf : InvPoly (· ∈ G) (lie G) f)
    (g : M k n) (hg : g ∈ G) (x : M k n) (hx : lie G x) :
    qterm f (g*x*g⁻¹) = qterm f x := by
  apply qterm_eq
  intro c
  simpa only [Matrix.mul_smul, Matrix.smul_mul] using hf g (c • x) hg (lie_scale h hx c)

theorem extend_qterm [Infinite k] (h : GroupData G) (hr : Restrict G) (f : P k n)
    (hf : InvPoly (normal G) (torLie G) f) :
    ∃ b : Coeff k n, InvPair G b ∧
      ∀ x y, torLie G x → torLie G y →
        pair b x y = qterm f (x+y) - qterm f x - qterm f y := by
  obtain ⟨a,ha,he⟩ := hr.extend h f hf
  obtain ⟨b,hs,hb⟩ := qterm_pair a
  refine ⟨b, fun x y hx hy => ⟨hs x y, fun g hg => ?_⟩, fun x y hx hy => ?_⟩
  · rw [hb, hb, ← Matrix.add_mul, ← Matrix.mul_add,
      inv_qterm h a ha g hg _ (lie_plus hx hy),
      inv_qterm h a ha g hg _ hx, inv_qterm h a ha g hg _ hy]
  · have eq (z : M k n) (hz : torLie G z) : qterm a z = qterm f z :=
      qterm_eq fun c => he _ (hz.smul h c)
    rw [hb, eq _ (hx.add hy), eq _ hx, eq _ hy]

end WY
end

noncomputable section
namespace WY
open WG Matrix

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G}

theorem pair_smul_right (b : Coeff k n) (x y : M k n) (c : k) :
    pair b x (c • y) = c * pair b x y := by
  simp only [pair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def pairDiag (b : Coeff k n) (x : M k n) : (Fin n → k) →ₗ[k] k where
  toFun v := pair b x (diagonal v)
  map_add' u v := by
    change pair b x (diagonal (fun i => u i + v i)) = _
    rw [← Matrix.diagonal_add, pair_add_right]
  map_smul' c u := by
    rw [Matrix.diagonal_smul, pair_smul_right]
    rfl

theorem fieldAct_mem (σ : ↥(WY.WG h)) {v : Fin n → k} (hv : v ∈ coSpace G) :
    fieldAct σ v ∈ coSpace G := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact Submodule.subset_span (Set.mem_range_self (f := coVec) (act σ w))
  | zero => rw [map_zero]; exact (coSpace G).zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact (coSpace G).add_mem ha hb
  | smul c _ _ ha => rw [map_smul]; exact (coSpace G).smul_mem c ha

theorem fieldAct_mul [Infinite k] (σ τ : ↥(WY.WG h)) {v : Fin n → k}
    (hv : v ∈ coSpace G) :
    fieldAct (σ*τ) v = fieldAct σ (fieldAct τ v) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact congrArg coVec (act_mul σ τ w)
  | zero => rw [map_zero, map_zero, map_zero]
  | add _ _ _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul c _ _ ha => rw [map_smul, map_smul, map_smul, ha]

variable (H : Subgroup ↥(WY.WG h)) [Fintype H]

def avgVec (v : Fin n → k) := ∑ σ : H, fieldAct σ.val v

theorem avgVec_mem {v : Fin n → k} (hv : v ∈ coSpace G) : avgVec H v ∈ coSpace G :=
  (coSpace G).sum_mem fun σ _ => fieldAct_mem σ.val hv

theorem avgVec_fixed [Infinite k] {v : Fin n → k} (hv : v ∈ coSpace G) (σ : H) :
    fieldAct σ.val (avgVec H v) = avgVec H v := by
  rw [avgVec, map_sum]
  calc
    _ = ∑ τ : H, fieldAct (σ * τ).val v :=
      Finset.sum_congr rfl fun τ _ => (fieldAct_mul σ.val τ.val hv).symm
    _ = _ := Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : H => fieldAct τ.val v)

theorem avgVec_test {p : ℕ} [CharP k p] (hp : ¬ p ∣ Nat.card ↥(W G))
    (v : Fin n → k) (F : (Fin n → k) →ₗ[k] k)
    (hF : ∀ σ : H, F (fieldAct σ.val v) = F v) (hz : F (avgVec H v) = 0) :
    F v = 0 := by
  simp only [avgVec, map_sum, hF, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hz
  exact (mul_eq_zero.mp hz).resolve_left (subgroup_card_ne_zero H hp)

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G}

theorem commute_iff_conj (h : GroupData G) (g : Norm G) (x : M k n) :
    Commute g.val x ↔ g.val * x * g.val⁻¹ = x := by
  constructor
  · intro hx
    rw [hx.eq, Matrix.mul_nonsing_inv_cancel_right _ _ (h.det g.property.1)]
  · intro he
    have e := congrArg (fun y => y * g.val) he
    change g.val * x = x * g.val
    simpa only [Matrix.nonsing_inv_mul_cancel_right _ _ (h.det g.property.1)] using e

theorem act_fixed_iff [Infinite k] (h : GroupData G) (g : Norm G) (w : Co G) :
    act (weyl h g) w = w ↔ ∀ c : kˣ, Commute g.val (pt w.val c) := by
  constructor
  · intro he c
    apply (commute_iff_conj h g _).mpr
    exact congrArg Subtype.val ((act_coPt (weyl h g) w c).trans
      (congrArg (fun a : Co G => coPt a c) he))
  · intro he
    apply coPt_ext
    intro c
    rw [← act_coPt]
    exact Subtype.ext ((commute_iff_conj h g _).mp (he c))

def projectDiff (u : Fin n → k) (i j : Fin n) : (Fin n → k) →ₗ[k] (Fin n → k) where
  toFun v := (u i - u j) • v - (v i - v j) • u
  map_add' x y := by
    ext a
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' a x := by
    ext b
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem projectDiff_fixed (h : GroupData G) (σ : ↥(WY.WG h)) (i j : Fin n)
    (hs : ∀ w : Co G, w.val i = w.val j → act σ w = w) (u v : Co G) :
    fieldAct σ (projectDiff (coVec u) i j (coVec v)) =
      projectDiff (coVec u) i j (coVec v) := by
  let a := u.val i - u.val j
  let b := v.val i - v.val j
  let w : Co G := ⟨a • v.val + (-b) • u.val,
    h.co_add (h.co_zsmul a v.property) (h.co_zsmul (-b) u.property)⟩
  have hw : w.val i = w.val j := by
    simp only [w, a, b, Pi.add_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, Int.cast_id]
    ring
  have he : projectDiff (coVec u) i j (coVec v) = coVec w := by
    ext r
    change ((_ - _) • coVec v - (_ - _) • coVec u) r = _
    simp only [coVec, w, a, b, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    simp only [smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_sub]
    ring
  rw [he]
  exact congrArg coVec (hs w hw)

theorem fieldAct_fixed_of_eq (h : GroupData G) (σ : ↥(WY.WG h)) (i j : Fin n)
    (hs : ∀ w : Co G, w.val i = w.val j → act σ w = w)
    (u : Co G) (hu : coVec u i ≠ coVec u j)
    {x : Fin n → k} (hx : x ∈ coSpace G) (he : x i = x j) :
    fieldAct σ x = x := by
  let R := projectDiff (coVec u) i j
  have hr (y : Fin n → k) (hy : y ∈ coSpace G) : fieldAct σ (R y) = R y := by
    induction hy using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨w,rfl⟩ := ha
      exact projectDiff_fixed h σ i j hs u w
    | zero => rw [map_zero, map_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | smul c a _ ha => rw [map_smul, map_smul, ha]
  have hR : R x = (coVec u i - coVec u j) • x := by
    change _ - (x i - x j) • coVec u = _
    rw [he, sub_self, zero_smul, sub_zero]
  have hv := hr x hx
  rw [hR, map_smul] at hv
  exact (smul_right_inj (sub_ne_zero.mpr hu)).mp hv

end WY
end

noncomputable section
namespace WY
open WG Matrix

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

theorem tor_diag_eq {x : M k n} (hx : torLie G x) : x = diagonal (vec x) :=
  diag_eq hx.2

theorem diagonal_commute {x y : M k n} (hx : WY.diag x) (hy : WY.diag y) :
    Commute x y := by
  change x * y = y * x
  rw [diag_eq hx, diag_eq hy, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => mul_comm _ _)

theorem invPair_diag (h : GroupData G) (hd : ∀ g ∈ G, WY.diag g)
    {A : M k n} (hA : Aᵀ = A) :
    InvPair G (diagCoeff A) := by
  have ha (x : M k n) (hx : lie G x) : WY.diag x := fun i j he =>
    lie_zero_coord hx (fun g hg => hd g hg i j he)
  have he (x : M k n) (hx : lie G x) (g : M k n) (hg : g ∈ G) :
      g*x*g⁻¹ = x := by
    rw [(diagonal_commute (hd g hg) (ha x hx)).eq,
      Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hg)]
  intro x y hx hy
  exact ⟨by rw [diagCoeff_apply, diagCoeff_apply, d_symm A hA],
    fun g hg => by rw [he x hx g hg, he y hy g hg]⟩

variable [IsAlgClosed k]

theorem tor_mem (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) {x : M k n} (hx : torLie G x) :
    vec x ∈ coSpace G := by
  apply (co_iff_lie h hi hc ht hm (vec x)).mpr
  rw [← tor_diag_eq hx]
  exact hx.1

theorem tor_normal (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (g : Norm G)
    (x : M k n) (hx : torLie G x) :
    g.val * x * g.val⁻¹ = diagonal (fieldAct (weyl h g) (vec x)) := by
  have hv := tor_mem h hi hc ht hm hx
  exact (congrArg (fun v => g.val * v * g.val⁻¹) (tor_diag_eq hx)).trans (coSpace_normal h g hv)

theorem diagQ_inv (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (A : M k n)
    (hW : ∀ σ : ↥(WY.WG h), ∀ u ∈ coSpace G, ∀ v ∈ coSpace G,
      fieldAct σ u ⬝ᵥ (A *ᵥ fieldAct σ v) = u ⬝ᵥ (A *ᵥ v)) :
    InvPoly (normal G) (torLie G) (diagQ A) := by
  intro g x hg hx
  have hv := tor_mem h hi hc ht hm hx
  let a : Norm G := ⟨g,hg⟩
  have he : g * x * g⁻¹ = diagonal (fieldAct (weyl h a) (vec x)) :=
    tor_normal h hi hc ht hm a x hx
  rw [diagQ_apply, diagQ_apply, he, vec_diagonal]
  exact hW (weyl h a) (vec x) hv (vec x) hv

theorem tor_perfect (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (A : M k n)
    (hA : ∀ u ∈ coSpace G, (∀ v ∈ coSpace G, u ⬝ᵥ (A *ᵥ v) = 0) → u = 0)
    (b : Coeff k n) (c : k) (hc' : c ≠ 0)
    (hb : ∀ x y, torLie G x → torLie G y → pair b x y = c * (vec x ⬝ᵥ (A *ᵥ vec y))) :
    Perfect b (torLie G) := by
  intro x hx hy
  have hz : vec x = 0 := by
    apply hA _ (tor_mem h hi hc ht hm hx)
    intro v hv
    have hv' : torLie G (diagonal v) :=
      ⟨(co_iff_lie h hi hc ht hm v).mp hv, diagonal_diag v⟩
    have he := hy _ hv'
    rw [hb _ _ hx hv', vec_diagonal] at he
    exact (mul_eq_zero.mp he).resolve_left hc'
  rw [tor_diag_eq hx, hz]
  exact diagonal_zero

theorem lie_form {p : ℕ} [Fact p.Prime] [CharP k p] (h : GroupData G)
    (hi : irred G) (hc : closed G) (ht : torusParam G) (hm : maxT G)
    (hp : ¬ p ∣ Nat.card ↥(W G)) (h₂ : p = 2 → ∀ g ∈ G, WY.diag g) (hr : Restrict G) :
    ∃ b : Coeff k n, InvPair G b ∧ Perfect b (torLie G) := by
  obtain ⟨A,hs,hA,hW⟩ := tor_form h hp
  by_cases h2 : p = 2
  · exact ⟨diagCoeff A, invPair_diag h (h₂ h2) hs,
      tor_perfect h hi hc ht hm A hA _ 1 one_ne_zero
        (fun x y _ _ => by rw [one_mul, diagCoeff_apply])⟩
  have hne : (2 : k) ≠ 0 := by
    intro he
    have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using he)
    exact h2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdiv)
  obtain ⟨b,hb,he⟩ := extend_qterm h hr _ (diagQ_inv h hi hc ht hm A hW)
  exact ⟨b, hb, tor_perfect h hi hc ht hm A hA _ _ hne
    (fun x y hx hy => (he x y hx hy).trans (polar_diagQ A hs x y))⟩

end WY
end

noncomputable section
namespace WY
open WG Matrix

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {G : Set (M k n)}

theorem tor_comm_iff (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (g : Norm G)
    {x : M k n} (hx : torLie G x) :
    Commute g.val x ↔ fieldAct (weyl h g) (vec x) = vec x := by
  rw [commute_iff_conj h g, tor_normal h hi hc ht hm g x hx]
  constructor
  · intro e
    simpa only [vec_diagonal] using congrArg vec e
  · intro he
    rw [he, ← tor_diag_eq hx]

theorem sep_of_commute {p : ℕ} [CharP k p] (h : GroupData G)
    (hi : irred G) (hc : closed G) (ht : torusParam G) (hm : maxT G)
    (hp : ¬ p ∣ Nat.card ↥(W G)) (g : Norm G)
    (i j : Fin n) (hs : ∀ w : Co G, act (weyl h g) w = w → w.val i = w.val j)
    {x : M k n} (hx : torLie G x) (he : Commute g.val x) : x i i = x j j := by
  let H := torStab h x
  have hsx : vec x ∈ Submodule.span k
      (coVec '' {w : Co G | ∀ σ : H, act σ.val w = w}) :=
    span_fixed H hp (vec x) (tor_mem h hi hc ht hm hx)
      (torStab_spec h hi hc ht hm hx.1 hx.2)
  let σ : H := ⟨weyl h g,g,rfl,he⟩
  have heq (u : Fin n → k)
      (hu : u ∈ Submodule.span k (coVec '' {w : Co G | ∀ τ : H, act τ.val w = w})) :
      u i = u j := by
    induction hu using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨w,hw,rfl⟩ := ha
      rw [coVec, coVec, hs w (hw σ)]
    | zero => rfl
    | add a b _ _ ha hb => rw [Pi.add_apply, Pi.add_apply, ha, hb]
    | smul c a _ ha => rw [Pi.smul_apply, Pi.smul_apply, ha]
  exact heq _ hsx

theorem root_commute {p : ℕ} [CharP k p] (h : GroupData G)
    (hi : irred G) (hc : closed G) (ht : torusParam G) (hm : maxT G)
    (hp : ¬ p ∣ Nat.card ↥(W G)) (hn : RootNonzero G) (hr : RootReflection G)
    {y : M k n} (hy : lie G y) {i j : Fin n} (hij : i ≠ j) (hnz : y i j ≠ 0) :
    ∃ g : Norm G, (∀ w, co G w → ((∀ c : kˣ, Commute g.val (pt w c)) ↔ w i = w j)) ∧
      ∀ x, torLie G x → (Commute g.val x ↔ x i i = x j j) := by
  obtain ⟨a,ha,hs⟩ := hr y hy i j hij hnz
  let g : Norm G := ⟨a,ha⟩
  obtain ⟨v,hv,hne⟩ := hn y hy i j hij hnz
  have hw (w : Co G) : act (weyl h g) w = w ↔ w.val i = w.val j :=
    (act_fixed_iff h g w).trans (hs w.val w.property)
  refine ⟨g,hs,fun x hx => ⟨sep_of_commute h hi hc ht hm hp g i j
    (fun w => (hw w).mp) hx,fun he => ?_⟩⟩
  apply (tor_comm_iff h hi hc ht hm g hx).mpr
  exact fieldAct_fixed_of_eq h (weyl h g) i j (fun w => (hw w).mpr)
    ⟨v,hv⟩ hne (tor_mem h hi hc ht hm hx) he

end WY
end

noncomputable section
namespace WY
open WG Matrix

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}

theorem diag_block {x : M k n} (hd : WY.diag x) (w : Fin n → ℤ) : block w x :=
  fun i j he => hd i j (fun e => he (congrArg w e))

theorem center_tor [Infinite k] (h : GroupData G) (hn : RootNonzero G)
    {x : M k n} (hx : centerLie G w x) : torLie G x := by
  refine ⟨hx.1.1,fun i j hij => ?_⟩
  by_contra he
  obtain ⟨v,hv,hne⟩ := hn x hx.1.1 i j hij he
  let a : Co G := ⟨v,hv⟩
  have hd := diagonal_diag (coVec a)
  have hp := hx.2 _ ⟨co_lie h a, diag_block hd w⟩
  have heq := (diag_comm hd).mp hp i j he
  rw [diagonal_apply_eq, diagonal_apply_eq] at heq
  exact hne heq

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

theorem fixed_center (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hp : ¬ p ∣ Nat.card ↥(W G))
    (hn : RootNonzero G) (hr : RootReflection G)
    {x y : M k n} (hx : centerLie G w x) (hy : torLie G y)
    (hfix : ∀ σ : torStab h x, fieldAct σ.val (vec y) = vec y) : centerLie G w y := by
  have hx' := center_tor h hn hx
  refine ⟨⟨hy.1,diag_block hy.2 w⟩, fun z hz => Commute.symm ?_⟩
  apply (diag_comm hy.2).mpr
  intro i j he
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨g,_,hg⟩ := root_commute h hi hc ht hm hp hn hr hz.1 hij he
  have heq := (diag_comm hx'.2).mp (hx.2 z hz).symm i j he
  let σ : torStab h x := ⟨weyl h g,g,rfl,(hg x hx').mpr heq⟩
  exact (hg y hy).mp ((tor_comm_iff h hi hc ht hm g hy).mpr (hfix σ))

theorem fixed_pair (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G)
    {x y : M k n} (hx : torLie G x) (hy : torLie G y)
    {b : Coeff k n} (hb : InvPair G b) (σ : torStab h x) :
    pairDiag b x (fieldAct σ.val (vec y)) = pairDiag b x (vec y) := by
  obtain ⟨g,hg,hgx⟩ := σ.property
  have he : weyl h g = σ.val := Subtype.ext hg
  have hi' := (hb x y hx.1 hy.1).2 g.val g.property.1
  rw [(commute_iff_conj h g x).mp hgx, tor_normal h hi hc ht hm g y hy, he] at hi'
  exact hi'.trans (congrArg (pair b x) (tor_diag_eq hy))

theorem center_perfect (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hp : ¬ p ∣ Nat.card ↥(W G))
    (hn : RootNonzero G) (hr : RootReflection G)
    {b : Coeff k n} (hb : InvPair G b) (hp' : Perfect b (torLie G)) (w : Fin n → ℤ) :
    Perfect b (centerLie G w) := by
  classical
  intro x hx hxz
  have hx' := center_tor h hn hx
  apply hp' x hx'
  intro y hy
  have := wg_finite h
  let H := torStab h x
  let _ := Fintype.ofFinite ↥H
  have hv := tor_mem h hi hc ht hm hy
  let u := avgVec H (vec y)
  have hu : torLie G (diagonal u) :=
    ⟨(co_iff_lie h hi hc ht hm u).mp (avgVec_mem H hv), diagonal_diag u⟩
  have hc' : centerLie G w (diagonal u) := by
    apply fixed_center h hi hc ht hm hp hn hr hx hu
    intro σ
    rw [vec_diagonal]
    exact avgVec_fixed H hv σ
  rw [tor_diag_eq hy]
  exact avgVec_test H hp (vec y) (pairDiag b x)
    (fixed_pair h hi hc ht hm hx' hy hb) (hxz _ hc')

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {b : Coeff k n}
variable {B C : Type} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

def pairR (b : Coeff k n) (x y : M B n) : B :=
  ∑ i : IX n, ∑ j : IX n, algebraMap k B (b i j) * x i.1 i.2 * y j.1 j.2

theorem pairR_base (b : Coeff k n) (x y : M k n) :
    pairR b (x.map (algebraMap k B)) (y.map (algebraMap k B)) =
      algebraMap k B (pair b x y) := by
  simp only [pairR,pair,map_sum,map_mul,Matrix.map_apply]

theorem pairR_map (b : Coeff k n) (φ : B →ₐ[k] C) (x y : M B n) :
    φ (pairR b x y) = pairR b (x.map φ) (y.map φ) := by
  simp only [pairR,map_sum,map_mul,Matrix.map_apply,AlgHom.commutes]

theorem pairR_add_l (b : Coeff k n) (x y z : M B n) :
    pairR b (x+y) z = pairR b x z + pairR b y z := by
  simp only [pairR, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem pairR_add_r (b : Coeff k n) (x y z : M B n) :
    pairR b x (y+z) = pairR b x y + pairR b x z := by
  simp only [pairR, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairR_smul_l (b : Coeff k n) (x y : M B n) (c : B) :
    pairR b (c • x) y = c * pairR b x y := by
  simp only [pairR, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pairR_smul_r (b : Coeff k n) (x y : M B n) (c : B) :
    pairR b x (c • y) = c * pairR b x y := by
  simp only [pairR, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def pairEq (b : Coeff k n) (x y : M k n) (u : M B n) : B :=
  pairR b (u * x.map (algebraMap k B) * u.adjugate) (y.map (algebraMap k B)) -
  pairR b (x.map (algebraMap k B)) (u.adjugate * y.map (algebraMap k B) * u)

theorem pairEq_map (b : Coeff k n) (x y : M k n) (u : M B n) (φ : B →ₐ[k] C) :
    φ (pairEq b x y u) = pairEq b x y (u.map φ) := by
  have hmap (v : M k n) : (v.map (algebraMap k B)).map φ = v.map (algebraMap k C) := by
    ext i j
    simp only [Matrix.map_apply, AlgHom.commutes]
  have he : u.adjugate.map φ = (u.map φ).adjugate := AlgHom.map_adjugate φ u
  rw [pairEq,map_sub,pairR_map,pairR_map,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,
    Matrix.map_mul,he,hmap,hmap,pairEq]

theorem pairEq_zero (b : Coeff k n) (x y : M k n) (u : M B n) (hu : IsUnit u) :
    pairEq b x y u = 0 ↔
      pairR b (u * x.map (algebraMap k B) * u⁻¹) (y.map (algebraMap k B)) =
      pairR b (x.map (algebraMap k B)) (u⁻¹ * y.map (algebraMap k B) * u) := by
  have hd := (Matrix.isUnit_iff_isUnit_det u).mp hu
  have hA : u.adjugate = u.det • u⁻¹ := by
    rw [u.nonsing_inv_apply hd,smul_smul,mul_comm,hd.val_inv_mul,one_smul]
  rw [pairEq,hA,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    pairR_smul_l,pairR_smul_r,← mul_sub,hd.mul_right_eq_zero,sub_eq_zero]

theorem pair_lift (h : GroupData G) (hb : InvPair G b) {x y : M k n}
    (hx : lie G x) (hy : lie G y) {u : M B n} (hu : point G u) (hu' : IsUnit u) :
    pairR b (u * x.map (algebraMap k B) * u⁻¹) (y.map (algebraMap k B)) =
      pairR b (x.map (algebraMap k B)) (u⁻¹ * y.map (algebraMap k B) * u) := by
  let f := pairEq b x y (genericMatrix k n)
  have he {R : Type} [CommRing R] [Algebra k R] (z : M R n) :
      ev z f = pairEq b x y z := by
    have hgen : (genericMatrix k n).map (ev (k:=k) z) = z := generic_eval z
    rw [show f = pairEq b x y (genericMatrix k n) from rfl,pairEq_map,hgen]
  apply (pairEq_zero b x y u hu').mp
  rw [← he]
  apply hu
  intro g hg
  rw [← ev_self,he]
  apply (pairEq_zero b x y g (h.group _ hg).1).mpr
  have hy' : lie G (g⁻¹*y*g) := by
    have hgy := lie_conj h hy (h.group _ hg).2.1
    rwa [Matrix.nonsing_inv_nonsing_inv _ (h.det hg)] at hgy
  have hinv := (hb _ _ hx hy').2 g hg
  rw [Matrix.mul_assoc g⁻¹ y g, Matrix.mul_nonsing_inv_cancel_left _ _ (h.det hg),
    Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hg)] at hinv
  have hid (v : M k n) : v.map (algebraMap k k) = v := by ext; rfl
  rw [hid x, hid y, Matrix.mul_assoc g⁻¹ y g]
  exact hinv

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {b : Coeff k n}

theorem scalar_conj {R : Type} [CommRing R] {a : R} (ha : a*a=0) (A B : M R n) :
    (1+a • A) * B * (1-a • A) = B + a • (A*B-B*A) := by
  have hz (C : M R n) : (a • C) * (a • A) = 0 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,ha,zero_smul]
  rw [add_mul,one_mul,Matrix.smul_mul,mul_sub,mul_one,add_mul,hz,Matrix.mul_smul,smul_sub]
  abel

theorem jet_conj (x y : M k n) :
    firstJet x * y.map (algebraMap k (Jet k 2)) * (firstJet x)⁻¹ =
      y.map (algebraMap k (Jet k 2)) + delta k • (x*y-y*x).map (algebraMap k (Jet k 2)) := by
  rw [firstJet_inverse,firstJet_eq,firstJet_neg,Matrix.map_sub _ (map_sub _),
    Matrix.map_mul,Matrix.map_mul]
  exact scalar_conj (delta_sq (k:=k)) _ _

theorem jet_conj_rev (x y : M k n) :
    (firstJet x)⁻¹ * y.map (algebraMap k (Jet k 2)) * firstJet x =
      y.map (algebraMap k (Jet k 2)) + delta k • (y*x-x*y).map (algebraMap k (Jet k 2)) := by
  have he := jet_conj (-x) y
  rw [firstJet_inverse (-x),neg_neg,neg_mul,mul_neg,neg_sub_neg] at he
  rw [firstJet_inverse]
  exact he

theorem pair_bracket (h : GroupData G) (hb : InvPair G b)
    {x y z : M k n} (hx : lie G x) (hy : lie G y) (hz : lie G z) :
    pair b (x*y-y*x) z = pair b y (z*x-x*z) := by
  have he := pair_lift h hb hy hz ((lie_jet h.one x).mp hx) (firstJet_unit x)
  rw [jet_conj,jet_conj_rev,pairR_add_l,pairR_add_r,pairR_smul_l,pairR_smul_r,
    pairR_base,pairR_base,pairR_base,add_right_inj] at he
  apply sub_eq_zero.mp
  apply delta_const
  rw [map_sub,mul_sub,he,sub_self]

end WY
end

end LiuWeyl
