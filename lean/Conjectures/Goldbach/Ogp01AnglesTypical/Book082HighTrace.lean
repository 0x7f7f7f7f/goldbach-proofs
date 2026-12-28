import Conjectures.Goldbach.Ogp01AnglesTypical.Book002Engine
import Conjectures.Goldbach.Ogp01AnglesTypical.Book010Line
import Conjectures.Goldbach.Ogp01AnglesTypical.Book046Transfer
import Conjectures.Goldbach.Ogp01AnglesTypical.Book047Eich
import Conjectures.Goldbach.Ogp01AnglesTypical.Book081SplitRep
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- HighTrace.Recurrence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
variable {G K : Type*} [Group G] [Field K]
variable {t d x y : K} {m n p N k q : ℕ}
def H (t d : K) : ℕ → K
  | 0 => 1
  | 1 => t
  | m+2 => t * H t d (m+1) - d * H t d m
lemma H_sum (h : x+y=t) (e : x*y=d) (m : ℕ) :
    H t d (m+1) = x * H t d m + y^(m+1) := by
  subst t d
  induction m with
  | zero => simp [H]
  | succ m ih =>
    rw [show m.succ+1 = m+2 by rfl,H,ih,pow_succ y (m+1)]
    ring
lemma H_map {L : Type*} [Field L] (f : K →+* L) (t d : K) (m : ℕ) :
    f (H t d m) = H (f t) (f d) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [H]
  | one => simp [H]
  | more n hi hj => rw [H,H,map_sub,map_mul,map_mul,hi,hj]
lemma H_int (ht : IsIntegral ℤ t) (hd : IsIntegral ℤ d) (m : ℕ) :
    IsIntegral ℤ (H t d m) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [H];exact isIntegral_one
  | one => exact ht
  | more n hi hj => rw [H];exact (ht.mul hj).sub (hd.mul hi)
lemma H_norm {x y t d : ℂ} {r : ℝ} (hs : x+y=t) (hd : x*y=d)
    (hx : ‖x‖=r) (hy : ‖y‖=r) (m : ℕ) :
    ‖H t d m‖ ≤ (m+1:ℝ)*r^m := by
  induction m with
  | zero => simp [H]
  | succ m hi =>
    rw [H_sum hs hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow,hx,hy]
    refine (add_le_add (mul_le_mul_of_nonneg_left hi (hx ▸ norm_nonneg x : 0 ≤ r)) (le_refl _)).trans ?_
    push_cast
    rw [pow_succ]
    exact le_of_eq (by ring)
end GLPrime.Harmonic
end
end

-- HighTrace.Arch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
variable {G K : Type*} [Group G] [Field K]
variable {t d x y : K} {m n p N k q : ℕ}
open OGP Growth GLPrime.Local
variable {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
lemma power (hf : OGP.Form N k χ a) (hp : p.Prime) (m : ℕ) :
    H (a p) (χ p*(p:ℂ)^(k-1)) m = a (p^m) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [H,pow_zero,hf.one]
  | one => rw [H,pow_one]
  | more m hi hj => rw [H,hi,hj,hf.recursion hp m]
lemma bound_all {E : Type} [Field E] [NumberField E] {u v : E} {i : E →+* ℂ}
    (h : Pair p k (i u) (i v)) (j : E →+* ℂ) (m : ℕ) :
    ‖j (H u v m)‖ ≤ (m+1:ℝ) * root k p ^ m := by
  obtain ⟨x,y,he,hm,hx,hy⟩ := h
  obtain ⟨σ,hσ⟩ := Growth.move i j
  have hn (z : ℂ) (hz : Pure p k z) : ‖σ z‖ = root k p := by
    rw [root,← hz σ,Real.sqrt_sq (norm_nonneg _)]
  rw [H_map,← hσ u,← hσ v,← he,← hm,map_add,map_mul]
  exact H_norm rfl rfl (hn _ hx) (hn _ hy) _
lemma sym_formula (hf : OGP.Form N k χ a) (hp : p.Prime) (hd : ¬p ∣ N) (m : ℕ)
    (ψ : DirichletCharacter ℂ q) :
    GLPrime.Line.Satake.sym N k a m ψ p =
      H (a p) (χ p*(p:ℂ)^(k-1)) m / (root k p:ℂ)^m * (χ p)⁻¹^(m/2) * ψ p := by
  have h : root k p = (p:ℝ)^(((k:ℝ)-1)/2) := by
    rw [root,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (by positivity),
      Nat.cast_sub (by have := hf.weight;omega),Nat.cast_one]
    congr 1;ring
  rw [GLPrime.Line.Series.sym_coefficient hf hp hd,GLPrime.Line.Series.normalized_power,power hf hp,h]
end GLPrime.Harmonic
end
end

-- HighTrace.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
variable {G K : Type*} [Group G] [Field K]
variable {t d x y : K} {m n p N k q : ℕ}
open scoped Matrix
abbrev M₂ (K : Type*) := Matrix (Fin 2) (Fin 2) K
variable {ρ : G →* M₂ K} {f : G → K}
end GLPrime.Harmonic
end
end

-- HighTrace.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
variable {G K : Type*} [Group G] [Field K]
variable {t d x y : K} {m n p N k q : ℕ}
open scoped Matrix
variable {ρ : G →* M₂ K} {f : G → K}
def character (ρ : G →* M₂ K) (m : ℕ) (g : G) :=
  H (ρ g).trace (ρ g).det m
end GLPrime.Harmonic
end
end

-- HighTrace.Central
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
variable {G K : Type*} [Group G] [Field K]
variable {t d x y : K} {m n p N k q : ℕ}
open scoped Matrix
variable {ρ : G →* M₂ K} {f : G → K}
variable [TopologicalSpace G] [TopologicalSpace K] [IsTopologicalRing K]
lemma continuous_H {f g : G → K} (hf : Continuous f) (hg : Continuous g) (m : ℕ) :
    Continuous (fun x => H (f x) (g x) m) := by
  induction m using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact hf
  | more m hi hj => exact (hf.mul hj).sub (hg.mul hi)
lemma continuous (h : Continuous ρ) (m : ℕ) : Continuous (character ρ m) := by
  have he (i j : Fin 2) : Continuous (fun x => ρ x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp h)
  apply continuous_H
  · simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
    exact (he 0 0).add (he 1 1)
  · simp only [Matrix.det_fin_two]
    exact ((he _ _).mul (he _ _)).sub ((he _ _).mul (he _ _))
end GLPrime.Harmonic
end
end

-- HighTrace.Data
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.GalChar GLPrime.CubicTrace GLPrime.Growth
open OGP GLPrime.Local
variable {p N k q m ℓ : ℕ} [Fact ℓ.Prime] {a b : ℕ → ℂ}
  {c g : GQ} {χ : DirichletCharacter ℂ N}
structure Table (ℓ : ℕ) [Fact ℓ.Prime] (c : GQ) (k : ℕ) (a : ℕ → ℂ) where
  E : Type
  [field : Field E]
  [nf : NumberField E]
  arch : E →+* ℂ
  localMap : E →+* ℚ_[ℓ]
  ρ : GQ →* M₂ ℚ_[ℓ]
  cont : Continuous ρ
  odd : (ρ c).det = -1
  primes : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    (∀ A : ClosurePlace, A.valuation (p:Ω) < 1 →
      ∀ i ∈ inertiaGroup GQ A, ρ i = 1) ∧
    ∀ m : ℕ, ∃ u : E, IsIntegral ℤ u ∧ arch u = a (p^m) ∧
      (∀ g : GQ, Arithmetic p g → character ρ m g = localMap u) ∧
      (∀ j : E →+* ℂ, ‖j u‖ ≤ (m+1:ℝ) * root k p ^ m)
instance coeffField (T : Table ℓ c k a) : Field T.E := T.field
instance coeffNumberField (T : Table ℓ c k a) : NumberField T.E := T.nf
theorem table (hf : OGP.Form N k χ a) (hc : IsComplexConj c) (B : ℕ) :
    ∃ ℓ : ℕ, B < ℓ ∧ ∃ hp : Fact ℓ.Prime, Nonempty (Table ℓ c k a) := by
  obtain ⟨ℓ,hℓ,hp,E,_,_,i,j,ρ,hρ,hd,hr⟩ := Pseudo.realization hf hc B
  refine ⟨ℓ,hℓ,hp,⟨⟨E,i,j,ρ,hρ,hd,?_⟩⟩⟩
  filter_upwards [hr,pure_pairs hf] with p he hq hpt
  obtain ⟨hu,x,y,hx,hy,h₁,h₂,hg⟩ := he
  refine ⟨fun _ ha _ hy => hu.inertia ha hy,fun m => ⟨H x y m,H_int hx hy _,?_,?_,?_⟩⟩
  · rw [H_map,h₁,h₂,power hf hpt.out]
  · intro g h
    rw [character,(hg g h).1,(hg g h).2,H_map]
  · have hh : Pair p k (i x) (i y) := by rw [h₁,h₂];exact hq
    exact fun f => bound_all hh f m
end GLPrime.Harmonic
end
end

-- Powers.Forms
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open Polynomial
open scoped Matrix
variable {K G : Type*} [Field K] [Group G] {m n i j : ℕ} {x y z : K}
  {A B : M₂ K} {P Q : K[X]}
def affine (x y : K) := C x * X + C y
def row (A : M₂ K) (i j : ℕ) :=
  affine (A 0 0) (A 0 1)^i * affine (A 1 0) (A 1 1)^j
def act (m : ℕ) (A : M₂ K) : Matrix (Fin (m+1)) (Fin (m+1)) K :=
  fun i j => (row A i.val (m-i.val)).coeff j.val
lemma aff_degree (x y : K) : (affine x y).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le (by
    exact (natDegree_mul_le.trans (by simp))) (by simp)
lemma row_degree (A : M₂ K) (i j : ℕ) : (row A i j).natDegree ≤ i+j := by
  unfold row
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_pow]
  gcongr
  · simpa only [Nat.mul_one] using Nat.mul_le_mul_left i (aff_degree (A 0 0) (A 0 1))
  · simpa only [Nat.mul_one] using Nat.mul_le_mul_left j (aff_degree (A 1 0) (A 1 1))
lemma aff_zero (x y : K) (P : K[X]) :
    (affine x y * P).coeff 0 = y * P.coeff 0 := by
  simp [affine,add_mul,mul_assoc]
lemma aff_next (x y : K) (P : K[X]) (i : ℕ) :
    (affine x y * P).coeff (i+1) = x * P.coeff i + y * P.coeff (i+1) := by
  simp [affine,add_mul,mul_assoc]
lemma inc_left (A : M₂ K) (i j : ℕ) :
    row A (i+1) j = affine (A 0 0) (A 0 1) * row A i j := by
  rw [row,row,pow_succ',mul_assoc]
lemma inc_right (A : M₂ K) (i j : ℕ) :
    row A i (j+1) = affine (A 1 0) (A 1 1) * row A i j := by
  rw [row,row,pow_succ',mul_left_comm]
lemma row_top (A : M₂ K) (i : ℕ) : (row A i 0).coeff i = A 0 0 ^ i := by
  induction i with
  | zero => simp [row]
  | succ i h =>
    have he : (row A i 0).coeff (i+1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((row_degree _ _ _).trans_lt (by omega))
    rw [inc_left,aff_next,h,he,mul_zero,add_zero,pow_succ']
end GLPrime.Harmonic
end
end

-- Powers.Sum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open Polynomial
open scoped Matrix
variable {K G : Type*} [Field K] [Group G] {m n i j : ℕ} {x y z : K}
  {A B : M₂ K} {P Q : K[X]}
def diagonalSum (A : M₂ K) (n : ℕ) :=
  ∑ i ∈ range (n+1), (row A i (n-i)).coeff i
def below (A : M₂ K) (n : ℕ) :=
  ∑ i ∈ range n, (row A (i+1) (n-(i+1))).coeff i
lemma diagonal_next (A : M₂ K) (n : ℕ) :
    diagonalSum A (n+1) =
      A 1 1 * diagonalSum A n + (A 0 0)^(n+1) + A 1 0 * below A n := by
  rw [diagonalSum, sum_range_succ,tsub_self,row_top,diagonalSum,below,
    Finset.mul_sum,Finset.mul_sum, sum_range_succ' (fun i => (row A i (n+1-i)).coeff i),
    sum_range_succ' (fun i => A 1 1 * (row A i (n-i)).coeff i)]
  rw [tsub_zero,tsub_zero,inc_right,aff_zero]
  have he : (∑ i ∈ range n, (row A (i+1) (n+1-(i+1))).coeff (i+1)) =
      (∑ i ∈ range n, A 1 0 * (row A (i+1) (n-(i+1))).coeff i) +
      (∑ i ∈ range n, A 1 1 * (row A (i+1) (n-(i+1))).coeff (i+1)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show n+1-(i+1) = n-(i+1)+1 by omega,inc_right,aff_next]
  rw [he]
  ring
lemma below_next (A : M₂ K) (n : ℕ) :
    below A (n+1) = A 0 0 * below A n + A 0 1 * diagonalSum A n := by
  rw [below,below,diagonalSum,mul_sum,mul_sum,
    sum_range_succ' (fun i => (row A (i+1) (n+1-(i+1))).coeff i),
    sum_range_succ' (fun i => A 0 1 * (row A i (n-i)).coeff i)]
  rw [← add_assoc,← sum_add_distrib,inc_left,aff_zero,Nat.add_sub_add_right]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_add_right,inc_left,aff_next]
lemma diagonal_H (A : M₂ K) (m : ℕ) :
    diagonalSum A m = H A.trace A.det m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [diagonalSum,H,row]
  | one => rw [diagonal_next A 0];simp [diagonalSum,H,row,below,Matrix.trace,Fin.sum_univ_two, add_comm]
  | more n hi hj =>
    rw [H,← hi,← hj,diagonal_next A (n+1),below_next,diagonal_next A n,
      Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.diag_apply,
      pow_succ _ (n+1)]
    ring
lemma trace (A : M₂ K) (m : ℕ) :
    (act m A).trace = H A.trace A.det m := by
  rw [← diagonal_H,diagonalSum,Matrix.trace,Finset.sum_range]
  rfl
end GLPrime.Harmonic
end
end

-- Powers.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open Polynomial
open scoped Matrix
variable {K G : Type*} [Field K] [Group G] {m n i j : ℕ} {x y z : K}
  {A B : M₂ K} {P Q : K[X]}
def evaluate (m : ℕ) (P u v : K[X]) :=
  ∑ j ∈ range (m+1), C (P.coeff j) * u^j * v^(m-j)
lemma evaluate_affine (h : P.natDegree ≤ m) (a b : K) (u v : K[X]) :
    evaluate (m+1) (affine a b * P) u v =
      (C a * u + C b * v) * evaluate m P u v := by
  let w (r : ℕ) (c : K) := C c * u^r * v^(m+1-r)
  have hs (r : ℕ) : w r (b * P.coeff r) =
      (C b * v) * (C (P.coeff r) * u^r * v^(m-r)) := by
    by_cases hr : r ≤ m
    · unfold w
      rw [show m+1-r = m-r+1 by omega,pow_succ,map_mul]
      ring
    simp [w,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h (by omega : m < r))]
  have ht (r : ℕ) : w (r+1) (a * P.coeff r) =
      (C a * u) * (C (P.coeff r) * u^r * v^(m-r)) := by
    unfold w
    rw [Nat.add_sub_add_right,pow_succ,map_mul]
    ring
  have hu (r : ℕ) : w (r+1) ((affine a b * P).coeff (r+1)) =
      w (r+1) (a*P.coeff r) + w (r+1) (b*P.coeff (r+1)) := by
    simp only [w,aff_next,map_add,add_mul]
  have hv : (∑ r ∈ range (m+1), w (r+1) (b*P.coeff (r+1))) + w 0 (b*P.coeff 0) =
      ∑ r ∈ range (m+1), w r (b*P.coeff r) := by
    rw [← sum_range_succ' (fun r => w r (b*P.coeff r)),sum_range_succ]
    simp [w,coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega : m < m+1))]
  change (∑ r ∈ range (m+1+1), w r ((affine a b * P).coeff r)) = _
  rw [sum_range_succ',aff_zero]
  simp only [hu,sum_add_distrib]
  rw [add_assoc,hv]
  simp only [ht,hs,← Finset.mul_sum,← add_mul,evaluate]
def upper (A : M₂ K) := affine (A 0 0) (A 0 1)
def lower (A : M₂ K) := affine (A 1 0) (A 1 1)
lemma eval_row (A B : M₂ K) (i j : ℕ) :
    evaluate (i+j) (row A i j) (upper B) (lower B) = row (A*B) i j := by
  have he (k : Fin 2) : C (A k 0) * upper B + C (A k 1) * lower B =
      affine ((A*B) k 0) ((A*B) k 1) := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two,upper,lower,affine,map_add,map_mul]
    ring
  induction i with
  | zero =>
    induction j with
    | zero => simp [evaluate,row]
    | succ j hj =>
      rw [← Nat.add_assoc,inc_right,inc_right,evaluate_affine (row_degree _ _ _),hj,he]
  | succ i hi =>
    rw [Nat.succ_add,inc_left,inc_left,evaluate_affine (row_degree _ _ _),hi,he]
lemma act_mul (m : ℕ) (A B : M₂ K) : act m (A*B) = act m A * act m B := by
  ext i j
  have h := eval_row A B i.val (m-i.val)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at h
  change (row (A*B) i.val (m-i.val)).coeff j.val = _
  rw [← h,evaluate,Finset.sum_range,← lcoeff_apply,map_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lcoeff_apply,mul_assoc,coeff_C_mul]
  rfl
end GLPrime.Harmonic
end
end

-- Powers.Diagonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open Polynomial
open scoped Matrix
variable {K G : Type*} [Field K] [Group G] {m n i j : ℕ} {x y z : K}
  {A B : M₂ K} {P Q : K[X]}
def spectral (m : ℕ) (a d : K) (i : Fin (m+1)) := a^i.val*d^(m-i.val)
lemma act_diagonal (a d : K) (m : ℕ) :
    act m !![a,0;0,d] = Matrix.diagonal (spectral m a d) := by
  ext i j
  change ((C a * X + C 0)^i.val * (C 0 * X + C d)^(m-i.val)).coeff j.val = _
  rw [map_zero,add_zero,zero_mul,zero_add,mul_pow,← map_pow,← map_pow,coeff_mul_C,coeff_C_mul,
    coeff_X_pow,Matrix.diagonal_apply]
  simp [Fin.val_inj,mul_ite,ite_mul,eq_comm,spectral]
lemma act_one (m : ℕ) : act m (1:M₂ K) = 1 := by
  have h : (1:M₂ K) = !![1,0;0,1] := by ext i j;fin_cases i <;> fin_cases j <;> simp
  rw [h,act_diagonal]
  ext i j
  simp [Matrix.diagonal_apply,spectral,Matrix.one_apply]
end GLPrime.Harmonic
end
end

-- Powers.Large
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open Polynomial
open scoped Matrix
variable {K G : Type*} [Field K] [Group G] {m n i j : ℕ} {x y z : K}
  {A B : M₂ K} {P Q : K[X]}
variable {a d : K} {ρ : G →* M₂ K} {u v : G}
structure Pivot (ρ : G →* M₂ K) (u v : G) (a d : K) : Prop where
  first : ρ u = !![a,0;0,d]
  unit_a : a ≠ 0
  unit_d : d ≠ 0
  split : ∀ n : ℕ, 0 < n → a^n ≠ d^n
  upper : ρ v 0 1 ≠ 0
  lower : ρ v 1 0 ≠ 0
  last : ρ v 1 1 ≠ 0
def Large (ρ : G →* M₂ K) := ∃ u v a d, Pivot ρ u v a d
end GLPrime.Harmonic
end
end

-- MatrixImage.Mix
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open scoped Matrix
variable {K L G : Type*} [Field K] [Field L] [Group G] {a b c d : K} {ρ : G →* M₂ K} {u v : G}
def Commuting (ρ : G →* M₂ K) : Prop :=
  ∀ g h z, (ρ (g*h*z)).trace = (ρ (h*g*z)).trace
lemma commuting_of_zero (h : (∀ g, ρ g 0 1 = 0) ∨ (∀ g, ρ g 1 0 = 0)) : Commuting ρ := by
  intro g y z
  rcases h with h|h <;>
    simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,h] <;> ring
lemma det_ne (ρ : G →* M₂ K) (g : G) : (ρ g).det ≠ 0 :=
  isUnit_iff_ne_zero.mp (((Group.isUnit g).map ρ).map Matrix.detMonoidHom)
lemma endpoints (h : ρ v 0 1 = 0 ∨ ρ v 1 0 = 0) : ρ v 0 0 ≠ 0 ∧ ρ v 1 1 ≠ 0 := by
  have he := det_ne ρ v
  rw [Matrix.det_fin_two,mul_eq_zero.mpr h,sub_zero] at he
  exact mul_ne_zero_iff.mp he
def Mixed (ρ : G →* M₂ K) (v : G) := ρ v 0 1 ≠ 0 ∧ ρ v 1 0 ≠ 0
lemma mixed_exists (h : ¬Commuting ρ) : ∃ v, Mixed ρ v := by
  have ht := mt commuting_of_zero h
  push Not at ht
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := ht
  by_cases hu : ρ x 1 0 = 0
  · by_cases hv : ρ y 0 1 = 0
    · have h₁ := (endpoints (Or.inr hu)).2
      have h₂ := (endpoints (Or.inl hv)).2
      refine ⟨x*y,?_⟩
      simpa only [Mixed,map_mul,Matrix.mul_apply,Fin.sum_univ_two,hu,hv,zero_mul,mul_zero,
        zero_add] using And.intro (mul_ne_zero hx h₂) (mul_ne_zero h₁ hy)
    exact ⟨y,hv,hy⟩
  exact ⟨x,hx,hu⟩
lemma anti (h : ∀ g, Mixed ρ g → ρ g 1 1 = 0) (hv : Mixed ρ v) :
    ρ v 0 0 = 0 ∧ ρ v 1 1 = 0 := by
  have hd := h _ hv
  refine ⟨?_,hd⟩
  by_contra ha
  have hm : Mixed ρ (v*v) := by
    simpa only [Mixed,map_mul,Matrix.mul_apply,Fin.sum_univ_two,hd,zero_mul,mul_zero,add_zero]
      using And.intro (mul_ne_zero ha hv.1) (mul_ne_zero hv.2 ha)
  have he := h _ hm
  rw [map_mul,Matrix.mul_apply,Fin.sum_univ_two,hd,zero_mul,add_zero] at he
  exact mul_ne_zero hv.2 hv.1 he
end GLPrime.Harmonic
end
end

-- MatrixImage.Basis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open scoped Matrix
variable {K L G : Type*} [Field K] [Field L] [Group G] {a b c d : K} {ρ : G →* M₂ K} {u v : G}
variable {A : M₂ K} {x y : K}
lemma roots_distinct (hd : A.det ≠ 0) (hi : ¬IsIntegral ℤ (A.trace^2/A.det))
    (hs : x+y=A.trace) (hp : x*y=A.det) :
    x ≠ 0 ∧ y ≠ 0 ∧ ∀ n : ℕ, 0 < n → x^n ≠ y^n := by
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp (hp.trans_ne hd)
  refine ⟨hx,hy,?_⟩
  intro n hn he
  have h₁ : IsIntegral ℤ (x/y) := by
    apply IsIntegral.of_pow hn
    rw [div_pow,he,div_self (pow_ne_zero _ hy)]
    exact isIntegral_one
  have h₂ : IsIntegral ℤ (y/x) := by
    apply IsIntegral.of_pow hn
    rw [div_pow,← he,div_self (pow_ne_zero _ hx)]
    exact isIntegral_one
  apply hi
  rw [← hs,← hp,show (x+y)^2/(x*y) = x/y+y/x+1+1 by field_simp;ring]
  exact ((h₁.add h₂).add isIntegral_one).add isIntegral_one
lemma eigen_basis (hxy : x ≠ y) (hx : x+y = A.trace) (hy : x*y = A.det) :
    ∃ (U : (M₂ K)ˣ) (a d : K), A * U.val = U.val * !![a,0;0,d] ∧
      a+d=A.trace ∧ a*d=A.det := by
  rw [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.diag_apply] at hx
  rw [Matrix.det_fin_two] at hy
  have e (z : K) (hz : z=x ∨ z=y) :
      z^2 - (A 0 0+A 1 1)*z + (A 0 0*A 1 1-A 0 1*A 1 0) = 0 := by
    rw [← hx,← hy]
    rcases hz with rfl|rfl <;> ring
  have p := e x (Or.inl rfl)
  have q := e y (Or.inr rfl)
  by_cases hb : A 0 1 ≠ 0
  · let U : M₂ K := !![A 0 1,A 0 1;x-A 0 0,y-A 0 0]
    have hu : IsUnit U := by
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_fin_two]
      convert mul_ne_zero hb (sub_ne_zero.mpr hxy.symm) using 1
      simp [U];ring
    refine ⟨hu.unit,x,y,?_,by simpa [Matrix.trace,Fin.sum_univ_two] using hx,
      by rw [Matrix.det_fin_two];exact hy⟩
    rw [hu.unit_spec]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U,Matrix.mul_apply,Fin.sum_univ_two]
    · ring
    · ring
    · linear_combination -p
    · linear_combination -q
  by_cases hc : A 1 0 ≠ 0
  · let U : M₂ K := !![x-A 1 1,y-A 1 1;A 1 0,A 1 0]
    have hu : IsUnit U := by
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_fin_two]
      convert mul_ne_zero hc (sub_ne_zero.mpr hxy) using 1
      simp [U];ring
    refine ⟨hu.unit,x,y,?_,by simpa [Matrix.trace,Fin.sum_univ_two] using hx,
      by rw [Matrix.det_fin_two];exact hy⟩
    rw [hu.unit_spec]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U,Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination -p
    · linear_combination -q
    · ring
    · ring
  push Not at hb hc
  refine ⟨1,A 0 0,A 1 1,?_,by simp [Matrix.trace,Fin.sum_univ_two],
    by simp [Matrix.det_fin_two,hb]⟩
  simp only [Units.val_one,one_mul,mul_one]
  ext i j;fin_cases i <;> fin_cases j <;> simp [hb,hc]
lemma angled_basis [CharZero K] [IsAlgClosed K] (hd : A.det ≠ 0)
    (hi : ¬IsIntegral ℤ (A.trace^2/A.det)) :
    ∃ (U : (M₂ K)ˣ) (a d : K), A * U.val = U.val * !![a,0;0,d] ∧
      a ≠ 0 ∧ d ≠ 0 ∧ ∀ n : ℕ, 0 < n → a^n ≠ d^n := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (A.trace^2-4*A.det) (by decide : 0 < 2)
  let x := (A.trace+z)/2
  let y := (A.trace-z)/2
  have hx : x+y=A.trace := by unfold x y;ring
  have hy : x*y=A.det := by unfold x y;linear_combination -hz/4
  have he : x ≠ y := by simpa using (roots_distinct hd hi hx hy).2.2 1 one_pos
  obtain ⟨U,a,d,h,h₁,h₂⟩ := eigen_basis he hx hy
  exact ⟨U,a,d,h,roots_distinct hd hi h₁ h₂⟩
end GLPrime.Harmonic
end
end

-- MatrixImage.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open scoped Matrix
variable {K L G : Type*} [Field K] [Field L] [Group G] {a b c d : K} {ρ : G →* M₂ K} {u v : G}
def stabilizer (ρ : G →* M₂ K) : Subgroup G where
  carrier := {g | ρ g 0 1 = 0}
  one_mem' := by simp
  mul_mem' {g h} (hg : ρ g 0 1 = 0) (hh : ρ h 0 1 = 0) := by
    simp [Matrix.mul_apply,Fin.sum_univ_two,hg,hh]
  inv_mem' {g} (hg : ρ g 0 1 = 0) := by
    have hh : ρ (g*g⁻¹) 0 1 = 0 := by simp
    rw [map_mul,Matrix.mul_apply,Fin.sum_univ_two,hg,zero_mul,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (endpoints (Or.inl hg)).1
lemma stab (h : ∀ g, Mixed ρ g → ρ g 1 1 = 0)
    (hv : Mixed ρ v) (g : G) (hg : g ∉ stabilizer ρ) : Mixed ρ g := by
  have hu := anti h hv
  change ρ g 0 1 ≠ 0 at hg
  refine ⟨hg,?_⟩
  intro he
  obtain ⟨ha,hd⟩ := endpoints (Or.inr he)
  have hm : Mixed ρ (v*g) := by
    simpa only [Mixed,map_mul,Matrix.mul_apply,Fin.sum_univ_two,hu.1,hu.2,mul_zero,zero_mul, add_zero,zero_add] using And.intro (mul_ne_zero hv.1 hd) (mul_ne_zero hv.2 ha)
  have hs := h _ hm
  rw [map_mul,Matrix.mul_apply,Fin.sum_univ_two,hu.2,zero_mul,add_zero] at hs
  exact mul_ne_zero hv.2 hg hs
lemma index_two (h : ∀ g, Mixed ρ g → ρ g 1 1 = 0) (hv : Mixed ρ v) :
    (stabilizer ρ).index = 2 := by
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨v,hv.1,fun g => or_iff_not_imp_right.mpr ?_⟩
  intro hn
  change ρ (g*v) 0 1 = 0
  rw [map_mul,Matrix.mul_apply,Fin.sum_univ_two,(anti h (stab h hv g hn)).1,
    (anti h hv).2,zero_mul,mul_zero,add_zero]
lemma off_stab (h : ∀ g, Mixed ρ g → ρ g 1 1 = 0) (hv : Mixed ρ v)
    (g : G) (hg : g ∉ stabilizer ρ) : (ρ g).trace = 0 := by
  obtain ⟨ha,hd⟩ := anti h (stab h hv g hg)
  simp [Matrix.trace,Fin.sum_univ_two,ha,hd]
def NoPair (ρ : G →* M₂ K) [TopologicalSpace G] :=
  ∀ H : Subgroup G, IsOpen (H:Set G) → H.index = 2 → ∃ g ∉ H, (ρ g).trace ≠ 0
theorem large_of_split [TopologicalSpace G] [IsTopologicalGroup G] [CharZero K]
    (ho : IsOpen {g | (ρ g).trace ≠ 0}) (hc : ¬Commuting ρ) (hp : NoPair ρ)
    (he : ρ u = !![a,0;0,d]) (ha : a ≠ 0) (hd : d ≠ 0)
    (hs : ∀ n : ℕ, 0 < n → a^n ≠ d^n) : Large ρ := by
  by_contra hn
  have h (g : G) (hg : Mixed ρ g) : ρ g 1 1 = 0 := by
    by_contra hv
    exact hn ⟨u,g,a,d,he,ha,hd,hs,hg.1,hg.2,hv⟩
  obtain ⟨v,hv⟩ := mixed_exists hc
  have hu : IsOpen (stabilizer ρ : Set G) := by
    apply (stabilizer ρ).isOpen_of_mem_nhds
    refine mem_of_superset (ho.mem_nhds (x:=(1:G)) (by simp)) fun g hg => ?_
    · by_contra he'
      exact hg (off_stab h hv _ he')
  obtain ⟨g,hg,hg'⟩ := hp _ hu (index_two h hv)
  exact hg' (off_stab h hv g hg)
end GLPrime.Harmonic
end
end

-- MatrixImage.Transport
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open scoped Matrix
variable {K L G : Type*} [Field K] [Field L] [Group G] {a b c d : K} {ρ : G →* M₂ K} {u v : G}
def transport (ρ : G →* M₂ K) (j : K →+* L) (U : (M₂ L)ˣ) : G →* M₂ L where
  toFun x := (U⁻¹).val * j.mapMatrix (ρ x) * U.val
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul,map_mul]
    simp [mul_assoc]
lemma transport_trace (ρ : G →* M₂ K) (j : K →+* L) (U : (M₂ L)ˣ) (x : G) :
    (transport ρ j U x).trace = j (ρ x).trace := by
  change ((U⁻¹).val * j.mapMatrix (ρ x) * U.val).trace = _
  rw [mul_assoc,Matrix.trace_mul_comm,mul_assoc,Units.mul_inv,mul_one]
  simp [Matrix.trace,Fin.sum_univ_two]
lemma transport_det (ρ : G →* M₂ K) (j : K →+* L) (U : (M₂ L)ˣ) (x : G) :
    (transport ρ j U x).det = j (ρ x).det := by
  change ((U⁻¹).val * j.mapMatrix (ρ x) * U.val).det = _
  rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,Units.inv_mul,Matrix.det_one,
    one_mul]
  simp [Matrix.det_fin_two]
lemma transport_non [TopologicalSpace G] (j : K →+* L) (U : (M₂ L)ˣ) (hc : ¬Commuting ρ)
    (hp : NoPair ρ) : ¬Commuting (transport ρ j U) ∧ NoPair (transport ρ j U) := by
  constructor
  · intro h
    apply hc
    intro g h' y
    have e := h g h' y
    rw [transport_trace,transport_trace] at e
    exact j.injective e
  intro H hH hi
  obtain ⟨g,hg,he⟩ := hp H hH hi
  exact ⟨g,hg,by rw [transport_trace];exact (map_ne_zero _).mpr he⟩
theorem exists_large [CharZero L] [IsAlgClosed L] [TopologicalSpace G] [IsTopologicalGroup G]
    (j : K →+* L) (ho : IsOpen {g | (ρ g).trace ≠ 0}) (hc : ¬Commuting ρ) (hp : NoPair ρ)
    (hi : ¬IsIntegral ℤ ((ρ u).trace^2/(ρ u).det)) :
    ∃ U : (M₂ L)ˣ, Large (transport ρ j U) := by
  let A := j.mapMatrix (ρ u)
  have hd : A.det = j (ρ u).det := by simp [A,Matrix.det_fin_two]
  have ht : A.trace = j (ρ u).trace := by simp [A,Matrix.trace,Fin.sum_univ_two]
  have h₁ : A.det ≠ 0 := hd.trans_ne ((map_ne_zero j).mpr (det_ne _ _))
  have h₂ : ¬IsIntegral ℤ (A.trace^2/A.det) := by
    rw [ht,hd,← map_pow,← map_div₀]
    exact fun h => hi ((isIntegral_algHom_iff j.toIntAlgHom j.injective).mp h)
  obtain ⟨U,a,d,he,ha,hd',hs⟩ := angled_basis h₁ h₂
  obtain ⟨hc',hp'⟩ := transport_non j U hc hp
  refine ⟨U,large_of_split (u:=u) ?_ hc' hp' ?_ ha hd' hs⟩
  · simpa only [transport_trace,map_ne_zero] using ho
  change (U⁻¹).val * A * U.val = _
  rw [mul_assoc,he,← mul_assoc,Units.inv_mul,one_mul]
end GLPrime.Harmonic
end
end

-- Image.Even
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.GalChar GLPrime.CubicTrace GLPrime.Growth
open OGP GLPrime.Local
variable {p N k q m ℓ : ℕ} [Fact ℓ.Prime] {a b : ℕ → ℂ}
  {c g : GQ} {χ : DirichletCharacter ℂ N}
open GLPrime.Eisen.Coeff
variable {E K : Type} [Field E] [Field K] {x y z : ℂ}
lemma avoid (hf : Form N k χ a) (hk : Even k) (z : ℂ) (hz : z ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → (a p)^2 ≠ z * (χ p * (p:ℂ)^(k-1)) := by
  let _ : NeZero N := ⟨hf.level.ne'⟩
  choose r hr using fun i : ZMod N => IsAlgClosed.exists_pow_nat_eq (z * χ i)⁻¹ (by decide : 0 < 2)
  obtain ⟨A,hA,ha⟩ := form_collected hf
  let S := (univ : Finset (ZMod N)).image r
  let B := A ⊔ Algebra.adjoin ℚ (S : Set ℂ)
  obtain ⟨M,hM⟩ := (finite_bag (hA.sup (Subalgebra.fg_adjoin_finset S))).bddAbove
  obtain ⟨d,hd⟩ : ∃ d, k-1 = 2*d+1 := by
    obtain ⟨i,hi⟩ := hk
    have := hf.weight
    exact ⟨i-1,by omega⟩
  filter_upwards [eventually_gt_atTop M,eventually_gt_atTop N] with p hm hN hp h
  have he := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hf.level hN)
  haveI : Fact p.Prime := ⟨hp⟩
  have hχ : χ p ≠ 0 := norm_ne_zero_iff.mp
    ((OGP.Form.char_p he χ).trans_ne one_ne_zero)
  have h₀ : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hv : (a p*r p/((p^d:ℕ):ℂ))^2 = (p:ℂ) := by
    rw [div_pow,mul_pow,hr,h,hd,pow_succ,pow_mul,Nat.cast_pow]
    field_simp
    ring
  have hh : r p ∈ B := (show Algebra.adjoin ℚ (S:Set ℂ) ≤ B from le_sup_right)
    (Algebra.subset_adjoin (mem_image_of_mem r (mem_univ (p:ZMod N))))
  exact hm.not_ge (hM (show p ∈ {p : ℕ | p.Prime ∧ ∃ z : ℂ, z ∈ B ∧ z^2 = (p:ℂ)} from
    ⟨hp,_,divide_bag B (mul_mem ((show A ≤ B from le_sup_left) (ha p)) hh) (p^d),hv⟩))
lemma bounded (h : Growth.Pair p k x y) (σ : ℂ ≃+* ℂ) (hp : p.Prime) :
    ‖σ (x^2/y)‖ ≤ 4 := by
  obtain ⟨u,v,rfl,rfl,hu,hv⟩ := h
  have hn (z : ℂ) (hz : Pure p k z) : ‖σ z‖ = root k p := by
    rw [root,← hz σ,Real.sqrt_sq (norm_nonneg _)]
  have he := norm_add_le (σ u) (σ v)
  rw [hn u hu,hn v hv] at he
  rw [map_div₀,map_pow,map_add,map_mul,norm_div,norm_pow,norm_mul,hn u hu,hn v hv]
  refine (div_le_iff₀ (mul_pos (root_pos k hp) (root_pos k hp))).mpr ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (by ring_nf;exact le_rfl)
lemma remove_int {u : E} (i : E →+* K) (h : IsIntegral ℤ (i u)) : IsIntegral ℤ u :=
  (isIntegral_algHom_iff i.toIntAlgHom i.injective).mp h
def Q (A : M₂ K) := A.trace^2/A.det
def UnboundedRatio (ρ : GQ →* M₂ K) := ∃ g, ¬IsIntegral ℤ (Q (ρ g))
lemma remove_finite (hf : Form N k χ a) (hk : Even k) {s : Set ℂ} (hs : s.Finite) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ z ∈ s, (a p)^2 = z * (χ p * (p:ℂ)^(k-1)) → a p = 0 := by
  have h : ∀ᶠ p : ℕ in atTop, ∀ z ∈ s,
      p.Prime → (a p)^2 = z * (χ p * (p:ℂ)^(k-1)) → a p = 0 := by
    apply hs.eventually_all.mpr
    intro z hz
    by_cases he : z = 0
    · filter_upwards with p _ hh
      rw [he,zero_mul] at hh
      exact (sq_eq_zero_iff.mp hh)
    filter_upwards [avoid hf hk z he] with p ht hp hh using (ht hp hh).elim
  filter_upwards [h] with p hp ht z hz using hp z hz ht
end GLPrime.Harmonic
end
end

-- Image.Scalar
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.GalChar GLPrime.CubicTrace GLPrime.Growth
open OGP GLPrime.Local
variable {p N k q m ℓ : ℕ} [Fact ℓ.Prime] {a b : ℕ → ℂ}
  {c g : GQ} {χ : DirichletCharacter ℂ N}
open GLPrime.Eisen.Coeff
variable {E K : Type} [Field E] [Field K] {x y z : ℂ}
lemma angle [NumberField E] (i : E →+* ℂ) (j : E →+* ℚ_[ℓ])
    (hf : Form N k χ a) (hk : Even k) (ρ : GQ →* M₂ ℚ_[ℓ]) (hr : Continuous ρ)
    (hv : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ x y : E, i x = a p ∧
      i y = χ p*(p:ℂ)^(k-1) ∧
      ∀ g : GQ, Arithmetic p g → (ρ g).trace = j x ∧ (ρ g).det = j y) :
    UnboundedRatio ρ := by
  by_contra h
  have hh (g : GQ) : IsIntegral ℤ (Q (ρ g)) := by
    by_contra hg
    exact h ⟨g,hg⟩
  let T := {x : E | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ 4}
  have hT : T.Finite := NumberField.Embeddings.finite_of_norm_le E ℂ 4
  have hd : Dense {g | (ρ g).trace = 0} := by
    apply dense_arithmetic
    filter_upwards [hv,pure_pairs hf,remove_finite hf hk (hT.image i),
      eventually_gt_atTop N] with p ht hq he hp hpt g hg
    obtain ⟨x,y,hx,hy,hs⟩ := ht
    obtain ⟨hs₁,hs₂⟩ := hs g hg
    have hu : x^2/y ∈ T := by
      refine ⟨remove_int j ?_,fun φ => ?_⟩
      · rw [map_div₀,map_pow,← hs₁,← hs₂]
        exact hh _
      obtain ⟨σ,hσ⟩ := Growth.move i φ
      rw [← hσ,map_div₀ i,map_pow,hx,hy]
      exact bounded hq σ hpt.out
    have hn : (ρ g).det ≠ 0 := isUnit_iff_ne_zero.mp (((Group.isUnit g).map ρ).map Matrix.detMonoidHom)
    rw [hs₂] at hn
    have hy' := (map_ne_zero j).mp hn
    have hz : a p = 0 := by
      refine he hpt.out _ (Set.mem_image_of_mem i hu) ?_
      rw [map_div₀,map_pow,hx,← hy,div_mul_cancel₀ _ ((map_ne_zero i).mpr hy')]
    have hx' : x = 0 := i.injective (by rw [hx,hz,map_zero])
    rw [hs₁,hx',map_zero]
  have hc : Continuous fun g => (ρ g).trace := by
    have he (i : Fin 2) : Continuous (fun x => ρ x i i) :=
      (continuous_apply i).comp ((continuous_apply i).comp hr)
    simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
    exact (he 0).add (he 1)
  have hz : (ρ 1).trace = 0 := (isClosed_eq hc continuous_const).closure_subset_iff.mpr
    (Set.Subset.refl _) (hd 1)
  simp [Matrix.trace,Fin.sum_univ_two] at hz
end GLPrime.Harmonic
end
end

-- IndexSign.Root
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.IndexSign
open New GLPrime.PlaceTheory GLPrime.QuarticField
variable {H : Subgroup GQ} {g y : GQ} {d : ℤ} {p n N : ℕ}
def Switch (H : Subgroup GQ) (a : Ω) := ∀ g : GQ, g a = if g ∈ H then a else -a
lemma switched (ho : IsOpen (H:Set GQ)) (h : H.index = 2) :
    ∃ a : Ω, a ≠ 0 ∧ Switch H a := by
  letI : Fact (IsOpen (H:Set GQ)) := ⟨ho⟩
  obtain ⟨x,hx⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.mp h
  obtain ⟨hx,ht⟩ := hx
  have hv := mt (fixed_subgroup H x).mpr hx
  push Not at hv
  obtain ⟨z,hz⟩ := hv
  let a := algebraMap (fixed H) Ω z
  have he (g : GQ) (hg : g ∈ H) : g a = a := (fixed_subgroup H g).mp hg z
  have hh (g : GQ) (hg : g ∉ H) : g a = x a := by
    apply x.injective
    exact (he (x*g) ((ht g).resolve_right hg)).trans (he (x*x) ((ht x).resolve_right hx)).symm
  refine ⟨a - x a,sub_ne_zero.mpr (Ne.symm hz),fun g => ?_⟩
  rw [map_sub,← AlgEquiv.mul_apply]
  by_cases hg : g ∈ H
  · have hn : g*x ∉ H := fun e => hx ((H.mul_mem_cancel_left hg).mp e)
    rw [if_pos hg,he _ hg,hh _ hn]
  have hn : g*x ∈ H := by
    have hm : x*g ∈ H := (ht g).resolve_right hg
    letI := Subgroup.normal_of_index_eq_two h
    simpa [mul_assoc] using (inferInstance : H.Normal).conj_mem _ hm g
  rw [if_neg hg,hh _ hg,he _ hn,neg_sub]
lemma rational_square {a : Ω} (h : Switch H a) :
    ∃ r : ℚ, algebraMap ℚ Ω r = a^2 := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) _).mpr
  intro g
  rw [map_pow,h g]
  split <;> simp
lemma square_root (ho : IsOpen (H:Set GQ)) (hi : H.index = 2) :
    ∃ (d : ℤ) (x : Ω), d ≠ 0 ∧ x^2 = (d:Ω) ∧ Switch H x := by
  obtain ⟨a,ha,hs⟩ := switched ho hi
  obtain ⟨r,hr⟩ := rational_square hs
  let x := a * r.den
  have hz : x ≠ 0 := mul_ne_zero ha (Nat.cast_ne_zero.mpr r.den_ne_zero)
  have he : x^2 = ((r.num * r.den:ℤ):Ω) := by
    rw [Int.cast_mul,Int.cast_natCast,show x = a*r.den from rfl,mul_pow,← hr,
      show algebraMap ℚ Ω r = (r:Ω) from rfl,Rat.cast_def]
    have hu : (r.den:Ω) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
    field_simp
  refine ⟨r.num*r.den,x,?_,he,fun g => ?_⟩
  · intro h
    rw [h,Int.cast_zero] at he
    exact pow_ne_zero _ hz he
  unfold x
  rw [map_mul,map_natCast,hs g]
  split <;> simp
end GLPrime.IndexSign
end
end

-- IndexSign.Residue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.IndexSign
open New GLPrime.PlaceTheory GLPrime.QuarticField
variable {H : Subgroup GQ} {g y : GQ} {d : ℤ} {p n N : ℕ}
open IsLocalRing
variable [Fact p.Prime]
lemma euler {R : Type*} [Field R] [CharP R p] {z : R} (h : z^2 = (d:R))
    (hp : Odd p) : z^p = (legendreSym p d:R)*z := by
  have hv := congrArg (ZMod.castHom (dvd_refl p) R) (legendreSym.eq_pow p d)
  rw [map_intCast,map_pow,map_intCast] at hv
  rw [hv,← h,← pow_mul,← pow_succ]
  congr 1
  have ht := Nat.mod_add_div p 2
  rw [Nat.odd_iff.mp hp] at ht
  omega
lemma residue_test {R : Type*} [Field R] [CharP R p] (ht : 2 < p) :
    (legendreSym p d:R) = 1 ↔ legendreSym p d = 1 := by
  refine ⟨?_,fun h => by rw [h,Int.cast_one]⟩
  have hu : (2:R) ≠ 0 := by
    norm_cast
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) ht)
      ((CharP.cast_eq_zero_iff R p 2).mp h)
  have he : legendreSym p d = 0 ∨ legendreSym p d = 1 ∨ legendreSym p d = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact jacobiSym.trichotomy _ _
  intro hh
  rcases he with h|h|h
  · simp [h] at hh
  · exact h
  rw [h,Int.cast_neg,Int.cast_one] at hh
  exact (hu (by linear_combination -hh)).elim
lemma frob {x : Ω} (hd : d ≠ 0) (he : x^2=(d:Ω)) (hs : Switch H x)
    (ht : 2 < p) (hv : d.natAbs < p) (hg : Arithmetic p g) :
    g ∈ H ↔ legendreSym p d = 1 := by
  obtain ⟨A,ha,hf⟩ := hg
  haveI : CharP (ResidueField A) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),← map_natCast (residue A),
      residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
    simpa using ha
  have hx : x ∈ A := by
    rw [← A.valuation_le_one_iff]
    by_contra! h
    have hu := one_lt_pow₀ h (by decide : (2:ℕ) ≠ 0)
    rw [← map_pow,he] at hu
    exact hu.not_ge ((A.valuation_le_one_iff _).mpr (intCast_mem A d))
  let y : A := ⟨x,hx⟩
  let f := residue A
  have hh : f y ^ 2 = (d:ResidueField A) := by
    rw [← map_pow,← map_intCast f]
    exact congrArg f (Subtype.ext he)
  have hn : f y ≠ 0 := by
    intro h
    rw [h,zero_pow two_ne_zero] at hh
    have hu := (CharP.intCast_eq_zero_iff (ResidueField A) p d).mp hh.symm
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hd) hv (by simpa using Int.natAbs_dvd_natAbs.mpr hu)
  let r : ℤ := if g ∈ H then 1 else -1
  have hu : (r:Ω)*x = g x := by rw [hs g];unfold r;split <;> simp
  have hh' : f ((r:A)*y) = f y ^ p := by
    rw [← map_pow,← sub_eq_zero,← map_sub,residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation ((r:Ω)*x-x^p) < 1
    rw [hu]
    exact hf.valuation_sub_pow_lt_one ((A.valuation_le_one_iff _).mpr hx)
  have po := (Fact.out : p.Prime).odd_of_ne_two ht.ne'
  rw [map_mul,map_intCast,euler hh po] at hh'
  have hl := mul_right_cancel₀ hn hh'
  rw [← residue_test (R:=ResidueField A) ht,← hl]
  by_cases h : g ∈ H
  · simp [r,h]
  simp only [r,h,if_false,Int.cast_neg,Int.cast_one,false_iff]
  intro he'
  have he₂ : ((2:ℕ):ResidueField A) = 0 := by push_cast;linear_combination -he'
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) ht
    ((CharP.cast_eq_zero_iff (ResidueField A) p 2).mp he₂)
end GLPrime.IndexSign
end
end

-- IndexSign.Jacobi
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.IndexSign
open New GLPrime.PlaceTheory GLPrime.QuarticField
variable {H : Subgroup GQ} {g y : GQ} {d : ℤ} {p n N : ℕ}
variable [NeZero N]
lemma odd_unit (hN : N = 4*d.natAbs) (x : (ZMod N)ˣ) : Odd (x:ZMod N).val := by
  apply Nat.coprime_two_right.mp
  refine (ZMod.val_coe_unit_coprime x).of_dvd_right ?_
  omega
def value (d : ℤ) (x : (ZMod N)ˣ) : ℂ := jacobiSym d (x:ZMod N).val
lemma value_power (hN : N = 4*d.natAbs) (x : (ZMod N)ˣ) : value d x ^ 2 = 1 := by
  have ht : d.natAbs.Coprime (x:ZMod N).val :=
    ((ZMod.val_coe_unit_coprime x).of_dvd_right (show d.natAbs ∣ N by
      rw [hN];exact dvd_mul_left _ _)).symm
  have he : Int.gcd d ((x:ZMod N).val:ℤ) = 1 := by
    simpa only [Int.gcd,Int.natAbs_natCast] using ht.gcd_eq_one
  rw [value,← Int.cast_pow,jacobiSym.sq_one he,Int.cast_one]
lemma value_at (hN : N = 4*d.natAbs) (x : (ZMod N)ˣ) (hn : Odd n)
    (he : (n:ZMod N) = x) : value d x = (jacobiSym d n:ℂ) := by
  rw [value,← he,ZMod.val_natCast,hN,jacobiSym.mod_right d hn]
lemma value_product (hN : N = 4*d.natAbs) (x y : (ZMod N)ˣ) :
    value d (x*y) = value d x * value d y := by
  have hx := odd_unit hN x
  have hy := odd_unit hN y
  rw [value_at hN _ (hx.mul hy) (by simp),jacobiSym.mul_right' _ hx.pos.ne' hy.pos.ne',
    Int.cast_mul]
  rfl
def hom (hN : N = 4*d.natAbs) : (ZMod N)ˣ →* ℂˣ where
  toFun x := ⟨value d x,value d x,by rw [← sq,value_power hN],
    by rw [← sq,value_power hN]⟩
  map_one' := by
    apply Units.ext
    change value d (1:(ZMod N)ˣ) = 1
    rw [value_at hN _ (by decide : Odd 1) (by simp),jacobiSym.one_right,Int.cast_one]
  map_mul' x y := Units.ext (value_product hN x y)
def symbol (hN : N = 4*d.natAbs) : DirichletCharacter ℂ N := MulChar.ofUnitHom (hom hN)
lemma symbol_square (hN : N = 4*d.natAbs) : symbol hN ^ 2 = 1 := by
  apply MulChar.ext
  intro x
  rw [MulChar.pow_apply_coe,MulChar.one_apply_coe,symbol,MulChar.ofUnitHom_coe]
  exact value_power hN x
lemma symbol_at (hN : N = 4*d.natAbs) (hn : n.Coprime N) (ho : Odd n) :
    symbol hN n = (jacobiSym d n:ℂ) := by
  let x := ZMod.unitOfCoprime n hn
  have he : (n:ZMod N) = x := by simp [x]
  rw [symbol,he,MulChar.ofUnitHom_coe]
  exact value_at hN x ho he
end GLPrime.IndexSign
end
end

-- IndexSign.Character
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.IndexSign
open New GLPrime.PlaceTheory GLPrime.QuarticField
variable {H : Subgroup GQ} {g y : GQ} {d : ℤ} {p n N : ℕ}
open NumberField
theorem arithmetic_exists (hp : p.Prime) : ∃ g, Arithmetic p g := by
  have he := (ratPlace hp).isPlaceOver_placeOver
  obtain ⟨g,hg⟩ := he.exists_isFrob GQ
  have ht := he.valuation_q_lt_one
  rw [q_ratPlace] at hg ht
  exact ⟨g,_,ht,hg⟩
theorem attached (ho : IsOpen (H:Set GQ)) (hi : H.index = 2) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ g : GQ, Arithmetic p g →
        (g ∈ H ↔ ψ p = 1) := by
  obtain ⟨d,x,hd,he,hs⟩ := square_root ho hi
  let q := 4 * d.natAbs
  have hq : 0 < q := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hd)
  letI : NeZero q := ⟨hq.ne'⟩
  let ψ : DirichletCharacter ℂ q := symbol (d:=d) (N:=q) rfl
  have hv : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ g : GQ, Arithmetic p g →
      (g ∈ H ↔ ψ p = 1) := by
    filter_upwards [eventually_gt_atTop q,eventually_gt_atTop 2,
      eventually_gt_atTop d.natAbs] with p hp ht hu h g hg
    have hn := h.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hp)
    have hm : ψ p = (legendreSym p d:ℂ) := by
      rw [jacobiSym.legendreSym.to_jacobiSym]
      exact symbol_at _ hn (h.out.odd_of_ne_two ht.ne')
    rw [hm,frob hd he hs ht hu hg]
    norm_cast
  refine ⟨q,hq,ψ,?_,symbol_square _,hv⟩
  intro h
  have ht : Dense (H:Set GQ) := by
    apply dense_arithmetic (P:=fun g => g ∈ H)
    filter_upwards [hv,eventually_gt_atTop q] with p hp ht hP g hg
    refine (hp g hg).mpr ?_
    rw [h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr
      (hP.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq ht)))
  obtain ⟨y,hy,_⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hi
  exact hy ((H.isClosed_of_isOpen ho).closure_subset_iff.mpr (Set.Subset.refl _) (ht y))
end GLPrime.IndexSign
end
end

-- IndexSign.CM
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.IndexSign
open New GLPrime.PlaceTheory GLPrime.QuarticField
variable {H : Subgroup GQ} {g y : GQ} {d : ℤ} {p n N : ℕ}
open GLPrime.Harmonic
variable {ℓ k : ℕ} [Fact ℓ.Prime] {a : ℕ → ℂ} {ρ : GQ →* M₂ ℚ_[ℓ]}
theorem no_pair (hn : ¬HolShift.HasCM a)
    (hb : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ g : GQ, Arithmetic p g →
      (ρ g).trace = 0 → a p = 0) : NoPair ρ := by
  intro H ho hi
  by_contra! he
  obtain ⟨q,hq,ψ,hψ,hv,ha⟩ := attached ho hi
  apply hn
  refine ⟨q,hq,ψ,hψ,hv,eventually_atTop.mp ?_⟩
  filter_upwards [hb,ha] with p hp h hp'
  letI : Fact p.Prime := ⟨hp'⟩
  obtain ⟨g,hg⟩ := arithmetic_exists hp'
  by_cases hu : g ∈ H
  · rw [(h g hg).mp hu,mul_one]
  rw [hp g hg (he g hu),zero_mul]
theorem table_no_pair (T : Table ℓ g k a) (hn : ¬HolShift.HasCM a) : NoPair T.ρ := by
  letI := T.field
  refine no_pair hn ?_
  filter_upwards [T.primes] with p h _ y hy hz
  obtain ⟨x,_,hx,ht,_⟩ := h.2 1
  have he : T.localMap x = 0 := (ht y hy).symm.trans hz
  have hx' : x=0 := T.localMap.injective (by rw [he,map_zero])
  simpa [hx'] using hx.symm
end GLPrime.IndexSign
end
end

-- Exponents.Digits
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
lemma digit_zero : toZModPow k x = 0 ↔ ((p:ℤ_[p]))^k ∣ x := by
  rw [← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton]
lemma digit_eq : toZModPow k x = toZModPow k y ↔ ((p:ℤ_[p]))^k ∣ x - y := by
  rw [← digit_zero,map_sub,sub_eq_zero]
lemma lower (h : toZModPow k x = toZModPow k y) (hb : b ≤ k) :
    toZModPow b x = toZModPow b y :=
  digit_eq.mpr ((pow_dvd_pow _ hb).trans (digit_eq.mp h))
lemma opposite (h : ¬ ((p:ℤ_[p]))^(k+1) ∣ x) : x ∣ ((p:ℤ_[p]))^k := by
  have hn : x ≠ 0 := by rintro rfl;exact h (dvd_zero _)
  have hv : x.valuation ≤ k := by
    by_contra! ht
    exact h (Ideal.mem_span_singleton.mp ((mem_span_pow_iff_le_valuation x hn _).mpr ht))
  nth_rw 1 [unitCoeff_spec hn]
  simpa [Units.isUnit,IsUnit.dvd_mul_left] using pow_dvd_pow ((p:ℤ_[p])) hv
lemma cancel (hx : ¬((p:ℤ_[p]))^(b+1) ∣ x) (h : ((p:ℤ_[p]))^(b+k) ∣ x*y) : ((p:ℤ_[p]))^k ∣ y := by
  have ht := h.trans (mul_dvd_mul_right (opposite hx) y)
  rw [pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))] at ht
  exact ht
lemma digit_distinct (hn : x ≠ y) :
    ∀ᶠ b : ℕ in atTop, toZModPow b x ≠ toZModPow b y := by
  obtain ⟨a,ha⟩ : ∃ a, toZModPow a x ≠ toZModPow a y := by
    by_contra! h
    exact hn (ext_of_toZModPow.mp h)
  filter_upwards [eventually_ge_atTop a] with b hb h using ha (lower h hb)
end GLPrime.LinearGrowth
end
end

-- Exponents.Newton
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
lemma factorial_bound (n : ℕ) : (n.factorial : (ℤ_[p])) ∣ ((p:ℤ_[p]))^n := by
  apply opposite
  have ht : FiniteMultiplicity p n.factorial :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,Nat.factorial_pos n⟩
  have h := ht.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_of_le (multiplicity_factorial_le p n))
  rw [← Int.cast_natCast n.factorial,PadicInt.pow_p_dvd_int_iff]
  exact_mod_cast h
def smallFalling (p j : ℕ) [Fact p.Prime] : (ℤ_[p])[X] :=
  ∏ i ∈ range j, (X - C ((p:ℤ_[p]) * i))
lemma falling_at (n j : ℕ) :
    (smallFalling p j).eval (((p:ℤ_[p]))*(n:(ℤ_[p]))) = ((p:ℤ_[p]))^j * (n.descFactorial j:(ℤ_[p])) := by
  rw [← descPochhammer_eval_eq_descFactorial,descPochhammer_eval_eq_prod_range]
  simp [smallFalling,eval_prod,← mul_sub,Finset.prod_mul_distrib]
lemma binomial_piece (h : ((p:ℤ_[p]))^2 ∣ x) (j : ℕ) : ∃ P : (ℤ_[p])[X],
    ∀ n : ℕ, P.eval (((p:ℤ_[p]))*(n:(ℤ_[p]))) = x^j * (n.choose j:(ℤ_[p])) := by
  obtain ⟨b,hb⟩ := factorial_bound (p:=p) j
  obtain ⟨a,ha⟩ := h
  refine ⟨C (b*a^j) * smallFalling p j,fun n => ?_⟩
  rw [eval_mul,eval_C,falling_at,ha,mul_pow,← pow_mul,mul_comm 2,pow_mul,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  rw [hb]
  ring
lemma truncate (h : ((p:ℤ_[p])) ∣ x) (n k : ℕ) :
    toZModPow k ((1+x)^n) =
      toZModPow k (∑ j ∈ range k, x^j * (n.choose j:(ℤ_[p]))) := by
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one,map_sum]
  by_cases hn : n+1 ≤ k
  · apply Finset.sum_subset (range_mono hn)
    intro j _ hj
    simp only [mem_range,not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (by omega : n < j)]
  symm
  apply Finset.sum_subset (range_mono (by omega : k ≤ n+1))
  intro j _ hj
  have he := (pow_dvd_pow ((p:ℤ_[p])) (show k ≤ j by simpa using hj)).trans (pow_dvd_pow_of_dvd h j)
  exact digit_zero.mpr (he.trans (dvd_mul_right _ _))
lemma approximate (hx : ((p:ℤ_[p]))^2 ∣ x-1) (k : ℕ) :
    ∃ P : (ℤ_[p])[X], ∀ n : ℕ, toZModPow k (P.eval (((p:ℤ_[p]))*(n:(ℤ_[p])))) = toZModPow k (x^n) := by
  choose P hP using binomial_piece hx
  have h : ((p:ℤ_[p])) ∣ x-1 := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hx
  refine ⟨∑ j ∈ range k, P j,fun n => ?_⟩
  rw [eval_finsetSum]
  simp only [hP]
  simpa only [show (1:(ℤ_[p]))+(x-1)=x by ring] using (truncate h n k).symm
end GLPrime.LinearGrowth
end
end

-- Exponents.Schwarz
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
variable {ι : Type*} {s : Finset ι}
lemma separation (P : (ℤ_[p])[X]) {a c : (ℤ_[p])} (h : toZModPow b (P.eval a) ≠ toZModPow b (P.eval c)) :
    toZModPow b a ≠ toZModPow b c :=
  fun he => h (digit_eq.mpr ((digit_eq.mp he).trans (sub_dvd_eval_sub a c P)))
lemma division (P : (ℤ_[p])[X]) (a : (ℤ_[p])) :
    ∃ Q : (ℤ_[p])[X], ∀ x : (ℤ_[p]), P.eval x = P.eval a + (x-a)*Q.eval x := by
  obtain ⟨Q,hQ⟩ := X_sub_C_dvd_sub_C_eval (a:=a) (p:=P)
  refine ⟨Q,fun x => ?_⟩
  have he := congrArg (Polynomial.eval x) hQ
  rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C] at he
  exact (sub_eq_iff_eq_add'.mp he)
lemma schwarz {w : ι → (ℤ_[p])} (P : (ℤ_[p])[X]) (hs : ∀ i ∈ s, ((p:ℤ_[p])) ∣ w i)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → toZModPow (p:=p) (b+1) (w i) ≠ toZModPow (p:=p) (b+1) (w j))
    (hz : ∀ i ∈ s, ((p:ℤ_[p]))^((b+1)*s.card) ∣ P.eval (w i)) (hx : ((p:ℤ_[p])) ∣ x) :
    ((p:ℤ_[p]))^s.card ∣ P.eval x := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a s ha ih =>
    have ht := hz a (mem_insert_self _ _)
    obtain ⟨Q,hQ⟩ := division P (w a)
    have hq : ((p:ℤ_[p]))^s.card ∣ Q.eval x := by
      refine ih Q (fun i hi => hs i (mem_insert_of_mem hi))
        (fun i hi j hj => he i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) ?_
      intro i hi
      have ht' := hz i (mem_insert_of_mem hi)
      have he' := he i (mem_insert_of_mem hi) a (mem_insert_self _ _)
        (fun e => ha (e ▸ hi))
      have hu := dvd_sub ht' ht
      rw [hQ (w i),add_sub_cancel_left] at hu
      apply cancel (b:=b) (x:=w i-w a) (mt digit_eq.mpr he')
      refine (pow_dvd_pow _ ?_).trans hu
      rw [card_insert_of_notMem ha,mul_add,mul_one]
      omega
    rw [hQ,card_insert_of_notMem ha]
    apply dvd_add
    · apply Dvd.dvd.trans _ ht
      rw [card_insert_of_notMem ha]
      exact pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by omega))
    rw [pow_succ']
    exact mul_dvd_mul (dvd_sub hx (hs a (mem_insert_self _ _))) hq
end GLPrime.LinearGrowth
end
end

-- Exponents.Curve
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
variable {ι : Type*} {L : ℕ}
def Coherent (f g : ι → (ℤ_[p])) : Prop :=
  ∀ k : ℕ, ∃ X Y : (ℤ_[p]), ((p:ℤ_[p]))^2 ∣ X-1 ∧ ((p:ℤ_[p]))^2 ∣ Y-1 ∧
    ∀ i, ∃ t : ℕ, toZModPow k (f i) = toZModPow k (X^t) ∧
      toZModPow k (g i) = toZModPow k (Y^t)
abbrev Slot (L : ℕ) := Fin (L+1) × Fin (L+1)
def mon {A : Type*} [CommRing A] (i : Slot L) (x y : A) :=
  x^i.1.val * y^i.2.val
def form {A : Type*} [CommRing A] (c : Slot L → ℤ) (x y : A) :=
  ∑ i, (c i : A) * mon i x y
lemma mon_power {A : Type*} [CommRing A] (i : Slot L) (x y : A) (t : ℕ) :
    mon i (x^t) (y^t) = (mon i x y)^t := by
  simp only [mon,mul_pow,← pow_mul,mul_comm t]
lemma form_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (c : Slot L → ℤ) (x y : A) :
    φ (form c x y) = form c (φ x) (φ y) := by
  simp only [form,mon,map_sum,map_mul,map_pow,map_intCast]
lemma form_eval (c : Slot L → ℤ) (P Q : (ℤ_[p])[X]) (w : (ℤ_[p])) :
    (form c P Q).eval w = form c (P.eval w) (Q.eval w) :=
  form_map (evalRingHom w) c P Q
lemma sep_index (s : Finset ι) {f : ι → (ℤ_[p])} (ho : Set.InjOn f (s : Set ι)) :
    ∃ b : ℕ, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      toZModPow (p:=p) (b+1) (f i) ≠ toZModPow (p:=p) (b+1) (f j) := by
  have hv : ∀ᶠ b : ℕ in atTop, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      toZModPow (p:=p) b (f i) ≠ toZModPow (p:=p) b (f j) := by
    apply (eventually_all_finset s).mpr
    intro i hi
    apply (eventually_all_finset s).mpr
    intro j hj
    by_cases h : i = j
    · exact Eventually.of_forall (fun b hn => (hn h).elim)
    filter_upwards [digit_distinct (show f i ≠ f j from mt (ho hi hj) h)] with b hb _ using hb
  obtain ⟨b,hb⟩ := hv.exists
  exact ⟨b, fun i hi j hj hij h => hb i hi j hj hij (lower h (Nat.le_succ b))⟩
end GLPrime.LinearGrowth
end
end

-- Exponents.Auxiliary
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
variable {L D H : ℕ}
lemma slot_size (L : ℕ) : Fintype.card (Slot L) = (L+1)^2 := by
  simp [Slot,sq]
lemma count_arrays (h : D*D < H*(L+1)^2) :
    Fintype.card (Fin D → ZMod (p^D)) < Fintype.card (Slot L → Fin (p^H)) := by
  have : NeZero (p^D) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,slot_size,← pow_mul]
  exact Nat.pow_lt_pow_right hp.out.one_lt h
lemma auxiliary (h : D*D < H*(L+1)^2) (e : Slot L → ZMod (p^D)) :
    ∃ c : Slot L → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ (p:ℤ)^H) ∧
      ∀ r : ℕ, r < D → ∑ i, (c i : ZMod (p^D)) * e i ^ r = 0 := by
  let a (v : Slot L → Fin (p^H)) (r : Fin D) :=
    ∑ i, ((v i).val : ZMod (p^D)) * e i ^ r.val
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt a (count_arrays h)
  refine ⟨fun i => (v i).val - (w i).val,?_,?_,?_⟩
  · intro hu
    apply hne
    funext i
    have he' := congrFun hu i
    change ((v i).val:ℤ) - (w i).val = 0 at he'
    exact Fin.ext (Int.ofNat_injective (sub_eq_zero.mp he'))
  · intro i
    have hv : ((v i).val:ℤ) < (p:ℤ)^H := by exact_mod_cast (v i).isLt
    have hw : ((w i).val:ℤ) < (p:ℤ)^H := by exact_mod_cast (w i).isLt
    dsimp only
    exact abs_le.mpr ⟨by omega,by omega⟩
  · intro r hr
    simp only [Int.cast_sub,Int.cast_natCast,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
    exact congrFun he ⟨r,hr⟩
end GLPrime.LinearGrowth
end
end

-- Exponents.Transport
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
variable {ι : Type*} {L : ℕ}
lemma extrapolate {f g : ι → (ℤ_[p])} (hc : Coherent f g)
    (s : Finset ι) (ho : Set.InjOn f (s : Set ι)) (c : Slot L → ℤ)
    (hz : ∀ i ∈ s, form c (f i) (g i) = 0) (j : ι) :
    ((p:ℤ_[p]))^s.card ∣ form c (f j) (g j) := by
  obtain ⟨b,hb⟩ := sep_index s ho
  let k := (b+1)*(s.card+1)
  have hbk : b+1 ≤ k := Nat.le_mul_of_pos_right _ (by omega)
  have hsk : (b+1)*s.card ≤ k := Nat.mul_le_mul_left _ (by omega)
  have hck : s.card ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hsk
  obtain ⟨X,Y,hX,hY,ht⟩ := hc k
  choose t ht ht' using ht
  obtain ⟨P,hP⟩ := approximate hX k
  obtain ⟨Q,hQ⟩ := approximate hY k
  let w := fun i => ((p:ℤ_[p]))*(t i:(ℤ_[p]))
  have hw (i : ι) : ((p:ℤ_[p])) ∣ w i := dvd_mul_right _ _
  have he (i : ι) :
      toZModPow k ((form c P Q).eval (w i)) = toZModPow k (form c (f i) (g i)) := by
    rw [form_eval,form_map,form_map,ht i,ht' i,hP (t i),hQ (t i)]
  have hs (i) (hi : i ∈ s) (a) (ha : a ∈ s) (hia : i ≠ a) :
      toZModPow (p:=p) (b+1) (w i) ≠ toZModPow (p:=p) (b+1) (w a) := by
    apply separation P
    rw [lower (hP (t i)) hbk,lower (hP (t a)) hbk,← lower (ht i) hbk,← lower (ht a) hbk]
    exact hb i hi a ha hia
  have hu (i) (hi : i ∈ s) : ((p:ℤ_[p]))^((b+1)*s.card) ∣ (form c P Q).eval (w i) := by
    apply digit_zero.mp
    rw [lower (he i) hsk,hz i hi,map_zero]
  apply digit_zero.mp
  rw [← lower (he j) hck]
  exact digit_zero.mpr (schwarz (form c P Q) (fun i _ => hw i) hs hu (hw j))
end GLPrime.LinearGrowth
end
end

-- Exponents.Existence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
variable {ι : Type*} {L D H : ℕ}
lemma mon_principal (hx : ((p:ℤ_[p]))^2 ∣ x-1) (hy : ((p:ℤ_[p]))^2 ∣ y-1) (i : Slot L) :
    ((p:ℤ_[p])) ∣ mon i x y - 1 := by
  have hx' := lower (digit_eq.mpr hx) (by decide : (1:ℕ) ≤ 2)
  have hy' := lower (digit_eq.mpr hy) (by decide : (1:ℕ) ≤ 2)
  rw [← pow_one ((p:ℤ_[p])),← digit_eq,mon,map_mul,map_pow,map_pow,hx',hy',map_one,one_pow,one_pow,one_mul]
lemma moment_to_zero (hx : ((p:ℤ_[p]))^2 ∣ x-1) (hy : ((p:ℤ_[p]))^2 ∣ y-1) (c : Slot L → ℤ)
    (he : ∀ r : ℕ, r < D →
      ∑ i, (c i : ZMod (p^D)) * (toZModPow D (mon i x y - 1)) ^ r = 0)
    (t : ℕ) : toZModPow D (form c (x^t) (y^t)) = 0 := by
  have hu (i : Slot L) : toZModPow D ((mon i x y)^t) =
      ∑ r ∈ range D, (toZModPow D (mon i x y - 1)) ^ r * (t.choose r : ZMod (p^D)) := by
    simpa only [show 1 + (mon i x y - 1) = mon i x y by ring,map_sum,map_mul,map_pow,map_natCast]
      using truncate (mon_principal hx hy i) t D
  unfold form
  rw [map_sum]
  simp only [map_mul,map_intCast,mon_power,hu,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun r hr => by rw [← Finset.sum_mul,he r (mem_range.mp hr),zero_mul]
lemma construct {f g : ι → (ℤ_[p])} (hc : Coherent f g) (h : D*D < H*(L+1)^2) :
    ∃ c : Slot L → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ (p:ℤ)^H) ∧
      ∀ j, ((p:ℤ_[p]))^D ∣ form c (f j) (g j) := by
  obtain ⟨x,y,hx,hy,ht⟩ := hc D
  obtain ⟨c,hn,hc',he⟩ := auxiliary h (fun i => toZModPow D (mon i x y - 1))
  refine ⟨c,hn,hc',?_⟩
  intro j
  obtain ⟨t,hu,hv⟩ := ht j
  rw [← digit_zero,form_map,hu,hv,← form_map]
  exact moment_to_zero hx hy c he t
end GLPrime.LinearGrowth
end
end

-- Exponents.Parameters
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
lemma cost (C b t : ℕ) (hb : 1 ≤ b) (ht : b^3 ≤ t) :
    C*(b^7 + (b^4+1)*(t+1) + 1) < (6*C+1)*b^4*t := by
  have hb' : 1 ≤ b^4 := one_le_pow₀ hb
  have ht' : 1 ≤ t := (one_le_pow₀ hb).trans ht
  have hb7 : b^7 ≤ b^4*t := by
    rw [show (7:ℕ)=4+3 by rfl,pow_add]
    gcongr
  calc
    C*(b^7 + (b^4+1)*(t+1) + 1) ≤ C*(b^4*t+(b^4+b^4)*(t+t)+b^4*t) := by
      have hu : 1 ≤ b^4*t := one_le_mul_of_one_le_of_one_le hb' ht'
      gcongr
    _ = 6*C*b^4*t := by ring
    _ < (6*C+1)*b^4*t := by gcongr;omega
lemma parameters (C : ℕ) : ∃ L H D T : ℕ,
    D*D < H*(L+1)^2 ∧
    C*(H+(L+1)*(T+1)+1) < D ∧
    ∀ t : ℕ, T ≤ t → C*(H+(L+1)*((t+1)+1)+1) < (t+1)^3 := by
  let A := 6*C+1
  let b := A^2+1
  have hb : 1 ≤ b := Nat.succ_pos _
  have ha : A ≤ b := Nat.le_succ_of_le (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) A)
  refine ⟨b^4,b^7,A*b^7,b^3,?_,?_,?_⟩
  · calc
      A*b^7*(A*b^7) = A^2*(b^7)^2 := by ring
      _ < b*(b^7)^2 := (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity))
      _ = b^7*(b^4)^2 := by ring
      _ ≤ b^7*(b^4+1)^2 := by gcongr;omega
  · calc
      _ < A*b^4*b^3 := cost C b _ hb le_rfl
      _ = _ := by ring
  intro t ht
  have ht' : b^3 ≤ t+1 := Nat.le_succ_of_le ht
  calc
    _ < A*b^4*(t+1) := cost C b _ hb ht'
    _ ≤ (b^2)*b^4*(t+1) := by
      have hv : A ≤ b^2 := ha.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) b)
      gcongr
    _ = (b^3)^2*(t+1) := by ring
    _ ≤ (t+1)^2*(t+1) := by gcongr
    _ = (t+1)^3 := by ring
end GLPrime.LinearGrowth
end
end

-- Exponents.Box
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
abbrev Triple := Fin 3 → ℕ
def box (t : ℕ) : Finset Triple := Fintype.piFinset fun _ => range (t+1)
lemma mem_box {t : ℕ} {e : Triple} : e ∈ box t ↔ ∀ i, e i ≤ t := by
  simp [box,Fintype.mem_piFinset,Nat.lt_succ_iff]
lemma size_box (t : ℕ) : (box t).card = (t+1)^3 := by
  simp [box]
def Linear (f g : Triple → (ℤ_[p])) : Prop :=
  ∃ C : ℕ, ∀ (L H t m : ℕ) (c : Slot L → ℤ) (_ : ∀ i, |c i| ≤ (p:ℤ)^H)
    (e : Triple) (_ : e ∈ box t), ((p:ℤ_[p]))^m ∣ form c (f e) (g e) →
      C*(H+(L+1)*(t+1)+1) < m → form c (f e) (g e) = 0
lemma all_zero {f g : Triple → (ℤ_[p])} (hc : Coherent f g) (hf : Function.Injective f)
    (hg : Linear f g) :
    ∃ (L : ℕ) (c : Slot L → ℤ), c ≠ 0 ∧ ∀ e, form c (f e) (g e) = 0 := by
  obtain ⟨C,hC⟩ := hg
  obtain ⟨L,H,D,T,hd,hi,hstep⟩ := parameters C
  obtain ⟨c,hn,hc',ha⟩ := construct hc hd
  have h (t : ℕ) (ht : T ≤ t) : ∀ e ∈ box t, form c (f e) (g e) = 0 := by
    induction t,ht using Nat.le_induction with
    | base => exact fun e he => hC L H T D c hc' e he (ha e) hi
    | succ t ht ih =>
      intro e he
      have hu := extrapolate hc (box t) hf.injOn c ih e
      rw [size_box] at hu
      exact hC L H (t+1) _ c hc' e he hu (hstep t ht)
  refine ⟨L,c,hn,fun e => h (T + ∑ i, e i) (Nat.le_add_right _ _) e ?_⟩
  apply mem_box.mpr
  intro i
  exact le_trans (Finset.single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) (mem_univ i))
    (Nat.le_add_left _ _)
end GLPrime.LinearGrowth
end
end

-- Exponents.Six
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
def combination {A : Type*} [CommMonoid A] (x : Fin 3 → A) (e : Triple) :=
  ∏ i, x i ^ e i
lemma combination_single {A : Type*} [CommMonoid A] (x : Fin 3 → A) (n : ℕ) :
    combination x (fun i => if i = 0 then n else 0) = x 0 ^ n := by
  rw [combination,Finset.prod_eq_single 0]
  · simp
  · intro i _ hi
    simp [hi]
  · simp
lemma distinct_powers {L : ℕ} (h : Function.Injective (fun i : Slot L => mon i x y))
    (c : Slot L → ℤ) (hz : ∀ n : ℕ, form c (x^n) (y^n) = 0) :
    c = 0 := by
  let e := (Fintype.equivFin (Slot L)).symm
  have he := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (h.comp e.injective)
    (v:=fun i => (c (e i) : (ℤ_[p]))) (by
      intro i
      have hv := hz i.val
      simp only [form,mon_power] at hv
      exact (e.sum_comp (fun j => (c j:(ℤ_[p])) * mon j x y ^ i.val)).trans hv)
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  have hv : (c (e j):(ℤ_[p])) = 0 := congrFun he j
  simpa using hv
lemma six (x y : Fin 3 → (ℤ_[p])) (hc : Coherent (combination x) (combination y))
    (hf : Function.Injective (combination x)) (hg : Linear (combination x) (combination y)) :
    ∃ (L : ℕ) (i j : Slot L), i ≠ j ∧ mon i (x 0) (y 0) = mon j (x 0) (y 0) := by
  obtain ⟨L,c,hn,hz⟩ := all_zero hc hf hg
  by_contra! h
  apply hn
  apply distinct_powers (x:=x 0) (y:=y 0) (fun i j he => by_contra fun hn' => h L i j hn' he) c
  intro n
  simpa only [combination_single] using hz (fun i => if i = 0 then n else 0)
end GLPrime.LinearGrowth
end
end

-- Exponents.Norm
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
open IntermediateField
variable {E : Type} [Field E] [NumberField E]
lemma norm_integer {z : E} (hz : IsIntegral ℤ z) :
    ∃ a : ℤ, (a:ℚ) = Algebra.norm ℚ z ∧ (minpoly ℤ z).coeff 0 ∣ a := by
  let r := Module.finrank (adjoin ℚ ({z} : Set E)) E
  let d := (adjoin.powerBasis (hz.tower_top (A:=ℚ))).dim
  refine ⟨((-1)^d * (minpoly ℤ z).coeff 0)^r,?_,
    dvd_pow (dvd_mul_left _ _) (show r ≠ 0 from Module.finrank_pos.ne')⟩
  rw [Algebra.norm_eq_norm_adjoin ℚ z,← adjoin.powerBasis_gen (hz.tower_top (A:=ℚ)),
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,adjoin.powerBasis_gen,minpoly_gen,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz,coeff_map]
  simp [d,r]
lemma coeff_divides (σ : E →+* ℚ_[p]) {z : E} (he : σ z = (x : ℚ_[p])) :
    x ∣ (((minpoly ℤ z).coeff 0 : ℤ) : (ℤ_[p])) := by
  have hu : ((minpoly ℤ z).map (algebraMap ℤ (ℤ_[p]))).IsRoot x := by
    rw [IsRoot,eval_map_algebraMap]
    apply (show Function.Injective (PadicInt.Coe.ringHom (p:=p)) from fun _ _ h => Subtype.ext h)
    let σ' : E →ₐ[ℤ] ℚ_[p] := σ.toIntAlgHom
    let φ := (PadicInt.Coe.ringHom (p:=p)).toIntAlgHom
    change φ (aeval x (minpoly ℤ z)) = φ 0
    rw [← aeval_algHom_apply,show φ x = σ' z from he.symm,aeval_algHom_apply,minpoly.aeval,
      map_zero,map_zero]
  simpa [coeff_map] using hu.dvd_coeff_zero
lemma digits_le_norm (σ : E →+* ℚ_[p]) {z : E} (hz : IsIntegral ℤ z)
    (he : σ z = (x : ℚ_[p])) (hd : ((p:ℤ_[p]))^m ∣ x) (hn : z ≠ 0) :
    (p:ℝ)^m ≤ ∏ τ : E →ₐ[ℚ] ℂ, ‖τ z‖ := by
  obtain ⟨a,ha,hd'⟩ := norm_integer hz
  have h : (p:ℤ)^m ∣ a := by
    rw [← PadicInt.pow_p_dvd_int_iff]
    exact (hd.trans (coeff_divides σ he)).trans (map_dvd (Int.castRingHom (ℤ_[p])) hd')
  have hne : a ≠ 0 := by
    intro ht
    exact Algebra.norm_ne_zero_iff.mpr hn (ha.symm.trans (by simp [ht]))
  have hu := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr h)
  rw [← norm_prod,← Algebra.norm_eq_prod_embeddings ℚ ℂ,← ha,map_intCast,Complex.norm_intCast]
  exact_mod_cast hu
end GLPrime.LinearGrowth
end
end

-- Exponents.Magnitude
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
open IntermediateField
variable {E : Type} [Field E] [NumberField E]
variable {L t H B : ℕ} {a b' : Fin 3 → E}
lemma input_bound (a b : Fin 3 → E) (p : ℕ) [hp : Fact p.Prime] :
    ∃ B : ℕ, ∀ τ : E →ₐ[ℚ] ℂ, ∀ i, ‖τ (a i)‖ ≤ (p:ℝ)^B ∧ ‖τ (b i)‖ ≤ (p:ℝ)^B := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < p by exact_mod_cast hp.out.one_lt)
  suffices ∀ᶠ B : ℕ in atTop, ∀ τ : E →ₐ[ℚ] ℂ, ∀ i, ‖τ (a i)‖ ≤ (p:ℝ)^B ∧
      ‖τ (b i)‖ ≤ (p:ℝ)^B from this.exists
  apply eventually_all.mpr
  intro τ
  apply eventually_all.mpr
  intro i
  exact (ht.eventually (eventually_ge_atTop _)).and (ht.eventually (eventually_ge_atTop _))
lemma bound_combination (τ : E →ₐ[ℚ] ℂ) (ha : ∀ i, ‖τ (a i)‖ ≤ (p:ℝ)^B)
    {e : Triple} (he : e ∈ box t) : ‖τ (combination a e)‖ ≤ (p:ℝ)^(B*t*3) := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  rw [combination,map_prod,norm_prod]
  calc
    _ ≤ ∏ _i : Fin 3, (p:ℝ)^(B*t) := by
      apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
      intro i _
      rw [map_pow,norm_pow,pow_mul]
      exact (pow_le_pow_left₀ (norm_nonneg _) (ha i) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ hp') (mem_box.mp he i))
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul (p:ℝ) (B*t) 3]
lemma bound_slots (L : ℕ) (p : ℕ) [hp : Fact p.Prime] :
    (Fintype.card (Slot L):ℝ) ≤ (p:ℝ)^(L*2) := by
  rw [slot_size,pow_mul]
  have h : L+1 ≤ p^L := (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left hp.out.two_le L)
  exact_mod_cast Nat.pow_le_pow_left h 2
lemma bound_form (τ : E →ₐ[ℚ] ℂ) (ha : ∀ i, ‖τ (a i)‖ ≤ (p:ℝ)^B)
    (hb : ∀ i, ‖τ (b' i)‖ ≤ (p:ℝ)^B) {e : Triple} (he : e ∈ box t)
    (c : Slot L → ℤ) (hc : ∀ i, |c i| ≤ (p:ℤ)^H) :
    ‖τ (form c (combination a e) (combination b' e))‖ ≤
      (p:ℝ)^((6*B+3)*(H+(L+1)*(t+1)+1)) := by
  let D := B*t*3
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hm (i : Slot L) :
      ‖τ ((c i : E) * mon i (combination a e) (combination b' e))‖ ≤
      (p:ℝ)^H * ((p:ℝ)^(D*L) * (p:ℝ)^(D*L)) := by
    rw [map_mul,norm_mul,map_intCast,Complex.norm_intCast,mon,map_mul,norm_mul,
      map_pow,map_pow,norm_pow,norm_pow,pow_mul]
    have hh : |(c i : ℝ)| ≤ (p:ℝ)^H := by exact_mod_cast hc i
    gcongr
    · exact (pow_le_pow_left₀ (norm_nonneg _) (bound_combination τ ha he) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ hp') (Nat.le_of_lt_succ i.1.isLt))
    · exact (pow_le_pow_left₀ (norm_nonneg _) (bound_combination τ hb he) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ hp') (Nat.le_of_lt_succ i.2.isLt))
  rw [form,map_sum]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (Finset.sum_le_sum (fun i _ => hm i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (bound_slots L p) (by positivity))
  simp only [← pow_add]
  apply pow_le_pow_right₀ hp'
  dsimp [D]
  nlinarith [Nat.zero_le (B*L),Nat.zero_le (B*t),Nat.zero_le (B*H)]
end GLPrime.LinearGrowth
end
end

-- Exponents.Height
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
open IntermediateField
variable {E : Type} [Field E] [NumberField E]
variable {L t H B : ℕ} {a b' : Fin 3 → E} {f g : Fin 3 → ℤ_[p]}
lemma integral_combination (ha : ∀ i, IsIntegral ℤ (a i)) (e : Triple) :
    IsIntegral ℤ (combination a e) :=
  IsIntegral.prod _ (fun i _ => (ha i).pow _)
lemma integral_form (ha : ∀ i, IsIntegral ℤ (a i)) (hb : ∀ i, IsIntegral ℤ (b' i))
    (c : Slot L → ℤ) (e : Triple) :
    IsIntegral ℤ (form c (combination a e) (combination b' e)) :=
  IsIntegral.sum _ (fun i _ => (isIntegral_intCast (c i)).mul
    (((integral_combination ha e).pow _).mul ((integral_combination hb e).pow _)))
lemma height (σ : E →+* ℚ_[p]) (ha : ∀ i, IsIntegral ℤ (a i)) (hb : ∀ i, IsIntegral ℤ (b' i))
    (hf : ∀ i, σ (a i) = (f i:ℚ_[p])) (hg : ∀ i, σ (b' i) = (g i:ℚ_[p])) :
    Linear (combination f) (combination g) := by
  obtain ⟨B,hB⟩ := input_bound a b' p
  let l := Fintype.card (E →ₐ[ℚ] ℂ)
  refine ⟨(6*B+3)*l,?_⟩
  intro L H t m c hc e he hd hm
  let z := form c (combination a e) (combination b' e)
  let w := form c (combination f e) (combination g e)
  have hw : σ z = (w:ℚ_[p]) := by
    change _ = PadicInt.Coe.ringHom w
    simp only [z,w,form_map,combination,map_prod,map_pow,hf,hg,PadicInt.Coe.ringHom_apply]
  by_contra h
  have hn : z ≠ 0 := fun ht => h (show w = 0 from Subtype.ext (hw.symm.trans (by rw [ht,map_zero];rfl)))
  let M := (6*B+3)*(H+(L+1)*(t+1)+1)
  have hu : (p:ℝ)^m ≤ (p:ℝ)^(M*l) := by
    apply le_trans (digits_le_norm σ (integral_form ha hb c e) hw hd hn)
    calc
      _ ≤ ∏ _τ : E →ₐ[ℚ] ℂ, (p:ℝ)^M := by
        apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
        exact fun τ _ => bound_form τ (fun i => (hB τ i).1) (fun i => (hB τ i).2) he c hc
      _ = _ := by rw [prod_const,card_univ,pow_mul (p:ℝ) M l]
  have ht : M*l < m := by dsimp [M];rwa [mul_right_comm]
  exact (pow_lt_pow_right₀ (show (1:ℝ) < p by exact_mod_cast hp.out.one_lt) ht).not_ge hu
lemma linear_of_integral (hf : ∀ i, IsIntegral ℤ (f i:ℚ_[p]))
    (hg : ∀ i, IsIntegral ℤ (g i:ℚ_[p])) :
    Linear (combination f) (combination g) := by
  let S := Set.range (fun i => (f i:ℚ_[p])) ∪ Set.range (fun i => (g i:ℚ_[p]))
  have hs : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hi (x) (hx : x ∈ S) : IsIntegral ℤ x := by
    rcases hx with (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact hf i
    · exact hg i
  let E := adjoin ℚ S
  have : Finite S := hs.to_subtype
  have : FiniteDimensional ℚ E := finiteDimensional_adjoin (fun x hx => (hi x hx).tower_top)
  have : NumberField E := {}
  let σ := E.val.toRingHom
  let a (i) : E := ⟨(f i:ℚ_[p]),subset_adjoin ℚ S (Or.inl ⟨i,rfl⟩)⟩
  let b (i) : E := ⟨(g i:ℚ_[p]),subset_adjoin ℚ S (Or.inr ⟨i,rfl⟩)⟩
  refine height (a:=a) (b':=b) σ ?_ ?_ (fun i => rfl) (fun i => rfl)
  · exact fun i => (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp (hf i)
  · exact fun i => (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp (hg i)
end GLPrime.LinearGrowth
end
end

end Ogp01AnglesTypicalProof
