import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneArc
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneNorm
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlanePole
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneShift
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneWeight
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.IntegerHarmonics -/
section
/-! # A real linear phase on an integer interval of arbitrary length -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open RML.ExpSum.Weil

variable {p : ℕ} [NeZero p] {S : ℝ}

theorem interval_sum {M : Type*} [AddCommMonoid M] (a b : ℤ)
    (F : ℤ → M) :
    ∑ i ∈ Icc a b, F i = ∑ n ∈ range (b+1-a).toNat, F (a+n) := by
  symm
  refine sum_bij (fun n _ => a+n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro i _ j _ he
    omega
  · intro i hi
    rw [mem_Icc] at hi
    exact ⟨(i-a).toNat,mem_range.mpr (by omega),by omega⟩

theorem ladder (a b : ℤ) (F : ℤ → ℂ) (z : ℂ) (hf : ∀ i, ‖F i‖ = 1)
    (hz : ∀ i, F (i+1) = F i * z) :
    ‖∑ i ∈ Icc a b, F i‖ * ‖z-1‖ ≤ 2 := by
  rw [← norm_mul,interval_sum,sum_mul]
  have he (n : ℕ) : F (a+n)*(z-1) = F (a+↑(n+1)) - F (a+n) := by
    rw [mul_sub,mul_one,Nat.cast_add,Nat.cast_one,← add_assoc,hz]
  simp_rw [he]
  rw [sum_range_sub (fun n : ℕ => F (a+n))]
  exact (norm_sub_le _ _).trans (by rw [hf,hf];norm_num)

theorem additive_zero : additive 0 = 1 := by simp [additive]

theorem additive_approx (p : ℕ) [NeZero p] (t : ℝ) :
    ‖additive t - ZMod.stdAddChar ((round (t*p):ℤ):ZMod p)‖ ≤ (7/2)/p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  rw [additive_iff_char]
  refine (additive_lip _ _).trans ?_
  rw [le_div_iff₀ hp,mul_assoc,← abs_of_pos hp,← abs_mul,abs_of_pos hp,
      sub_mul,div_mul_cancel₀ _ hp.ne']
  nlinarith [abs_sub_round (t*p), Real.pi_lt_d2, Real.pi_pos]

theorem chord_lower (t : ℝ) {j : ZMod p} (hj : j ≠ 0) :
    (zmodFrequencyDistance j:ℝ)/(2*p) ≤
      ‖additive t * ZMod.stdAddChar (j - (round (t*p):ZMod p)) - 1‖ := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  let k := (round (t*p):ZMod p)
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have he : ‖ψ j - additive t * ψ (j-k)‖ ≤ (7/2)/p := by
    rw [show ψ j = ψ k * ψ (j-k) by rw [← AddChar.map_add_eq_mul,add_sub_cancel],
      ← sub_mul,norm_mul,AddChar.norm_apply,mul_one,norm_sub_rev]
    exact additive_approx p t
  have hh : (1:ℝ) ≤ zmodFrequencyDistance j := by exact_mod_cast zmodFrequencyDistance_pos hj
  have h₁ := (stdAddChar_chord_lower hj).trans (norm_sub_le_norm_sub_add_norm_sub
    (ψ j) (additive t * ψ (j-k)) 1)
  have hu : (zmodFrequencyDistance j:ℝ)/(2*p)+(7/2)/p ≤ 4*zmodFrequencyDistance j/p := by
    field_simp
    linarith
  exact le_of_add_le_add_right ((hu.trans h₁).trans
    ((add_le_add_left he _).trans_eq (add_comm _ _)))

def weighted (t : ℝ) (j : ZMod p) (x : ℤ) :=
  additive (t*x) * ZMod.stdAddChar (j*(x:ZMod p))

def transform (S t : ℝ) (j : ZMod p) :=
  (p:ℂ)⁻¹ * ∑ x ∈ axis S, weighted t j x

theorem weighted_norm (t : ℝ) (j : ZMod p) (x : ℤ) :
    ‖weighted t j x‖ = 1 := by rw [weighted,norm_mul,additive_norm,AddChar.norm_apply,mul_one]

theorem weighted_step (t : ℝ) (j : ZMod p) (x : ℤ) :
    weighted t j (x+1) = weighted t j x * (additive t * ZMod.stdAddChar j) := by
  simp only [weighted,Int.cast_add,Int.cast_one,mul_add,mul_one,additive_add,
    AddChar.map_add_eq_mul]
  ring

theorem transform_trivial (hS : 1 ≤ S) (t : ℝ) (j : ZMod p) :
    ‖transform S t j‖ ≤ 3*S/p := by
  rw [transform,norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (bounded_sum _ _ 1 fun x _ => (weighted_norm _ _ _).le).trans (by rw [mul_one];exact axis_size hS)

theorem transform_shift (t : ℝ) {j : ZMod p} (hj : j ≠ 0) :
    ‖transform S t (j - (round (t*p):ZMod p))‖ ≤ 4*FreeNumerator.Cut.weight j := by
  let k := j - (round (t*p):ZMod p)
  have he := ladder (-⌊S⌋) ⌊S⌋ (weighted t k) _ (weighted_norm t k) (weighted_step t k)
  have h := (mul_le_mul_of_nonneg_left (chord_lower t hj)
    (norm_nonneg (∑ x ∈ axis S, weighted t k x))).trans he
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hj' : (0:ℝ) < zmodFrequencyDistance j := by exact_mod_cast zmodFrequencyDistance_pos hj
  change ‖transform S t k‖ ≤ _
  rw [transform,norm_mul,norm_inv,Complex.norm_natCast,FreeNumerator.Cut.weight,ite_eq_right hj]
  field_simp at h ⊢
  linarith

def fee (p : ℕ) (S : ℝ) := 3*S/p + 4*Sampling.Arc.fee p

theorem transform_mass (hS : 1 ≤ S) (p : ℕ) [NeZero p] (t : ℝ) :
    ∑ j : ZMod p, ‖transform S t j‖ ≤ fee p S := by
  let k := (round (t*p):ZMod p)
  have he : ∑ j : ZMod p, ‖transform S t j‖ =
      ∑ j : ZMod p, ‖transform S t (j-k)‖ :=
    (Fintype.sum_equiv (Equiv.subRight k) _ _ (fun j => rfl)).symm
  rw [he]
  have hb (j : ZMod p) : ‖transform S t (j-k)‖ ≤
      (if j = 0 then 3*S/p else 0) + 4*FreeNumerator.Cut.weight j := by
    by_cases hj : j = 0
    · rw [ite_eq_left hj]
      exact (transform_trivial hS _ _).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (FreeNumerator.Cut.weight_pos _).le))
    rw [ite_eq_right hj,zero_add]
    exact transform_shift t hj
  refine (sum_le_sum (fun j _ => hb j)).trans ?_
  rw [sum_add_distrib,← mul_sum,fee]
  simp only [sum_ite_eq', mem_univ,ite_true]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (FreeNumerator.Cut.weight_sum p) (by norm_num))

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.FourLines -/
section
/-! # A Gowers bound for any number of linear forms on the finite plane -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {K : Type*} [Field K] {j : ℕ} {u : K × K} {A : Fin j → K × K}
    {f : K → ℂ} {g : Fin j → K → ℂ}

def along (u v : K × K) (z : K) := (z / det v u) • perp v

theorem along_head {v : K × K} (h : det u v ≠ 0) (z : K) :
    dot u (along u v z) = z := by
  have hn : det v u ≠ 0 := by rw [det_swap]; exact neg_ne_zero.mpr h
  have he : dot u (along u v z) = z / det v u * det v u := by
    simp [along,dot,perp,det]
    ring
  exact he.trans (div_mul_cancel₀ _ hn)

theorem along_same (u v : K × K) (z : K) :
    dot v (along u v z) = 0 := by simp [along,dot,perp]; ring

theorem field_add (u x y : K × K) :
    dot u (x+y) = dot u x + dot u y := by simp [dot];ring

theorem field_sum (u : K × K) (x : Fin j → K × K) :
    dot u (∑ i, x i) = ∑ i, dot u (x i) := by
  suffices ∀ s : Finset (Fin j), dot u (∑ i ∈ s, x i) = ∑ i ∈ s, dot u (x i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | @insert i s hi ih => rw [sum_insert hi,field_add,ih,sum_insert hi]

def motion (u : K × K) (A : Fin j → K × K) (t : Fin j → K) :=
  ∑ i, along u (A i) (t i)

theorem field_move (ha : ∀ i, det u (A i) ≠ 0) (t : Fin j → K) :
    dot u (motion u A t) = ∑ i, t i := by
  rw [motion,field_sum]
  exact sum_congr rfl fun i _ => along_head (ha i) _

theorem field_missing (u x : K × K) (A : Fin j → K × K) (t : Fin j → K) (i : Fin j) (z : K) :
    dot (A i) (x+motion u A (Function.update t i z)) = dot (A i) (x+motion u A t) := by
  rw [field_add,field_add,motion,motion,field_sum,field_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  by_cases h : l = i
  · subst l; rw [along_same,along_same]
  rw [Function.update_of_ne h]

def product (u : K × K) (A : Fin j → K × K) (f : K → ℂ) (g : Fin j → K → ℂ) (x : K × K) :=
  f (dot u x) * ∏ i, g i (dot (A i) x)

variable [Fintype K]

theorem fixed_average (hj : 0 < j) (ha : ∀ i, det u (A i) ≠ 0)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (f : K → ℂ) (x : K × K) :
    ‖𝔼 t, product u A f g (x+motion u A t)‖ ≤ gowersNorm j f := by
  let W (i : Fin j) (t : Fin j → K) := g i (dot (A i) (x+motion u A t))
  have hm (i : Fin j) : MissesBoxCoordinate (W i) i :=
    fun t z => congrArg (g i) (field_missing _ _ _ _ _ _)
  have he := boxTest_cauchySchwarz_of_pos hj (fun t : Fin j → K => f (dot u x + ∑ i, t i)) W
    (fun i _ => hg i _) hm
  rw [one_cubes hj] at he
  cases j with
  | zero => omega
  | succ j =>
    rw [← gowersNorm_pow] at he
    simp only [product,field_add u,field_move ha]
    exact le_of_pow_le_pow_left₀ (by positivity) (gowersNorm_nonneg j _) he

theorem full_average (hj : 0 < j) (ha : ∀ i, det u (A i) ≠ 0)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (f : K → ℂ) :
    ‖∑ x, product u A f g x‖ ≤ (Fintype.card K:ℝ)^2 * gowersNorm j f := by
  let G := product u A f g
  have he : (𝔼 x, G x) = 𝔼 x : K × K, 𝔼 t, G (x + motion u A t) := by
    rw [expect_comm (s := (univ : Finset (K × K)))]
    simp_rw [add_comm _ (motion u A _),expect_translate G]
    exact (Fintype.expect_const _).symm
  have hm : ‖𝔼 x, G x‖ ≤ gowersNorm j f := by
    rw [he]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      ((expect_le_expect (fun x _ => fixed_average hj ha hg f x)).trans_eq (Fintype.expect_const _))
  rw [← card_mul_expect,norm_mul,Complex.norm_natCast,card_univ,Fintype.card_prod,Nat.cast_mul,← sq]
  exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)

omit [Fintype K] in
theorem split_twist {v w : K × K} (h : det v w ≠ 0) (z x : K × K) :
    dot z x = det z w / det v w * dot v x + det v z / det v w * dot w x := by
  field_simp
  simp only [det,dot]
  ring

theorem phased_four {A : Fin 3 → K × K} {g : Fin 3 → K → ℂ}
    (ha : ∀ i, det u (A i) ≠ 0) (hn : det (A 0) (A 1) ≠ 0)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (f : K → ℂ) (ψ : AddChar K ℂ) (z : K × K) :
    ‖∑ x, ψ (dot z x) * product u A f g x‖ ≤ (Fintype.card K:ℝ)^2 * gowersNorm 3 f := by
  let c : Fin 3 → K := ![det z (A 1) / det (A 0) (A 1),det (A 0) z / det (A 0) (A 1),0]
  let g' (i : Fin 3) (x : K) := ψ (c i * x) * g i x
  have hg' (i x) : ‖g' i x‖ ≤ 1 := by
    unfold g'
    rw [norm_mul,AddChar.norm_apply,one_mul]
    exact hg _ _
  refine le_trans (le_of_eq ?_) (full_average (by decide : 0 < 3) ha hg' f)
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [split_twist hn z x,AddChar.map_add_eq_mul]
  simp [product,g',c,Fin.prod_univ_succ]
  ring

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.SquareHarmonics -/
section
/-! # Fourier completion of an integer box in two dimensions -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {p : ℕ} [NeZero p] {B S : ℝ} {F : Residue p → ℂ}

theorem point_inversion (S t : ℝ) (y : ZMod p) :
    ∑ j : ZMod p, transform S t j * ZMod.stdAddChar (-(j*y)) =
      ∑ x ∈ axis S, if (x:ZMod p) = y then additive (t*x) else 0 := by
  have he (j : ZMod p) (x : ℤ) :
      weighted t j x * ZMod.stdAddChar (-(j*y)) =
        additive (t*x) * ZMod.stdAddChar (j*((x:ZMod p)-y)) := by
    rw [weighted,mul_assoc,← AddChar.map_add_eq_mul,← sub_eq_add_neg,← mul_sub]
  simp only [transform,mul_assoc,sum_mul,he,← mul_sum _ _ (p:ℂ)⁻¹]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum,FreeNumerator.char_orthogonal]
  simp only [sub_eq_zero]
  split
  · have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    field_simp
  · simp

def wave (t : ℝ × ℝ) (x : Point) := additive (t.1*x.1 + t.2*x.2)

theorem wave_add (t u : ℝ × ℝ) (x : Point) :
    wave (t+u) x = wave t x * wave u x := by
  simp only [wave,Prod.fst_add,Prod.snd_add,← additive_add]
  congr 1
  ring

theorem wave_norm (t : ℝ × ℝ) (x : Point) : ‖wave t x‖ = 1 := additive_norm _

def fourier (S : ℝ) (t : ℝ × ℝ) (j : Residue p) :=
  transform S t.1 j.1 * transform S t.2 j.2

theorem fourier_mass (hS : 1 ≤ S) (p : ℕ) [NeZero p] (t : ℝ × ℝ) :
    ∑ j : Residue p, ‖fourier S t j‖ ≤ (fee p S)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [fourier,norm_mul,← mul_sum,← sum_mul]
  rw [sq]
  exact mul_le_mul (transform_mass hS p t.1) (transform_mass hS p t.2)
    (by positivity) (le_trans (by positivity) (transform_mass hS p t.1))

theorem square_inversion (S : ℝ) (t : ℝ × ℝ) (y : Residue p) :
    ∑ j : Residue p, fourier S t j * ZMod.stdAddChar (dot (-j) y) =
      ∑ x ∈ square S, if red p x = y then wave t x else 0 := by
  rw [Fintype.sum_prod_type,square,sum_product]
  have he (i j : ZMod p) : fourier S t (i,j) * ZMod.stdAddChar (dot (-(i,j)) y) =
      transform S t.1 i * ZMod.stdAddChar (-(i*y.1)) *
        (transform S t.2 j * ZMod.stdAddChar (-(j*y.2))) := by
    simp [fourier,dot,AddChar.map_add_eq_mul]
    ring
  simp only [he,← mul_sum,← sum_mul,point_inversion]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [red,Prod.ext_iff,wave,additive_add]
  split_ifs with h h₁ h₂ <;> simp_all

theorem square_completion (S : ℝ) (t : ℝ × ℝ) (F : Residue p → ℂ) :
    ∑ x ∈ square S, wave t x * F (red p x) =
      ∑ j : Residue p, fourier S t j * ∑ y, ZMod.stdAddChar (dot (-j) y) * F y := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm (s := (univ : Finset (Residue p)))]
  simp_rw [← sum_mul,square_inversion]
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := (univ : Finset (Residue p)))]
  simp

def Tests (s : Finset Point) (F : Point → ℂ) (B : ℝ) :=
  ∀ t, ‖∑ x ∈ s, wave t x * F x‖ ≤ B

theorem tests_box (hS : 1 ≤ S) (hB : 0 ≤ B)
    (h : ∀ z, ‖∑ y, ZMod.stdAddChar (dot z y) * F y‖ ≤ B) :
    Tests (square S) (fun x => F (red p x)) ((fee p S)^2 * B) := by
  intro t
  rw [square_completion]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fourier_mass hS p t) hB)
  rw [sum_mul]
  exact sum_le_sum fun j _ => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))

theorem four_box {p : ℕ} [Fact p.Prime] (hS : 1 ≤ S) {u : Residue p} {A : Fin 3 → Residue p}
    {g : Fin 3 → ZMod p → ℂ} (ha : ∀ i, det u (A i) ≠ 0) (hn : det (A 0) (A 1) ≠ 0)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (f : ZMod p → ℂ) :
    Tests (square S) (fun x => product u A f g (red p x))
      ((3*S + 4*Sampling.Arc.fee p * p)^2 * gowersNorm 3 f) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h : (fee p S)^2 * ((p:ℝ)^2 * gowersNorm 3 f) =
      (3*S + 4*Sampling.Arc.fee p * p)^2 * gowersNorm 3 f := by
    unfold fee
    field_simp
  rw [← h]
  refine tests_box hS (mul_nonneg (sq_nonneg _) (gowersNorm_nonneg 2 f)) fun z => ?_
  simpa only [ZMod.card] using phased_four ha hn hg f ZMod.stdAddChar z

end Columns

end Plane

end
end
end Complements
end

/- BilinearSampling.ArcSupport -/
section
/-! # Embedding a translated integer interval in a cyclic group -/

namespace Sampling
open Finset Real
open scoped Classical

section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Arc

variable {q l d h m : ℕ} [NeZero q] {u : ℤ}

def block (u : ℤ) (l : ℕ) := Finset.Ico u (u+l)

def embed (q : ℕ) := Int.castAddHom (ZMod q)

@[simp] theorem embed_int (q : ℕ) (u : ℤ) : embed q u = u := rfl

theorem mem_block {n : ℤ} : n ∈ block u l ↔ u ≤ n ∧ n < u+l := mem_Ico

omit [NeZero q] in
theorem reflects (hl : 2*l ≤ q) (u : ℤ) :
    ReflectsPairSums (embed q) (block u l) := by
  intro a ha b hb c hc d hd he
  rw [← map_add, ← map_add, embed_int, embed_int, ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  simp only [mem_coe,mem_block] at ha hb hc hd
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega))).symm

theorem count_sum (q : ℕ) [NeZero q] (u : ℤ) (l : ℕ) (x : ZMod q) :
    count (↑u) l x = ∑ n ∈ block u l, if embed q n = x then 1 else 0 := by
  rw [block, Int.Ico_eq_finset_map, sum_map]
  simp [count]

theorem lift_eq (hl : 2*l ≤ q) (u : ℤ) (V : ZMod q → ℂ) :
    imageExtension (embed q) (block u l) (fun n => V n) =
      fun x => count (↑u) l x * V x := by
  funext x
  rw [count_sum]
  by_cases hx : x ∈ embed q '' (block u l : Set ℤ)
  · obtain ⟨n,hn,rfl⟩ := hx
    have hi := (reflects hl u).injOn
    rw [imageExtension_apply hi _ hn, sum_eq_single_of_mem n hn]
    · simp
    · intro m hm he
      rw [ite_eq_right (fun h => he (hi hm hn h))]
  · rw [imageExtension_eq_zero _ hx, sum_eq_zero, zero_mul]
    exact fun n hn => ite_eq_right (fun h => hx ⟨n,hn,h⟩)

theorem cut_norm (k : ℕ) (z : ZMod q) (hl : l ≤ q) (V : ZMod q → ℂ) :
    gowersNorm (k+2) (fun x => count z l x * V x) ≤ fee q * gowersNorm (k+2) V := by
  let F (h x : ZMod q) := coef z l h * (mode h x * V x)
  have he : (fun x => count z l x * V x) = fun x => ∑ h, F h x := by
    funext x
    simp only [inversion, sum_mul, mul_assoc, F]
  rw [he]
  refine (gowersNorm_sum (k+1) F).trans ?_
  have h (h : ZMod q) : gowersNorm (k+2) (F h) = ‖coef z l h‖ * gowersNorm (k+2) V := by
    rw [show F h = fun x => coef z l h * (mode h x * V x) by rfl,
      gowersNorm_const_mul, gowersNorm_mul_character k (mode h) V (mode_add h) (mode_norm h)]
  simp_rw [h]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (mass z hl) (gowersNorm_nonneg _ _)

end Arc

end
end
end Sampling
end

/- KloostermanComplements.FilterCost -/
section
/-! # Applying harmonic estimates to congruences and intervals -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Sampling.Arc

variable {q : ℕ} {s : Finset Point} {F : Point → ℂ} {B : ℝ}

theorem Tests.plain (h : Tests s F B) : ‖∑ x ∈ s, F x‖ ≤ B := by
  simpa [wave,additive_zero] using h 0

theorem Tests.nonneg (h : Tests s F B) : 0 ≤ B := (norm_nonneg _).trans h.plain

theorem Tests.mono {C : ℝ} (h : Tests s F B) (hc : B ≤ C) : Tests s F C :=
  fun t => (h t).trans hc

theorem Tests.on_filter (h : Tests s F B) (P : Point → Prop) [DecidablePred P]
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (z : ι → ℝ × ℝ)
    (he : ∀ x ∈ s, (if P x then (1:ℂ) else 0) = ∑ i, c i * wave (z i) x) :
    Tests (s.filter P) F ((∑ i, ‖c i‖)*B) := by
  intro t
  have H (x : Point) (hx : x ∈ s) :
      (if P x then wave t x * F x else 0) = ∑ i, c i * (wave (z i+t) x * F x) := by
    calc
      _ = (if P x then (1:ℂ) else 0) * (wave t x * F x) := by split <;> simp
      _ = _ := by
        rw [he x hx,sum_mul]
        simp only [wave_add,mul_assoc]
  rw [sum_filter,sum_congr rfl H,sum_comm,sum_mul]
  simp_rw [← mul_sum]
  exact (norm_sum_le _ _).trans <| sum_le_sum fun i _ =>
    (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))

variable [NeZero q]

def frequency (u : Point) (j : ZMod q) : ℝ × ℝ :=
  (-((j.val:ℝ)/q)*u.1,-((j.val:ℝ)/q)*u.2)

theorem mode_wave (u x : Point) (j : ZMod q) :
    mode j (dot u x:ℤ) = wave (frequency u j) x := by
  have he : -(j*((dot u x:ℤ):ZMod q)) = ((-((j.val:ℤ)*dot u x):ℤ):ZMod q) := by simp
  rw [mode,he,additive_iff_char,wave,frequency]
  simp only [dot]
  push_cast
  congr 1
  ring

theorem Tests.modular (h : Tests s F B) (u : Point) (a : ZMod q) :
    Tests (s.filter fun x => ((dot u x:ℤ):ZMod q) = a) F B := by
  let c (j : ZMod q) := (q:ℂ)⁻¹ * ZMod.stdAddChar (j*a)
  have he (x : Point) (_ : x ∈ s) :
      (if ((dot u x:ℤ):ZMod q) = a then (1:ℂ) else 0) =
        ∑ j : ZMod q, c j * wave (frequency u j) x := by
    have H (j : ZMod q) : c j * wave (frequency u j) x =
        (q:ℂ)⁻¹ * ZMod.stdAddChar (j*(a-((dot u x:ℤ):ZMod q))) := by
      rw [← mode_wave,mode,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,← mul_assoc]
    simp_rw [H]
    rw [← mul_sum,FreeNumerator.char_orthogonal]
    have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    by_cases h : ((dot u x:ℤ):ZMod q) = a
    · simp [h,hq]
    simp [sub_eq_zero,h,Ne.symm h]
  have hc : ∑ j, ‖c j‖ = 1 := by
    simp [c,AddChar.norm_apply,ZMod.card,NeZero.ne q]
  simpa only [hc,one_mul] using h.on_filter (fun x => ((dot u x:ℤ):ZMod q) = a) c (frequency u) he

theorem match_interval {a x : ℤ} {l : ℕ} (h₁ : a ≤ x) (h₂ : x < a+q) (hl : l ≤ q) :
    count (a:ZMod q) l (x:ZMod q) = if x < a+l then 1 else 0 := by
  rw [count_sum]
  have he (y : ℤ) (hy : y ∈ block a l) : embed q y = (x:ZMod q) ↔ y = x := by
    refine ⟨fun h => ?_,by rintro rfl; rfl⟩
    rw [embed_int,ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨_,_⟩ := mem_block.mp hy
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega))).symm
  trans ∑ y ∈ block a l, if y = x then (1:ℂ) else 0
  · exact sum_congr rfl fun y hy => if_congr (he y hy) rfl rfl
  simp [mem_block,h₁]

theorem Tests.below (h : Tests s F B) {u : Point} {a : ℤ}
    (hu : ∀ x ∈ s, a ≤ dot u x ∧ dot u x < a+q) (m : ℤ) :
    Tests (s.filter (fun x => dot u x < m)) F (Sampling.Arc.fee q * B) := by
  let l := min (m-a).toNat q
  have hl : l ≤ q := min_le_right _ _
  have he (x : Point) (hx : x ∈ s) :
      (if dot u x < m then (1:ℂ) else 0) =
        ∑ j : ZMod q, coef (a:ZMod q) l j * wave (frequency u j) x := by
    obtain ⟨h₁,h₂⟩ := hu x hx
    simp_rw [← mode_wave]
    rw [← inversion,match_interval h₁ h₂ hl]
    exact if_congr (by unfold l;omega) rfl rfl
  exact (h.on_filter _ _ _ he).mono (mul_le_mul_of_nonneg_right (mass _ hl) h.nonneg)

omit [NeZero q] in
theorem Tests.narrow (h : Tests s F B) {u : Point} {M : ℕ}
    (hu : ∀ x ∈ s, |dot u x| ≤ (M:ℤ)) (m : ℤ) :
    Tests (s.filter (fun x => dot u x < m)) F (Sampling.Arc.fee (2*M+1) * B) := by
  exact h.below (a := -(M:ℤ)) (fun x hx => by obtain ⟨_,_⟩ := abs_le.mp (hu x hx); omega) m

end Columns

end Plane

end
end
end Complements
end
