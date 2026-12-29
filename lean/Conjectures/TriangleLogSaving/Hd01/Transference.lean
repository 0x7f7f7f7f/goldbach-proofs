import Conjectures.TriangleLogSaving.Hd01.Factors
import Conjectures.TriangleLogSaving.Hd01.CubeMean
import Conjectures.TriangleLogSaving.Hd01.Slabs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

-- Majorant
section
open Finset Filter Real
noncomputable section
namespace HD01


variable {Y Z d P : ℕ} {D : Finset ℕ}
variable (s : Scale Y Z d P) (u : Thin Y d D)

private theorem weight_inverse (hlog : 1 ≤ log Y) (hm : 0 < mass D)
    (hlo : 1/(200000000 * log Y) ≤ mass D) :
    (mass D)⁻¹ ≤ 200000000 * log Y := by
  have hl : 0 < log Y := by linarith
  rw [← one_div, div_le_iff₀ hm, mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hlo

private theorem mod_ratio (y d p : ℝ) (hy : 1 ≤ y) (hd : 0 ≤ d)
    (hu : d ≤ y^126) (hp : y^2000 ≤ p) :
    d^8 / p + 1/y^52 ≤ 2 / y^52 := by
  have h : 0 < y := by linarith
  have h' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hs : d^8 * y^52 ≤ p := by
    calc
      d^8 * y^52 ≤ (y^126)^8 * y^52 := by gcongr
      _ = y^(126*8 + 52) := by rw [pow_add,pow_mul]
      _ ≤ y^2000 := pow_le_pow_right₀ hy (by decide)
      _ ≤ p := hp
  have h1 : d^8 / p ≤ 1 / y^52 :=
    (div_le_div_iff₀ h' (by positivity)).mpr (by rwa [one_mul])
  exact (add_le_add h1 le_rfl).trans_eq (by ring)

private theorem scale_error (y z : ℝ) (hy : 1 ≤ y) (_hz : 1 ≤ z)
    (he : 2 * 10^30 * z^9 * 200000000^8 ≤ y) :
    10^30 * z^9 * (200000000*y)^8 * (2/y^52) ≤ (1/y^4)^8 := by
  have h : 0 < y := by linarith
  calc
    _ = (2*10^30*z^9*200000000^8) / y^44 := by
      rw [mul_pow, show (52:ℕ) = 44 + 8 by rfl,pow_add]
      field_simp
    _ ≤ y^12 / y^44 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact he.trans (le_self_pow₀ hy (by decide))
    _ = (1/y^4)^8 := by
      rw [div_pow,one_pow,← pow_mul, show (44:ℕ) = 12+4*8 by rfl,pow_add]
      field_simp

include s u

theorem Thin.family : Cube.Family Y d D := by
  intro t ht
  obtain ⟨h1,h2,hp⟩ := u.shape t ht
  exact ⟨h1,h2,hp,u.large s.hy s.dlow t ht⟩

theorem Scale.nuBound [Fact P.Prime] (x : ZMod P) :
    0 ≤ nu D x ∧ nu D x ≤ 10^14 * log Y := by
  have hm := u.pos s.hy
  have hl := s.hlog
  refine ⟨div_nonneg (mults_nonneg D x) hm.le, (nu_le Y d D s.hy s.pupper (Thin.family s u) hm x).trans ?_⟩
  linarith [weight_inverse s.hlog hm u.lower]

theorem Scale.cubeBound [Fact P.Prime] (ρ : ZMod P → ℝ) (h : ∀ x, |ρ x| ≤ Z)
    (h' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*(Z:ℝ)^2/P) :
    cube (fun x => ρ x * (nu D x - 1)) ≤ (1/(Y:ℝ)^4)^8 := by
  have hm := u.pos s.hy
  have hz : 1 ≤ (Z:ℝ) := by exact_mod_cast s.zone
  have hy : 1 ≤ (Y:ℝ) := by exact_mod_cast s.ypos
  have hw : (mass D)⁻¹ ≤ 200000000 * (Y:ℝ) := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < (Y:ℝ) from zero_lt_one.trans_le hy)
    linarith [weight_inverse s.hlog hm u.lower]
  have hdp := mod_ratio Y d P hy (by positivity) (by exact_mod_cast s.dup)
    (by exact_mod_cast (Nat.le_mul_of_pos_left _ (by decide : 0 < 100)).trans s.plow.le)
  refine (cube_nu Y d D (Z:ℝ) ρ s.hy s.dpos s.pupper (Thin.family s u) hm u.upper hz h h').trans ?_
  refine le_trans ?_ (scale_error Y Z hy hz (by exact_mod_cast s.err))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 8)
    (by positivity)) hdp (by positivity) (by positivity)

theorem Scale.cubeOne [Fact P.Prime] :
    cube (fun x : ZMod P => nu D x - 1) ≤ (1/(Y:ℝ)^4)^8 := by
  simpa using s.cubeBound u (fun _ => 1)
    (fun _ => by simpa using (show (1:ℝ) ≤ Z by exact_mod_cast s.zone))
    (fun _ => by rw [sub_self,abs_zero]; positivity)

theorem Scale.cubeKernel [Fact P.Prime] :
    cube (fun x : ZMod P => kernel Z x * (nu D x - 1)) ≤ (1/(Y:ℝ)^4)^8 :=
  s.cubeBound u (kernel Z) (fun x => (abs_of_nonneg (kernel_nonneg Z x)).trans_le
    (kernel_le Z x)) (kernel_step Z)

end HD01
end
end

-- TransferBasic
section
/-!
Real averages and the two weighted Cauchy--Schwarz steps.
We keep the four weights separate so that the error is linear in each slot.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace HD01.Transfer

section Averages

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) :
    (𝔼 x, f x) = 𝔼 x, g x :=
  expect_congr rfl (fun x _ => h x)

theorem avg_swap (f : X → Y → ℝ) :
    (𝔼 x, 𝔼 y, f x y) = 𝔼 y, 𝔼 x, f x y :=
  expect_comm _ _ _

theorem avg_pair (f : X × Y → ℝ) :
    (𝔼 q, f q) = 𝔼 x, 𝔼 y, f (x, y) := by
  rw [← univ_product_univ, expect_product]

theorem avg_sq (f : X → ℝ) :
    (𝔼 x, f x) ^ 2 = 𝔼 x, 𝔼 x', f x * f x' := by
  rw [sq, expect_mul_expect]

theorem abs_avg_le [Nonempty X] (f : X → ℝ) {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    |𝔼 x, f x| ≤ M :=
  (abs_expect_le _ _).trans <| expect_le univ_nonempty (fun x _ => hf x)

theorem weighted_cauchy (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (𝔼 x, w x * f x) ^ 2 ≤ (𝔼 x, w x) * (𝔼 x, w x * f x ^ 2) := by
  have h := expect_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (w x))
    (fun x => Real.sqrt (w x) * f x)
  have hsq (x : X) : Real.sqrt (w x) ^ 2 = w x := Real.sq_sqrt (hw x)
  have hmul (x : X) : Real.sqrt (w x) * (Real.sqrt (w x) * f x) = w x * f x := by
    rw [← mul_assoc, ← sq, hsq]
  simpa only [hmul, mul_pow, hsq] using h

theorem majorant_cauchy {w u : X → ℝ} {C : ℝ} (f : X → ℝ)
    (hC : 0 ≤ C) (hw : ∀ x, 0 ≤ w x) (he : (𝔼 x, w x) ≤ C)
    (hwu : ∀ x, w x ≤ C * u x) :
    (𝔼 x, w x * f x) ^ 2 ≤ C ^ 2 * (𝔼 x, u x * f x ^ 2) := by
  calc
    _ ≤ (𝔼 x, w x) * (𝔼 x, w x * f x ^ 2) := weighted_cauchy w f hw
    _ ≤ C * (𝔼 x, w x * f x ^ 2) :=
      mul_le_mul_of_nonneg_right he <| expect_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
    _ ≤ C * (𝔼 x, C * (u x * f x ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => ?_) hC
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hwu x) (sq_nonneg _)
    _ = _ := by rw [← mul_expect, sq, mul_assoc]

theorem avg_swap_pairs (f : X → X → Y → Y → ℝ) :
    (𝔼 x, 𝔼 x', 𝔼 y, 𝔼 y', f x x' y y') =
      𝔼 y, 𝔼 y', 𝔼 x, 𝔼 x', f x x' y y' := by
  simpa only [avg_pair] using avg_swap
    (fun (p : X × X) (q : Y × Y) => f p.1 p.2 q.1 q.2)

end Averages

section Corners

variable {X : Type} [Fintype X]

def corner (U V W S : X → ℝ) (A : X → X → ℝ) : ℝ :=
   𝔼 x, 𝔼 x', 𝔼 y, 𝔼 y',
     U x * V x' * (W y * S y') * ((A x y * A x y') * (A x' y * A x' y'))

theorem corner_swap (U V W S : X → ℝ) (A : X → X → ℝ) :
    corner U V W S A = corner V U W S A := by
  unfold corner
  rw [avg_swap]
  exact avg_congr fun _ => avg_congr fun _ => avg_congr fun _ => avg_congr fun _ => by ac_rfl

theorem corner_flip (U V W S : X → ℝ) (A : X → X → ℝ) :
    corner U V W S A = corner W S U V (fun y x => A x y) := by
  unfold corner
  rw [avg_swap_pairs]
  refine avg_congr fun _ => avg_congr fun _ => avg_congr fun _ => avg_congr fun _ => ?_
  dsimp only
  ac_rfl

theorem corner_sub (U U' V W S : X → ℝ) (A : X → X → ℝ) :
    corner U V W S A - corner U' V W S A = corner (fun x => U x - U' x) V W S A := by
  simp only [corner, sub_mul, expect_sub_distrib]

theorem corner_sq (U W S : X → ℝ) (A : X → X → ℝ) :
    corner U U W S A =
      𝔼 y, 𝔼 y', W y * S y' * (𝔼 x, U x * A x y * A x y') ^ 2 := by
  unfold corner
  rw [avg_swap_pairs]
  refine avg_congr fun y => avg_congr fun y' => ?_
  rw [avg_sq, mul_expect]
  exact avg_congr fun _ => by rw [mul_expect]; exact avg_congr fun _ => by ac_rfl

theorem sq_expand (U G : X → ℝ) (A : X → X → ℝ) :
    (𝔼 x, U x * (𝔼 y, G y * A x y) ^ 2) =
      𝔼 y, 𝔼 y', G y * G y' * (𝔼 x, U x * A x y * A x y') := by
  have h1 : (𝔼 x, U x * (𝔼 y, G y * A x y) ^ 2) =
      𝔼 x, 𝔼 y, 𝔼 y', U x * (G y * A x y * (G y' * A x y')) := by
    refine avg_congr fun x => ?_
    rw [avg_sq, mul_expect]
    exact avg_congr fun _ => by rw [mul_expect]
  rw [h1, avg_swap]
  refine avg_congr fun y => ?_
  rw [avg_swap]
  exact avg_congr fun _ => by rw [mul_expect]; exact avg_congr fun _ => by ac_rfl

end Corners

section Weighted

variable {P : ℕ} [Fact P.Prime]

theorem corner_unit (ρ : ZMod P → ℝ) (A : ZMod P → ZMod P → ℝ) :
    corner (fun _ => 1) (fun _ => 1) ρ ρ A = box ρ A := by
  rw [corner_flip, corner_sq]
  simp only [box, one_mul]

theorem weighted_corner {F G U W : ZMod P → ℝ} (A : ZMod P → ZMod P → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hF : ∀ x, 0 ≤ F x) (hG : ∀ y, 0 ≤ G y)
    (heF : (𝔼 x, F x) ≤ C) (heG : (𝔼 y, G y) ≤ C)
    (hFU : ∀ x, F x ≤ C * U x) (hGW : ∀ y, G y ≤ C * W y) :
    (count4 F G A) ^ 4 ≤ C ^ 8 * corner U U W W A := by
  have hw (y : ZMod P) : 0 ≤ C * W y := (hG y).trans (hGW y)
  have hg : 0 ≤ 𝔼 y, G y := expect_nonneg fun y _ => hG y
  have hq : (𝔼 p : ZMod P × ZMod P, G p.1 * G p.2) ≤ C ^ 2 := by
    rw [avg_pair, ← avg_sq]
    exact pow_le_pow_left₀ hg heG _
  let L (p : ZMod P × ZMod P) := 𝔼 x, U x * A x p.1 * A x p.2
  have htwo := majorant_cauchy (w := fun p => G p.1 * G p.2)
    (u := fun p => W p.1 * W p.2) L (sq_nonneg C)
    (fun p => mul_nonneg (hG _) (hG _)) hq (fun p => by
      rw [sq, mul_mul_mul_comm C C]
      exact mul_le_mul (hGW _) (hGW _) (hG _) (hw _))
  have hc : count4 F G A = 𝔼 x, F x * (𝔼 y, G y * A x y) := by
    unfold count4
    refine avg_congr fun x => ?_
    rw [mul_expect]
    exact avg_congr fun y => mul_assoc _ _ _
  have hone : (count4 F G A) ^ 2 ≤
      C ^ 2 * (𝔼 p : ZMod P × ZMod P, G p.1 * G p.2 * L p) := by
    rw [hc, avg_pair, ← sq_expand]
    exact majorant_cauchy _ hC hF heF hFU
  calc
    (count4 F G A) ^ 4 = ((count4 F G A) ^ 2) ^ 2 := by ring
    _ ≤ (C ^ 2 * (𝔼 p : ZMod P × ZMod P, G p.1 * G p.2 * L p)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hone _
    _ = (C ^ 2) ^ 2 * (𝔼 p : ZMod P × ZMod P, G p.1 * G p.2 * L p) ^ 2 :=
      mul_pow _ _ _
    _ ≤ (C ^ 2) ^ 2 * ((C ^ 2) ^ 2 *
        (𝔼 p : ZMod P × ZMod P, W p.1 * W p.2 * L p ^ 2)) :=
      mul_le_mul_of_nonneg_left htwo (sq_nonneg _)
    _ = C ^ 8 * corner U U W W A := by
      rw [avg_pair, corner_sq, ← mul_assoc]
      congr 1
      ring

end Weighted
end HD01.Transfer
end
end

-- TransferCauchy
section
/-!
The three Cauchy--Schwarz steps for a real function of the sum of three variables.
A function on a face of the cube is independent of the missing variable.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace HD01.Transfer

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem pair_abs_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem avg_jensen [Nonempty X] (f : X → ℝ) :
    (𝔼 x, f x) ^ 2 ≤ 𝔼 x, (f x) ^ 2 := by
  simpa only [one_mul, Fintype.expect_const] using
    weighted_cauchy (fun _ : X => 1) f (fun _ => zero_le_one)

private theorem avg_jensen4 [Nonempty X] (f : X → ℝ) :
    (𝔼 x, f x) ^ 4 ≤ 𝔼 x, (f x) ^ 4 := by
  have h := (pow_le_pow_left₀ (sq_nonneg _) (avg_jensen f) 2).trans
    (avg_jensen fun x => (f x) ^ 2)
  simpa only [← pow_mul, show 2 * 2 = 4 by rfl] using h

private theorem avg_jensen_pair [Nonempty X] (f : X → X → ℝ) :
    (𝔼 x, 𝔼 x', f x x') ^ 2 ≤ 𝔼 x, 𝔼 x', (f x x') ^ 2 := by
  simpa only [avg_pair] using avg_jensen (fun p : X × X => f p.1 p.2)

private theorem avg_jensen4_pair [Nonempty X] (f : X → X → ℝ) :
    (𝔼 x, 𝔼 x', f x x') ^ 4 ≤ 𝔼 x, 𝔼 x', (f x x') ^ 4 := by
  simpa only [avg_pair] using avg_jensen4 (fun p : X × X => f p.1 p.2)

private theorem peel [Nonempty Y] (f : X → Y → ℝ) (g : Y → ℝ)
    {B : ℝ} (hg : ∀ y, |g y| ≤ B) :
    (𝔼 x, 𝔼 y, g y * f x y) ^ 2 ≤
      B ^ 2 * (𝔼 x, 𝔼 x', 𝔼 y, f x y * f x' y) := by
  have hg' : (𝔼 y, (g y) ^ 2) ≤ B ^ 2 := by
    refine expect_le univ_nonempty fun y _ => ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg y) 2
  have h : (𝔼 x, 𝔼 y, g y * f x y) = 𝔼 y, g y * (𝔼 x, f x y) := by
    rw [avg_swap]
    exact avg_congr fun y => (mul_expect _ _ _).symm
  have hf : (𝔼 y, (𝔼 x, f x y) ^ 2) = 𝔼 x, 𝔼 x', 𝔼 y, f x y * f x' y := by
    simp_rw [avg_sq]
    rw [avg_swap]
    exact avg_congr fun _ => avg_swap _
  rw [h, ← hf]
  exact (expect_mul_sq_le_sq_mul_sq univ g _).trans <|
    mul_le_mul_of_nonneg_right hg' <| expect_nonneg fun _ _ => sq_nonneg _

private theorem peel_two [Nonempty X] (f : X → X → ℝ) (g h : X → ℝ)
    {B C : ℝ} (hg : ∀ y, |g y| ≤ B) (hh : ∀ x, |h x| ≤ C) :
    (𝔼 x, 𝔼 y, g y * (h x * f x y)) ^ 4 ≤
      (B * C) ^ 4 * (𝔼 x, 𝔼 x', (𝔼 y, f x y * f x' y) ^ 2) := by
  let T (x x' : X) := 𝔼 y, h x * f x y * (h x' * f x' y)
  have h1 := peel (fun x y => h x * f x y) g hg
  have h2 (x x' : X) : T x x' ^ 2 ≤ C ^ 4 * (𝔼 y, f x y * f x' y) ^ 2 := by
    have eqT : T x x' = h x * h x' * (𝔼 y, f x y * f x' y) := by
      rw [mul_expect]
      exact avg_congr fun _ => by ac_rfl
    have hb : (h x * h x') ^ 2 ≤ C ^ 4 := by
      have ht := pow_le_pow_left₀ (abs_nonneg _) (pair_abs_le (hh x) (hh x')) 2
      rw [sq_abs, ← sq, ← pow_mul] at ht
      exact ht
    rw [eqT, mul_pow]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  calc
    _ = ((𝔼 x, 𝔼 y, g y * (h x * f x y)) ^ 2) ^ 2 := by ring
    _ ≤ (B ^ 2 * (𝔼 x, 𝔼 x', T x x')) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 _
    _ = (B ^ 2) ^ 2 * (𝔼 x, 𝔼 x', T x x') ^ 2 := mul_pow _ _ _
    _ ≤ (B ^ 2) ^ 2 * (𝔼 x, 𝔼 x', T x x' ^ 2) :=
      mul_le_mul_of_nonneg_left (avg_jensen_pair T) (sq_nonneg _)
    _ ≤ (B ^ 2) ^ 2 * (𝔼 x, 𝔼 x', C ^ 4 * (𝔼 y, f x y * f x' y) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (expect_le_expect fun x _ => expect_le_expect fun x' _ => h2 x x') (sq_nonneg _)
    _ = _ := by
      simp only [← mul_expect]
      ring

def tripleEnergy (f : X → X → X → ℝ) : ℝ :=
  𝔼 x, 𝔼 x', 𝔼 y, 𝔼 y',
    (𝔼 z, f x y z * f x' y z * (f x y' z * f x' y' z)) ^ 2

theorem peel_three [Nonempty X] (f : X → X → X → ℝ) (g h k : X → X → ℝ)
    {B C D : ℝ} (hg : ∀ y z, |g y z| ≤ B) (hh : ∀ x z, |h x z| ≤ C)
    (hk : ∀ x y, |k x y| ≤ D) :
    (𝔼 x, 𝔼 y, 𝔼 z, g y z * (h x z * (k x y * f x y z))) ^ 8 ≤
      (B * C * D) ^ 8 * tripleEnergy f := by
  let T (x x' : X) := 𝔼 y, 𝔼 z,
    h x z * (k x y * f x y z) * (h x' z * (k x' y * f x' y z))
  have h1 : (𝔼 x, 𝔼 y, 𝔼 z, g y z * (h x z * (k x y * f x y z))) ^ 2 ≤
      B ^ 2 * (𝔼 x, 𝔼 x', T x x') := by
    simpa only [T, avg_pair] using peel
      (fun (x : X) (p : X × X) => h x p.2 * (k x p.1 * f x p.1 p.2))
      (fun p => g p.1 p.2) (fun _ => hg _ _)
  have h2 (x x' : X) : T x x' ^ 4 ≤
      (C * C * (D * D)) ^ 4 * (𝔼 y, 𝔼 y',
        (𝔼 z, f x y z * f x' y z * (f x y' z * f x' y' z)) ^ 2) := by
    have eqT : T x x' = 𝔼 y, 𝔼 z,
        h x z * h x' z * (k x y * k x' y * (f x y z * f x' y z)) :=
      avg_congr fun _ => avg_congr fun _ => by ac_rfl
    rw [eqT]
    exact peel_two (fun y z => f x y z * f x' y z) (fun z => h x z * h x' z)
      (fun y => k x y * k x' y) (fun z => pair_abs_le (hh _ z) (hh _ z))
      (fun y => pair_abs_le (hk _ y) (hk _ y))
  calc
    _ = ((𝔼 x, 𝔼 y, 𝔼 z, g y z * (h x z * (k x y * f x y z))) ^ 2) ^ 4 := by ring
    _ ≤ (B ^ 2 * (𝔼 x, 𝔼 x', T x x')) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) h1 _
    _ = (B ^ 2) ^ 4 * (𝔼 x, 𝔼 x', T x x') ^ 4 := mul_pow _ _ _
    _ ≤ (B ^ 2) ^ 4 * (𝔼 x, 𝔼 x', T x x' ^ 4) :=
      mul_le_mul_of_nonneg_left (avg_jensen4_pair T) (by positivity)
    _ ≤ (B ^ 2) ^ 4 * (𝔼 x, 𝔼 x', (C * C * (D * D)) ^ 4 *
        (𝔼 y, 𝔼 y', (𝔼 z, f x y z * f x' y z * (f x y' z * f x' y' z)) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (expect_le_expect fun x _ => expect_le_expect fun x' _ => h2 x x') (by positivity)
    _ = _ := by
      simp only [tripleEnergy, ← mul_expect]
      ring

end HD01.Transfer
end
end

-- TransferCube
section
/-!
Uniform translations convert the last Cauchy--Schwarz average into the two
increment average defining `cube`. The other change of variables inserts
two independent translation parameters without changing the average.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace HD01.Transfer

section Translate

variable {X : Type} [Fintype X] [AddGroup X]

theorem avg_translate (a : X) (f : X → ℝ) : (𝔼 x, f (a + x)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addLeft a) _ _ fun _ => rfl

theorem avg_increment (f : X → X → ℝ) :
    (𝔼 x, 𝔼 x', f x x') = 𝔼 x, 𝔼 h, f x (x + h) :=
  avg_congr fun x => (avg_translate x (f x)).symm

theorem spread (Q : X → X → X → ℝ) (D : X → X → X) :
    (𝔼 y, 𝔼 y', 𝔼 x, Q x y y') =
      𝔼 s, 𝔼 t, 𝔼 v, 𝔼 w, 𝔼 u, Q (v + w + u) (D v w + s) (D v w + t) := by
  have h (v w : X) :
      (𝔼 s, 𝔼 t, 𝔼 u, Q (v + w + u) (D v w + s) (D v w + t)) =
      𝔼 y, 𝔼 y', 𝔼 x, Q x y y' := by
    calc
      _ = 𝔼 s, 𝔼 t, 𝔼 x, Q x (D v w + s) (D v w + t) :=
        avg_congr fun s => avg_congr fun t => avg_translate _ (fun x => Q x _ _)
      _ = 𝔼 s, 𝔼 y', 𝔼 x, Q x (D v w + s) y' :=
        avg_congr fun s => avg_translate _ (fun y' => 𝔼 x, Q x (D v w + s) y')
      _ = _ := avg_translate _ (fun y => 𝔼 y', 𝔼 x, Q x y y')
  rw [avg_swap_pairs]
  simp_rw [h, Fintype.expect_const]

end Translate

variable {P : ℕ} [Fact P.Prime]

theorem triple_sum_energy (f : ZMod P → ℝ) :
    tripleEnergy (fun x y z => f (x + y + z)) = cube f := by
  have h (x h y k : ZMod P) :
      (𝔼 z, f (x + y + z) * f (x + h + y + z) *
        (f (x + (y + k) + z) * f (x + h + (y + k) + z))) =
      𝔼 t, f t * f (t+h) * f (t+k) * f (t+h+k) := by
    refine Eq.trans ?_ (avg_translate (x + y) (fun t => f t * f (t+h) * f (t+k) * f (t+h+k)))
    refine avg_congr fun z => ?_
    simp only [add_comm, add_left_comm, mul_assoc]
  calc
    _ = 𝔼 x, 𝔼 h, 𝔼 y, 𝔼 k,
        (𝔼 z, f (x + y + z) * f (x + h + y + z) *
          (f (x + (y + k) + z) * f (x + h + (y + k) + z))) ^ 2 := by
      unfold tripleEnergy
      rw [avg_increment]
      exact avg_congr fun _ => avg_congr fun _ => avg_increment _
    _ = _ := by simp only [h, Fintype.expect_const, cube]

theorem control_sum (f : ZMod P → ℝ) (g h k : ZMod P → ZMod P → ℝ)
    {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) (hf : cube f ≤ e ^ 8)
    (hg : ∀ v w, |g v w| ≤ 1) (hh : ∀ v w, |h v w| ≤ 1)
    (hk : ∀ v w, |k v w| ≤ B) :
    |𝔼 v, 𝔼 w, 𝔼 u, g w u * (h v u * (k v w * f (v + w + u)))| ≤ B * e := by
  refine le_of_pow_le_pow_left₀ (n := 8) (by decide) (mul_nonneg hB he) ?_
  rw [Even.pow_abs (show Even 8 from ⟨4, rfl⟩), mul_pow]
  have h₀ := peel_three (fun v w u => f (v + w + u)) g h k hg hh hk
  rw [one_mul, one_mul, triple_sum_energy] at h₀
  exact h₀.trans (mul_le_mul_of_nonneg_left hf (by positivity))

end HD01.Transfer
end
end

-- TransferDirections
section
/-!
For the target coordinate x put x = v + w + u and translate both other
coordinates by β v + γ w. The two forms then lose v and w respectively.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace HD01.Transfer

variable {P : ℕ} [Fact P.Prime]

def forms (H K : ZMod P → ℝ) (a b c d x y : ZMod P) : ℝ :=
  H (a * x + b * y) * K (c * x + d * y)

def correlation (f : ZMod P → ℝ) (g A : ZMod P → ZMod P → ℝ) : ℝ :=
  𝔼 y, 𝔼 y', 𝔼 x, g y y' * (f x * (A x y * A x y'))

private theorem shifted_form (a b β γ : ZMod P) (h : a + b * β = 0)
    (v w u s : ZMod P) :
    a * (v + w + u) + b * (β * v + γ * w + s) =
      a * (w + u) + b * (γ * w + s) := by
  calc
    _ = (a + b * β) * v + (a * (w + u) + b * (γ * w + s)) := by ring
    _ = _ := by rw [h, zero_mul, zero_add]

private theorem shifted_form' (c d β γ : ZMod P) (h : c + d * γ = 0)
    (v w u s : ZMod P) :
    c * (v + w + u) + d * (β * v + γ * w + s) =
      c * (v + u) + d * (β * v + s) := by
  rw [add_comm v w, add_comm (β * v), shifted_form c d γ β h]

theorem control_correlation {f H K : ZMod P → ℝ} {B e : ℝ}
    (g : ZMod P → ZMod P → ℝ) (a b c d : ZMod P)
    (hb : b ≠ 0) (hd : d ≠ 0) (hB : 0 ≤ B) (he : 0 ≤ e) (hf : cube f ≤ e ^ 8)
    (hH : ∀ y, |H y| ≤ 1) (hK : ∀ y, |K y| ≤ 1)
    (hg : ∀ y y', |g y y'| ≤ B) :
    |correlation f g (forms H K a b c d)| ≤ B * e := by
  let β := -a / b
  let γ := -c / d
  let D (v w : ZMod P) := β * v + γ * w
  have hβ : a + b * β = 0 := by
    dsimp only [β]
    rw [mul_div_cancel₀ _ hb, add_neg_cancel]
  have hγ : c + d * γ = 0 := by
    dsimp only [γ]
    rw [mul_div_cancel₀ _ hd, add_neg_cancel]
  unfold correlation
  rw [spread (fun x y y' => g y y' * (f x *
    (forms H K a b c d x y * forms H K a b c d x y'))) D]
  refine abs_avg_le _ fun s => abs_avg_le _ fun t => ?_
  let L (w u r : ZMod P) := a * (w + u) + b * (γ * w + r)
  let M (v u r : ZMod P) := c * (v + u) + d * (β * v + r)
  let J (w u : ZMod P) := H (L w u s) * H (L w u t)
  let I (v u : ZMod P) := K (M v u s) * K (M v u t)
  let G (v w : ZMod P) := g (D v w + s) (D v w + t)
  have hJ (w u : ZMod P) : |J w u| ≤ 1 :=
    (pair_abs_le (hH _) (hH _)).trans_eq (one_mul _)
  have hI (v u : ZMod P) : |I v u| ≤ 1 :=
    (pair_abs_le (hK _) (hK _)).trans_eq (one_mul _)
  refine le_trans ?_ (control_sum f J I G hB he hf hJ hI (fun _ _ => hg _ _))
  refine le_of_eq (congrArg abs (avg_congr fun v => avg_congr fun w =>
    avg_congr fun u => ?_))
  dsimp only [D, J, I, G, L, M, forms]
  rw [shifted_form a b β γ hβ, shifted_form a b β γ hβ,
    shifted_form' c d β γ hγ, shifted_form' c d β γ hγ]
  ac_rfl

theorem forms_flip (H K : ZMod P → ℝ) (a b c d : ZMod P) :
    (fun y x => forms H K a b c d x y) = forms H K b a d c := by
  funext y x
  unfold forms
  rw [add_comm (a * x), add_comm (c * x)]

theorem forms_unit {H K : ZMod P → ℝ} (a b c d : ZMod P)
    (hH : ∀ y, |H y| ≤ 1) (hK : ∀ y, |K y| ≤ 1) (x y : ZMod P) :
    |forms H K a b c d x y| ≤ 1 :=
  (pair_abs_le (hH _) (hK _)).trans_eq (one_mul _)

end HD01.Transfer
end
end

-- TransferEliminate
section
/-!
Eliminate one row weight using the uniformity estimate, and then both row
weights by linearity. Exchanging the axes gives the column estimate.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace HD01.Transfer

variable {P : ℕ} [Fact P.Prime]

private def other (V W S : ZMod P → ℝ) (A : ZMod P → ZMod P → ℝ)
    (x' y y' : ZMod P) : ℝ :=
  V x' * (W y * S y') * (A x' y * A x' y')

private theorem corner_corr (f V W S : ZMod P → ℝ) (A : ZMod P → ZMod P → ℝ) :
    corner f V W S A = 𝔼 x', correlation f (other V W S A x') A := by
  unfold corner correlation
  rw [avg_swap]
  refine avg_congr fun x' => ?_
  rw [avg_swap]
  refine avg_congr fun y => ?_
  rw [avg_swap]
  refine avg_congr fun y' => avg_congr fun x => ?_
  dsimp only [other]
  ac_rfl

theorem corner_error {f V W H K : ZMod P → ℝ} {M N e : ℝ}
    (a b c d : ZMod P) (hb : b ≠ 0) (hd : d ≠ 0)
    (hM : 0 ≤ M) (he : 0 ≤ e) (hf : cube f ≤ e ^ 8)
    (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1)
    (hV : ∀ x, |V x| ≤ M) (hW : ∀ x, |W x| ≤ N) :
    |corner f V W W (forms H K a b c d)| ≤ M * (N * N) * e := by
  rw [corner_corr]
  refine abs_avg_le _ fun x' => control_correlation _ a b c d hb hd
    (mul_nonneg hM (mul_self_nonneg N)) he hf hH hK ?_
  intro y y'
  have hw := pair_abs_le (hV x') (pair_abs_le (hW y) (hW y'))
  have ha := forms_unit a b c d hH hK x'
  simpa only [other, one_mul, mul_one] using pair_abs_le hw (pair_abs_le (ha y) (ha y'))

theorem replace_rows {U V W H K : ZMod P → ℝ} {M N e : ℝ}
    (a b c d : ZMod P) (hb : b ≠ 0) (hd : d ≠ 0)
    (hM : 0 ≤ M) (he : 0 ≤ e) (hf : cube (fun x => U x - V x) ≤ e ^ 8)
    (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1)
    (hU : ∀ x, |U x| ≤ M) (hV : ∀ x, |V x| ≤ M) (hW : ∀ x, |W x| ≤ N) :
    |corner U U W W (forms H K a b c d) - corner V V W W (forms H K a b c d)| ≤
      2 * (M * (N * N) * e) := by
  let A := forms H K a b c d
  change |corner U U W W A - corner V V W W A| ≤ _
  refine (abs_sub_le _ (corner V U W W A) _).trans ?_
  rw [two_mul, corner_sub, corner_swap V U, corner_sub]
  exact add_le_add (corner_error a b c d hb hd hM he hf hH hK hU hW)
    (corner_error a b c d hb hd hM he hf hH hK hV hW)

theorem eliminate {H K ν ρ : ZMod P → ℝ} {B Z e : ℝ} {z : ZMod P}
    (h2 : (2 : ZMod P) ≠ 0) (h3 : (3 : ZMod P) ≠ 0) (hz : z ≠ 0) (hz1 : z - 1 ≠ 0)
    (hB : 1 ≤ B) (hZ : 1 ≤ Z) (he : 0 ≤ e)
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ B) (hρ : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ Z)
    (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1)
    (hu : cube (fun x => ν x - 1) ≤ e ^ 8)
    (hv : cube (fun x => ρ x * (ν x - 1)) ≤ e ^ 8) :
    |corner ν ν (fun x => ρ x * ν x) (fun x => ρ x * ν x) (form H K z) -
      box ρ (form H K z)| ≤ 4 * B ^ 3 * Z ^ 2 * e := by
  let W (x : ZMod P) := ρ x * ν x
  let I (_ : ZMod P) : ℝ := 1
  let A := forms H K 3 (z - 1) 2 z
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ
  have hBZ := mul_nonneg hB₀ hZ₀
  have hi (x : ZMod P) : |I x| ≤ B := by simpa only [I, abs_one] using hB
  have hnu (x : ZMod P) : |ν x| ≤ B := (abs_of_nonneg (hν x).1).trans_le (hν x).2
  have hrho (x : ZMod P) : |ρ x| ≤ Z := (abs_of_nonneg (hρ x).1).trans_le (hρ x).2
  have hW (x : ZMod P) : |W x| ≤ B * Z :=
    (pair_abs_le (hrho x) (hnu x)).trans_eq (mul_comm _ _)
  have hr (x : ZMod P) : |ρ x| ≤ B * Z :=
    (hrho x).trans (le_mul_of_one_le_left hZ₀ hB)
  have hv' : cube (fun x => W x - ρ x) ≤ e ^ 8 := by
    simpa only [W, mul_sub, mul_one] using hv
  have hrow : |corner ν ν W W A - corner I I W W A| ≤
      2 * (B * (B * Z * (B * Z)) * e) :=
    replace_rows 3 (z - 1) 2 z hz1 hz hB₀ he hu hH hK hnu hi hW
  have hcol : |corner I I W W A - box ρ A| ≤ 2 * (B * Z * (B * B) * e) := by
    rw [← corner_unit]
    dsimp only [I, A]
    rw [corner_flip, corner_flip (fun _ => 1) (fun _ => 1) ρ, forms_flip]
    exact replace_rows (z - 1) 3 z 2 h3 h2 hBZ he hv' hH hK hW hr hi
  change |corner ν ν W W A - box ρ A| ≤ _
  refine (abs_sub_le _ (corner I I W W A) _).trans ((add_le_add hrow hcol).trans ?_)
  calc
    _ ≤ 2 * (B * (B * Z * (B * Z)) * e) +
        2 * (B * Z * (B * B) * e) * Z := by
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hZ)
    _ = _ := by ring

end HD01.Transfer
end
end

-- Transfer
section
/-!
The fourfold average is controlled by the unweighted box average and the
two cube estimates. The leading constant does not use the kernel bound.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

theorem transfer {F G H K ν ρ : ZMod P → ℝ} {C B Z e : ℝ} {z : ZMod P}
    (h2 : (2 : ZMod P) ≠ 0) (h3 : (3 : ZMod P) ≠ 0) (hz : z ≠ 0) (hz1 : z - 1 ≠ 0)
    (hC : 0 ≤ C) (hB : 1 ≤ B) (hZ : 1 ≤ Z) (he : 0 ≤ e)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ C * ν x)
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ C * (ρ x * ν x))
    (heF : (𝔼 x, F x) ≤ C) (heG : (𝔼 x, G x) ≤ C)
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ B) (hρ : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ Z)
    (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1)
    (hu : cube (fun x => ν x - 1) ≤ e ^ 8)
    (hv : cube (fun x => ρ x * (ν x - 1)) ≤ e ^ 8) :
    (count4 F G (form H K z)) ^ 4 ≤ C ^ 8 * (box ρ (form H K z) + 4 * B ^ 3 * Z ^ 2 * e) := by
  have h₁ := Transfer.weighted_corner (U := ν) (W := fun x => ρ x * ν x) (form H K z) hC
    (fun x => (hF x).1) (fun x => (hG x).1) heF heG (fun x => (hF x).2) (fun x => (hG x).2)
  have h₂ := Transfer.eliminate h2 h3 hz hz1 hB hZ he hν hρ hH hK hu hv
  exact h₁.trans <| mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mp ((le_abs_self _).trans h₂)) (by positivity)

end HD01
end
end
