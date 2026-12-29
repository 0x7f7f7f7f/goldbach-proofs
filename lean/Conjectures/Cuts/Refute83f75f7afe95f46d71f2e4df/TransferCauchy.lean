import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.TransferBasic

/-!
The three Cauchy--Schwarz steps for a real function of the sum of three variables.
A function on a face of the cube is independent of the missing variable.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EG02.Transfer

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

end EG02.Transfer
