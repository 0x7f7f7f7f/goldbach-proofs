import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.TransferCauchy

/-!
Uniform translations convert the last Cauchy--Schwarz average into the two
increment average defining `cube`. The other change of variables inserts
two independent translation parameters without changing the average.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EG02.Transfer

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

end EG02.Transfer
