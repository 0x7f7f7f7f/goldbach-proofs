import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeBorder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Finset
open scoped BigOperators

noncomputable section
namespace EG02
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Four factors at the corners of a parallelogram. -/
def four (f g l m : ZMod P → ℝ) (h k x : ZMod P) :=
  f x * g (x+h) * l (x+k) * m (x+h+k)

def face (f : ZMod P → ℝ) (h k : ZMod P) := four f f f f h k

theorem abs_prod4 {a b c d Z : ℝ} (ha : |a| ≤ Z) (hb : |b| ≤ Z)
    (hc : |c| ≤ Z) (hd : |d| ≤ Z) : |a*b*c*d| ≤ Z^4 := by
  have hz := (abs_nonneg _).trans ha
  simp only [abs_mul]
  calc
    _ ≤ Z*Z*Z*Z := by gcongr
    _ = Z^4 := by ring

theorem face_abs {Z : ℝ} {ρ : ZMod P → ℝ} (hρ : ∀ x, |ρ x| ≤ Z) (h k x : ZMod P) :
    |face ρ h k x| ≤ Z^4 := abs_prod4 (hρ _) (hρ _) (hρ _) (hρ _)

theorem delta3 {a b c d e f Z : ℝ} (ha : |a| ≤ Z) (hb : |b| ≤ Z)
    (he : |e| ≤ Z) (hf : |f| ≤ Z) :
    |a*b*c - d*e*f| ≤ Z^2 * (|a-d| + |b-e| + |c-f|) := by
  have hz := (abs_nonneg _).trans ha
  rw [show a*b*c - d*e*f = (a-d)*e*f + a*(b-e)*f + a*b*(c-f) by ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ |a-d| *Z*Z + Z*|b-e| *Z + Z*Z*|c-f| := by gcongr
    _ = _ := by ring

theorem delta4 {a b c d e f g j Z L : ℝ} (ha : |a| ≤ Z) (hb : |b| ≤ Z)
    (hc : |c| ≤ Z) (hf : |f| ≤ Z) (hg : |g| ≤ Z) (hj : |j| ≤ Z)
    (h1 : |a-e| ≤ L) (h2 : |b-f| ≤ L) (h3 : |c-g| ≤ L) (h4 : |d-j| ≤ L) :
    |a*b*c*d - e*f*g*j| ≤ 4 * Z^3 * L := by
  have hz := (abs_nonneg _).trans ha
  have hL := (abs_nonneg _).trans h1
  rw [show a*b*c*d - e*f*g*j = (a*b*c-e*f*g)*j + a*b*c*(d-j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (a*b*c)]
  have ht : |a*b*c - e*f*g| ≤ Z^2 * (L+L+L) :=
    (delta3 ha hb hf hg).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add h1 h2) h3) (sq_nonneg _))
  rw [abs_mul (a*b), abs_mul a]
  calc
    _ ≤ Z^2*(L+L+L)*Z + Z*Z*Z*L := by gcongr
    _ = _ := by ring

theorem walk_delta {ρ : ZMod P → ℝ} {L : ℝ} (hρ : ∀ x, |ρ (x+1) - ρ x| ≤ L)
    (x : ZMod P) (m : ℕ) : |ρ (x + (m:ZMod P)) - ρ x| ≤ (m:ℝ) * L := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Nat.cast_succ, add_mul, one_mul, add_comm (_*L)]
    exact (abs_sub_le _ (ρ (x + (m:ZMod P))) _).trans (add_le_add (hρ _) ih)

theorem face_delta {Z : ℝ} {ρ : ZMod P → ℝ} (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P)
    (h k x : ZMod P) (m : ℕ) :
    |face ρ h k (x + (m:ZMod P)) - face ρ h k x| ≤
      400 * Z^5 * (m:ℝ) / P := by
  unfold face four
  rw [add_right_comm x (m:ZMod P) h, add_right_comm x (m:ZMod P) k, add_right_comm (x+h) (m:ZMod P) k]
  refine (delta4 (hρ _) (hρ _) (hρ _) (hρ _) (hρ _) (hρ _)
    (walk_delta hρ' _ m) (walk_delta hρ' _ m) (walk_delta hρ' _ m) (walk_delta hρ' _ m)).trans ?_
  exact le_of_eq (by ring)

end Cube
end EG02
