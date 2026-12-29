import Conjectures.TriangleLogSaving.Ek01.CubeEdge
import Conjectures.TriangleLogSaving.Ek01.CubeWeightValue
import Conjectures.TriangleLogSaving.Ek01.Frame
import Mathlib.Basic.Real.Sign

/-!
An edge identifies its slot by its weight and its left product modulo 11. For fixed slope
and centre, the left product in that slot identifies the two inputs.
-/

open Finset
noncomputable section
namespace EK01

abbrev Ring4 := Fin 4 → ((ℕ × ℕ) × (ℕ × ℕ))

def weight (n : ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ := wt n e.1.1 * wt n e.1.2

def ok (n : ℕ) (r : Ring4) : Prop :=
 (∀ i, r i ∈ edges n) ∧
 (r 0).2.1 = (r 1).2.1 ∧ (r 2).2.1 = (r 3).2.1 ∧ (r 0).2.1 ≠ (r 2).2.1 ∧
 (r 0).2.2 = (r 2).2.2 ∧ (r 1).2.2 = (r 3).2.2 ∧ (r 0).2.2 ≠ (r 1).2.2 ∧
 |weight n (r 0)| = 1 ∧ weight n (r 1) = 0 ∧ weight n (r 2) = 0 ∧ weight n (r 3) = 0 ∧
 ∀ i, weight n (r i) = if n^11 < (r i).2.2^16 then -Real.sign (wt n (r i).1.2) else 0

def leftVal (z u v : ℕ) (i : Fin 4) : ℕ :=
  ![105*(z+2)*u, 35*(z+2)*u, 35*(z+2)*(3*u+(z-1)*v), 35*z*(3*u+(z-1)*v)] i

private def slot (n : ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  if weight n e = 0 then
    if e.1.1 * e.2.1 % 11 = 10 then 1 else if e.1.1 * e.2.1 % 11 = 6 then 2 else 3
  else 0

def valid (n z u v : ℕ) (r : Ring4) : Prop :=
  ok n r ∧ (∀ i, (r i).1.1 * (r i).2.1 = leftVal z u v i) ∧ ∀ i, slot n (r i) = i.val

theorem make_valid {X Z z u v n : ℕ} {r : Ring4} (f : Frame X Z z u v)
    (hr : ok n r) (hv : ∀ i, (r i).1.1 * (r i).2.1 = leftVal z u v i) :
    valid n z u v r := by
  refine ⟨hr,hv,?_⟩
  obtain ⟨_, _, _, _, _, _, _, a₀, a₁, a₂, a₃, _⟩ := hr
  have ne : weight n (r 0) ≠ 0 := by intro h; rw [h,abs_zero] at a₀; norm_num at a₀
  obtain ⟨hz,hu,hw⟩ := f.congruences
  have hd := Qdiv (by decide : 0 < 11) (by decide)
  have hz' : Nat.ModEq 11 (z+2) 5 := (hz.add_right 2).of_dvd hd
  have h3 : Nat.ModEq 11 (3*u+(z-1)*v) 5 :=
    ((hu.mul_left 3).add ((hz.sub_right f.zone (by decide)).mul hw)).of_dvd hd
  have h₁ : leftVal z u v 1 % 11 = 10 :=
    (hz'.mul_left 35).mul (hu.of_dvd hd)
  have h₂ : leftVal z u v 2 % 11 = 6 := (hz'.mul_left 35).mul h3
  have h₃ : leftVal z u v 3 % 11 = 8 := ((hz.of_dvd hd).mul_left 35).mul h3
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · simp [slot,ne]
  · rw [slot, ite_eq_left a₁, hv, h₁]
    rfl
  · rw [slot, ite_eq_left a₂, hv, h₂]
    rfl
  · rw [slot, ite_eq_left a₃, hv, h₃]
    rfl

private theorem recover {z u v u' v' : ℕ} (hz : 1 ≤ z) (i : Fin 4)
    (hm : 3*u + z*v = 3*u' + z*v') (he : leftVal z u v i = leftVal z u' v' i) :
    u = u' ∧ v = v' := by
  have h : u = u' ∨ 3*u + (z-1)*v = 3*u' + (z-1)*v' := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl (Nat.mul_left_cancel (show 0 < 105 * (z+2) by omega) he)
    · exact Or.inl (Nat.mul_left_cancel (show 0 < 35 * (z+2) by omega) he)
    · exact Or.inr (Nat.mul_left_cancel (show 0 < 35 * (z+2) by omega) he)
    · exact Or.inr (Nat.mul_left_cancel (show 0 < 35 * z by omega) he)
  rcases h with hu | hw
  · exact ⟨hu, Nat.mul_left_cancel hz (by omega)⟩
  · have hsub (t : ℕ) : (z-1)*t + t = z*t := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hz]
    have hv : v = v' := by
      have h₁ := hsub v
      have h₂ := hsub v'
      omega
    subst v'
    exact ⟨by omega, rfl⟩

private theorem common_edge {n z u v u' v' : ℕ} {r s : Ring4} (hz : 1 ≤ z)
    (hx : 35*(z+2)*(3*u+z*v) = n) (hy : 35*(z+2)*(3*u'+z*v') = n)
    (hr : valid n z u v r) (hs : valid n z u' v' s) (i j : Fin 4) (he : r i = s j) :
    u = u' ∧ v = v' := by
  have hij : i = j := Fin.ext ((hr.2.2 i).symm.trans
    ((congrArg (slot n) he).trans (hs.2.2 j)))
  subst j
  have hm := Nat.mul_left_cancel (show 0 < 35 * (z+2) by omega) (hx.trans hy.symm)
  apply recover hz i hm
  rw [← hr.2.1 i, ← hs.2.1 i, he]

theorem pack {P : ℕ} [Fact P.Prime] (S : Finset (ZMod P × ZMod P)) (n z : ℕ)
    (hz : 1 ≤ z) (hf : ∀ x ∈ S, 35*(z+2)*(3*x.1.val+z*x.2.val) = n)
    (hv : ∀ x ∈ S, ∃ r, valid n z x.1.val x.2.val r) :
    ∃ R : Finset Ring4,
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ i j, r i ≠ s j) ∧
      (∀ r ∈ R, ok n r) ∧ R.card = S.card := by
  classical
  let R (x : ZMod P × ZMod P) : Ring4 :=
    if hx : x ∈ S then Classical.choose (hv x hx) else fun _ => ((0, 0), (0, 0))
  have hR (x : ZMod P × ZMod P) (hx : x ∈ S) : valid n z x.1.val x.2.val (R x) := by
    simp only [R, dite_eq_left hx]
    exact Classical.choose_spec (hv x hx)
  have huniq (x : ZMod P × ZMod P) (hx : x ∈ S) (y : ZMod P × ZMod P) (hy : y ∈ S)
      (i j : Fin 4) (he : R x i = R y j) : x = y := by
    have h := common_edge hz (hf x hx) (hf y hy) (hR x hx) (hR y hy) i j he
    exact Prod.ext (ZMod.val_injective P h.1) (ZMod.val_injective P h.2)
  refine ⟨S.image R, ?_, ?_, card_image_of_injOn ?_⟩
  · intro r hr s hs hrs i j he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    exact hrs (congrArg R (huniq x hx y hy i j he))
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    exact (hR x hx).1
  · intro x hx y hy hxy
    exact huniq x hx y hy 0 0 (congrFun hxy 0)

end EK01
