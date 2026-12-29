import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeEdge
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeWeightValue

/-!
A common edge identifies its slot by its two weights. For fixed slope
and centre, the left product in that slot identifies the two inputs.
-/

open Finset
noncomputable section
namespace EG02

abbrev Ring4 := Fin 4 → ((ℕ × ℕ) × (ℕ × ℕ))

def ok (n : ℕ) (r : Ring4) : Prop :=
 (∀ i, r i ∈ edges n) ∧
 (r 0).2.1 = (r 1).2.1 ∧ (r 2).2.1 = (r 3).2.1 ∧ (r 0).2.1 ≠ (r 2).2.1 ∧
 (r 0).2.2 = (r 2).2.2 ∧ (r 1).2.2 = (r 3).2.2 ∧ (r 0).2.2 ≠ (r 1).2.2 ∧
 (∀ i, Odd (r i).1.1 ∧ Odd (r i).1.2) ∧
 wt n (r 0).1.1 = -1 ∧ wt n (r 1).1.1 = -1 ∧ wt n (r 2).1.1 = 0 ∧ wt n (r 3).1.1 = 0 ∧
 wt n (r 0).1.2 = -1 ∧ wt n (r 2).1.2 = -1 ∧ wt n (r 1).1.2 = 0 ∧ wt n (r 3).1.2 = 0

def det (r : Ring4) : ℤ :=
 ((r 0).1.1:ℤ)*(r 3).1.1*(r 1).1.2*(r 2).1.2 -
 ((r 0).1.2:ℤ)*(r 1).1.1*(r 2).1.1*(r 3).1.2

def leftVal (z u v : ℕ) (i : Fin 4) : ℕ :=
  ![9*(z+2)*u, 3*(z+2)*u, 3*(z+2)*(3*u+(z-1)*v), 3*z*(3*u+(z-1)*v)] i

def valid (n z u v : ℕ) (r : Ring4) : Prop :=
  ok n r ∧ det r = 0 ∧ ∀ i, (r i).1.1 * (r i).2.1 = leftVal z u v i

private def slot (n : ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  (if wt n e.1.1 = 0 then 2 else 0) + (if wt n e.1.2 = 0 then 1 else 0)

private theorem slot_eq {n : ℕ} {r : Ring4} (hr : ok n r) (i : Fin 4) :
    slot n (r i) = i.val := by
  obtain ⟨_, _, _, _, _, _, _, _, a₀, a₁, a₂, a₃, b₀, b₂, b₁, b₃⟩ := hr
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · norm_num [slot, a₀, b₀]
  · norm_num [slot, a₁, b₁]
  · norm_num [slot, a₂, b₂]
  · norm_num [slot, a₃, b₃]

private theorem recover {z u v u' v' : ℕ} (hz : 1 ≤ z) (i : Fin 4)
    (hm : 3*u + z*v = 3*u' + z*v') (he : leftVal z u v i = leftVal z u' v' i) :
    u = u' ∧ v = v' := by
  have h : u = u' ∨ 3*u + (z-1)*v = 3*u' + (z-1)*v' := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl (Nat.mul_left_cancel (show 0 < 9 * (z+2) by omega) he)
    · exact Or.inl (Nat.mul_left_cancel (show 0 < 3 * (z+2) by omega) he)
    · exact Or.inr (Nat.mul_left_cancel (show 0 < 3 * (z+2) by omega) he)
    · exact Or.inr (Nat.mul_left_cancel (show 0 < 3 * z by omega) he)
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
    (hx : 3*(z+2)*(3*u+z*v) = n) (hy : 3*(z+2)*(3*u'+z*v') = n)
    (hr : valid n z u v r) (hs : valid n z u' v' s) (i j : Fin 4) (he : r i = s j) :
    u = u' ∧ v = v' := by
  have hij : i = j := Fin.ext ((slot_eq hr.1 i).symm.trans
    ((congrArg (slot n) he).trans (slot_eq hs.1 j)))
  subst j
  have hm := Nat.mul_left_cancel (show 0 < 3 * (z+2) by omega) (hx.trans hy.symm)
  apply recover hz i hm
  rw [← hr.2.2 i, ← hs.2.2 i, he]

theorem pack {P : ℕ} [Fact P.Prime] (S : Finset (ZMod P × ZMod P)) (n z : ℕ)
    (hz : 1 ≤ z) (hf : ∀ x ∈ S, 3*(z+2)*(3*x.1.val+z*x.2.val) = n)
    (hv : ∀ x ∈ S, ∃ r, valid n z x.1.val x.2.val r) :
    ∃ R : Finset Ring4,
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ i j, r i ≠ s j) ∧
      (∀ r ∈ R, ok n r ∧ det r = 0) ∧ R.card = S.card := by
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
    exact ⟨(hR x hx).1, (hR x hx).2.1⟩
  · intro x hx y hy hxy
    exact huniq x hx y hy 0 0 (congrFun hxy 0)

end EG02
