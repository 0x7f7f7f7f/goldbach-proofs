import Conjectures.TriangleLogSaving.Hd04.Support
import Conjectures.TriangleLogSaving.Hd04.RPack

open Finset Filter Real
noncomputable section
namespace HD04

/-- A single choice of factorization for each surviving pair. -/
structure Cell (Y Z z : ℕ) (D : Finset ℕ) where
  u : ℕ
  v : ℕ
  fr : Frame (Y^2000) Z z u v
  A : Part Y D 400 1456 u
  B : Part Y D 480 1376 v
  C : Part Y {1} 520 1456 (third z u v)
  E : Part Y {1} 600 1376 (fourth z u v)

namespace Cell
variable {Y Z z P d : ℕ} {D : Finset ℕ}

def pt (x : Cell Y Z z D) := (x.u,x.v)
def row (x : Cell Y Z z D) := x.A.t
def col (x : Cell Y Z z D) := x.B.t
def mid (x : Cell Y Z z D) := 3*x.u + z*x.v
def n (x : Cell Y Z z D) := center z x.u x.v
def topL (x : Cell Y Z z D) := 9*(z+2)*x.A.h
def topR (x : Cell Y Z z D) := 3*z*(z+2)*x.B.h

theorem n_eq (x : Cell Y Z z D) : x.n = 3*(z+2)*x.mid := rfl

theorem rowcol (x : Cell Y Z z D) : x.row ∈ D ∧ x.col ∈ D :=
  ⟨x.A.ht,x.B.ht⟩

theorem mid_bounds (x : Cell Y Z z D) :
    1 ≤ x.mid ∧ x.mid ≤ 10*Y^2000 := by
  have := x.fr.vb
  have := x.fr.ub
  have := x.fr.xpos
  unfold mid
  omega

theorem raw (x : Cell Y Z z D) :
    0 < x.pt.1 ∧ x.pt.1 ≤ 2*Y^2000 ∧ 0 < x.pt.2 ∧ x.pt.2 ≤ 2*Y^2000 ∧
    (∃ t ∈ D, t ∣ x.pt.1) ∧ (∃ s ∈ D, s ∣ x.pt.2) := by
  have u := x.fr.ub
  have v := x.fr.vrange
  have hp := x.fr.xpos
  have hz := x.fr.zmin
  have hv : 0 < x.v := Nat.pos_of_ne_zero fun h => by
    have := v.1
    rw [h,mul_zero] at this
    exact hp.not_ge this
  have hv' := (Nat.le_mul_of_pos_left x.v (by omega : 0 < Z)).trans v.2.1
  refine ⟨hp.trans_le u.1, u.2,hv,hv',⟨x.row,x.A.ht,?_⟩,⟨x.col,x.B.ht,?_⟩⟩
  · exact ⟨x.A.r*x.A.p*x.A.h, x.A.value.symm.trans (by unfold row; ring)⟩
  · exact ⟨x.B.r*x.B.p*x.B.h, x.B.value.symm.trans (by unfold col; ring)⟩

def Clean (H R : ℕ) (x : Cell Y Z z D) : Prop :=
  Nat.gcd x.u x.v ≤ H ∧
  ∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬ p ∣ x.u ∧ ¬ p ∣ x.v

theorem cells [Fact P.Prime] (s : Sample Y Z d P z D) :
    ∃ S : Finset (Cell Y Z z D), Set.InjOn pt (↑S : Set (Cell Y Z z D)) ∧
      (threshold / Z) * (Y:ℝ)^4000 ≤ (S.card:ℝ) * (log Y)^2 := by
  classical
  let I := pool (P := P) Y Z z D
  have h (x : ↥I) : ∃ y : Cell Y Z z D, pt y = (x.val.1.val,x.val.2.val) := by
    obtain ⟨fr,⟨A⟩,⟨B⟩,⟨C⟩,⟨E⟩⟩ := s.extract x.val x.property
    exact ⟨⟨_,_,fr,A,B,C,E⟩,rfl⟩
  choose w hw using h
  have inj {i j : ↥I} (e : pt (w i) = pt (w j)) : i = j := by
    rw [hw, hw] at e
    exact Subtype.ext (Prod.ext (ZMod.val_injective P (Prod.mk.inj e).1)
      (ZMod.val_injective P (Prod.mk.inj e).2))
  let S := I.attach.image w
  have he : S.card = I.card := by
    unfold S
    rw [card_image_of_injective _ (show Function.Injective w from
      fun _ _ e => inj (congrArg pt e)),card_attach]
  refine ⟨S,?_,?_⟩
  · intro a ha b hb heq
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact congrArg w (inj heq)
  · rw [he,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast s.scale.zpos)]
    have hsize := s.size
    rw [Nat.cast_pow, ← pow_mul,show 2000*2 = 4000 by decide] at hsize
    exact hsize.trans_eq (by unfold I; ring)

end Cell
end HD04
