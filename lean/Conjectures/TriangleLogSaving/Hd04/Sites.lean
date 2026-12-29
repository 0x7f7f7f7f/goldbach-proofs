import Conjectures.TriangleLogSaving.Hd04.Profiles
import Conjectures.TriangleLogSaving.Hd04.CubeEdge

open Finset
noncomputable section
namespace HD04

abbrev Edge := (ℕ × ℕ) × (ℕ × ℕ)

variable {Y Z z W d P i j a b u v n ℓ : ℕ} {D F : Finset ℕ}

namespace Part
def tag (A : Part Y D i j u) (k : ℕ) := k * A.seed

theorem tag_mul (A : Part Y D i j u) (k : ℕ) : A.tag k * A.p = k * u := by
  rw [tag, mul_assoc, A.seed_mul]

def link (A : Part Y D i 1456 u) (B : Part Y F j 1376 v) (a b : ℕ) : Edge :=
  ((A.tag a,B.tag b),(A.p,B.p))

theorem edge_mem (A : Part Y D i 1456 u) (B : Part Y F j 1376 v)
    (s : Scale Y W d P) (hn : n ≤ 75*W*Y^2000)
    (h : a*u + b*v = n) (hl : Y^2000 ≤ a*u) (hr : Y^2000 ≤ b*v) :
    A.link B a b ∈ edges n := by
  unfold link
  refine edge_pass s _ _ _ _ _ ?_ ?_ ?_ hn A.prime B.prime A.lower
    (powUp A.upper s.hy (by decide)) B.lower (powUp B.upper s.hy (by decide))
  · rwa [A.tag_mul,B.tag_mul]
  · rwa [A.tag_mul]
  · rwa [B.tag_mul]

end Part

namespace Cell

def sites (ℓ : ℕ) (x : Cell Y Z z D) : Rect Edge :=
  ⟨x.A.link x.B (ℓ*(9*(z+2))) (ℓ*(3*z*(z+2))),
   x.A.link x.E (ℓ*(3*(z+2))) (ℓ*(3*(z+2))),
   x.C.link x.B (ℓ*(3*(z+2))) (ℓ*(3*(z+2))),
   x.C.link x.E (ℓ*(3*z)) (ℓ*9)⟩

theorem ceiling (x : Cell Y Z z D) (hW : ℓ*Z ≤ W) :
    ℓ*x.n ≤ 75*W*Y^2000 := by
  calc
    _ ≤ ℓ*(75*Z*Y^2000) := Nat.mul_le_mul_left _ x.fr.normal.2
    _ = 75*(ℓ*Z)*Y^2000 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW)

set_option maxHeartbeats 800000 in
theorem sites_mem (x : Cell Y Z z D) (s : Scale Y W d P)
    (hW : ℓ*Z ≤ W) (hl : 0 < ℓ) :
    (sites ℓ x).In (edges (ℓ*x.n)) := by
  have f := x.fr
  have hn := x.ceiling hW
  have hz : 0 < z := f.zone
  have hm {i j : ℕ} (hi : 0 < i) (hj : Y^2000 ≤ j) :
      Y^2000 ≤ ℓ*i*j := hj.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hl hi))
  have hv : Y^2000 ≤ ℓ*(3*(z+2))*x.v :=
    f.vb.1.trans (Nat.mul_le_mul_right _ ((show z ≤ 3*(z+2) by omega).trans
      (Nat.le_mul_of_pos_left _ hl)))
  have hv' : Y^2000 ≤ ℓ*(3*z*(z+2))*x.v :=
    f.vb.1.trans (Nat.mul_le_mul_right _ (le_trans (by omega : z ≤ 3*z) <|
      (Nat.le_mul_of_pos_right _ (show 0 < z+2 by omega)).trans (Nat.le_mul_of_pos_left _ hl)))
  refine ⟨x.A.edge_mem x.B s hn ?_ (hm (by positivity) f.ub.1) hv',
    x.A.edge_mem x.E s hn ?_ (hm (by positivity) f.ub.1) (hm (by positivity) f.fourths.1),
    x.C.edge_mem x.B s hn ?_ (hm (by positivity) f.thirds.1) hv,
    x.C.edge_mem x.E s hn ?_ (hm (by positivity) f.thirds.1) (hm (by positivity) f.fourths.1)⟩
  · unfold n center; ring
  · unfold n center fourth; ring
  · rw [mul_assoc ℓ,mul_assoc ℓ,← mul_add]; exact congrArg (ℓ * ·) f.sum_other
  · rw [mul_assoc ℓ,mul_assoc ℓ,← mul_add]; exact congrArg (ℓ * ·) f.sum_last

theorem recover {x y : Cell Y Z z D} (h : x.n = y.n) :
    x.mid = y.mid := by
  rw [n_eq,n_eq] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

theorem via_u {x y : Cell Y Z z D} (h : x.n = y.n) (hu : x.u = y.u) :
    x.pt = y.pt := by
  have hm := recover h
  unfold mid at hm
  rw [hu] at hm
  have hv := Nat.eq_of_mul_eq_mul_left (show 0 < z from x.fr.zone) (Nat.add_left_cancel hm)
  exact Prod.ext hu hv

theorem via_third {x y : Cell Y Z z D} (h : x.n = y.n)
    (hu : third z x.u x.v = third z y.u y.v) : x.pt = y.pt := by
  have hm := recover h
  have huv : ∀ w : Cell Y Z z D, third z w.u w.v + w.v = w.mid := by
    intro w
    unfold third mid
    rw [add_assoc,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel w.fr.zone]
  have hv : x.v = y.v := Nat.add_left_cancel
    (show third z y.u y.v + x.v = third z y.u y.v + y.v by rw [← hu,huv,hm,hu,huv])
  unfold mid at hm
  rw [hv] at hm
  exact via_u h (Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel hm))

private theorem recover_link {u' v' i' j' : ℕ} {D' F' : Finset ℕ}
    {A : Part Y D i 1456 u} {B : Part Y F j 1376 v}
    {A' : Part Y D' i' 1456 u'} {B' : Part Y F' j' 1376 v'} (ha : 0 < a)
    (he : A.link B a b = A'.link B' a b) : u = u' := by
  have h := congrArg (fun e : Edge => e.1.1*e.2.1) he
  simp only [Part.link, Part.tag_mul] at h
  exact Nat.eq_of_mul_eq_mul_left ha h

theorem recover_site {x y : Cell Y Z z D} (hl : 0 < ℓ) (h : x.n = y.n)
    (he : (sites ℓ x).a = (sites ℓ y).a ∨ (sites ℓ x).b = (sites ℓ y).b ∨
      (sites ℓ x).c = (sites ℓ y).c ∨ (sites ℓ x).e = (sites ℓ y).e) : x.pt = y.pt := by
  have hz : 0 < z := x.fr.zone
  simp only [sites] at he
  rcases he with he | he | he | he
  · exact via_u h (recover_link (by positivity) he)
  · exact via_u h (recover_link (by positivity) he)
  · exact via_third h (recover_link (by positivity) he)
  · exact via_third h (recover_link (by positivity) he)

end Cell
end HD04
