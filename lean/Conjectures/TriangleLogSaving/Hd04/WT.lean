import Conjectures.TriangleLogSaving.Hd04.WTTag
import Conjectures.TriangleLogSaving.Hd04.RFDef

open Finset

noncomputable section

namespace HD04.Cell

def reward (n : ℕ) (e : Edge) : ℝ := wt n e.1.1 * wt n e.1.2

theorem site_reward {Y Z z d ℓ n : ℕ} {D : Finset ℕ} (x : Cell Y Z z D)
    (hy : 200 ≤ Y) (hd : 2*Y^125 ≤ d) (ht : Thin Y d D) (hl : 1 ≤ ℓ)
    (hb : ℓ*(9*(z+2)*(z+2)) ≤ Y) (hn : Y^2000 ≤ n) (hn' : n ≤ Y^2001) :
    (sites ℓ x).diff (reward n) =
      SW.f n (ℓ*x.topL) x.row * SW.f n (ℓ*x.topR) x.col := by
  have hY : 2 ≤ Y := by omega
  have hz : 0 < z := x.fr.zone
  have hmul (r : ℕ) (hr : 1 < r) (hu : r ≤ 9*(z+2)*(z+2)) :
      1 < ℓ*r ∧ ℓ*r ≤ Y :=
    ⟨hr.trans_le (Nat.le_mul_of_pos_left r hl),(Nat.mul_le_mul_left ℓ hu).trans hb⟩
  obtain ⟨a,a'⟩ := hmul (9*(z+2)) (by omega) (by nlinarith only [hz])
  obtain ⟨b,b'⟩ := hmul (3*z*(z+2)) (by nlinarith only [hz]) (by nlinarith only [hz])
  obtain ⟨c,c'⟩ := hmul (3*(z+2)) (by omega) (by nlinarith only [hz])
  obtain ⟨e,e'⟩ := hmul 9 (by decide) (by nlinarith only [hz])
  have h1 := tag_prime x.A hY hd ht a a' hn hn'
  have h2 := tag_prime x.B hY hd ht b b' hn hn'
  have h3 := tag_one x.E hY c c' hn hn'
  have h4 := tag_one x.C hY c c' hn hn'
  have h5 := tag_one x.E hY e e' hn hn'
  simp only [Rect.diff, sites, reward, Part.link, h1, h2, h3, h4, h5, mul_zero,
    zero_mul, sub_zero, add_zero]
  rw [topL,topR,row,col,Nat.mul_assoc ℓ (9*(z+2)) x.A.h,
    Nat.mul_assoc ℓ (3*z*(z+2)) x.B.h]

end HD04.Cell
