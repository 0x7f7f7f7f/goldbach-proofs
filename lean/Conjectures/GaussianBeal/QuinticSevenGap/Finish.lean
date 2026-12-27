import Conjectures.GaussianBeal.QuinticSevenGap.FinishDefs
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

namespace QSG

theorem blocked_false {b c : GaussianInt} {x y : Nat}
    (hx : c.re = (x : Int)) (hy : c.im = (y : Int))
    (hB : b.norm.natAbs ≤ 177101353) (hC : 2 ≤ c.norm.natAbs)
    (hcop : IsCoprime b c) :
    blocked x y (b.re + 13307).toNat (b.im + 13307).toNat ≠ true := by
  intro h
  obtain ⟨hr, hr', hi, hi'⟩ := G33.b_box hB
  have hr0 : ((b.re + 13307).toNat : Int) - 13307 = b.re := by omega
  have hi0 : ((b.im + 13307).toNat : Int) - 13307 = b.im := by omega
  unfold blocked at h
  dsimp only at h
  rw [hr0, hi0] at h
  rcases of_decide_eq_true h with h₁ | h₂ | ⟨h₃, h₄⟩
  · omega
  · omega
  · rw [← hx, ← hy] at h₃ h₄
    exact G33.block hcop hC _ _ h₃ h₄

theorem cbox {c : GaussianInt} (hlo : 2 ≤ c.norm.natAbs)
    (hhi : c.norm.natAbs ≤ 215045) (hs : 0 ≤ c.im ∧ c.im ≤ c.re) :
    ∃ x y : Nat, x ≤ 463 ∧ y ≤ x ∧ 2 ≤ x*x+y*y ∧ x*x+y*y ≤ 215045 ∧
      c.re = (x : Int) ∧ c.im = (y : Int) := by
  rw [GaussianInt.natAbs_norm_eq] at hlo hhi
  have hx : (c.re.natAbs : Int) = c.re := Int.natAbs_of_nonneg (hs.1.trans hs.2)
  have hy : (c.im.natAbs : Int) = c.im := Int.natAbs_of_nonneg hs.1
  refine ⟨c.re.natAbs, c.im.natAbs, ?_, ?_, hlo, hhi, hx.symm, hy.symm⟩
  · by_contra hb
    have h : 464 ≤ c.re.natAbs := by omega
    have hsq := Nat.mul_le_mul h h
    omega
  · exact Int.ofNat_le.mp (by rw [hy, hx]; exact hs.2)

end QSG
