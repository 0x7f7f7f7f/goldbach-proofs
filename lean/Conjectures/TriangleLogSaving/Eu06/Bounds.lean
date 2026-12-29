import Conjectures.TriangleLogSaving.Eu06.BoundSpec
import Conjectures.TriangleLogSaving.Ek04.CubeEdge

/- EK04.edge_pass only uses the size bounds on its auxiliary modulus.
   The endpoint 200 Y^2000 supplies both inequalities in EK04.Scale. -/
open Filter Real
noncomputable section
namespace EU6

theorem bounds : Bounds := by
  intro M hM
  let Z := M^16
  have hz : 4 ≤ Z := le_trans (by decide : 4 ≤ (2:ℕ)^16) (Nat.pow_le_pow_left hM _)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (10000*Z^3), eventually_ge_atTop M,
    EK04.primeSupply_eventually, hlog.eventually_ge_atTop (2002 + 75*(Z:ℝ))]
    with Y hY hy hs hl
  have hy0 : 0 < Y := by omega
  have hd : M*Y^125 ≤ Y^126 := (Nat.mul_le_mul_right (Y^125) hy).trans_eq
    (pow_succ' Y 125).symm
  have he : (M*Y^125)^16 = Z*Y^2000 := by
    rw [mul_pow, ← pow_mul]
  have s : EK04.Scale Y Z (M*Y^125) (200*Y^2000) :=
    ⟨hY,hz,hl,hs,Nat.mul_le_mul_right _ hM,hd,he,
      Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hy0 _), le_rfl⟩
  intro n a b p q hn h hna hnb hp hp₁ hp₂ hq hq₁ hq₂
  exact EK04.edge_pass s n a b p q h hna hnb
    (hn.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 12 ≤ 75))))
    hp hq hp₁ hp₂ hq₁ hq₂

end EU6
