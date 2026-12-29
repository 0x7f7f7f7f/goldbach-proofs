import Conjectures.TriangleLogSaving.Ec03.Weights
import Conjectures.TriangleLogSaving.Ec03.Mix

open Real Finset Filter
open scoped BigOperators
noncomputable section
namespace EC03

def MixAt (U Z : ℕ) : Prop :=
  ∀ (P : ℕ) [Fact P.Prime], 40*Z^2 < P →
    ∀ (F G H K : ZMod P → ℝ),
      (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
      (∀ x, 0 ≤ G x ∧ G x ≤ 4*kernel Z x) →
      (∀ x, 0 ≤ H x ∧ H x ≤ 1) →
      (∀ x, 0 ≤ K x ∧ K x ≤ 1) →
      1/(U : ℝ)^99 ≤ (𝔼 x, F x) → 1/(U : ℝ)^99 ≤ (𝔼 x, G x) →
      1/(U : ℝ)^99 ≤ (𝔼 x, H x) → 1/(U : ℝ)^99 ≤ (𝔼 x, K x) →
      (∀ i, ‖coeff (fun x => H x - (𝔼 t, H t)) i‖ ≤ 1/(U : ℝ)^10000) →
      (∀ i, ‖coeff (fun x => K x - (𝔼 t, K t)) i‖ ≤ 1/(U : ℝ)^10000) →
      ∃ z : ℕ, Z ≤ z ∧ z ≤ 2*Z ∧ z % 4 = 1 ∧
        (1/(U : ℝ)^99)^4/2 ≤ count4 F G (form H K z)

theorem mix_eventually : ∀ᶠ U : ℕ in atTop, MixAt U (U^800) := mixing

variable {U R Y Z d P z : ℕ} {D E : Finset (ℕ × ℕ)} [Fact P.Prime]

structure Sample (U R Y Z d P z : ℕ) [Fact P.Prime] (D E : Finset (ℕ × ℕ)) : Prop where
  par : Params U R Y Z d P
  minus : Abundant U R Y (-1) D
  plus : Abundant U R Y 1 E
  low : Z ≤ z
  high : z ≤ 2*Z
  cong : z % 4 = 1
  size : ((1/(U:ℝ)^99)^4/(2*200000000^2))*((Y^2000:ℕ):ℝ)^2 ≤
    (Z:ℝ)*((pool (P:=P) Y R Z d z D E).card:ℝ)*(1:ℝ)^2

theorem self_pow (n k : ℕ) (hk : k ≠ 0) : n ≤ n^k :=
  Nat.le_self_pow hk _

theorem select (a : Params U R Y Z d P) (hd : Abundant U R Y (-1) D)
    (he : Abundant U R Y 1 E) (hm : MixAt U Z) : ∃ z, Sample U R Y Z d P z D E := by
  have ha := hd.useful a left_levels
  have hb := hd.useful a right_levels
  have hc := he.useful a left_levels
  have hj := he.useful a right_levels
  have hx : Y^2000 ≤ 100*Y^2000 := Nat.le_mul_of_pos_left _ (by decide)
  have hp : 40*Z^2 < P := by
    have he : 40*Z^2 ≤ 10000*Z^3 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right a.sc.zpos (by decide))
    have hu := self_pow Y 2000 (by decide)
    exact (he.trans (a.sc.big.trans (hu.trans hx))).trans_lt a.sc.plow
  obtain ⟨z,hl,hu,hr,hs⟩ := hm P hp _ _ _ _ (ha.first a) (hb.second a)
    (hc.plain a) (hj.plain a) (ha.avg a 1 le_rfl a.sc.zone) (hb.avg a Z a.sc.zone le_rfl)
    (hc.avg_plain a) (hj.avg_plain a) (hc.ns.small a) (hj.ns.small a)
  refine ⟨z,a,hd,he,hl,hu,hr,?_⟩
  have hU := a.upos
  exact survivors_many _ _ _ _ _ _ Z 1 1 (1/(U:ℝ)^99) (hx.trans a.sc.plow.le)
    (by norm_num) (by positivity) (by norm_num) (fun x => by simpa using ha.first a x)
    (fun x => by simpa using hb.limits a x Z) (hc.plain a) (hj.plain a) hs

end EC03
