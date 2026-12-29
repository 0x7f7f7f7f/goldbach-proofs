import Conjectures.TriangleLogSaving.Ek01.Weights
import Conjectures.TriangleLogSaving.Ek01.Majorant
import Conjectures.TriangleLogSaving.Ek01.TransferMixing
import Conjectures.TriangleLogSaving.Ek01.TransferSupport
import Conjectures.TriangleLogSaving.Ek01.FreqCenter

open Finset Filter Real
noncomputable section
namespace EK01


open scoped BigOperators

def pool {P : ℕ} [Fact P.Prime] (Y Z z : ℕ) (D : Finset ℕ) :
    Finset (ZMod P × ZMod P) :=
  survivors (light Y 1 D 400 1456) (light Y Z D 480 1376)
    (heavy Y 520 1456) (heavy Y 600 1376) z

def threshold : ℝ := densityC ^ 4 / (2 * 200000000 ^ 2)

theorem threshold_pos : 0 < threshold := by
  have := densityC_pos
  unfold threshold
  positivity

structure Sample (Y Z d P z : ℕ) [Fact P.Prime] (D : Finset ℕ) : Prop where
  scale : Scale Y Z d P
  divs : Thin Y d D
  low : Z ≤ z
  high : z ≤ 2*Z
  narrow : 10*(z+2) ≤ 11*Z
  cong : z % Q = 3
  negligible : 320000 * (Z:ℝ) * 200000000 ≤ threshold * Y
  size : threshold * ((Y^2000:ℕ):ℝ)^2 * (mass D)^2 ≤
    (Z:ℝ) * ((pool (P := P) Y Z z D).card:ℝ)

theorem enough : ∃ Z : ℕ, 4 ≤ Z ∧ ∀ᶠ Y : ℕ in atTop,
    ∃ (P : ℕ) (hp : P.Prime), letI : Fact P.Prime := ⟨hp⟩; ∃ d z D, Sample Y Z d P z D := by
  obtain ⟨k, hk, mix⟩ := mixing densityC densityC_pos densityC_le
  let Z := (32*k)^16
  refine ⟨Z,(show 4 ≤ 2^16 by decide).trans (Nat.pow_le_pow_left (by omega : 2 ≤ 32*k) 16),?_⟩
  have htail : ∀ᶠ Y : ℕ in atTop, 320000 * (Z:ℝ) * 200000000 ≤ threshold * Y := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (320000 * (Z:ℝ) * 200000000 / threshold))] with Y hy
    rw [mul_comm threshold]
    exact (div_le_iff₀ threshold_pos).mp hy
  filter_upwards [mix,Scale.eventually k hk,htail] with Y hy hs htail
  obtain ⟨P,hp,s⟩ := hs
  have : Fact P.Prime := ⟨hp⟩
  obtain ⟨D,v⟩ := s.dset
  have a : RangeData Y D 400 1456 := RangeData.sparse s.hy s.dlow s.dup v
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have b : RangeData Y D 480 1376 := RangeData.sparse s.hy s.dlow s.dup v
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have e : RangeData Y {1} 520 1456 := RangeData.dense s.hy
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have f : RangeData Y {1} 600 1376 := RangeData.dense s.hy
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have he := coeff_center_mults Y (products Y {1} 520 1456) s.ybig s.plow s.pup
    (dense_info s.hy (by decide) (by decide) (by decide) (by decide) (by decide))
  have hf := coeff_center_mults Y (products Y {1} 600 1376) s.ybig s.plow s.pup
    (dense_info s.hy (by decide) (by decide) (by decide) (by decide) (by decide))
  have hu := light_mean s v a le_rfl s.zone
  have hw := light_mean s v b s.zone le_rfl
  obtain ⟨z,hz,hz',hza,hr,hc⟩ := hy P s.plow
    (light Y 1 D 400 1456) (light Y Z D 480 1376)
    (heavy Y 520 1456) (heavy Y 600 1376) (nu D)
    (light_first s v a) (light_second s v b)
    (heavy_unit s e) (heavy_unit s f) (s.nuBound v)
    hu.1 hu.2 hw.1 hw.2 (heavy_lower s e) (heavy_lower s f) he hf
    (s.cubeOne v) (s.cubeKernel v)
  refine ⟨P,hp,k*Y^125,z,D,s,v,hz,hz',hza,hr,htail,?_⟩
  have hmass := v.pos s.hy
  have hw' : 1 / (200000000 * (mass D)⁻¹) ≤ mass D := by
    rw [div_le_iff₀ (by positivity),mul_left_comm, mul_inv_cancel₀ hmass.ne']
    norm_num
  rw [← le_div_iff₀ (by positivity : 0 < (mass D)^2),div_eq_mul_inv,← inv_pow]
  refine survivors_many (light Y 1 D 400 1456) (light Y Z D 480 1376)
    (heavy Y 520 1456) (heavy Y 600 1376) (z : ZMod P) (Y^2000) Z (mass D)
    ((mass D)⁻¹) densityC ((Nat.le_mul_of_pos_left _ (by decide : 0 < 100)).trans s.plow.le)
    (inv_pos.mpr hmass) densityC_pos hw' ?_ ?_
    (heavy_unit s e) (heavy_unit s f) hc
  · exact fun x => ⟨light_nonneg _ _ _ _ _ _,by simpa only [Nat.cast_one] using light_limit s v a 1 x⟩
  · exact fun x => ⟨light_nonneg _ _ _ _ _ _, light_limit s v b Z x⟩

end EK01
