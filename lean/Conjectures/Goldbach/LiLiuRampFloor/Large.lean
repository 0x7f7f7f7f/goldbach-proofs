import Conjectures.Goldbach.LiLiuRampFloor.Windows.Layers
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassGrid
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Endpoints
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassCheck
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Uniform
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.CellBounds
import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.Partition

section

/-! All constants passed to the analytic argument are rational. In the
fourth and fifth columns of each proof we certify an upper bound on
the logarithm and a lower bound on the square root. -/

open CentralRamp.Edge Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Wheel30

structure Cell (a u : ℕ) (r l v₁ v₂ v₃ : ℝ) : Prop where
  lower : 1440 ≤ a
  upper : u ≤ 3969
  pos : 0 < r
  floor : r^2 ≤ a
  ceil : (logHi u:ℝ) ≤ 1000000*l
  first : 0 ≤ v₁
  second : 0 ≤ v₂
  last : 0 ≤ v₃
  price : fits a u r l v₁ v₂ v₃

theorem cell1470 : Cell 1440 1470 (3794/100) (7295/1000) (627955/1000000) (327186/1000000) (99961/1000000) := by
  have hl : logHi 1470 ≤ 7295000 := by decide +kernel
  refine ⟨by decide,by decide,by norm_num,by norm_num,?_,by norm_num,by norm_num,by norm_num,?_⟩
  · norm_num
    <;> exact_mod_cast hl
  · norm_num [fits,zerosCost,primeCost,columnCost,bill,fee,sizeBound,penalty]

theorem cell1530 : Cell 1470 1530 (3834/100) (7335/1000) (641867/1000000) (339293/1000000) (108282/1000000) := by
  have hl : logHi 1530 ≤ 7335000 := by decide +kernel
  refine ⟨by decide,by decide,by norm_num,by norm_num,?_,by norm_num,by norm_num,by norm_num,?_⟩
  · norm_num
    <;> exact_mod_cast hl
  · norm_num [fits,zerosCost,primeCost,columnCost,bill,fee,sizeBound,penalty]

theorem cell1640 : Cell 1530 1640 (3911/100) (7404/1000) (665998/1000000) (360477/1000000) (123273/1000000) := by
  have hl : logHi 1640 ≤ 7404000 := by decide +kernel
  refine ⟨by decide,by decide,by norm_num,by norm_num,?_,by norm_num,by norm_num,by norm_num,?_⟩
  · norm_num
    <;> exact_mod_cast hl
  · norm_num [fits,zerosCost,primeCost,columnCost,bill,fee,sizeBound,penalty]

theorem cell1830 : Cell 1640 1830 (4049/100) (7514/1000) (704244/1000000) (394466/1000000) (148334/1000000) := by
  have hl : logHi 1830 ≤ 7514000 := by decide +kernel
  refine ⟨by decide,by decide,by norm_num,by norm_num,?_,by norm_num,by norm_num,by norm_num,?_⟩
  · norm_num
    <;> exact_mod_cast hl
  · norm_num [fits,zerosCost,primeCost,columnCost,bill,fee,sizeBound,penalty]

theorem cell2200 : Cell 1830 2200 (4277/100) (7698/1000) (769877/1000000) (453541/1000000) (194085/1000000) := by
  have hl : logHi 2200 ≤ 7698000 := by decide +kernel
  refine ⟨by decide,by decide,by norm_num,by norm_num,?_,by norm_num,by norm_num,by norm_num,?_⟩
  · norm_num
    <;> exact_mod_cast hl
  · norm_num [fits,zerosCost,primeCost,columnCost,bill,fee,sizeBound,penalty]

theorem cell3000 : Cell 2200 3000 (4690/100) (8008/1000) (881652/1000000) (556305/1000000) (279128/1000000) := by
  have hl : logHi 3000 ≤ 8008000 := by decide +kernel
  refine ⟨by decide,by decide,by norm_num,by norm_num,?_,by norm_num,by norm_num,by norm_num,?_⟩
  · norm_num
    <;> exact_mod_cast hl
  · norm_num [fits,zerosCost,primeCost,columnCost,bill,fee,sizeBound,penalty]

theorem cell3969 : Cell 3000 3969 (5477/100) (8288/1000) (984316/1000000) (652315/1000000) (362743/1000000) := by
  have hl : logHi 3969 ≤ 8288000 := by decide +kernel
  refine ⟨by decide,by decide,by norm_num,by norm_num,?_,by norm_num,by norm_num,by norm_num,?_⟩
  · norm_num
    <;> exact_mod_cast hl
  · norm_num [fits,zerosCost,primeCost,columnCost,bill,fee,sizeBound,penalty]

end CentralRamp.Wheel30

end

section

/-! On a cell of cube roots, the two principal costs and the three
difference moments are bounded at the respective worst endpoints. -/

open CentralRamp.Explicit CentralRamp.Explicit.MassCheck CentralRamp.Cascade

namespace CentralRamp.Wheel30

theorem Cell.finish {a u X : ℕ} {r l v₁ v₂ v₃ : ℝ} (c : Cell a u r l v₁ v₂ v₃)
    (he : Even X) (hg : good X) (s : Spectra X) (ha : (a:ℝ) ≤ root X)
    (hu : root X ≤ u) (h₁ : Vdiff (root X) 100 ≤ v₁) (h₂ : Vdiff (root X) 250 ≤ v₂)
    (h₃ : Vdiff (root X) 600 ≤ v₃) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  have hN := c.lower
  have hA : 1440 ≤ root X := (show (1440:ℝ) ≤ a by exact_mod_cast hN).trans ha
  have hU : (u:ℝ) ≤ 3969 := by exact_mod_cast c.upper
  have hB := hu.trans hU
  have hx : 1440^3 ≤ X := (root_cut X _).mp
    ((Nat.le_floor_iff (by linarith : 0 ≤ root X)).mpr (by norm_num; exact hA))
  have hx' : X ≤ 10000^3 := by
    have h' := pow_le_pow_left₀ (by linarith : 0 ≤ root X)
      (show root X ≤ 10000 by linarith) 3
    rw [root_cube] at h'
    exact_mod_cast h'
  have hu₁ : 1 ≤ u := by
    have h : (1:ℝ) ≤ u := by linarith only [hA,hu]
    exact_mod_cast h
  have hl : Real.log (root X) ≤ l := by
    have hb := (L_mono (by linarith) hu).trans ((log_bounds hu₁).2.trans c.ceil)
    unfold L at hb
    linarith only [hb]
  have info : ScaleInfo X a r l :=
    ⟨by omega,by exact_mod_cast (show 0 < a by omega),ha,c.pos,c.floor,hl⟩
  have hz := info.four_prime he s hA hB
  have hw := info.edges he hg hA hu hU c.first c.second c.last h₁ h₂ h₃
  have hd := density_fine he (by omega) hx'
  have hp := c.price
  unfold fits at hp
  have hn := Nat.cast_nonneg (α := ℝ) X
  linarith only [hz,hw,mul_le_mul_of_nonneg_left hd hn,mul_le_mul_of_nonneg_left hp hn]

end CentralRamp.Wheel30

end

section

/-! The analytic range is obtained from four transform inequalities.
The seven overlapping real cells are used only when 3 and 5 do not
divide X. Other values gain a factor in the principal coefficient. -/

open CentralRamp.Explicit CentralRamp.Cascade

namespace CentralRamp.Wheel30

theorem cells {X : ℕ} (he : Even X) (hg : good X) (s : Spectra X)
    (hl1440 : 1440 ≤ root X) (hu3969 : root X ≤ 3969) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  rcases le_total (root X) 1470 with hu1470 | hl1470
  · exact cell1470.finish he hg s (by norm_num; exact hl1440) (by norm_num; exact hu1470)
      (Vdiff_100_1470 (by linarith only [hl1440]) hu1470)
      (Vdiff_250_1470 (by linarith only [hl1440]) hu1470)
      (Vdiff_600_1470 (by linarith only [hl1440]) hu1470)
  rcases le_total (root X) 1530 with hu1530 | hl1530
  · exact cell1530.finish he hg s (by norm_num; exact hl1470) (by norm_num; exact hu1530)
      (Vdiff_100_1530 (by linarith only [hl1440]) hu1530)
      (Vdiff_250_1530 (by linarith only [hl1440]) hu1530)
      (Vdiff_600_1530 (by linarith only [hl1440]) hu1530)
  rcases le_total (root X) 1640 with hu1640 | hl1640
  · exact cell1640.finish he hg s (by norm_num; exact hl1530) (by norm_num; exact hu1640)
      (Vdiff_100_1640 (by linarith only [hl1440]) hu1640)
      (Vdiff_250_1640 (by linarith only [hl1440]) hu1640)
      (Vdiff_600_1640 (by linarith only [hl1440]) hu1640)
  rcases le_total (root X) 1830 with hu1830 | hl1830
  · exact cell1830.finish he hg s (by norm_num; exact hl1640) (by norm_num; exact hu1830)
      (Vdiff_100_1830 (by linarith only [hl1440]) hu1830)
      (Vdiff_250_1830 (by linarith only [hl1440]) hu1830)
      (Vdiff_600_1830 (by linarith only [hl1440]) hu1830)
  rcases le_total (root X) 2200 with hu2200 | hl2200
  · exact cell2200.finish he hg s (by norm_num; exact hl1830) (by norm_num; exact hu2200)
      (Vdiff_100_2200 (by linarith only [hl1440]) hu2200)
      (Vdiff_250_2200 (by linarith only [hl1440]) hu2200)
      (Vdiff_600_2200 (by linarith only [hl1440]) hu2200)
  rcases le_total (root X) 3000 with hu3000 | hl3000
  · exact cell3000.finish he hg s (by norm_num; exact hl2200) (by norm_num; exact hu3000)
      (Vdiff_100_3000 (by linarith only [hl1440]) hu3000)
      (Vdiff_250_3000 (by linarith only [hl1440]) hu3000)
      (Vdiff_600_3000 (by linarith only [hl1440]) hu3000)
  exact cell3969.finish he hg s (by norm_num; exact hl3000) (by norm_num; exact hu3969)
    (Vdiff_100_3969 (by linarith only [hl1440]) hu3969)
    (Vdiff_250_3969 (by linarith only [hl1440]) hu3969)
    (Vdiff_600_3969 (by linarith only [hl1440]) hu3969)

theorem compact_lower {X : ℕ} (he : Even X) (hl : 1440^3 ≤ X) (hu : X ≤ 63^6)
    (s : Spectra X) : (1/3:ℝ)*X ≤ total X (short X) := by
  by_cases h : good X
  · have h0 : 0 ≤ root X := by unfold root; positivity
    apply cells he h s
    · rw [← pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1440) h0 (by decide : 3 ≠ 0),
        root_cube]
      exact_mod_cast hl
    · rw [← pow_le_pow_iff_left₀ h0 (by norm_num : (0:ℝ) ≤ 3969) (by decide : 3 ≠ 0),
        root_cube]
      exact_mod_cast (show X ≤ 3969^3 by omega)
  · exact uniform_small_factor (by omega) hu he (by unfold good at h; omega) s

theorem compact_all {X : ℕ} (he : Even X) (hl : 1440^3 ≤ X) (s : Spectra X) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  rcases le_total X (63^6) with hu|h
  · exact compact_lower he hl hu s
  rcases le_total X (95^6) with hu|h'
  · exact uniform_high h hu he s
  exact floor_analytic h' he

end CentralRamp.Wheel30

end

section

/-! The common analytic conclusion. The two finite-sieve certificates
overlap this bound because the cube of 1440 is below three billion. -/

namespace CentralRamp.Explicit

theorem compact_spectra {X : ℕ} (hx : 0 < X) : Cascade.Spectra X := by
  have hx' : (0:ℝ) < X := Nat.cast_pos.mpr hx
  exact Cascade.of_windows hx (Spectrum.norm_compact_diff_pos hx') (Spectrum.norm_compact_last hx')

theorem floor_above_1440_cube {X : ℕ} (hl : 1440^3 ≤ X) (he : Even X) :
    (1/3:ℝ)*X ≤ total X (short X) :=
  Wheel30.compact_all he hl (compact_spectra (by omega))

end CentralRamp.Explicit

end
