import Conjectures.TriangleLogSaving.Rl05.Angular
import Conjectures.TriangleLogSaving.Rl05.RealSign
import Conjectures.TriangleLogSaving.Rl05.Outside

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

structure Panel (K : ℕ) where
  b : Base
  D : Device
  big : Sized D b K
  S : Many.Spec K
  U : Many.Spec K
  n : ℕ
  coupled : Coupled S.g U.g n
  T : ℝ
  low : 5*Real.log K ≤ T
  left : Many.Hall S b T 2
  right : Many.Hall U b T 2
  center : S.c = U.c
  driveS : S.d = drive D b
  driveU : U.d = drive D b
  R : Ruler b
  good : Good R
  goods : Ruler.Stocks b

namespace Panel
variable {K : ℕ} (V : Panel K) (x : X K) {j a : ℤ}

def amp (j : ℝ) := profile K V.S.d (coord x 2) V.S.c j
def change (j : ℤ) :=
  avgRow (V.U.rehold x) V.T V.R.L j - avgRow (V.S.rehold x) V.T V.R.L j
def diff (j : ℤ) :=
  shape (energy (V.S.rehold x) V.b j) 1 - shape (energy (V.U.rehold x) V.b j) 1
def lead (j : ℤ) := bell (j/V.T)^2 * (RL.rate V.R * V.diff x j)
def cost (j : ℤ) := V.change x j - V.lead x j

lemma rich : Rich V.b := V.big.toRich
lemma log : Real.log K = V.b.w 2400000 := V.left.armed.log
lemma pointS (j : ℝ) : Pointwise (V.S.rehold x) V.b j :=
  re_pointwise (Or.inl V.coupled.two) V.big (Or.inl V.driveS) V.left x j
lemma pointU (j : ℝ) : Pointwise (V.U.rehold x) V.b j :=
  re_pointwise (Or.inr V.coupled.three) V.big (Or.inl V.driveU) V.right x j

lemma ampS (j : ℝ) : (V.S.rehold x).amp j = V.amp x j := re_two V.coupled.two x j
lemma ampU (j : ℝ) : V.amp x j / 8 ≤ (V.U.rehold x).amp j := by
  unfold amp
  rw [V.center,V.driveS,← V.driveU]
  exact re_floor (Or.inr V.coupled.three) (clean_three (Or.inl V.driveU)) x j

lemma rate_nonneg : 0 ≤ RL.rate V.R := (V.b.nn _).trans (V.good.rate_lower V.goods)
lemma rate_upper : RL.rate V.R ≤ V.b.w (-119997) := V.good.rate_upper

def levels := Icc (1:ℤ) 600018
lemma levels_mem : a ∈ levels ↔ 1 ≤ a ∧ a ≤ 600018 := mem_Icc
lemma count : (levels.card:ℝ) ≤ V.b.w 1 := by
  rw [levels,Int.card_Icc]
  exact V.rich.num (by norm_num)

def options (j : ℤ) := levels.filter fun a => V.b.w (-2*a) ≤ V.amp x j
lemma ready (j : ℤ) : (V.options x j).Nonempty := by
  refine ⟨600018,mem_filter.mpr ⟨levels_mem.mpr ⟨by decide,le_rfl⟩,?_⟩⟩
  exact (V.b.le (by decide)).trans (drive_floor V.big (Or.inl V.driveS) _ _ _)

def rank (j : ℤ) := (V.options x j).min' (V.ready x j)
lemma mem (j : ℤ) : V.rank x j ∈ V.options x j := min'_mem _ (V.ready x j)
lemma level (j : ℤ) : V.rank x j ∈ levels := (mem_filter.mp (V.mem x j)).1
lemma lower (j : ℤ) : V.b.w (-2*V.rank x j) ≤ V.amp x j := (mem_filter.mp (V.mem x j)).2
lemma upper (j : ℤ) : V.amp x j ≤ V.b.w (3-2*V.rank x j) := by
  obtain ⟨hlo,hhi⟩ := levels_mem.mp (V.level x j)
  by_cases he : V.rank x j = 1
  · rw [he]
    exact (u_small ..).trans (V.rich.num (by norm_num))
  by_contra hn
  have hh : V.rank x j - 1 ∈ V.options x j :=
    mem_filter.mpr ⟨levels_mem.mpr (by omega),(V.b.le (by omega)).trans (le_of_not_ge hn)⟩
  have ht : V.rank x j ≤ V.rank x j-1 := (V.options x j).min'_le _ hh
  omega

lemma floorS (j : ℤ) : V.b.w (-(2*V.rank x j+1)) ≤ (V.S.rehold x).amp j :=
  (V.b.le (by omega)).trans ((V.lower x j).trans_eq (V.ampS x _).symm)
lemma floorU (j : ℤ) : V.b.w (-(2*V.rank x j+1)) ≤ (V.U.rehold x).amp j := by
  refine le_trans ?_ (V.ampU x j)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8)]
  exact (V.b.mul_le le_rfl (V.rich.num (by norm_num)) (by norm_num) (by omega)).trans (V.lower x j)

def bin (a : ℤ) := (indices V.T).filter fun j => V.rank x j = a
lemma bin_card (ha : a ∈ levels) : ((V.bin x a).card:ℝ) ≤ V.b.w (2400004-a) := by
  let r := V.b.w (2-a)
  let d := lifted x V.S.d
  have hr : 0 < r := V.b.p _
  have hk := V.S.g.logpos
  have hv : 1 ≤ r*Real.log K := by
    unfold r
    rw [V.log,V.b.prod]
    exact V.b.ge (by have := (levels_mem.mp ha).2; omega)
  have hp (j) (hj : j ∈ V.bin x a) :
      Many.rare K d r (clock (Real.log K) V.S.c 0 j * Real.log 2) := by
    rw [Many.rare,u_as,clock,add_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hr.le)
    unfold r
    rw [V.b.prod]
    exact V.b.mul_le (V.rich.num (by norm_num)) (V.upper x j) (norm_nonneg _)
      (by have := (mem_filter.mp hj).2; omega)
  have he := box_count (s := V.bin x a) (P := Many.rare K d r) (c := V.S.c) (t := 0) hk hr
    log2_lo (by linarith [log2_hi]) (fun _ _ _ hx hy hz => rare_triple hx hy hz hr)
    (fun _ hj => V.left.size (mem_filter.mp hj).1) hp
  have ht : ((V.bin x a).card:ℝ) ≤ 10^18*(r*Real.log K) := by linarith only [he,hv]
  unfold r at ht
  rw [V.log,V.b.prod] at ht
  exact ht.trans (V.b.mul_le (V.rich.num (by norm_num)) le_rfl (V.b.nn _) (by omega))

lemma aggregate (f : ℤ → ℝ) :
    ∑ a ∈ levels, ∑ j ∈ V.bin x a, f j = ∑ j ∈ indices V.T, f j :=
  sum_fiberwise_of_maps_to (g := V.rank x) (fun j _ => V.level x j) f

end Panel
end Twist.RL
end
