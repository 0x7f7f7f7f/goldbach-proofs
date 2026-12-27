import Conjectures.Goldbach.JointshiftUniformThirteen.Pool
import Conjectures.Goldbach.JointshiftUniformThirteen.Volume
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Weights

/-!
Rescale the prime volume before estimating the two signs of each sieve weight.

Adapted under Apache-2.0 from vege114514 and Goldbach-Proofs contributors,
SynthTwf5over8CompressedWindowParityReduction, ea9979e591f37e44d600f4aecd85e29d1fb0379c.
This includes estimates based on @gfhdhytghd, PortWangSieveSbbSameBandPairLowerPremise
(b2a343c18a578b18e8350e71caf5dbe8dd171e4b), WeakChenLi2026S2SieveLower
(64cc7901a8629e7d3865e45143b165b6924d9e6c) and logtrusoul's work on
RoughSemiprimeJointTenth (535756d182695a46dcc52db63def774131db933d).
-/

open Compressed (Leaf oneLine line line_eq)
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (cost tagWeight liftSeed Bounded Length block_half block_cost mass)
open WangS1 (bin)
open WuChen.Mesh
open scoped Classical
noncomputable section
namespace J13.WindowSieve
variable (v : Band)
open BB.WinBlocks (Site)
open Wang2.Pack (Weight save)
open BB.WinCount (Price)
open J13.WinCount (pool revenue volume)
variable {k n L : ℕ} {d z η ε : ℝ} {xs : List ℕ}

def ratio (L : ℕ) := (L:ℝ) / volume v L

lemma volume_nn (L : ℕ) : 0 ≤ volume v L :=
  sum_nonneg fun p _ => Real.log_natCast_nonneg p

lemma ratio_nn (L : ℕ) : 0 ≤ ratio v L := div_nonneg (Nat.cast_nonneg _) (volume_nn v L)

theorem ratio_bounds (u : Band) :
    ∀ᶠ L : ℕ in atTop, 0 < ratio u L ∧ ratio u L ≤ 1.0001/(u.B-u.A) ∧
      ratio u L * volume u L = L := by
  have hw := u.len_pos
  have hv : 0.99999*(u.B-u.A) < u.B-u.A := by linarith only [hw]
  filter_upwards [WinCount.volume_lower u hv,eventually_gt_atTop 0] with L hh hl
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  have h : 0 < volume u L := lt_of_lt_of_le (by positivity) hh
  unfold ratio
  refine ⟨by positivity,?_,div_mul_cancel₀ _ h.ne'⟩
  rw [div_le_div_iff₀ h hw]
  linarith only [hh, mul_nonneg hw.le hp.le]

theorem ratio_limit (v : Band) : ∀ᶠ L : ℕ in atTop, ratio v L ≤ 2000000 := by
  filter_upwards [ratio_bounds v] with L h
  exact h.2.1.trans ((div_le_iff₀ v.len_pos).mpr (by linarith only [v.wide]))

lemma block_saving (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → 2000000 * save (2^k) 2 ≤ ε * base L := by
  have he : 0 < ε * 3 / 2000000 := by positivity
  filter_upwards [Compressed.small_saving he] with k hk L h
  linarith only [hk L h]

def delta (k L : ℕ) (w : Weight) : ℝ :=
  ratio v L * revenue v L w - (L:ℝ) * Price k w

lemma delta_linear (k L : ℕ) (x y z : Weight) :
    delta v k L (x+(y-z)) = delta v k L x + (delta v k L y - delta v k L z) := by
  simp only [delta,revenue,divisorSum,Price,oddTotientMass,add_apply,sub_apply,add_div,sub_div,
    mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  ring

theorem Leaf.progression (a : Leaf n xs d z) (hη : 0 < η) (hz : η ≤ z)
    (t : Bool) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ w, Seed η L w →
      |delta v k L (oneLine n L xs η z d t w)| ≤ ε * base L := by
  obtain ⟨J,hJ⟩ := a.ready hη hz t
  filter_upwards [hJ, WinCount.theta_split v Compressed.zerosOnLine J 2,
    BB.WinBlocks.dyadic.eventually r6_large, eventually_on_block ((ratio_bounds v).and (ratio_limit v)), block_saving hε]
    with k hf hs hh hr he L h w hw
  let D := ⌊(L:ℝ)^d⌋₊
  let P := band η z L
  let x := line true k n L D xs P t w
  let y := line false k n L D xs P t w
  obtain ⟨hx,hy,hy₁,hy₂,hy₃⟩ := hf L h w hw
  have hb := hs L h x y hx hy hy₁ hy₂
  have hu : Wang2.Pack.Unit L (x+y) := by
    intro m hm
    by_cases h' : x m = 0
    · exact hy m (fun h'' => hm (by rw [add_apply,h',h'',add_zero]))
    exact hx.unit m h'
  have hc : Wang2.Pack.Capped (2^k) 0.625 (x+y) := by
    intro m hm
    by_cases h' : x m = 0
    · exact hy₃ m (fun h'' => hm (by rw [add_apply,h',h'',add_zero]))
    exact hx.level m h'
  have : R6Large (2^k) := hh
  rw [WinCount.pool_price v h hu hc] at hb
  obtain ⟨⟨_,_,hv⟩,hr'⟩ := hr L h.low
  have eq : delta v k L (oneLine n L xs η z d t w) =
      ratio v L * (revenue v L (x+y) - volume v L * Price k (x+y)) := by
    rw [delta,oneLine,line_eq,mul_sub,← mul_assoc (ratio v L) (volume v L),hv]
  rw [eq,abs_mul,abs_of_nonneg (ratio_nn v L)]
  exact (mul_le_mul hr' hb (abs_nonneg _) (by norm_num)).trans (he L h)

theorem Leaf.lower_progression (a : Leaf n xs d z) (hη : 0 < η) (hz : η ≤ z)
    (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ x y, Seed η L x → Seed η L y →
      -delta v k L (leafLower n L xs η z d x y) ≤ ε * base L := by
  have hp : 0 < ε/3 := by positivity
  filter_upwards [Leaf.progression v a hη hz false hp,Leaf.progression v a hη hz true hp]
    with k hl hu L h x y hx hy
  rw [leafLower,presievedLower,sub_mul,mul_add,mul_sub,delta_linear]
  have h₁ := (abs_le.mp (hl L h y hy)).1
  have h₂ := (abs_le.mp (hu L h x hx)).1
  have h₃ := (abs_le.mp (hu L h y hy)).2
  unfold oneLine at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

end J13.WindowSieve
