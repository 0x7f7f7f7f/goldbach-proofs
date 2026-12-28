import Conjectures.TriangleLogSaving.Rl05.Panel

noncomputable section
namespace Twist.RL.Panel
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} (V : Panel K) (x : X K) {a j : ℤ}

lemma scaled_tail {b : Base} {m u : ℝ}
    (hu : b.w (1200000-2*a) ≤ u) (hm : 0 < m) (hc : m ≤ b.w 2) :
    |shape m u - 4/45| ≤ b.w (4*a-2399998) := by
  have he := (shape_cost ((b.nn _).trans hu) hm).trans hc
  apply le_of_mul_le_mul_right _ (pow_pos (b.p (1200000-2*a)) 2)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b.nn _) hu 2)
    (abs_nonneg _)).trans (he.trans ?_)
  rw [b.pow,b.prod]
  apply b.le
  omega

lemma height_rank (j : ℤ) : V.b.w (1200000-2*V.rank x j) ≤
    RL.height V.D V.b K (offset V.D (coord x 2) (V.S.arg j)) := by
  have hn := V.lower x j
  rw [amp,profile,V.driveS,top_eq] at hn
  have hf := mul_le_mul_of_nonneg_left hn (V.b.nn 1200000)
  rw [V.b.prod] at hf
  exact (V.b.le (by omega)).trans hf

lemma diff_upper (j : ℤ) : |V.diff x j| ≤ V.b.w (4*V.rank x j-2399997) := by
  have hs := regular_two V.big V.coupled V.left.armed.toReady V.right.armed.toReady
  have hu := regular_three V.big V.coupled V.left.armed.toReady V.right.armed.toReady
    (V.S.arg j * Real.log 3) (coord x 3)
  let t := offset V.D (coord x 2) (V.S.arg j)
  have h1 := scaled_tail (V.height_rank x j) (hs.pos t) (hs.hi t)
  have h2 := scaled_tail (V.height_rank x j) (hu.pos t) (hu.hi t)
  rw [diff,contrast_eq V.big V.coupled V.left.armed.toReady V.right.armed.toReady V.center
    V.driveS V.driveU,contrast,actual,actual]
  exact (abs_sub ..).trans (V.b.add_le h1 h2 (by omega) (by omega))

lemma lead_upper (j : ℤ) : |V.lead x j| ≤ V.b.w (outCost (2*V.rank x j+1)) := by
  rw [lead,abs_mul,abs_mul,abs_of_nonneg V.rate_nonneg,abs_pow]
  rw [abs_of_nonneg (bell_nonneg _)]
  have hb := pow_le_one₀ (bell_nonneg ((j:ℝ)/V.T)) (bell_le _) (n := 2)
  refine (mul_le_of_le_one_left (mul_nonneg V.rate_nonneg (abs_nonneg _)) hb).trans ?_
  exact V.b.mul_le V.rate_upper (V.diff_upper x j) (abs_nonneg _)
    (by unfold outCost toll;omega)

lemma change_upper (hj : j ∈ indices V.T) (he : V.rank x j ≤ 555000) :
    |V.change x j| ≤ V.b.w (outCost (2*V.rank x j+1)) := by
  have ha := (levels_mem.mp (V.level x j)).1
  exact outer_row (V.right.rehold x) (V.left.rehold x) (V.pointU x) (V.pointS x) hj V.R
    ⟨(V.right.rehold x).bench hj,by omega,by omega,V.floorU x j⟩
    ⟨(V.left.rehold x).bench hj,by omega,by omega,V.floorS x j⟩

lemma cost_far (ha : a ∈ levels) (he : a ≤ 555000) :
    ‖∑ j ∈ V.bin x a, V.cost x j‖ ≤ V.b.w 1671004 := by
  refine V.b.sum_norm (V.bin_card x ha) (j := outCost (2*a+1)+1) ?_ ?_
  · intro j hj
    obtain ⟨hi,hr⟩ := mem_filter.mp hj
    rw [cost,Real.norm_eq_abs,← hr]
    exact (abs_sub ..).trans (V.b.add_le (V.change_upper x hi (by omega)) (V.lead_upper x j)
      le_rfl le_rfl)
  have := (levels_mem.mp ha).1
  unfold outCost toll
  omega

lemma plain_floor {S : Many.Spec K} {b : Base} (hb : Rich b)
    (hq : S.g.Q=2 ∨ S.g.Q=3) (hd : S.d = 0) (x : X K) (j : ℝ) :
    b.w (-1) ≤ (S.rehold x).amp j := by
  refine le_trans ?_ (re_floor hq (by rw [hd]; exact fun _ => rfl) x j)
  rw [profile,hd]
  refine le_trans ?_ (div_le_div_of_nonneg_right (base_plain ..) (by norm_num : (0:ℝ) ≤ 8))
  rw [← b.inv 1]
  exact (inv_le_inv₀ (b.p _) (by norm_num : (0:ℝ) < 64)).mpr (hb.num (by norm_num)) |>.trans
    (by norm_num)

lemma plain_sum {D : Device} {S U : Many.Spec K} {b : Base} {T : ℝ}
    (hd : Sized D b K) (h : Many.Hall S b T 2) (u : Many.Hall U b T 2)
    (hs : S.g.Q = 2) (hu : U.g.Q = 3) (he : S.d = 0) (hf : U.d = 0)
    (R : Ruler b) (x : X K) :
    |(∑ j ∈ indices T, avgRow (U.rehold x) T R.L j) -
      (∑ j ∈ indices T, avgRow (S.rehold x) T R.L j)| ≤ b.w 1660022 := by
  rw [← sum_sub_distrib,← Real.norm_eq_abs]
  refine b.sum_norm h.count (j := outCost 1) ?_ (by unfold outCost toll; omega)
  intro j hj
  rw [Real.norm_eq_abs]
  exact outer_row (u.rehold x) (h.rehold x)
    (re_pointwise (Or.inr hu) hd (Or.inr hf) u x)
    (re_pointwise (Or.inl hs) hd (Or.inr he) h x) hj R
    ⟨(u.rehold x).bench hj,by decide,by decide,plain_floor hd.toRich (Or.inr hu) hf x j⟩
    ⟨(h.rehold x).bench hj,by decide,by decide,plain_floor hd.toRich (Or.inl hs) he x j⟩

end Twist.RL.Panel
end
