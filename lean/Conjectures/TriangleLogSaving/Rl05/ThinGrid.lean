import Conjectures.TriangleLogSaving.Rl05.Sound

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory
open PrimeRows (X)
open scoped Classical ComplexConjugate
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j : ℤ} {x : X K}
  {c L : ℝ} {z : ℂ}

def mesh (L : ℝ) := range (⌈2*L⌉₊+1)
def meshAt (j L : ℝ) (n : ℕ) := j-1+(n:ℝ)/L

private lemma mesh_size (hL : 0 ≤ L) : ((mesh L).card:ℝ) ≤ 2*L+2 := by
  rw [mesh,card_range,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.ceil_lt_add_one (mul_nonneg zero_le_two hL)]

lemma mesh_count (b : Base) :
    ((mesh (b.w 2900000)).card:ℝ) ≤ b.w 2900002 :=
  (mesh_size (b.nn 2900000)).trans (b.add_le (b.mul_le b.w2 le_rfl (b.nn 2900000) (k := 2900001) (by decide))
      b.w2 (by decide) (by decide))

lemma mesh_close (j : ℝ) (hL : 2 ≤ L) (hz : z ∈ tile j 1) (hb : z ∈ band L) :
    ∃ n ∈ mesh L, |meshAt j L n-j| ≤ 21/10 ∧
      ‖z-(meshAt j L n:ℂ)‖ ≤ 3/L := by
  let u := z.re-j+1
  have hu : 0 ≤ u ∧ u ≤ 2 := by
    dsimp [u];constructor <;> linarith [abs_le.mp hz.1]
  have hp := zero_lt_two.trans_le hL
  let n := ⌊u*L⌋₊
  have hn : (n:ℝ) ≤ u*L := Nat.floor_le (mul_nonneg hu.1 hp.le)
  have hn' : u*L < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hn2 : (n:ℝ) ≤ 2*L := hn.trans (mul_le_mul_of_nonneg_right hu.2 hp.le)
  refine ⟨n,mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp
    (hn2.trans (Nat.le_ceil _)))),?_,?_⟩
  · have ha := (div_le_iff₀ hp).mpr hn2
    have hb : 0 ≤ (n:ℝ)/L := div_nonneg (Nat.cast_nonneg _) hp.le
    unfold meshAt
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ha : |z.re-meshAt j L n| ≤ 1/L := by
    rw [show z.re-meshAt j L n = (u*L-n)/L by
      unfold meshAt u;field_simp;ring,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hp.le
  have hi : |z.im| ≤ 2/L := by
    change |L*z.im| ≤ 2 at hb
    rw [abs_mul,abs_of_pos hp,mul_comm] at hb
    exact (le_div_iff₀ hp).mpr hb
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  exact (add_le_add ha hi).trans_eq (by ring)

lemma mesh_distance (h : Rich b) (j : ℤ) (hz : z ∈ tile j 1)
    (hb : z ∈ band (b.w 2900000)) :
    ∃ n ∈ mesh (b.w 2900000), |meshAt j (b.w 2900000) n-j| ≤ 21/10 ∧
      ‖z-(meshAt j (b.w 2900000) n:ℂ)‖ ≤ b.w (-2899999) := by
  have hl := b.w2.trans (b.le (by decide : (1:ℤ) ≤ 2900000))
  obtain ⟨n,hn,hc,hd⟩ := mesh_close _ hl hz hb
  refine ⟨n,hn,hc,hd.trans ?_⟩
  exact (div_le_div_of_nonneg_right (h.num (by norm_num : (3:ℝ) ≤ 10^80)) (b.nn _)).trans_eq
    (b.div _ _)

lemma mesh_half (b : Base) : b.w (-2899999) ≤ 1/2 := by
  rw [one_div]
  exact (b.le (by decide : (-2899999:ℤ) ≤ -1)).trans
    ((b.inv 1).symm.trans_le ((inv_le_inv₀ (b.p _) zero_lt_two).mpr b.w2))

lemma dome_pair {f : ℂ → ℂ} {M d : ℝ} (hd : d ≤ 1/2) (hf : Dome c 1 M f)
    (hx : ‖z-c‖ ≤ d) (hz : f z = 0) (hy : f (conj z) = 0)
    (hi : z.im ≠ 0) : ‖f c‖ ≤ d*d*(4*(4*M)) := by
  have hh : ‖conj z-(c:ℂ)‖ ≤ d := by
    simpa only [map_sub,Complex.conj_ofReal,Complex.norm_conj] using
      (Complex.norm_conj (z-(c:ℂ))).trans_le hx
  have hne : conj z-z ≠ 0 := sub_ne_zero.mpr (fun h => hi (Complex.conj_eq_iff_im.mp h))
  have h₁ : dslope f z (conj z) = 0 :=
    (mul_eq_zero.mp ((drop_zero hz (conj z)).trans hy)).resolve_left hne
  have he := ((hf.unit_drop (hx.trans hd)).unit_drop (hh.trans hd)).bound c (by simp)
  rw [← drop_zero hz c,← drop_zero h₁ c,← mul_assoc,norm_mul,norm_mul,norm_sub_rev,
    norm_sub_rev (c:ℂ)]
  have h0 := (norm_nonneg _).trans hx
  exact mul_le_mul (mul_le_mul hx hh (norm_nonneg _) h0) he (norm_nonneg _) (mul_nonneg h0 h0)

lemma grid_small (h : Many.Bench S b j)
    (hr : ∀ w ∈ Metric.closedBall (j:ℂ) (7/2), ‖tuned S j x w‖ ≤ b.w 10000)
    (hc : |c-j| ≤ 21/10) (hz : z ∈ tile j 1) (hd : ‖z-c‖ ≤ b.w (-2899999))
    (he : S.bright x z = 0) (hi : z.im ≠ 0) :
    ‖tuned S j x c‖ ≤ b.w (-5789900) := by
  have hf : Dome c 1 (b.w 10000) (tuned S j x) := by
    refine ⟨zero_lt_one,fun w hw => tune_an h x (chart_tile hc ?_),fun w hw =>
      hr w (inside_chart hc hw)⟩
    rwa [Metric.mem_closedBall,dist_eq_norm] at hw
  have hx : tuned S j x z = 0 := by
    rw [tuned,← S.cancel,← S.scale_up,he,mul_zero]
  have hy : tuned S j x (conj z) = 0 := by
    have hz' : z ∈ tile j 4 := ⟨hz.1.trans (by norm_num),hz.2.trans (by norm_num)⟩
    rw [tune_conj h x hz',hx,map_zero]
  apply (dome_pair (mesh_half b) hf hd hx hy hi).trans
  rw [b.prod]
  have hw : (4:ℝ) ≤ b.w 1 := h.fund.num (by norm_num)
  exact b.mul_le le_rfl (b.mul_le hw (b.mul_le hw le_rfl (b.nn 10000)
    (k := 10001) (by decide)) (mul_nonneg (by norm_num) (b.nn 10000))
    (k := 10002) (by decide)) (by have := b.nn 10000;positivity) (by decide)

end Twist.RL
end
