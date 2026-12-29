import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.HighCorners

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open scoped Classical
noncomputable section

def xAxis : ℝ →+ V where
  toFun x := pt x 0
  map_zero' := by apply pt_ext <;> simp
  map_add' := by intros; apply pt_ext <;> simp

def yAxis : ℝ →+ V where
  toFun y := pt 0 y
  map_zero' := by apply pt_ext <;> simp
  map_add' := by intros; apply pt_ext <;> simp

structure Sight (W : Width) where
  w : V →+ ℝ
  horizontal : 0 ≤ w (pt 1 0)
  vertical : w (pt 0 1) = 0
  sign : w (pt 0 W.a) = 1 ∨ (w (pt 0 W.a) = -1 ∧ 0 < w (pt 1 0))

theorem Board.sight {I : Type} [Fintype I] {D : Board I} {T : Set V}
    (ht : localSet T) (he : exactCover T D.box) (hg : fullGrid T) :
    ∃ E : Sight D.w, periods T ≤ E.w.ker := by
  obtain ⟨w,hw,hy,ha⟩ := Board.weight_exists ht he hg
  rcases le_or_gt 0 (w (pt 1 0)) with h|h
  · exact ⟨⟨w,h,hy,.inl ha⟩,hw⟩
  refine ⟨⟨-w,neg_nonneg.mpr h.le,by simp [hy],.inr ⟨by simp [ha],neg_pos.mpr h⟩⟩,?_⟩
  intro v hv
  have e : w v = 0 := hw hv
  exact show -w v = 0 by simp [e]

namespace Sight

variable {W : Width} (E : Sight W)

def X : ℝ →+ ℝ := E.w.comp xAxis
def Y : ℝ →+ ℝ := E.w.comp yAxis
def roof := max (E.X (66150+W.a)) (E.X (66150+1))
def cap := max 0 (E.Y W.a)
def level := E.roof + E.cap

lemma split_pt (x y : ℝ) : E.w (pt x y) = E.X x + E.Y y := by
  have he : pt x y = xAxis x + yAxis y := by
    change pt x y = pt x 0 + pt 0 y
    apply pt_ext <;> simp
  rw [he,map_add]
  rfl

lemma X_pos : 0 ≤ E.X 1 := E.horizontal
lemma Y_zero : E.Y 1 = 0 := E.vertical
lemma Y_sign : E.Y W.a = 1 ∨ (E.Y W.a = -1 ∧ 0 < E.X 1) := E.sign

lemma X_nat (k : ℕ) : E.X k = k * E.X 1 := by
  simpa only [mul_one] using map_natural_mul E.X k 1

lemma Y_nat (k : ℕ) : E.Y k = 0 := by
  simpa only [mul_one, E.Y_zero,mul_zero] using map_natural_mul E.Y k 1

lemma Y_slope : 44100 * E.Y W.slope = E.Y W.a := by
  have h := map_natural_mul E.Y 44100 W.slope
  norm_num only [Nat.cast_ofNat] at h
  rw [show (44100:ℝ)*W.slope = W.a by unfold Width.slope;ring] at h
  exact h.symm

lemma X_big : E.X 66150 = 66150 * E.X 1 := by simpa using E.X_nat 66150

lemma levels {n j c : ℕ} (hn : n < 66150) (hj : j < 44100) {y : ℝ}
    (hy : y = j * W.slope + c)
    {b : ℝ} (hb : E.X b ≤ max (E.X W.a) (E.X 1)) :
    E.w (pt (n + b) y) < E.level := by
  have hn' : (n : ℝ) < 66150 := by exact_mod_cast hn
  have hj' : (j : ℝ) < 44100 := by exact_mod_cast hj
  have hx := E.X_pos
  have hu : E.X b + 66150 * E.X 1 ≤ E.roof := by
    unfold roof
    rw [map_add,map_add,E.X_big,← add_max]
    linarith
  have h₁ := E.Y_slope
  rw [split_pt, map_add, E.X_nat, hy, map_add,map_natural_mul,E.Y_nat,add_zero,level]
  rcases E.Y_sign with h|⟨h,hh⟩
  · have hv : 0 < E.Y W.slope := by linarith
    have hm := mul_lt_mul_of_pos_right hj' hv
    have hk := mul_le_mul_of_nonneg_right hn'.le hx
    unfold cap
    linarith [le_max_right 0 (E.Y W.a)]
  have hv : E.Y W.slope ≤ 0 := by linarith
  have hm := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) hv
  have hk := mul_lt_mul_of_pos_right hn' hh
  unfold cap
  linarith [le_max_left (0:ℝ) (E.Y W.a)]

lemma top_levels {n j c : ℕ} (hn : n < 66150) (hj : j < 44100) {y : ℝ}
    (hy : y = j * W.slope + c)
    {b : ℝ} (hb : E.X b ≤ max (E.X W.a) (E.X 1)) :
    E.w (pt (n + b) (y+1)) < E.level := by
  rw [split_pt,map_add E.Y,E.Y_zero,add_zero,← E.split_pt]
  exact E.levels hn hj hy hb

lemma below_one {n : ℕ} (hn : n < 66150) {y : ℝ}
    (hy : ∃ j c : ℕ, j < 44100 ∧ y = j * W.slope + c)
    (b d : ℝ) (hz : (n:ℝ) + b < n + d)
    (hb : E.X b ≤ max (E.X W.a) (E.X 1)) (hd : E.X d ≤ max (E.X W.a) (E.X 1)) :
    below E.w E.level ⟨n+b,n+d,y,y+1,hz,by linarith⟩ := by
  obtain ⟨j,c,hj,hc⟩ := hy
  rintro ⟨s,t⟩
  cases s <;> cases t
  · exact E.top_levels hn hj hc hd
  · exact E.levels hn hj hc hd
  · exact E.top_levels hn hj hc hb
  exact E.levels hn hj hc hb

end Sight
end
end TilingPlane
