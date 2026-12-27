import Conjectures.GaussianBeal.CubeLargePair.CrossBid

noncomputable section
namespace GaussCross
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape
open Neighbours SeventeenThreeHighMaster

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma negative {p : ℕ} [Fact p.Prime] {w u : PadicAlgCl p} {t : ℝ}
    (hw : hex.Root w) (hp : p = 3) (hu : JExact u t (t-2)) (ht : t ≤ -1) :
    ∃ s, Chart w u s (1/2) (-1/2) 0 := by
  let F := bare !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have h₀ : F.pivot (hex.row w u) = 1-u := by simp [F,Flag.pivot,bare,Flag.β,row_zero]
  have h₁ : F.cross (hex.row w u) = (w-1)+(w+2)*u := by
    norm_num [F,Flag.cross,bare,Flag.α,row_zero,row_one,vel,e]
    ring
  have hv : VExact p (F.pivot (hex.row w u)) t := by
    rw [h₀,show 1-u=-(u-1) by ring]
    exact (hu.val.sub_of_lt VExact.one.bound (by linarith)).neg
  have hi : JExact u⁻¹ (-t) (-1) := by
    have hx := (JExact.one.mono (by norm_num : (0:ℝ)-2 ≤ 0)).div_loss hu
    rw [one_div,zero_sub] at hx
    exact hx.mono (by linarith)
  have hden : JExact (u⁻¹ - 1) 0 (-1) := by
    rw [show u⁻¹ - 1 = -(1-u⁻¹) by ring]
    exact ((JExact.one.sub_of_lt hi.bound (by linarith)).mono (by norm_num)).neg
  obtain ⟨hr,hs⟩ := root_three hp hw
  have hc : JBound ((w-1)*u⁻¹+(w+2)) (1/2) (-1/2) :=
    ((hr.mul hi.bound).mono (by linarith) (le_min (by linarith) (by linarith))).add hs
  have hsl : JBound (F.slope (hex.row w u)) (1/2) (-1/2) := by
    rw [Flag.slope,h₀,h₁,show ((w-1)+(w+2)*u)/(1-u)=
          ((w-1)*u⁻¹+(w+2))/(u⁻¹-1) by
        symm
        rw [← mul_div_mul_left _ _ hu.val.ne,
          show u*(u⁻¹-1)=1-u by rw [mul_sub,mul_inv_cancel₀ hu.val.ne,mul_one],
          show u*((w-1)*u⁻¹+(w+2))=(w-1)+(w+2)*u by field_simp [hu.val.ne] <;> ring]]
    exact (hc.div hden).mono (by norm_num) (le_min (by norm_num) (by norm_num))
  have hx := (hsl.val.mono (by norm_num : (0:ℝ) ≤ 1/2)).mul hv.bound
  rw [Flag.slope,div_mul_cancel₀ _ hv.ne,zero_add] at hx
  exact ⟨_,F,rfl,hv.ne,hsl,by rw [corr_eq hu.val hv hx,min_eq_right (by linarith),sub_self,zero_mul]⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma cross_away {p : Nat.Primes} {w z : PadicAlgCl p.val} {m : ℝ}
    (hw : hex.Root w) (hp : p.val = 3) (hz : JExact (z^3) m (m-1)) (hg : 3 ≤ |m|) :
    Net (Bid p) w z (-9/110) := by
  have h₁ := hz.of_pow (hex.val_n p.val)
  rw [sub_sub] at h₁
  change JExact z (m/3) (m/3 - (1 + hex.wild p.val)) at h₁
  rw [show hex.wild p.val = 1 by norm_num [wild,n,hp],show (1:ℝ)+1=2 by norm_num] at h₁
  have hch : ∃ s, Chart w z s (1/2) (-1/2) 0 := by
    rcases le_total 0 m with h|h
    · rw [abs_of_nonneg h] at hg
      exact chart_shear hw hp (t:=m/3) (h₁.mono (by linarith)) (by linarith) le_rfl
        (VExact.one.sub_of_lt h₁.val.bound (by linarith))
    · rw [abs_of_nonpos h] at hg
      exact negative hw hp h₁ (by linarith)
  obtain ⟨s,wit⟩ := hch
  exact wit.net (by norm_num) (by norm_num) (bid_three hp s le_rfl) (by norm_num [three])

end GaussCross
