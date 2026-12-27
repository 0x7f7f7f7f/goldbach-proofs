import Conjectures.Goldbach.RoughShiftExceptionalSet.Part003
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part033
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part006

/-! 单独估算每个模数的欧拉函数会多付一个对数。
对补除数先按整除关系反转求和，可以用平方倒数的和控制平均值。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

def divisorWeight (D q : ℕ) :=
  ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ q), (1:ℝ)/d

theorem reciprocal_bound (D : ℕ) :
    (∑ d ∈ Icc 1 D, (1:ℝ)/(d:ℝ)^2) ≤ 2 - 2 / ((D:ℝ)+1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have he : Icc 1 (D+1) = insert (D+1) (Icc 1 D) := by
      ext n
      simp
      omega
    rw [he,sum_insert (by simp)]
    apply (add_le_add_right ih _).trans
    push_cast
    field_simp
    nlinarith only [Nat.cast_nonneg (α := ℝ) D]

theorem multiples_card {d : ℕ} (hd : 0 < d) (D : ℕ) :
    ((Icc 1 D).filter fun q => d ∣ q).card ≤ D/d := by
  have h : ((Icc 1 D).filter fun q => d ∣ q).card ≤ (Icc 1 (D/d)).card := by
    apply card_le_card_of_injOn (fun q => q/d)
    · intro q hq
      obtain ⟨hq,hdiv⟩ := mem_filter.mp hq
      obtain ⟨hp,hD⟩ := mem_Icc.mp hq
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hdiv) hd,Nat.div_le_div_right hD⟩
    · intro u hu v hv he
      exact (Nat.mul_div_cancel' (mem_filter.mp hu).2).symm.trans
        ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hv).2))
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h

theorem divisor_mean (D : ℕ) : ∑ q ∈ Icc 1 D, divisorWeight D q ≤ 2*D := by
  unfold divisorWeight
  simp only [sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (D:ℝ)*(1/(d:ℝ)^2) := by
      apply sum_le_sum
      intro d hd
      have hp : 0 < d := (mem_Icc.mp hd).1
      have hp' : 0 < (d:ℝ) := Nat.cast_pos.mpr hp
      have h : ((D/d:ℕ):ℝ) ≤ (D:ℝ)/d := (le_div_iff₀ hp').mpr
        (by exact_mod_cast Nat.div_mul_le_self D d)
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (multiples_card hp D)).trans h) (by positivity)).trans_eq
      ring
    _ ≤ _ := by
      rw [← mul_sum,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left ((reciprocal_bound D).trans
        (sub_le_self _ (by positivity))) (Nat.cast_nonneg _)

theorem complement_sum {D : ℕ} {S : Finset ℕ} (hs : S ∈ rIndex D) :
    ∑ T ∈ S.powerset, |rWeight S T| ≤
      ((den S:ℝ)/(den S).totient) * divisorWeight D (den S) := by
  let f := fun T => den (S \ T)
  obtain ⟨hp,hq⟩ := rIndex_iff.mp hs
  have hi : Set.InjOn f ↑S.powerset := by
    intro T ht U hu he
    have ht' : T ⊆ S := mem_powerset.mp ht
    have hu' : U ⊆ S := mem_powerset.mp hu
    have h : S \ T = S \ U := (hp.mono sdiff_subset).factors.symm.trans
      ((congrArg Nat.primeFactors he).trans (hp.mono sdiff_subset).factors)
    ext p
    have h₁ : p ∈ S \ T ↔ p ∈ S \ U := by rw [h]
    simp only [mem_sdiff] at h₁
    exact ⟨fun ht => Classical.byContradiction fun hu => (h₁.mpr ⟨ht' ht,hu⟩).2 ht,
      fun hu => Classical.byContradiction fun ht => (h₁.mp ⟨hu' hu,ht⟩).2 hu⟩
  have hsub : S.powerset.image f ⊆ (Icc 1 D).filter (fun d => d ∣ den S) := by
    intro d hd
    obtain ⟨T,_,rfl⟩ := mem_image.mp hd
    have hdv : f T ∣ den S := den_dvd sdiff_subset
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hp.mono sdiff_subset).pos,
      (Nat.le_of_dvd hp.pos hdv).trans hq⟩,hdv⟩
  apply le_trans (b := ((den S:ℝ)/(den S).totient) * ∑ d ∈ S.powerset.image f, (1:ℝ)/d)
  · rw [sum_image hi,mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro T ht
    have hpos : 0 < (f T:ℝ) := Nat.cast_pos.mpr (hp.mono sdiff_subset).pos
    have hm : (den S:ℝ) = (f T:ℝ) * den T := by
      exact_mod_cast (prod_sdiff (mem_powerset.mp ht) (f := fun p : ℕ => p)).symm
    simp only [rWeight,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
    conv_rhs => lhs; lhs; rw [hm]
    field_simp
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => by positivity)) (by positivity)

theorem rNorm_mean {D : ℕ} {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ q : ℕ, 0 < q → q ≤ D → (q:ℝ)/q.totient ≤ R) :
    rNorm D ≤ R * (2 * D) := by
  have h₁ : Set.InjOn den ↑(rIndex D) := by
    intro S hs T ht he
    exact (rIndex_iff.mp hs).1.factors.symm.trans
      ((congrArg Nat.primeFactors he).trans (rIndex_iff.mp ht).1.factors)
  have h₂ : (rIndex D).image den ⊆ Icc 1 D := by
    intro q hq
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hq
    obtain ⟨hp,hq⟩ := rIndex_iff.mp hs
    exact mem_Icc.mpr ⟨hp.pos,hq⟩
  have hw (q : ℕ) : 0 ≤ divisorWeight D q := sum_nonneg (fun _ _ => by positivity)
  apply le_trans (b := R * ∑ q ∈ (rIndex D).image den, divisorWeight D q)
  · rw [sum_image h₁,mul_sum]
    refine sum_le_sum fun S hs => (complement_sum hs).trans ?_
    obtain ⟨hp,hq⟩ := rIndex_iff.mp hs
    exact mul_le_mul_of_nonneg_right (h _ hp.pos hq) (hw _)
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg h₂ (fun q _ _ => hw q)).trans (divisor_mean D)) hr

end
end ExceptionalSetResearch.RoughShift

/-! 把所有除数的几何级数相加。分母超过截断点时，目标主项本身已经够小。 -/

namespace ExceptionalSetResearch.RoughShift
open Real Finset ArithmeticFunction
noncomputable section

def spectrum (X D : ℕ) (t : ℝ) : ℂ :=
  ∑ S ∈ rIndex D, ∑ T ∈ S.powerset, (rWeight S T:ℂ) * geometric X (den T) t

theorem spectrum_error {X a b : ℕ} {β : ℝ} (hx : 0 < X) (h : Arc X a b β)
    (hr : 2*(1+4*π) ≤ root4 X) :
    ‖spectrum X (depth X) (β+(a:ℝ)/b) -
      (rEval (depth X) (signal b):ℂ)/pole X β‖ ≤ rNorm (depth X) * (2*sqrt X) := by
  unfold spectrum rEval rNorm
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_div,Finset.sum_mul,
    ← Finset.sum_sub_distrib,mul_div_assoc,← mul_sub]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro S hs
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro T ht
  obtain ⟨hp,hd⟩ := rDen_bounds hs ht
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (geometric_error hx h hr hp hd) (abs_nonneg _)

theorem mode_log (hφ : RatioInput) {X b : ℕ} (hx : 1 ≤ X) (hb : 0 < b)
    (h : (b:ℝ) ≤ sqrt X) :
    |mode b| * b ≤ 2*ell X := by
  have hxb : b ≤ X := Nat.cast_le (α := ℝ) |>.mp
    (h.trans (by
      have hx₀ : 1 ≤ (X:ℝ) := by exact_mod_cast hx
      nlinarith only [one_le_sqrt.mpr hx₀,sq_sqrt (Nat.cast_nonneg (α := ℝ) X)]))
  have hm : |(moebius b:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := b))
  unfold mode
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b.totient),div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg b) hm)
    (Nat.cast_nonneg _)).trans (hφ X hx b hb hxb)

theorem profile_loss (hφ : RatioInput) {X a b : ℕ} {β : ℝ} (hx : 0 < X)
    (h : Arc X a b β) :
    ‖(rEval (depth X) (signal b):ℂ)/pole X β - (mode b:ℂ)/pole X β‖ ≤
      2 * root4 X ^ 3 * ell X := by
  have hr := root4_pos hx
  have hel := zero_lt_one.trans_le (ell_one hx)
  rw [resonance h.pos]
  split_ifs with hb
  · rw [sub_self,norm_zero]
    positivity
  rw [Complex.ofReal_zero,zero_div,zero_sub,norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,
    div_eq_mul_inv]
  have hinv : ‖pole X β‖⁻¹ ≤ (X:ℝ) :=
    inv_le_of_inv_le₀ (Nat.cast_pos.mpr hx) (pole_lower X β)
  have hb' : root4 X ≤ (b:ℝ) := (Nat.lt_of_floor_lt (by exact (lt_of_not_ge hb) :
    ⌊root4 X⌋₊ < b)).le
  apply (mul_le_mul_of_nonneg_left hinv (abs_nonneg _)).trans
  conv_lhs => rw [← root4_pow X]
  have h₁ := (mul_le_mul_of_nonneg_left hb' (abs_nonneg (mode b))).trans
    (mode_log hφ hx h.pos h.small)
  linarith only [mul_le_mul_of_nonneg_right h₁ (pow_nonneg hr.le 3)]

theorem norm_mean_at_depth (hφ : RatioInput) {X : ℕ} (hx : 1 ≤ X) (hr : 2 ≤ root4 X) :
    rNorm (depth X) ≤ 4 * root4 X * ell X := by
  have he := zero_le_one.trans (ell_one hx)
  have hd := depth_le hr (show Shell X X from ⟨by omega,le_rfl⟩)
  apply (rNorm_mean (D := depth X) (R := 2*ell X) (by positivity)
    (fun q hq h => hφ X hx q hq (h.trans hd))).trans
  linarith only [mul_le_mul_of_nonneg_right (depth_bounds hr).2.1 he]

theorem spectrum_approx (hφ : RatioInput) {X a b : ℕ} {β : ℝ} (hx : 0 < X)
    (h : Arc X a b β) (hr : 2*(1+4*π) ≤ root4 X) :
    ‖spectrum X (depth X) (β+(a:ℝ)/b) - (mode b:ℂ)/pole X β‖ ≤
      10 * root4 X ^ 3 * ell X := by
  apply (norm_sub_le_norm_sub_add_norm_sub _
    ((rEval (depth X) (signal b):ℂ)/pole X β) _).trans
  apply (add_le_add (spectrum_error hx h hr) (profile_loss hφ hx h)).trans
  have h₁ := mul_le_mul_of_nonneg_right (norm_mean_at_depth hφ hx (by linarith [pi_pos]))
    (by positivity : 0 ≤ 2*sqrt X)
  rw [← root4_sq] at h₁ ⊢
  linarith only [h₁]

end
end ExceptionalSetResearch.RoughShift
