import Conjectures.Goldbach.LiLiuRampFloor.Windows.Moments
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Layers
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Projection
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Prices
import Conjectures.Goldbach.LiLiuRampFloor.Windows.PowerPrices

section

/-! Estimate one change of window. The first summand, which depends
on primes, is expressed as a difference of two nested smooth weights.
It telescopes with the prices of the adjacent windows. -/

open Finset CentralRamp.Edge CentralRamp.Hybrid
namespace CentralRamp.Wheel30
noncomputable section

def variableMass (X : ℕ) (change : Bool) (δ : ℝ) :=
  if change then both X (2*δ) (thetaTerm X) - both X δ (thetaTerm X)
  else both X δ (thetaTerm X)

def localFee (change : Bool) (c δ α V W : ℝ) :=
  α/2*mean^2 * (1.001/3*(c*δ*(4/15)) + penalty change*(28/15)) +
  (1.001/3*(c*δ*V) + penalty change*(28/15*W^2)) / (2*α) +
  mean*(0.2*c*δ^2 + 2.8*W)

theorem sum_averaged (X : ℕ) {δ : ℝ} (hd : 0 < δ) (change : Bool) :
    averaged X change δ (2*X/3) (thetaTerm X) + averaged X change δ ((X:ℝ)/3) (thetaTerm X) =
      variableMass X change δ := by
  cases change
  · simp only [variableMass,Bool.false_eq_true,↓reduceIte,both,averaged,kernel,layerSum,add_comm]
  · simp only [variableMass,↓reduceIte,both,averaged,radial,kernel_shift hd,
      sub_mul,sum_sub_distrib,layerSum]
    ring

theorem fee_identity {X : ℕ} (hx : 0 < X) (change : Bool) (δ α V W : ℝ) :
    localFee change (2*X/3) δ α V W + localFee change ((X:ℝ)/3) δ α V W =
      (X:ℝ)/3 * fee change (3/X) δ α V W := by
  have h : (X:ℝ)*(3/X) = 3 := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hx.ne')
  unfold localFee fee
  have h1 := congrArg (fun t : ℝ => α/2*mean^2 * (2*penalty change*(28/15)*t) +
    (2*penalty change*(28/15*W^2)*t) / (2*α) + mean*(5.6*W*t)) h
  unfold mean at h1 ⊢
  simp only [div_eq_mul_inv] at h1 ⊢
  linarith only [h1]

theorem Valid.pay {X : ℕ} {δ c y a α V W : ℝ} (h : Valid X δ c) (change : Bool)
    (ha : 0 < α) (hay : a ≤ y) (hy : y ≤ 7569)
    (hv : 0 ≤ V) (hv' : Vdiff y a ≤ V) (hw : weightDiff y a ≤ W) :
    |contribution X change δ c (part y a)| ≤
      α/2*(logCap X - 2*mean)*averaged X change δ c (thetaTerm X) +
      localFee change c δ α V W := by
  refine (contribution_bound h.big h.pos ha change c (part y a)).trans ?_
  rw [localFee,← add_assoc,← add_assoc]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.unit change) (by positivity)))
      (div_le_div_of_nonneg_right (h.square change hay hv hv' hw) (by positivity)))
        (mul_le_mul_of_nonneg_left (h.signed change hay hy hw) mean_pos.le)

theorem pay_band {X : ℕ} {δ y a α V W : ℝ} (hx : 300 ≤ X) (hg : good X)
    (hd : 0 < δ) (hu : δ ≤ 0.016) (change : Bool)
    (ha : 0 < α) (hay : a ≤ y) (hy : y ≤ 7569)
    (hv : 0 ≤ V) (hv' : Vdiff y a ≤ V) (hw : weightDiff y a ≤ W) :
    -bandValue X change δ (part y a) ≤
      α/2*(logCap X - 2*mean)*variableMass X change δ +
      (X:ℝ)/3 * fee change (3/X) δ α V W := by
  have h : (X:ℝ)/3 ≤ 2*X/3 := by linarith only [Nat.cast_nonneg (α := ℝ) X]
  have hh : Valid X δ (2*X/3) := ⟨hx,hg,hd,hu,h,le_rfl⟩
  have hl : Valid X δ ((X:ℝ)/3) := ⟨hx,hg,hd,hu,le_rfl,h⟩
  have up := hh.pay change ha hay hy hv hv' hw
  have lo := hl.pay change ha hay hy hv hv' hw
  rw [bandValue,← fee_identity (by omega),← sum_averaged X hd]
  linarith only [(abs_le.mp up).1,(abs_le.mp lo).2]

end
end CentralRamp.Wheel30

end

section

/-! Summation by parts on the four nested prime windows. Only the
first Young parameter survives in the endpoint error. -/

open CentralRamp.Edge

namespace CentralRamp.Wheel30
noncomputable section

def combinedPrime (X : ℕ) :=
  0.16 * both X (1/250) (thetaTerm X) +
  0.06 * both X (1/125) (thetaTerm X) +
  0.06 * both X (2/125) (thetaTerm X) +
  0.09 * both X (4/125) (thetaTerm X)

theorem combined_bound {X : ℕ} (hx : 1000 ≤ X) :
    combinedPrime X ≤ (X:ℝ)/3*0.00496496 + 0.37*primeExtra X := by
  have h₀ := prime_both hx (δ := 1/250) (by norm_num) (by norm_num)
  have h₁ := prime_both hx (δ := 1/125) (by norm_num) (by norm_num)
  have h₂ := prime_both hx (δ := 2/125) (by norm_num) (by norm_num)
  have h₃ := prime_both hx (δ := 4/125) (by norm_num) (by norm_num)
  unfold combinedPrime
  linarith only [h₀,h₁,h₂,h₃]

structure ScaleInfo (X : ℕ) (a r l : ℝ) : Prop where
  big : 4096 ≤ X
  pos : 0 < a
  root_lb : a ≤ root X
  rpos : 0 < r
  rbound : r^2 ≤ a
  log_ub : Real.log (root X) ≤ l

variable {X : ℕ} {a r l : ℝ}

theorem ScaleInfo.cube (h : ScaleInfo X a r l) : a^3 ≤ X := by
  rw [← root_cube X]
  exact pow_le_pow_left₀ h.pos.le h.root_lb _

theorem ScaleInfo.sq (h : ScaleInfo X a r l) : a*r ≤ Real.sqrt X := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h.rbound (sq_nonneg _)).trans
    ((show a^2*a = a^3 by ring).le.trans h.cube)

theorem ScaleInfo.ell (h : ScaleInfo X a r l) : Real.log X ≤ 3*l := by
  have he := CentralRamp.Explicit.log_root (show 0 < X by have := h.big; omega)
  linarith only [h.log_ub,he]

theorem ScaleInfo.inv (h : ScaleInfo X a r l) : 3/(X:ℝ) ≤ 3/a^3 :=
  div_le_div_of_nonneg_left (by norm_num) (pow_pos h.pos _) h.cube

theorem ScaleInfo.extra (h : ScaleInfo X a r l) :
    primeExtra X ≤ (X:ℝ)/3 * (0.18*(3*l)^2/(a*r) + 3/a^3) := by
  have hxl : 4096 ≤ X := h.big
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega) : (1:ℝ) ≤ X)
  have hr := mul_pos h.pos h.rpos
  have hx : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have ht : (Real.log X)^2/Real.sqrt X ≤ (3*l)^2/(a*r) :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hl h.ell _) hr h.sq
  have he : primeExtra X = (X:ℝ)/3 *
      (0.18*((Real.log X)^2/Real.sqrt X) + 3/X) := by
    have hs := Real.sqrt_pos.mpr hx
    have hrw : (X:ℝ)*(0.18*((Real.log X)^2/Real.sqrt X)) =
        0.18*Real.sqrt X*(Real.log X)^2 := by
      calc
        _ = (Real.sqrt X)^2*(0.18*((Real.log X)^2/Real.sqrt X)) := by
          rw [Real.sq_sqrt hx.le]
        _ = _ := by field_simp
    rw [primeExtra]
    linarith only [hrw,show (X:ℝ)*(3/X) = 3 from mul_div_cancel₀ _ hx.ne']
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_div_assoc (0.18 : ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num)) h.inv

theorem ScaleInfo.prime (h : ScaleInfo X a r l) :
    (logCap X - 2*mean)/2 * combinedPrime X ≤ (X:ℝ)/3 * primeCost a r l := by
  have hx := h.big
  have hp : 0 ≤ (logCap X - 2*mean)/2 := div_nonneg (cap_pos hx) (by norm_num)
  have hh : (logCap X - 2*mean)/2 ≤ (3*l-7.8)/2 := by
    unfold logCap mean
    linarith only [h.ell]
  let R := (X:ℝ)/3 * (0.00496496+0.37*(0.18*(3*l)^2/(a*r)+3/a^3))
  have hb : combinedPrime X ≤ R := by
    unfold R
    linarith only [combined_bound (by omega : 1000 ≤ X),h.extra]
  have hr : 0 ≤ R := by
    have := h.pos
    have := h.rpos
    unfold R
    positivity
  refine (mul_le_mul_of_nonneg_left hb hp).trans ?_
  exact (mul_le_mul_of_nonneg_right hh hr).trans_eq (by unfold R primeCost; ring)

end
end CentralRamp.Wheel30

end

section

/-! One-sided error for the original central prime interval. -/

open CentralRamp.Explicit CentralRamp.Hybrid CentralRamp.Edge

namespace CentralRamp.Wheel30
noncomputable section

def primeShare (X : ℕ) (change : Bool) (δ α : ℝ) :=
  α/2 * (logCap X - 2*mean) * variableMass X change δ

theorem prime_identity (X : ℕ) :
    primeShare X false (1/250) 0.37 + primeShare X true (1/250) 0.21 +
      primeShare X true (1/125) 0.15 + primeShare X true (2/125) 0.09 =
      (logCap X - 2*mean)/2 * combinedPrime X := by
  simp only [primeShare,variableMass,Bool.false_eq_true,↓reduceIte,combinedPrime,
    show (2*(1/250):ℝ) = 1/125 by ring,show (2*(1/125):ℝ) = 2/125 by ring,
    show (2*(2/125):ℝ) = 4/125 by ring]
  ring

theorem column_upper {X : ℕ} {u l y : ℝ} (hu : root X ≤ u) (hl : Real.log (root X) ≤ l)
    (h1 : 1 ≤ y) (hy : y ≤ root X) :
    weightDiff (root X) y ≤ sizeBound u l y := by
  refine (weightDiff_le h1 hy).trans ?_
  unfold sizeBound
  linarith only [hu,hl,Real.log_nonneg h1]

theorem sum_edges {X : ℕ} (hx : 300 ≤ X) (he : Even X) (hg : good X)
    {u l v₁ v₂ v₃ : ℝ} (hy : 1440 ≤ root X) (hu : root X ≤ u)
    (hU : u ≤ 3969) (hl : Real.log (root X) ≤ l)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃)
    (h₁ : Vdiff (root X) 100 ≤ v₁) (h₂ : Vdiff (root X) 250 ≤ v₂)
    (h₃ : Vdiff (root X) 600 ≤ v₃) :
    fourTrace X (primeTwist X) - total X (short X) ≤
      (logCap X - 2*mean)/2 * combinedPrime X +
      (X:ℝ)/3 * bill (3/X) (1577/4000*l) v₁ v₂ v₃ (sizeBound u l 1)
        (sizeBound u l 100) (sizeBound u l 250) (sizeBound u l 600) := by
  have hh : root X ≤ 7569 := by linarith only [hu,hU]
  have h0 : 0 ≤ l :=
    (Real.log_nonneg (by linarith only [hy] : 1 ≤ root X)).trans hl
  have hv₀ : Vdiff (root X) 1 ≤ 1577/4000*l := by
    rw [Vdiff_one]
    exact (V_le_wide_sharp (by linarith only [hy]) hh).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))
  have p₀ := pay_band (α := 0.37) (δ := 1/250) hx hg (by norm_num) (by norm_num) false
    (by norm_num) (by linarith only [hy] : 1 ≤ root X) hh (by positivity) hv₀
    (column_upper hu hl le_rfl (by linarith only [hy]))
  have p₁ := pay_band (α := 0.21) (δ := 1/250) hx hg (by norm_num) (by norm_num) true
    (by norm_num) (by linarith only [hy] : 100 ≤ root X) hh hv₁ h₁
    (column_upper hu hl (by norm_num) (by linarith only [hy]))
  have p₂ := pay_band (α := 0.15) (δ := 1/125) hx hg (by norm_num) (by norm_num) true
    (by norm_num) (by linarith only [hy] : 250 ≤ root X) hh hv₂ h₂
    (column_upper hu hl (by norm_num) (by linarith only [hy]))
  have p₃ := pay_band (α := 0.09) (δ := 2/125) hx hg (by norm_num) (by norm_num) true
    (by norm_num) (by linarith only [hy] : 600 ≤ root X) hh hv₃ h₃
    (column_upper hu hl (by norm_num) (by linarith only [hy]))
  have ep := edge_decomposition hx he (by linarith only [hy])
  have hp := prime_identity X
  have e : part (root X) 1 = divisorSum (root X) := funext (part_one _)
  rw [e] at p₀
  unfold part at p₁ p₂ p₃
  unfold primeShare at hp
  unfold bill
  linarith only [p₀,p₁,p₂,p₃,ep,hp]

theorem ScaleInfo.edges {X : ℕ} {a u r l v₁ v₂ v₃ : ℝ} (h : ScaleInfo X a r l)
    (he : Even X) (hg : good X) (hy : 1440 ≤ root X) (hu : root X ≤ u) (hU : u ≤ 3969)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃)
    (h₁ : Vdiff (root X) 100 ≤ v₁) (h₂ : Vdiff (root X) 250 ≤ v₂)
    (h₃ : Vdiff (root X) 600 ≤ v₃) :
    fourTrace X (primeTwist X) - total X (short X) ≤
      (X:ℝ)/3 * (primeCost a r l + columnCost a u l v₁ v₂ v₃) := by
  have hX := h.big
  refine (sum_edges (by omega) he hg hy hu hU h.log_ub hv₁ hv₂ hv₃ h₁ h₂ h₃).trans ?_
  rw [mul_add (X/3:ℝ) (primeCost a r l),columnCost]
  have hl := (Real.log_nonneg (by linarith only [hy] : 1 ≤ root X)).trans h.log_ub
  refine add_le_add h.prime (mul_le_mul_of_nonneg_left
    (bill_mono h.inv _ _ _ _ ?_ ?_ ?_ ?_) (by positivity))
  all_goals unfold sizeBound; linarith only [hy,hu,hl]

end
end CentralRamp.Wheel30

end

section

/-! Transition from the spectral sums on the critical line to the
unweighted finite set of primes in the enlarged box. -/

open CentralRamp.Hybrid CentralRamp.Cascade CentralRamp.Explicit CentralRamp.Edge
namespace CentralRamp.Wheel30
noncomputable section

variable {X : ℕ} {a r l : ℝ}

theorem ScaleInfo.zero_bound (h : ScaleInfo X a r l)
    (h1 : 1440 ≤ root X) (h2 : root X ≤ 3969) :
    Real.sqrt X * (fixedExpense + expense (root X) 1.59650 0.44257 1.95944) ≤
      (X:ℝ)/3 * zerosCost a r l := by
  have hy : 1 ≤ root X := by linarith
  have hx : 0 < X := by have := h.big; omega
  have hv : 0 ≤ Real.log (root X) := Real.log_nonneg hy
  have hl : 0 ≤ l := hv.trans h.log_ub
  have ha := h.pos
  have hr := h.rpos
  have hp : 0 < root X := ha.trans_le h.root_lb
  have hu := PriceGrid.at24576.prices_sharp (by decide) (a := 1.59650)
    (b := 0.44257) (by norm_num) (by norm_num) (y := root X) (by linarith only [h1])
    (by norm_num; linarith only [h2])
  have hf : fixedExpense ≤ 544 := PriceGrid.three_fixed.1
  let P := 0.253*(1.59650*(l-1.59)+0.44257)+(544+1.95944*l)/a
  have hP : fixedExpense + expense (root X) 1.59650 0.44257 1.95944 ≤ root X * P := by
    have h₁ : 544+1.95944*l ≤ root X * ((544+1.95944*l)/a) := by
      have hm := mul_le_mul_of_nonneg_right h.root_lb
        (by positivity : 0 ≤ (544+1.95944*l)/a)
      rwa [mul_div_cancel₀ _ ha.ne'] at hm
    unfold expense P
    linarith only [hu,hf,h₁,h.log_ub,mul_le_mul_of_nonneg_left h.log_ub hp.le]
  have hl1 : 1.59 ≤ l := by
    have h' := Real.log_le_log (by norm_num : (0:ℝ) < 2^3)
      (by linarith only [h1] : (2:ℝ)^3 ≤ root X)
    rw [Real.log_pow] at h'
    push_cast at h'
    linarith only [h',h.log_ub,Real.log_two_gt_d9]
  have h0 : 0 ≤ P := by unfold P; have := sub_nonneg.mpr hl1; positivity
  have hsq : root X * r ≤ Real.sqrt X := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, ← root_cube X]
    exact (mul_le_mul_of_nonneg_left (h.rbound.trans h.root_lb) (sq_nonneg _)).trans_eq
      (by ring)
  have hcost : Real.sqrt X * root X ≤ (X:ℝ)/r := by
    rw [le_div_iff₀ hr,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg (X:ℝ))).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hcost h0).trans_eq (by unfold P zerosCost; ring)

theorem ScaleInfo.four_prime (h : ScaleInfo X a r l) (he : Even X) (s : Spectra X)
    (h1 : 1440 ≤ root X) (h2 : root X ≤ 3969) :
    (X:ℝ)/3 * density X ≤ fourTrace X (primeTwist X) +
      (X:ℝ)/3 * (0.00384 + zerosCost a r l) := by
  have hx := h.big
  have hp := compact_power_sharp (by linarith : 1200 ≤ root X)
    (by linarith : root X ≤ 9025) he
  have hd : fixedDrift ≤ 0.00104 := PriceGrid.three_fixed.2
  linarith only [s.gamma_bound (by omega) he,hp,h.zero_bound h1 h2,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) X)]

end
end CentralRamp.Wheel30

end
