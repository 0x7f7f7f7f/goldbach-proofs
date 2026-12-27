import Conjectures.Goldbach.GrhProgressionError
import Mathlib
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

namespace GoldbachResearchWide.PF06.Balance
open Goldbach GoldbachSmoothing Complex Filter MeasureTheory Set
open scoped BigOperators Interval Topology Classical
noncomputable section

namespace Broad

variable {X k q n i j : ℕ} {a x h u r c A B K : ℝ} {s : ℂ}

def conductorFactor (q : ℝ) := 1+Real.log q

theorem conductor_pos (b : 1 ≤ x) : 0 < conductorFactor x := by
  unfold conductorFactor
  linarith only [Real.log_nonneg b]

theorem conductor_major (b : 1 ≤ x) (m : 2 ≤ u) :
    Real.log (2*x*u) ≤ conductorFactor x * Real.log (2*1*u) := by
  have s : 0 < x := by linarith
  have v : 0 < u := by linarith
  have y : 1 ≤ Real.log (2*u) := by
    have l := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    rw [Real.log_mul (by positivity) v.ne']
    norm_num at l
    linarith only [l,Real.log_le_log (by norm_num : (0:ℝ) < 2) m]
  rw [show 2*x*u = x*(2*u) by ring,Real.log_mul s.ne' (by positivity),mul_one,conductorFactor]
  linarith only [mul_le_mul_of_nonneg_left y (Real.log_nonneg b)]

theorem dilate (z : ℂ) (b : 0 < u) (l : 0 < x) (m : 0 < h) :
    kernel (u*x) (u*h) z = (u:ℂ)^z * kernel x h z := by
  have p : (u:ℂ) ≠ 0 := by exact_mod_cast b.ne'
  rw [kernel,kernel,← mul_add,ofReal_mul,ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg b.le (add_pos l m).le,
    Complex.mul_cpow_ofReal_nonneg b.le l.le,
    Complex.cpow_add _ _ p,Complex.cpow_one,ofReal_mul]
  rw [← mul_sub,show (u:ℂ)*h*z*(z+1) = (u:ℂ)*(h*z*(z+1)) by ring]
  rw [mul_assoc,mul_left_comm ((u:ℂ)^z) _,mul_div_mul_left _ _ p]
  ring

theorem ratio_kernel (v : 4 ≤ a) (b : 0 < h) (z : ℂ) :
    kernel (a*h) h z = ((h/a:ℝ):ℂ)^z * kernel (a^2) (Real.sqrt (a^2)) z := by
  have p : 0 < a := by linarith
  rw [Real.sqrt_sq p.le,← dilate z (div_pos b p) (by positivity) p,
    div_mul_cancel₀ _ p.ne',show h/a * a^2 = a*h by field_simp]

theorem modulus (b : 1 ≤ u) (l : s.re ≤ 1/2) :
    ‖(u:ℂ)^s‖ ≤ Real.sqrt u := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le b),Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le b l

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Goldbach GoldbachSmoothing Complex Filter MeasureTheory Set
open scoped BigOperators Interval Topology Classical
noncomputable section

namespace Broad

variable {X k q n i j : ℕ} {a x h u r c A B K : ℝ} {s : ℂ}

theorem ratio_range (v : 4 ≤ a) (w : a ≤ 7) (p : 7 ≤ h) :
    2 ≤ a^2 ∧ a^2 ≤ 49 ∧ 1 ≤ h/a ∧ h/a ≤ h := by
  have b : 1 ≤ a := by linarith
  exact ⟨by nlinarith,by nlinarith,(one_le_div (by linarith : 0 < a)).mpr (w.trans p),
    div_le_self (by linarith) b⟩

theorem fixed_cost (v : 2 ≤ x) (w : x ≤ 49) :
    Real.sqrt x * Real.log (2*1*x)^2 ≤ 70000 := by
  have h : Real.sqrt x ≤ 7 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  have p : 0 < 2*1*x := by linarith
  have u : Real.log (2*1*x) ≤ 100 := by linarith [Real.log_le_sub_one_of_pos p]
  have i := Real.log_nonneg (show 1 ≤ 2*1*x by linarith)
  exact (mul_le_mul h (pow_le_pow_left₀ i u 2) (sq_nonneg _) (by norm_num)).trans_eq
    (by norm_num)

theorem fixed_scale (v : 2 ≤ x) (w : x ≤ 49) (b : 0 ≤ A) :
    A * Real.sqrt x * Real.log (2*1*x)^2 ≤ A * 70000 := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (fixed_cost v w) b

theorem fixed_zero {Q : ℝ} (v : 2 ≤ x) (w : x ≤ 49) (p : 1 ≤ Q) (l : 0 ≤ K)
    (S : Finset ℂ) (m : ℂ → ℝ) (i : ∀ s ∈ S, 0 ≤ m s) (r : ∀ s ∈ S, s.re = 1/2)
    (f : ∀ k : ℕ, (∑ s ∈ S.filter (fun s => ⌊|s.im|⌋₊ = k), m s) ≤
      K * Real.log (2*Q*((k:ℝ)+2))) :
    (∑ s ∈ S, m s * ‖kernel x (Real.sqrt x) s‖) ≤
      256 * (K*conductorFactor Q) * 70000 := by
  have y := conductor_pos p
  refine (smoothed_zero_sum_le (le_refl 1) v (mul_nonneg l y.le) S m i r ?_).trans
    (fixed_scale v w (by positivity))
  intro k
  rw [mul_assoc K]
  exact (f k).trans (mul_le_mul_of_nonneg_left (conductor_major p
    (by linarith [Nat.cast_nonneg (α := ℝ) k])) l)

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Goldbach GoldbachSmoothing Complex Filter MeasureTheory Set
open scoped BigOperators Interval Topology Classical
noncomputable section

namespace Broad

variable {X k q n i j : ℕ} {a x h u r c A B K : ℝ} {s : ℂ}

theorem continuous_twist (u : ℝ) (b : 0 < u) :
    Continuous fun t : ℝ => (u:ℂ)^(((9/20:ℝ):ℂ) + (t:ℂ)*I) := by
  have p : (u:ℂ) ≠ 0 := by exact_mod_cast b.ne'
  simp_rw [Complex.cpow_def_of_ne_zero p]
  fun_prop

theorem vertical :
    ∃ D : ℝ, 0 < D ∧ ∀ (g : ℝ → ℂ) (a h Q A l r : ℝ), 4 ≤ a → a ≤ 7 → 7 ≤ h →
      1 ≤ Q → 0 ≤ A → Continuous g →
      (∀ t, ‖g t‖ ≤ A * Real.log (2*Q*(2+|t|))) →
      ‖∫ t : ℝ in l..r, g t * kernel (a*h) h (((9/20:ℝ):ℂ)+(t:ℂ)*I)‖ ≤
        D * A * Real.sqrt h * conductorFactor Q := by
  obtain ⟨D,d,f⟩ := GoldbachSmoothing.norm_left_vertical_integral_le
  refine ⟨D*70000,by positivity,?_⟩
  intro g a h Q A l r v w p q y m i
  have b := conductor_pos q
  obtain ⟨x,s,z,t⟩ := ratio_range v w p
  let H (t : ℝ) := g t * ((h/a:ℝ):ℂ)^(((9/20:ℝ):ℂ)+(t:ℂ)*I)
  have hc : Continuous H := m.mul (continuous_twist _ (zero_lt_one.trans_le z))
  have hp (j : ℝ) : ‖H j‖ ≤ (A * conductorFactor Q * Real.sqrt h) *
      Real.log (2*1*(2+|j|)) := by
    unfold H
    rw [norm_mul]
    have n : ‖((h/a:ℝ):ℂ)^(((9/20:ℝ):ℂ)+(j:ℂ)*I)‖ ≤ Real.sqrt h :=
      (modulus z (by simp;norm_num)).trans (Real.sqrt_le_sqrt t)
    refine (mul_le_mul (i j) n (norm_nonneg _) ((norm_nonneg _).trans (i j))).trans ?_
    have a₀ := conductor_major q (show 2 ≤ 2+|j| by linarith [abs_nonneg j])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a₀ y)
      (Real.sqrt_nonneg h)).trans_eq (by ring)
  have u := f H (a^2) 1 (A*conductorFactor Q*Real.sqrt h) l r x le_rfl (by positivity) hc hp
  simp_rw [ratio_kernel v (show 0 < h by linarith),← mul_assoc (g _) _ (kernel _ _ _)]
  exact (u.trans (fixed_scale x s (by positivity))).trans_eq (by ring)

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Goldbach GoldbachSmoothing Complex Filter MeasureTheory Set
open scoped BigOperators Interval Topology Classical
noncomputable section

namespace Broad

variable {X k q n i j : ℕ} {a x h u r c A B K : ℝ} {s : ℂ}

set_option maxHeartbeats 3000000 in
theorem residues (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (a h : ℝ) (S : Finset ℂ), 4 ≤ a → a ≤ 7 → 7 ≤ h →
      (∀ ρ ∈ S, 0 < ρ.re ∧ regularizedL χ ρ = 0) →
      ‖∑ ρ ∈ S, (analyticOrderNatAt (regularizedL χ) ρ : ℂ) * kernel (a*h) h ρ‖ ≤
        D * Real.sqrt h * conductorFactor q := by
  classical
  obtain ⟨K, hK, hCount⟩ := uniform_dirichlet_zero_slice hGRH
  refine ⟨256*(4*K)*70000,by positivity,?_⟩
  intro q _ χ a h S v w p hS
  let F := regularizedL χ
  let m (z : ℂ) : ℝ := analyticOrderNatAt F z
  have hm (z : ℂ) : 0 ≤ m z := by dsimp [m]; positivity
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hLine : ∀ ρ ∈ S, ρ.re = 1 / 2 := fun ρ hρ =>
    regularizedL_zero_line χ hGRH (hS ρ hρ).1 (hS ρ hρ).2
  have hCount' (t : ℝ) :
      (∑ ρ ∈ S.filter (fun ρ => ρ ∈ criticalZeroSlice F t), m ρ) ≤
        K * Real.log (2 * (q : ℝ) * (2 + |t|)) := by
    obtain ⟨hfin, hbound⟩ := hCount q χ t
    let zeros := hfin.toFinset
    have hSub : S.filter (fun ρ => ρ ∈ criticalZeroSlice F t) ⊆ zeros := by
      intro ρ hρ
      exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hρ).2
    have hSupp : Function.support ((criticalZeroSlice F t).indicator m) ⊆ (zeros : Set ℂ) := by
      intro ρ hρ
      apply hfin.mem_toFinset.mpr
      by_contra hn
      exact hρ (indicator_of_notMem hn _)
    have hEq : (∑ᶠ ρ : ℂ, (criticalZeroSlice F t).indicator m ρ) = ∑ ρ ∈ zeros, m ρ := by
      rw [finsum_eq_sum_of_support_subset _ hSupp]
      exact Finset.sum_congr rfl fun ρ hρ => indicator_of_mem (hfin.mem_toFinset.mp hρ) _
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun ρ _ _ => hm ρ)).trans
      (hEq.symm.le.trans hbound)
  have hBucket (k : ℕ) : (∑ ρ ∈ S.filter (fun ρ => Nat.floor |ρ.im| = k), m ρ) ≤
      (4 * K) * Real.log (2 * (q : ℝ) * ((k : ℝ) + 2)) := by
    let t : ℝ := (k : ℝ) + 1 / 2
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hincl (ρ : ℂ) (hρ : ρ ∈ S) (hk : Nat.floor |ρ.im| = k) :
        ρ ∈ criticalZeroSlice F t ∨ ρ ∈ criticalZeroSlice F (-t) := by
      have hlo := Nat.floor_le (abs_nonneg ρ.im)
      have hhi := Nat.lt_floor_add_one |ρ.im|
      rw [hk] at hlo hhi
      have hre := hLine ρ hρ
      have hpos := (hS ρ hρ).1
      have hlt : ρ.re < 1 := by linarith
      have hz := (hS ρ hρ).2
      by_cases hsign : 0 ≤ ρ.im
      · left
        rw [abs_of_nonneg hsign] at hlo hhi
        exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, hz⟩
      · right
        rw [abs_of_neg (lt_of_not_ge hsign)] at hlo hhi
        exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, hz⟩
    have hsplit : (∑ ρ ∈ S.filter (fun ρ => Nat.floor |ρ.im| = k), m ρ) ≤
        (∑ ρ ∈ S.filter (fun ρ => ρ ∈ criticalZeroSlice F t), m ρ) +
        (∑ ρ ∈ S.filter (fun ρ => ρ ∈ criticalZeroSlice F (-t)), m ρ) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hnneg (p : Prop) [Decidable p] : 0 ≤ (if p then m ρ else 0) := by
        split
        · exact hm ρ
        · exact le_rfl
      by_cases hk : Nat.floor |ρ.im| = k
      · rcases hincl ρ hρ hk with hp | hn
        · simp only [hk, ite_true, hp]
          exact le_add_of_nonneg_right (hnneg _)
        · simp only [hk, ite_true, hn]
          exact le_add_of_nonneg_left (hnneg _)
      · simp only [hk, ite_false]
        exact add_nonneg (hnneg _) (hnneg _)
    let U : ℝ := 2 * (q : ℝ) * ((k : ℝ) + 2)
    have hU : 2 ≤ U := by
      have k0 : (0 : ℝ) ≤ k := by positivity
      calc
        _ ≤ 2 * (1 : ℝ) * ((k : ℝ) + 2) := by linarith
        _ ≤ _ := by dsimp [U]; gcongr
    have hArg : 2 * (q : ℝ) * (2 + |t|) ≤ U ^ 2 := by
      rw [abs_of_nonneg ht]
      have h0 : 2 + t ≤ 2 * ((k : ℝ) + 2) := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        _ ≤ 2 * (q : ℝ) * (2 * ((k : ℝ) + 2)) := by gcongr
        _ = 2 * U := by dsimp [U]; ring
        _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ U by linarith) (show 0 ≤ U - 2 by linarith)]
    have hlog := Real.log_le_log (show 0 < 2 * (q : ℝ) * (2 + |t|) by positivity) hArg
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have hs := hsplit.trans (add_le_add (hCount' t) (hCount' (-t)))
    rw [abs_neg] at hs
    change _ ≤ (4 * K) * Real.log U
    have htBound := mul_le_mul_of_nonneg_left hlog hK.le
    exact hs.trans ((add_le_add htBound htBound).trans_eq (by ring))
  obtain ⟨x,s,z,t⟩ := ratio_range v w p
  have u := fixed_zero x s hq (by positivity) S m (fun i _ => hm i) hLine hBucket
  calc
    _ ≤ ∑ ρ ∈ S, ‖(analyticOrderNatAt F ρ : ℂ) * kernel (a*h) h ρ‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ S, Real.sqrt h * (m ρ * ‖kernel (a^2) (Real.sqrt (a^2)) ρ‖) := by
      refine Finset.sum_le_sum fun ρ i => ?_
      rw [ratio_kernel v (show 0 < h by linarith),norm_mul,norm_mul,Complex.norm_natCast]
      have n := (modulus z (hLine ρ i).le).trans (Real.sqrt_le_sqrt t)
      change m ρ * _ ≤ _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_right n (mul_nonneg (hm _) (norm_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left u (Real.sqrt_nonneg _)).trans_eq (by ring)

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Goldbach GoldbachSmoothing Complex Filter MeasureTheory Set
open scoped BigOperators Interval Topology Classical
noncomputable section

namespace Broad

variable {X k q n i j : ℕ} {a x h u r c A B K : ℝ} {s : ℂ}

set_option maxHeartbeats 3500000 in
theorem wide (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (a h : ℝ),
      4 ≤ a → a ≤ 7 → 7 ≤ h →
      ‖(∑' n, twistedCoefficient χ n * cutoff (a*h) h n) - principalFlag χ * kernel (a*h) h 1‖ ≤
        D * Real.sqrt h * conductorFactor q := by
  classical
  obtain ⟨A, B, hA, hB, hBounds⟩ := dirichlet_contour_bounds hGRH uniform_dirichlet_log_control
  obtain ⟨L, hL, hVertical⟩ := vertical
  obtain ⟨Z, hZ, hResidues⟩ := residues hGRH
  let c : ℝ := 1 / (2 * Real.pi)
  refine ⟨c * (L * A) + Z, by dsimp [c]; positivity, ?_⟩
  intro q _ χ a h v w p
  let x : ℝ := a*h
  let K := GoldbachSmoothing.kernel x h
  let F := regularizedL χ
  let δ := principalFlag χ
  let G (z : ℂ) : ℂ := contourLog χ z * K z
  let left (t : ℝ) : ℂ := contourLog χ (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)
  let right (t : ℝ) : ℂ :=
    (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * I)) * K (2 + (t : ℂ) * I)
  have hx : 2 ≤ x := by dsimp [x]; nlinarith
  have hx0 : 0 < x := by linarith
  have hh : 0 < h := by linarith
  have hq : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  obtain ⟨hbLeft, hbGood⟩ := hBounds q χ
  let good (u : ℝ) : Prop :=
    (∀ ρ : ℂ, 0 < ρ.re → F ρ = 0 → ρ.im ≠ u) ∧
      ∀ σ ∈ Icc (9 / 20 : ℝ) 2,
        ‖contourLog χ ((σ : ℂ) + (u : ℂ) * I)‖ ≤ B * logHeight q u ^ 2
  obtain ⟨lo, up, _, hSign, hGood, hLoLimit, hUpLimit, hLoAbs, hUpAbs⟩ :=
    exists_height_sequences good hbGood
  choose S hZeros hInside hReal using
    fun n : ℕ => exists_regularizedL_contourZeros χ hGRH (lo n) (up n)
      (hGood n).1.1 (hGood n).2.1
  let zeros (n : ℕ) : ℂ := ∑ ρ ∈ S n, (analyticOrderNatAt F ρ : ℂ) * K ρ
  let leftInt (n : ℕ) :=
    ∫ t : ℝ in lo n..up n, G (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)
  let horizontal (u : ℝ) := ∫ σ : ℝ in (9 / 20 : ℝ)..2, G ((σ : ℂ) + (u : ℂ) * I)
  let err (n : ℕ) := I * (horizontal (lo n) - horizontal (up n))
  have hRight (t : ℝ) : G (2 + (t : ℂ) * I) = right t := by
    let s : ℂ := 2 + (t : ℂ) * I
    have hsr : s.re = 2 := by simp [s]
    have hne : s ≠ 1 := by
      intro hs
      have e := congrArg Complex.re hs
      rw [hsr, one_re] at e
      norm_num at e
    have hLne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
      (by rw [hsr]; norm_num)
    change (-logDeriv F s + δ / (s - 1)) * K s =
      (-logDeriv (DirichletCharacter.LFunction χ) s) * K s
    rw [logDeriv_regularizedL_eq χ hne hLne]
    ring
  have hRint : Integrable right := GoldbachSmoothing.integrable_twist_vertical χ hx0 hh
  have hLeftBound (n : ℕ) : ‖leftInt n‖ ≤
      L * A * Real.sqrt h * conductorFactor q :=
    hVertical left a h q A (lo n) (up n) v w p hq hA.le (contourLog_continuous_left χ hGRH) hbLeft
  have hZeroBound (n : ℕ) : ‖zeros n‖ ≤
      Z * Real.sqrt h * conductorFactor q := hResidues q χ a h (S n) v w p (hReal n)
  have hHorizLo : Tendsto (fun n => horizontal (lo n)) atTop (𝓝 0) :=
    tendsto_horizontal_kernel_integral_zero hx hh (by norm_num) hq hB.le (contourLog χ) lo
      hLoAbs (Eventually.of_forall fun n => (hGood n).1.2)
  have hHorizUp : Tendsto (fun n => horizontal (up n)) atTop (𝓝 0) :=
    tendsto_horizontal_kernel_integral_zero hx hh (by norm_num) hq hB.le (contourLog χ) up
      hUpAbs (Eventually.of_forall fun n => (hGood n).2.2)
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, sub_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => I) atTop (𝓝 I)).mul (hHorizLo.sub hHorizUp)
  have hRect (n : ℕ) : (∫ t : ℝ in lo n..up n, right t) =
      leftInt n + (2 * Real.pi) • (δ * K 1 - zeros n) + err n := by
    have hFanalytic : AnalyticOnNhd ℂ F (Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)) :=
      (analytic_regularizedL χ).mono (subset_univ _)
    have hKanalytic : AnalyticOnNhd ℂ K (Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)) := by
      refine (GoldbachSmoothing.kernel_analytic hx0 hh).mono ?_
      intro z hz
      exact (by norm_num : (0 : ℝ) < 9 / 20).trans_le hz.1.1
    have hr := rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K (S n) δ
      (by norm_num) (by norm_num) (hSign n).1 (hSign n).2 hFanalytic hKanalytic
      (fun z hz => ⟨fun h => (hZeros n z).2 ⟨hz, h⟩, fun h => ((hZeros n z).1 h).2⟩)
      (fun z hz => ⟨(hInside n z hz).1.1, (hInside n z hz).1.2,
        (hInside n z hz).2.1, (hInside n z hz).2.2⟩)
      (fun z _ => regularizedL_analyticOrder_ne_top χ z) (regularizedL_ne_zero_at_one χ)
    have hr' := right_vertical_integral_of_rect hr
    change (∫ t : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (t : ℂ) * I)) = _ at hr'
    have hIntegral : (∫ t : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        ∫ t : ℝ in lo n..up n, right t := by
      simp only [ofReal_ofNat, hRight]
    rw [hIntegral] at hr'
    simpa only [Complex.real_smul, ofReal_mul, ofReal_ofNat, leftInt, horizontal, err, zeros,
      G, contourLog] using hr'
  have hf := vertical_contour_error_le hRint hLoLimit hUpLimit hErr
    (Eventually.of_forall hRect) (Eventually.of_forall hLeftBound) (Eventually.of_forall hZeroBound)
  rw [GoldbachSmoothing.smoothed_twist_eq_vertical χ hx0 hh]
  change ‖c • (∫ t : ℝ, right t) - δ * K 1‖ ≤ _
  exact hf.trans_eq (by dsimp [c]; ring)

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Goldbach GoldbachSmoothing Complex Filter MeasureTheory Set
open scoped BigOperators Interval Topology Classical
noncomputable section

namespace Broad

variable {X k q n i j : ℕ} {a x h u r c A B K : ℝ} {s : ℂ}

def rise (x h t : ℝ) := (max (x+h-t) 0 - max (x-t) 0)/h

def hill (a h : ℝ) (n : ℕ) := rise ((a+1)*h) h n - rise (a*h) h n

theorem rise_complex (x h t : ℝ) : cutoff x h t = (rise x h t : ℂ) := by
  simp [rise,cutoff,triangle]

theorem rise_zero {t : ℝ} (p : 0 < h) (s : x+h ≤ t) : rise x h t = 0 := by
  rw [rise,max_eq_right (by linarith : x+h-t ≤ 0),max_eq_right (by linarith : x-t ≤ 0)]
  simp

theorem rise_one {t : ℝ} (p : 0 < h) (s : t ≤ x) : rise x h t = 1 := by
  rw [rise,max_eq_left (by linarith : 0 ≤ x+h-t),max_eq_left (by linarith : 0 ≤ x-t),
    div_eq_iff p.ne']
  ring

theorem rise_box (p : 0 < h) (x t : ℝ) : 0 ≤ rise x h t ∧ rise x h t ≤ 1 := by
  rw [rise,le_div_iff₀ p,div_le_iff₀ p]
  rcases le_total t x with l | l
  · rw [max_eq_left (by linarith : 0 ≤ x+h-t),max_eq_left (by linarith : 0 ≤ x-t)]
    constructor <;> linarith
  rw [max_eq_right (by linarith : x-t ≤ 0)]
  constructor <;> linarith [le_max_right (x+h-t) 0,
    max_le (by linarith : x+h-t ≤ h) p.le]

theorem hill_box (p : 0 < h) (a : ℝ) (n : ℕ) : 0 ≤ hill a h n ∧ hill a h n ≤ 1 := by
  unfold hill
  obtain ⟨v,x⟩ := rise_box p (a*h) n
  obtain ⟨i,w⟩ := rise_box p ((a+1)*h) n
  refine ⟨?_,by linarith⟩
  rcases le_total (n:ℝ) ((a+1)*h) with b|b
  · rw [rise_one p b];linarith
  rw [rise_zero p (show a*h+h ≤ n by linarith)]
  linarith

theorem hill_left (p : 0 < h) (b : (n:ℝ) ≤ a*h) : hill a h n = 0 := by
  rw [hill,rise_one p (show (n:ℝ) ≤ (a+1)*h by linarith),rise_one p b,sub_self]

theorem hill_right (p : 0 < h) (b : (a+2)*h ≤ n) : hill a h n = 0 := by
  rw [hill,rise_zero p (show (a+1)*h+h ≤ n by linarith),
    rise_zero p (show a*h+h ≤ n by linarith),sub_self]

theorem kernel_one (x : ℝ) (p : 0 < h) : kernel x h 1 = ((x+h/2:ℝ):ℂ) := by
  have i : (h:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [kernel,show (1:ℂ)+1 = (2:ℕ) by norm_num,Complex.cpow_natCast,Complex.cpow_natCast]
  push_cast
  field_simp
  ring

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Goldbach GoldbachSmoothing Complex Filter MeasureTheory Set
open scoped BigOperators Interval Topology Classical
noncomputable section

namespace Broad

variable {X k q n i j : ℕ} {a x h u r c A B K : ℝ} {s : ℂ}

def span (X : ℕ) := (X:ℝ)/4

def whole (X : ℕ) := Finset.Ioc X (2*X)

def tentSum (χ : DirichletCharacter ℂ q) (X : ℕ) (a : ℝ) :=
  ∑ n ∈ whole X, twistedCoefficient χ n * (hill a (span X) n:ℂ)

def takeAll (χ : DirichletCharacter ℂ q) (X : ℕ) (a : ℝ) :=
  ∑' n, twistedCoefficient χ n * cutoff (a * span X) (span X) n

theorem span_eq (X : ℕ) : 4*span X = X := by unfold span;ring

theorem span_high (x : 28 ≤ X) : 7 ≤ span X := by
  have w : (28:ℝ) ≤ X := by exact_mod_cast x
  unfold span
  linarith

theorem takeAll_eq (χ : DirichletCharacter ℂ q) (w : a ≤ 7) (x : 28 ≤ X) :
    takeAll χ X a = ∑ n ∈ Finset.range (2*X+1),
      twistedCoefficient χ n * cutoff (a * span X) (span X) n := by
  apply tsum_eq_sum
  intro n b
  have l : (2:ℝ)*X ≤ n := by
    exact_mod_cast (show 2*X ≤ n from (le_of_not_gt (mt Finset.mem_range.mpr b)).trans'
      (Nat.le_succ _))
  have f := span_high x
  rw [cutoff_eq_zero (show 0 ≤ span X by linarith)
    (show a*span X+span X ≤ n by
      linarith only [l,span_eq X,mul_le_mul_of_nonneg_right w (by linarith : 0 ≤ span X)]),mul_zero]

theorem tentSum_sub (χ : DirichletCharacter ℂ q) (v : 4 ≤ a) (w : a ≤ 6) (x : 28 ≤ X) :
    tentSum χ X a = takeAll χ X (a+1) - takeAll χ X a := by
  have f := span_high x
  have b : 0 < span X := by linarith
  rw [takeAll_eq χ (by linarith : a+1 ≤ 7) x,takeAll_eq χ (by linarith : a ≤ 7) x,
    ← Finset.sum_sub_distrib]
  simp only [rise_complex,← mul_sub,← Complex.ofReal_sub]
  unfold tentSum hill
  apply Finset.sum_subset
  · intro n m
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp m).2)
  intro n i j
  have l : n ≤ X := le_of_not_gt (fun g => j
    (Finset.mem_Ioc.mpr ⟨g,Nat.le_of_lt_succ (Finset.mem_range.mp i)⟩))
  have e : (n:ℝ) ≤ a*span X :=
    (Nat.cast_le.mpr l).trans ((span_eq X).symm.trans_le (mul_le_mul_of_nonneg_right v b.le))
  change twistedCoefficient χ n * (hill a (span X) n:ℂ) = 0
  rw [hill_left b e,Complex.ofReal_zero,mul_zero]

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Goldbach GoldbachSmoothing Complex Filter MeasureTheory Set
open scoped BigOperators Interval Topology Classical
noncomputable section

namespace Broad

variable {X k q n i j : ℕ} {a x h u r c A B K : ℝ} {s : ℂ}

def leftover (χ : DirichletCharacter ℂ q) (X : ℕ) (a : ℝ) :=
  takeAll χ X a - principalFlag χ * kernel (a*span X) (span X) 1

theorem centered (χ : DirichletCharacter ℂ q) (x : 28 ≤ X) (v : 4 ≤ a) (w : a ≤ 6) :
    tentSum χ X a - principalFlag χ * (span X:ℂ) =
      leftover χ X (a+1) - leftover χ X a := by
  have p : 0 < span X := by linarith [span_high x]
  rw [tentSum_sub χ v w x,leftover,leftover,kernel_one _ p,kernel_one _ p]
  push_cast
  ring

theorem span_le (X : ℕ) : span X ≤ X := by
  unfold span
  linarith [Nat.cast_nonneg (α := ℝ) X]

theorem tent_bound (g : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) (a : ℝ),
      28 ≤ X → 4 ≤ a → a ≤ 6 →
      ‖tentSum χ X a - principalFlag χ * (span X:ℂ)‖ ≤
        D * Real.sqrt X * conductorFactor q := by
  obtain ⟨K,k,r⟩ := wide g
  refine ⟨2*K,by positivity,?_⟩
  intro q i χ X a x v w
  rw [centered χ x v w]
  have p := conductor_pos (show (1:ℝ) ≤ q by exact_mod_cast (Nat.pos_of_ne_zero i.out))
  have h (b : ℝ) (s : 4 ≤ b) (y : b ≤ 7) :
      ‖leftover χ X b‖ ≤ K * Real.sqrt X * conductorFactor q := by
    apply (r q χ b (span X) s y (span_high x)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (span_le X)) k.le) p.le
  exact (norm_sub_le _ _).trans
    ((add_le_add (h _ (by linarith : 4 ≤ a+1) (by linarith))
      (h a v (by linarith))).trans_eq (by ring))

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Goldbach GoldbachSmoothing Complex Filter MeasureTheory Set
open scoped BigOperators Interval Topology Classical
noncomputable section

namespace Broad

variable {X k q n i j : ℕ} {a x h u r c A B K : ℝ} {s : ℂ}

open ArithmeticFunction

def extraWeight (n : ℕ) := if n.Prime then (0:ℝ) else vonMangoldt n

theorem extraWeight_pos (n : ℕ) : 0 ≤ extraWeight n := by
  unfold extraWeight
  split
  · exact le_rfl
  exact vonMangoldt_nonneg

theorem power_cost (x : 2 ≤ X) : (∑ n ∈ whole X, extraWeight n) ≤
    2 * Real.sqrt ((2:ℝ)*X) * Real.log (2*X) := by
  have s : (0:ℕ) < X := by omega
  have a : whole X ⊆ Finset.Ioc 0 (2*X) := fun _ i =>
    Finset.mem_Ioc.mpr ⟨s.trans (Finset.mem_Ioc.mp i).1,(Finset.mem_Ioc.mp i).2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg a (fun _ _ _ => extraWeight_pos _)).trans ?_
  have h := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ 2*X by exact_mod_cast (by omega : 1 ≤ 2*X))
  rw [Chebyshev.psi,Chebyshev.theta,
    show ⌊(2:ℝ)*X⌋₊ = 2*X by exact_mod_cast Nat.floor_natCast (R := ℝ) (2*X),
    Finset.sum_filter,← Finset.sum_sub_distrib] at h
  apply le_trans _ h
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases p : n.Prime
  · simp [extraWeight,p,vonMangoldt_apply_prime p]
  simp [extraWeight,p]

def primeTent (χ : DirichletCharacter ℂ q) (X : ℕ) (a : ℝ) :=
  ∑ n ∈ (whole X).filter Nat.Prime,
    χ (n : ZMod q) * (Real.log n:ℂ) * (hill a (span X) n:ℂ)

theorem power_term (χ : DirichletCharacter ℂ q) (x : 28 ≤ X) (a : ℝ) (n : ℕ) :
    ‖twistedCoefficient χ n * (hill a (span X) n:ℂ) -
      (if n.Prime then χ (n : ZMod q) * (Real.log n:ℂ) * (hill a (span X) n:ℂ) else 0)‖ ≤
      extraWeight n := by
  by_cases p : n.Prime
  · simp [extraWeight,twistedCoefficient,p,vonMangoldt_apply_prime p]
  have z := hill_box (show 0 < span X by linarith [span_high x]) a n
  rw [ite_eq_right p,sub_zero,twistedCoefficient,Pi.mul_apply,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg z.1,extraWeight,ite_eq_right p]
  have m := mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ (n : ZMod q))
    (vonMangoldt_nonneg (n := n))
  exact (mul_le_of_le_one_right (by exact mul_nonneg (norm_nonneg _) vonMangoldt_nonneg)
    z.2).trans (m.trans_eq (one_mul _))

theorem prime_error (χ : DirichletCharacter ℂ q) (x : 28 ≤ X) (a : ℝ) :
    ‖tentSum χ X a - primeTent χ X a‖ ≤
      2 * Real.sqrt ((2:ℝ)*X) * Real.log (2*X) := by
  rw [tentSum,primeTent,Finset.sum_filter,← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => power_term χ x a n).trans
    (power_cost (by omega)))

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter
open scoped Pointwise Topology symmDiff Classical
noncomputable section

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

theorem spectral_trace (h : A.IsHermitian) (j : ℕ) :
    (A^j).trace = ∑ i, (h.eigenvalues i)^j := by
  have eq := h.spectral_theorem
  rw [RCLike.ofReal_real_eq_id,Function.id_comp] at eq
  conv_lhs => rw [eq,← map_pow,diagonal_pow,Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_comm,← Matrix.mul_assoc,Unitary.coe_star_mul_self,Matrix.one_mul,
    trace_diagonal]
  simp only [Pi.pow_apply]

theorem conj_positive (p : A.PosSemidef) (U : unitary (Matrix ι ι ℝ)) :
    ((Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ)) U A).PosSemidef := by
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
  exact p.mul_mul_conjTranspose_same _

theorem eig_lower (h : A.IsHermitian) (B : ℝ) (lb : ∀ x : ι → ℝ,
    -(B*(x ⬝ᵥ x)) ≤ x ⬝ᵥ A *ᵥ x) (i : ι) : -B ≤ h.eigenvalues i := by
  have p : (A + B • (1 : Matrix ι ι ℝ)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (h.add (isHermitian_one.smul
      (show IsSelfAdjoint B from star_trivial _))) fun x => ?_
    rw [star_trivial,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
    linarith only [lb x]
  have g := conj_positive p (star h.eigenvectorUnitary)
  rw [map_add,map_smul,map_one,h.conjStarAlgAut_star_eigenvectorUnitary,
    RCLike.ofReal_real_eq_id,Function.id_comp] at g
  have v := g.diag_nonneg (i := i)
  rw [Matrix.add_apply,diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul] at v
  linarith

theorem eig_upper (h : A.IsHermitian) (D : ℝ) (hi : ∀ i, h.eigenvalues i ≤ D)
    (x : ι → ℝ) : x ⬝ᵥ A *ᵥ x ≤ D*(x ⬝ᵥ x) := by
  have p : (D • (1 : Matrix ι ι ℝ) - diagonal h.eigenvalues).PosSemidef := by
    rw [← diagonal_one,← diagonal_smul,diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    simpa using sub_nonneg.mpr (hi i)
  have g := conj_positive p h.eigenvectorUnitary
  have eq := h.spectral_theorem
  rw [RCLike.ofReal_real_eq_id,Function.id_comp] at eq
  rw [map_sub,map_smul,map_one,← eq] at g
  have v := g.dotProduct_mulVec_nonneg x
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at v
  linarith

theorem odd_spectral (h : A.IsHermitian) {B R : ℝ} {j : ℕ} (o : Odd j)
    (z : (A^j).trace = 0) (p : 0 ≤ B) (m : (Fintype.card ι:ℝ) ≤ R^j)
    (lb : ∀ x : ι → ℝ, -(B*(x ⬝ᵥ x)) ≤ x ⬝ᵥ A *ᵥ x)
    (x : ι → ℝ) : x ⬝ᵥ A *ᵥ x ≤ R*B*(x ⬝ᵥ x) := by
  rw [spectral_trace h] at z
  refine eig_upper h _ (fun i => o.pow_le_pow.mp ?_) x
  have t (l : ι) (_ : l ∈ (univ : Finset ι)) : 0 ≤ h.eigenvalues l ^ j + B^j := by
    have q := o.pow_le_pow.mpr (eig_lower h B lb l)
    rw [o.neg_pow] at q
    linarith
  have e := single_le_sum t (mem_univ i)
  rw [sum_add_distrib,z,sum_const,nsmul_eq_mul,card_univ,zero_add] at e
  rw [mul_pow]
  exact (le_add_of_nonneg_right (pow_nonneg p j)).trans
    (e.trans (mul_le_mul_of_nonneg_right m (pow_nonneg p j)))

end
end GoldbachResearchWide.PF06.Balance
