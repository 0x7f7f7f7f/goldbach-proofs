import Conjectures.TriangleLogSaving.Zc03.Defs
import Conjectures.Goldbach.ZetaZeroCountExplicit

/- Explicit window counts via ZetaZeroCountExplicit. The summation by finite
fibres and the small-height estimate are adapted from ZE01 by allezgavin. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace ZC

private def valZ (z : ℂ) : ℝ := analyticOrderNatAt riemannZeta z
private def mainZ (T : ℝ) := T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))

private lemma diff_main {L T : ℝ} (hl : 3 ≤ L) (ht : L ≤ T) :
    mainZ T - mainZ L ≤ (T-L)*(Real.log T+1) := by
  let a := 2*Real.pi
  let d := a*Real.exp 1
  have ha : 1 ≤ a := by unfold a; linarith [Real.pi_gt_three]
  have hd : 1 ≤ d := one_le_mul_of_one_le_of_one_le ha (Real.one_le_exp (by norm_num))
  have ha' : 0 < a := by linarith
  have hd' : 0 < d := by linarith
  have hl' : 0 < L := by linarith
  have ht' : 0 < T := by linarith
  have hlog : Real.log (T/d) ≤ Real.log T :=
    Real.log_le_log (by positivity) (div_le_self ht'.le hd)
  have hm := Real.log_le_sub_one_of_pos (div_pos ht' hl')
  have hlast : L * Real.log (T/L) ≤ T-L := by
    have h := mul_le_mul_of_nonneg_left hm hl'.le
    rwa [mul_sub,mul_div_cancel₀ _ hl'.ne',mul_one] at h
  have hEst : (T-L) * Real.log (T/d) + L * Real.log (T/L) ≤ (T-L)*(Real.log T+1) := by
    rw [mul_add (T-L),mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr ht)) hlast
  have hu : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  calc
    mainZ T - mainZ L = ((T-L) * Real.log (T/d) + L * Real.log (T/L)) / a := by
      change T/a*Real.log (T/d) - L/a*Real.log (L/d) = _
      rw [Real.log_div ht'.ne' hd'.ne', Real.log_div hl'.ne' hd'.ne', Real.log_div ht'.ne' hl'.ne']
      ring
    _ ≤ ((T-L)*(Real.log T+1)) / a := div_le_div_of_nonneg_right hEst ha'.le
    _ ≤ _ := div_le_self (mul_nonneg (sub_nonneg.mpr ht) (by linarith)) ha

private lemma window {g : ℝ} (A : Finset (Roots g)) {L T : ℝ}
    (hl : 3 ≤ L) (ht : L ≤ T) (hw : ∀ y ∈ A, L < y.val ∧ y.val ≤ T) :
    ∑ y ∈ A, (mu y.val : ℝ) ≤ (T-L)*(Real.log T+1) + Real.log T + 10 := by
  classical
  obtain ⟨Z,hZ,hz⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T (hl.trans ht)
  obtain ⟨W,hW,hwc⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit L hl
  rw [Nat.cast_sum] at hz hwc
  have hs : W ⊆ Z := by
    intro s h
    obtain ⟨a,b,c,d,e⟩ := (hW s).mp h
    exact (hZ s).mpr ⟨a,b,c,d.trans ht,e⟩
  let k (y : Roots g) := rho y.val
  have hk (y : Roots g) : (k y).im = y.val := by norm_num [k,rho,atI]
  have ki : Function.Injective k := by
    intro x y he
    exact Subtype.ext (by rw [← hk x,← hk y, he])
  have hsub : A.image k ⊆ Z \ W := by
    intro z hz'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz'
    obtain ⟨hlo,hup⟩ := hw y hy
    have hr : (k y).re = 1/2 := by norm_num [k,rho,atI]
    rw [Finset.mem_sdiff, hZ, hW, hk, hr]
    exact ⟨⟨by norm_num, by norm_num,y.property.1.1,hup,y.property.1.2⟩,
      fun h => hlo.not_ge h.2.2.2.1⟩
  calc
    _ = ∑ z ∈ A.image k, valZ z := (sum_image (f := valZ) ki.injOn).symm
    _ ≤ ∑ z ∈ Z \ W, valZ z :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold valZ; positivity)
    _ = (∑ z ∈ Z, valZ z) - ∑ z ∈ W, valZ z := sum_sdiff_eq_sub hs
    _ ≤ _ := by
      have hd := diff_main hl ht
      unfold mainZ at hd
      unfold valZ
      linarith only [hd, (abs_le.mp hz).2,(abs_le.mp hwc).1,
        Real.log_le_log (by linarith : 0 < L) ht,Real.log_nonneg (by linarith : 1 ≤ T)]


private lemma smallTotal (T : ℝ) (hT : 3 ≤ T) :
    ∃ Z : Finset ℂ, (∀ y, hit y → y ≤ T → rho y ∈ Z) ∧
      ∑ s ∈ Z, valZ s ≤ 10 * T^2 := by
  obtain ⟨Z,hz,hs⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  refine ⟨Z, ?_, ?_⟩
  · intro y hy hu
    have a : (rho y).re = 1/2 := by norm_num [rho, atI]
    have b : (rho y).im = y := by norm_num [rho, atI]
    rw [hz,a,b]
    exact ⟨by norm_num,by norm_num,hy.1,hu,hy.2⟩
  have h1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h2 : 1 ≤ 2 * Real.pi * Real.exp 1 := one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by norm_num))
  have ha : 0 ≤ T / (2 * Real.pi) := div_nonneg (by linarith) (by linarith)
  have hb := div_le_self (by linarith : 0 ≤ T) h1
  have hc : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ T := by
    linarith [Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < T) (by linarith : 0 < 2*Real.pi*Real.exp 1)),
      div_le_self (by linarith : 0 ≤ T) h2]
  have hd : T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ T*T :=
    (mul_le_mul_of_nonneg_left hc ha).trans (mul_le_mul_of_nonneg_right hb (by linarith))
  rw [Nat.cast_sum] at hs
  unfold valZ
  nlinarith [(abs_le.mp hs).2, Real.log_le_sub_one_of_pos (by linarith : 0 < T)]


private lemma shellTotal {g x n : ℝ} (hx : 0 ≤ x) (hn : 3 ≤ n) (A : Finset (Roots g))
    (hb : ∀ y ∈ A, |x-y.val| < n) :
    ∑ y ∈ A, (mu y.val : ℝ) ≤ 100*n^2*(1+Real.log (1+x)) := by
  classical
  have hz := Real.log_nonneg (by linarith : 1 ≤ 1+x)
  have ht : 3 ≤ x+n := by linarith
  by_cases hl : 3 ≤ x-n
  · have hu := window A hl (show x-n ≤ x+n by linarith) (by
      intro y hy
      obtain ⟨hc,hd⟩ := abs_lt.mp (hb y hy)
      constructor <;> linarith)
    have hlog : Real.log (x+n) ≤ Real.log (1+x) + n := by
      have h : 0 < x+n := by linarith
      have t : x+n ≤ (1+x)*n := by nlinarith
      have hm := Real.log_le_log h t
      rw [Real.log_mul (by linarith) (by linarith)] at hm
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < n)]
    have h1 : 1 ≤ n^2 := by nlinarith
    have h2 : n ≤ n^2 := by nlinarith
    apply hu.trans
    nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ n by linarith),
      mul_le_mul_of_nonneg_right h1 hz, mul_le_mul_of_nonneg_right h2 hz]
  · obtain ⟨Z,hZ,h⟩ := smallTotal (x+n) ht
    let k (y : Roots g) := rho y.val
    have hk (y : Roots g) : (k y).im = y.val := by norm_num [k,rho,atI]
    have ki : Function.Injective k := by
      intro p q he
      exact Subtype.ext (by rw [← hk p,← hk q, he])
    calc
      _ = ∑ z ∈ A.image k, valZ z := (sum_image (f := valZ) ki.injOn).symm
      _ ≤ ∑ z ∈ Z, valZ z := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; unfold valZ; positivity)
        intro z h'
        obtain ⟨y,hy,rfl⟩ := mem_image.mp h'
        exact hZ _ y.property.1 (by linarith [(abs_lt.mp (hb y hy)).1])
      _ ≤ _ := h.trans (by
        have hm : (x+n)^2 ≤ (3*n)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
        nlinarith [mul_nonneg (sq_nonneg n) hz])

private def bill (n : ℕ) : ℝ :=
  100 * Real.exp (3/10) * ((n:ℝ)^2 * Real.exp (-(1/10)*(n:ℝ)))

private lemma bill_sum : Summable bill :=
  (Real.summable_pow_mul_exp_neg_nat_mul 2 (by norm_num : (0:ℝ)<1/10)).mul_left _

private lemma mass_sum {g x : ℝ} (hx : 0 ≤ x) (A : Finset (Roots g)) :
    ∑ y ∈ A, (mu y.val:ℝ) * weight (x-y.val) ≤ (∑' n, bill n)*(1+Real.log (1+x)) := by
  classical
  let m (y : Roots g) := ⌊|x-y.val|⌋₊ + 3
  have hz := Real.log_nonneg (by linarith : 1 ≤ 1+x)
  rw [← sum_fiberwise_of_maps_to (g := m) (fun i hi => mem_image_of_mem m hi)]
  have hs := bill_sum.sum_le_tsum (A.image m) (by intros; unfold bill; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ 1+Real.log (1+x)))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  have h3 : (3 : ℝ) ≤ n := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp hn
    unfold m
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌊|x-s.val|⌋₊]
  let B := A.filter fun y => m y = n
  have hc (y : Roots g) (hy : y ∈ B) :
      (n:ℝ)-3 ≤ |x-y.val| ∧ |x-y.val| < n := by
    rw [← (mem_filter.mp hy).2]
    unfold m
    push_cast
    constructor <;> linarith [Nat.floor_le (abs_nonneg (x-y.val)), Nat.lt_floor_add_one |x-y.val|]
  calc
    _ ≤ ∑ y ∈ B, (mu y.val:ℝ) * Real.exp (-((n:ℝ)-3)/10) := by
      refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith [(hc y hy).1]
    _ ≤ 100*(n:ℝ)^2*(1+Real.log (1+x)) * Real.exp (-((n:ℝ)-3)/10) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (shellTotal hx h3 B fun y hy => (hc y hy).2) (Real.exp_pos _).le
    _ = bill n * (1+Real.log (1+x)) := by
      rw [show -((n:ℝ)-3)/10 = 3/10 + -(1/10)*(n:ℝ) by ring, Real.exp_add]
      unfold bill
      ring

theorem localMass : ∃ C : ℝ, 0 < C ∧ ∀ (g x : ℝ), 0 ≤ x →
    Summable (fun y : Roots g => (mu y.val : ℝ) * weight (x-y.val)) ∧
    ∀ A : Finset (Roots g), ∑ y ∈ A, (mu y.val:ℝ) * weight (x-y.val) ≤ C*(1+Real.log (1+x)) := by
  refine ⟨1 + |∑' n, bill n|, by positivity, fun g x hx => ⟨?_,?_⟩⟩
  · exact summable_of_sum_le (fun y => by unfold weight; positivity) (mass_sum hx)
  · intro A
    exact (mass_sum hx A).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (∑' n, bill n)])
      (by linarith [Real.log_nonneg (by linarith : 1 ≤ 1+x)]))
end ZC
