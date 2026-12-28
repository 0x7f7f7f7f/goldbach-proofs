import Conjectures.Goldbach.Ogp01PrimeMass.Book005AngleLaw
import Conjectures.Goldbach.Ogp01PrimeMass.Book006PrimeMass
-- SPDX-License-Identifier: Apache-2.0
open Ogp01PrimeMassProof.SieveIntegrals

namespace Ogp01PrimeMassProof

-- PrimeMass.Semi.WindowComparison
section
open Finset Real MeasureTheory
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
theorem live_prime_size {d : ℕ} {y : ℝ} {p : ℕ} {b : Bool} (hp : 2 ≤ p)
    (h : 0 < terminalRow d b (y/p) p) : y ≤ (p:ℝ)^(d+3) := by
  by_contra! hn
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hh : (p:ℝ)^((d+1)+1) < y/p := (lt_div_iff₀ hp0).mpr (by simpa only [pow_succ _ (d+2)] using hn)
  have hT := terminal_support (d+1) p b hh
  unfold terminalRow at h
  rw [hT] at h
  linarith only [h,terminal_nonneg d b (y/p) p]
theorem prime_window_scaled : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Finset ℕ) (m n : ℕ) (L K : ℝ) (g : ℝ → ℝ),
    2 ≤ m → m ≤ n → S ⊆ Ioc m n → (∀ p ∈ S, p.Prime ∧ min p (Halves.label p) = 3) →
    1+log n ≤ L → L ≤ K*log m →
    Continuous g → Antitone g → (∀ v, 0 ≤ g v) →
    let W (p : ℕ) := g (SieveIntegrals.sieveCoordinate L p)/sqrt (L-log p)
    (∑ p ∈ S, W p / ((p:ℝ)-1))*sqrt L ≤
      (∫ v in SieveIntegrals.sieveCoordinate L n..SieveIntegrals.sieveCoordinate L m, g v/sqrt (1+v^2)) +
      (C*K*g 0)/sqrt L := by
  obtain ⟨C,hC,H⟩ := prime_kernel_upper
  refine ⟨C,hC,?_⟩
  intro S m n L K g hm hmn hS hpr hgap hK hc hanti hpos
  have hml := log_pos (show (1:ℝ)< m by exact_mod_cast (show 1< m by omega))
  have hmn' := log_le_log (by exact_mod_cast (show 0< m by omega) : 0<(m:ℝ)) (show (m:ℝ)≤n by exact_mod_cast hmn)
  have hL : 0<L := by linarith
  have hs := sqrt_pos.mpr hL
  let W (p : ℕ) := g (SieveIntegrals.sieveCoordinate L p)/sqrt (L-log p)
  have h0 (p : ℕ) : 0 ≤ W p := div_nonneg (hpos _) (sqrt_nonneg _)
  have hQ := H m n L g hm hmn (by linarith) hc.continuousOn (hanti.antitoneOn _) (fun v _ => hpos v)
  have hsum : (∑ p ∈ S, W p/((p:ℝ)-1)) ≤ ∑ p ∈ Ioc m n, primeDensity p*W p := by
    calc
      _ = ∑ p ∈ S, primeDensity p*W p := sum_congr rfl (fun p hp => by
        simp [primeDensity,hpr p hp,div_eq_mul_inv,mul_comm])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => by
        apply mul_nonneg _ (h0 _)
        unfold primeDensity; split_ifs with h
        · have h1 : (1:ℝ)<p := by exact_mod_cast h.1.one_lt
          positivity
        · rfl)
  have hW : W n ≤ g 0 := by
    apply (div_le_self (hpos _) (Real.le_sqrt_of_sq_le (by linarith : (1:ℝ)^2 ≤ L-log n))).trans
    exact hanti (sqrt_nonneg _)
  have herr : C/log m ≤ (C*K)/L := by
    apply (div_le_div_iff₀ hml hL).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hK hC.le]
  have herr' : (C/log m)*W n ≤ (C*K/L)*g 0 :=
    mul_le_mul herr hW (h0 n) ((div_nonneg hC.le hml.le).trans herr)
  have he := mul_le_mul_of_nonneg_right (hsum.trans hQ) hs.le
  dsimp only at he ⊢
  rw [add_mul,div_mul_cancel₀ _ hs.ne'] at he
  have he' := mul_le_mul_of_nonneg_right herr' hs.le
  have hh : (C*K/L*g 0)*sqrt L = C*K*g 0/sqrt L := by
    apply (eq_div_iff hs.ne').mpr
    rw [mul_assoc _ (sqrt L),←sq,Real.sq_sqrt hL.le]; field_simp
  exact he.trans (add_le_add le_rfl (he'.trans_eq hh))
structure LiveWindow (S : Finset ℕ) (L K : ℝ) where
  m : ℕ
  n : ℕ
  hm : 2 ≤ m
  hmn : m ≤ n
  sub : S ⊆ Ioc m n
  first_mem : m+1 ∈ S
  last_mem : n ∈ S
  scale : L ≤ K*log m
theorem live_window {d : ℕ} {b : Bool} {y : ℝ} {z : ℕ} {S : Finset ℕ}
    (hy : 1 ≤ y) (hn : S.Nonempty) (hS : S ⊆ nextPrimes b y z)
    (hpos : ∀ p ∈ S, 0 < terminalRow d (!b) (y/p) p) :
    Nonempty (LiveWindow S (1+log y) (2*(d+3:ℝ)+2)) := by
  let a := S.min' hn
  let n := S.max' hn
  let m := a-1
  have ha := S.min'_mem hn
  have ha' := (mem_filter.mp (mem_filter.mp (hS ha)).1).2.2
  change min a (Halves.label a) = 3 at ha'
  have hm : 2 ≤ m := by dsimp [m]; omega
  have he : m+1 = a := by dsimp [m]; omega
  have hap := live_prime_size (show 2≤a by omega) (hpos a ha)
  have ha0 : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have hy0 : 0<y := by linarith
  have hl := log_le_log hy0 hap
  rw [log_pow] at hl
  push_cast at hl
  have hm0 : (2:ℝ)≤ m := by exact_mod_cast hm
  have ha2 : (a:ℝ) ≤ (m:ℝ)^2 := by
    have he' : (m:ℝ)+1=a := by exact_mod_cast he
    nlinarith
  have hlog := log_le_log ha0 ha2
  rw [log_pow] at hlog
  norm_num1 at hlog
  have hml : 1/2 ≤ log m := by
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hm0,Real.log_two_gt_d9]
  have han := S.min'_le n (S.max'_mem hn)
  refine ⟨⟨m,n,hm,by change a≤n at han; omega,?_,he ▸ ha,S.max'_mem hn,?_⟩⟩
  · intro p hp
    exact mem_Ioc.mpr ⟨by have := S.min'_le p hp; change a≤p at this; omega,S.le_max' p hp⟩
  · nlinarith only [hl,mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ)≤(d:ℝ)+3),hml]
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.WindowGeometry
section
open Finset Real MeasureTheory
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
open ContinuousMass
def rowFloor (b : Bool) : ℝ := if b then 1 else 0
theorem window_geometry {b : Bool} {y : ℝ} {z : ℕ} {S : Finset ℕ} {K : ℝ}
    (_hy : 1 ≤ y) (valid : b = false → (z:ℝ) ≤ y) (hS : S ⊆ nextPrimes b y z)
    (w : LiveWindow S (1+log y) K) :
    let L := 1+log y
    let u := SieveIntegrals.sieveCoordinate L w.n
    let v := SieveIntegrals.sieveCoordinate L w.m
    1+log w.n ≤ L ∧ u ≤ v ∧ v ≤ sqrt K ∧
      rowStart (rowFloor b) (sqrt (L/log z)) ≤ u := by
  let L := 1+log y
  let m := w.m
  let n := w.n
  have hn' := hS w.last_mem
  obtain ⟨hn2,hny,_⟩ := child_valid valid hn'
  obtain ⟨hnp,hncase⟩ := mem_filter.mp hn'
  have hm1 : (1:ℝ)< m := by exact_mod_cast (show 1<w.m by have := w.hm; omega)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<w.n by omega)
  have hlm := log_pos hm1
  have hm0 := zero_lt_one.trans hm1
  have hmn := log_le_log hm0 (show (m:ℝ)≤n by exact_mod_cast w.hmn)
  have hln := hlm.trans_le hmn
  have hnz := log_le_log hn0 (show (n:ℝ)≤z by exact_mod_cast (mem_range.mp (mem_filter.mp hnp).1).le)
  have hly := log_le_log hn0 ((one_le_div hn0).mp hny)
  have hL : 0<L := by dsimp [L]; linarith [log_nonneg _hy]
  have hx : 0 ≤ L/log z := div_nonneg hL.le (hln.le.trans hnz)
  refine ⟨by change 1+log n ≤ 1+log y; linarith, sqrt_le_sqrt (sub_le_sub_right (div_le_div_of_nonneg_left hL.le hlm hmn) _),
    sqrt_le_sqrt (by have H := (div_le_iff₀ hlm).mpr w.scale; change L/log m-1 ≤ K; linarith),?_⟩
  unfold rowStart
  rw [max_eq_right (sqrt_nonneg _),sq_sqrt hx]
  apply max_le _ (sqrt_le_sqrt (sub_le_sub_right (div_le_div_of_nonneg_left hL.le hln hnz) _))
  cases b with
  | false => exact sqrt_nonneg _
  | true =>
    have h := log_le_log (by positivity : 0<(n:ℝ)^2) (hncase.resolve_left (by decide)).le
    rw [Real.log_pow] at h
    norm_num1 at h
    apply le_sqrt_of_sq_le
    have hr : (2:ℝ) ≤ L/log n := (le_div_iff₀ hln).mpr (by dsimp [L]; linarith)
    change (1:ℝ)^2 ≤ L/log n-1
    linarith
theorem residual_window {y Y K : ℝ} {S : Finset ℕ} (hy : 1 ≤ y) (hY : 1 ≤ Y)
    (w : LiveWindow S (1+log y) K) (hsmall : y/(w.m+1:ℕ) ≤ Y) :
    SieveIntegrals.sieveCoordinate (1+log y) w.m ≤ sqrt ((1+log Y+log 2)*K)/sqrt (1+log y) := by
  let m := w.m
  let L := 1+log y
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast w.hm
  have hm1 : 1 < (m:ℝ) := by linarith
  have hm0 := zero_lt_one.trans hm1
  have hl := log_pos hm1
  have hy0 : 0<y := by linarith
  have hL : 0<L := by dsimp [L]; linarith [log_nonneg hy]
  have hL' := w.scale
  change L ≤ K*log m at hL'
  have hK : 0 ≤ K := by by_contra! h; linarith [mul_neg_of_neg_of_pos h hl]
  have hmplus : (0:ℝ) < m+1 := by positivity
  have hr := log_le_log (div_pos hy0 hmplus) (show y/((m:ℝ)+1) ≤ Y by exact_mod_cast hsmall)
  rw [log_div hy0.ne' hmplus.ne'] at hr
  have hm' := log_le_log hmplus (show (m:ℝ)+1 ≤ 2*m by linarith)
  rw [log_mul (by norm_num) hm0.ne'] at hm'
  let A := 1+log Y+log 2
  have hA : 0 ≤ A := by dsimp [A]; linarith [log_nonneg hY,Real.log_two_gt_d9]
  have hh : L-log m ≤ A := by dsimp [A,L]; linarith
  unfold SieveIntegrals.sieveCoordinate
  rw [←sqrt_div (mul_nonneg hA hK)]
  apply sqrt_le_sqrt
  rw [div_sub_one hl.ne']
  apply (div_le_div_iff₀ hl hL).mpr
  calc
    _ ≤ A*L := mul_le_mul_of_nonneg_right hh hL.le
    _ ≤ _ := (mul_le_mul_of_nonneg_left hL' hA).trans_eq (by ring)
theorem scaled_child_windows : ∃ C : ℝ, 0<C ∧ ∀ {b : Bool} {y : ℝ} {z d : ℕ}
    {S : Finset ℕ} {K : ℝ}, 1 ≤ y → (b = false → (z:ℝ) ≤ y) →
    S ⊆ nextPrimes b y z → ∀ (w : LiveWindow S (1+log y) K) (g : ℝ → ℝ),
    Continuous g → Antitone g → (∀ v, 0 ≤ g v) →
    (∀ p ∈ S, terminalRow d (!b) (y/p) p * sqrt (1+log (y/p)) ≤
        g (sqrt ((1+log (y/p))/log p))) →
    let L := 1+log y
    (∑ p ∈ S, terminalRow d (!b) (y/p) p / ((p:ℝ)-1))*sqrt L ≤
      (∫ v in SieveIntegrals.sieveCoordinate L w.n..SieveIntegrals.sieveCoordinate L w.m, g v/sqrt (1+v^2)) +
        C*K*g 0/sqrt L := by
  obtain ⟨C,hC,H⟩ := prime_window_scaled
  refine ⟨C,hC,?_⟩
  intro b y z d S K hy valid hS w g hc hanti h0 hrow
  have geo := window_geometry hy valid hS w
  have hpr (p : ℕ) (hp : p ∈ S) := (mem_filter.mp (mem_filter.mp (hS hp)).1).2
  have hh := H S w.m w.n (1+log y) K g w.hm w.hmn w.sub hpr geo.1 w.scale hc hanti h0
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply sum_le_sum
  intro p hp
  obtain ⟨h2,hyp,_⟩ := child_valid valid (hS hp)
  have h1 : 1<(p:ℝ) := by exact_mod_cast (show 1<p by omega)
  have hp0 := zero_lt_one.trans h1
  have hy0 : 0<y := by linarith
  have he : (1+log y)-log p = 1+log (y/p) := by rw [log_div hy0.ne' hp0.ne']; ring
  have hv : SieveIntegrals.sieveCoordinate (1+log y) p = sqrt ((1+log (y/p))/log p) := by
    unfold SieveIntegrals.sieveCoordinate
    rw [div_sub_one (log_pos h1).ne',he]
  apply div_le_div_of_nonneg_right _ (by linarith)
  dsimp only
  rw [hv,he]
  exact (le_div_iff₀ (sqrt_pos.mpr (by linarith [log_nonneg hyp]))).mpr (hrow p hp)
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.FirstComparison
section
open Filter Finset Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
open ContinuousMass
def RowApprox (c : ℝ) (d : ℕ) (b : Bool) (h : Row) := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ y : ℝ in atTop, ∀ z : ℕ, 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
      terminalRow d b y z * sqrt (1+log y) ≤
        c*h.f (sqrt ((1+log y)/log z)) + ε
theorem first_comparison {c : ℝ} (hc : 0<c)
    (hlim : Tendsto (fun z : ℕ => sieveEuler z*sqrt (log z)) atTop (nhds c)) :
    RowApprox c 0 true triangle := by
  intro ε hε
  let δ := min 1 (ε/(c+7))
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left .. 
  have hδε : δ*(c+7) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) δ hδ)
  have hratio : Tendsto (fun y : ℝ => sqrt (2+2/log y)) atTop (nhds (sqrt 2)) := by
    have hh : Tendsto (fun y : ℝ => 2/log y) atTop (nhds 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=(2:ℝ))).add hh))
  filter_upwards [eventually_ge_atTop (max 4 (((N:ℝ)+1)^2)),
    hratio.eventually_lt_const (show sqrt 2 < sqrt 2+δ by linarith)] with y hy hrat
  intro z hz _
  have hy4 := (le_max_left ..).trans hy
  have hyN := (le_max_right ..).trans hy
  have hy0 : 0<y := by linarith
  have hly := log_pos (show 1<y by linarith)
  let w := ⌈sqrt y⌉₊
  have hw : sqrt y ≤ (w:ℝ) := Nat.le_ceil _
  have hw2 : (2:ℝ)≤w := (le_sqrt_of_sq_le (by linarith)).trans hw
  have hwN : N ≤ w := by
    have h := (le_sqrt_of_sq_le hyN).trans hw
    exact_mod_cast (show (N:ℝ) ≤ w by linarith)
  let L := 1+log y
  have hL : 0<L := by dsimp [L]; linarith
  let x (t : ℕ) := sqrt (L/log t)
  have he : terminalRow 0 true y z = sieveEuler (min z w)-sieveEuler z := by
    change terminalMass 1 true y z - 0 = _
    simpa only [sub_zero] using first_upper_terminal y z
  by_cases hez : z≤w
  · rw [he,min_eq_left hez,sub_self,zero_mul]
    exact add_nonneg (mul_nonneg hc.le (triangle.nonneg _)) hε.le
  have hwz := le_of_not_ge hez
  have hw0 : 0<(w:ℝ) := by linarith
  have hlogw := log_pos (show (1:ℝ)<w by linarith)
  have hlogz := log_le_log hw0 (show (w:ℝ)≤z by exact_mod_cast hwz)
  have hlogw' := log_le_log (sqrt_pos.mpr hy0) hw
  rw [log_sqrt hy0.le] at hlogw'
  have hxw : x w ≤ sqrt 2+δ := by
    apply (sqrt_le_sqrt _).trans hrat.le
    apply (div_le_iff₀ hlogw).mpr
    have heq : (2+2/log y)*(log y/2) = L := by dsimp [L]; field_simp; ring
    exact heq ▸ mul_le_mul_of_nonneg_left hlogw' (by positivity : (0:ℝ)≤2+2/log y)
  have hxz := sqrt_le_sqrt (div_le_div_of_nonneg_left hL.le hlogw hlogz)
  change x z ≤ x w at hxz
  have h3 : x w ≤ 3 := by linarith [show sqrt (2:ℝ) ≤ 2 from sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩]
  have hmul (t : ℕ) (h : 0<log t) : sqrt (log t) * x t = sqrt L := by
    dsimp [x]; rw [sqrt_div hL.le]; field_simp [(sqrt_pos.mpr h).ne']
  have hUp := (abs_lt.mp (by simpa only [Real.dist_eq] using hN w hwN)).2
  have hLo := (abs_lt.mp (by simpa only [Real.dist_eq] using hN z (hwN.trans hwz))).1
  have h1 : sieveEuler w *sqrt L ≤ (c+δ)*x w := by
    rw [←hmul w hlogw,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
  have h2 : (c-δ)*x z ≤ sieveEuler z *sqrt L := by
    rw [←hmul z (hlogw.trans_le hlogz),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
  rw [he,min_eq_right hwz,sub_mul]
  change _ ≤ c * max 0 (sqrt 2-max 0 (x z)) + ε
  rw [max_eq_right (show 0 ≤ x z from sqrt_nonneg _)]
  have htriangle := mul_le_mul_of_nonneg_left (le_max_right 0 (sqrt 2-x z)) hc.le
  nlinarith only [h1,h2,htriangle,hδε,mul_le_mul_of_nonneg_left hxw hc.le,
    mul_le_mul_of_nonneg_left h3 hδ.le,mul_le_mul_of_nonneg_left (hxz.trans h3) hδ.le,hδ.le]
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.RowComparison
section
open Filter Finset Real MeasureTheory
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
open ContinuousMass
private theorem unit_kernel {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    (∫ t in u..v, 1/sqrt (1+t^2)) ≤ v := by
  have hc : Continuous (fun t : ℝ => 1/sqrt (1+t^2)) := continuous_const.div (by fun_prop) (fun x => (sqrt_pos.mpr (by positivity)).ne')
  have H := intervalIntegral.integral_mono_on hv (hc.intervalIntegrable u v)
    (continuous_const.intervalIntegrable u v : IntervalIntegrable (fun _ => (1:ℝ)) volume u v)
    (fun t _ => (div_le_one (sqrt_pos.mpr (by positivity))).mpr
      (le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])))
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at H
  linarith
private theorem major_kernel (h : Row) {a x u v c δ : ℝ} (hc : 0≤c) (hd : 0≤δ)
    (hu0 : 0≤u) (hu : rowStart a x ≤ u) (hv : u≤v) :
    (∫ t in u..v, (c*h.f t+δ)/sqrt (1+t^2)) ≤ c*(h.next a).f x + δ*v := by
  have hcont : Continuous (fun t : ℝ => 1/sqrt (1+t^2)) := continuous_const.div (by fun_prop) (fun x => (sqrt_pos.mpr (by positivity)).ne')
  have he : (∫ t in u..v, (c*h.f t+δ)/sqrt (1+t^2)) =
      c*(∫ t in u..v, h.density t) + δ*(∫ t in u..v, 1/sqrt (1+t^2)) := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add ((h.cont_density.const_mul c).intervalIntegrable ..)
        ((hcont.const_mul δ).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    intro t _
    unfold Row.density radius; ring
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left (kernel_le_next h hu hv) hc)
    (mul_le_mul_of_nonneg_left (unit_kernel hu0 hv) hd)
private theorem degree_bound (d : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ),
    1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) → terminalRow d b y z*sqrt (1+log y) ≤ B := by
  obtain ⟨B,hB,H⟩ := finite_rows_bound d
  refine ⟨B,hB,?_⟩
  intro b y z hy hz valid
  have hL : 0<1+log y := by linarith [log_nonneg hy]
  have hs := sqrt_pos.mpr hL
  have hW : treeWeight b y z * sqrt (1+log y) ≤ 1 := by
    unfold treeWeight; dsimp only
    rw [div_mul_cancel₀ _ hs.ne']
    cases b with
    | false =>
      apply (div_le_one hL).mpr
      linarith [log_le_log (by exact_mod_cast (show 0<z by omega) : 0<(z:ℝ)) (valid rfl)]
    | true => exact (min_le_left ..).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_right (H b y z hy hz valid) hs.le).trans (by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hW hB).trans_eq (mul_one _))
theorem row_comparison_step {c : ℝ} (hc : 0<c) {d : ℕ} (b : Bool) (h : Row)
    (ih : RowApprox c d (!b) h) : RowApprox c (d+1) b (h.next (rowFloor b)) := by
  intro ε hε
  let K : ℝ := 2*(d+3:ℝ)+2
  have hK : 0<K := by dsimp [K]; positivity
  let δ := ε/(2*(sqrt K+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδε : δ * sqrt K ≤ ε/2 := by
    have hh : δ*(2*(sqrt K+1)) = ε := by dsimp [δ]; field_simp
    nlinarith only [hh,hδ.le]
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp (ih δ hδ)
  let Y := max 1 Y₀
  have hY := le_max_left (1:ℝ) Y₀
  obtain ⟨C,hC,Q⟩ := scaled_child_windows
  obtain ⟨B,hB,HB⟩ := degree_bound d
  let E := C*K*(c*h.f 0+δ)
  let F := B*sqrt ((1+log Y+log 2)*K)+C*K*B
  have hE : 0≤E := by dsimp [E]; have := h.nonneg 0; positivity
  have hF : 0≤F := by dsimp [F]; positivity
  have hGrow : Tendsto (fun y : ℝ => sqrt (1+log y)) atTop atTop := by
    exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ 1 Real.tendsto_log_atTop)
  have hzero : Tendsto (fun y : ℝ => (E+F)/sqrt (1+log y)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hGrow
  filter_upwards [eventually_ge_atTop (1:ℝ),hzero.eventually_lt_const (half_pos hε)] with y hy herr
  intro z hz valid
  let L := 1+log y
  let x := sqrt (L/log z)
  let R := h.next (rowFloor b)
  let live := (nextPrimes b y z).filter (fun (p : ℕ) => 0 < terminalRow d (!b) (y/p) p)
  let good := live.filter (fun (p : ℕ) => Y ≤ y/p)
  let bad := live.filter (fun (p : ℕ) => ¬Y ≤ y/p)
  let f (p : ℕ) := terminalRow d (!b) (y/p) p/((p:ℝ)-1)
  have he : terminalRow (d+1) b y z = (∑ p ∈ good, f p)+(∑ p ∈ bad, f p) := by
    rw [terminalRow_succ]
    change (∑ p ∈ nextPrimes b y z, f p) = _
    rw [sum_filter_add_sum_filter_not]
    symm
    apply sum_filter_of_ne
    intro p hp hn
    apply lt_of_le_of_ne (terminalRow_nonneg ..)
    intro he
    exact hn (by simp [f,←he])
  have hL : 0<L := by dsimp [L]; linarith [log_nonneg hy]
  have hR := R.nonneg x
  have hlive {p : ℕ} (hp : p ∈ live) := (mem_filter.mp hp).1
  have pos {p : ℕ} (hp : p ∈ live) := (mem_filter.mp hp).2
  have hg : (∑ p ∈ good, f p)*sqrt L ≤ c*R.f x + δ*sqrt K + E/sqrt L := by
    by_cases hem : good.Nonempty
    · have hS : good ⊆ nextPrimes b y z := fun p hp => hlive (mem_filter.mp hp).1
      obtain ⟨w⟩ := live_window hy hem hS (fun p hp => pos (mem_filter.mp hp).1)
      have geo := window_geometry hy valid hS w
      have hrow (p : ℕ) (hp : p ∈ good) := mem_filter.mp hp
      have q := Q hy valid hS w (fun t => c*h.f t+δ) ((continuous_const.mul h.cont).add continuous_const)
        (fun s t hst => add_le_add (mul_le_mul_of_nonneg_left (h.anti hst) hc.le) le_rfl)
        (fun t => add_nonneg (mul_nonneg hc.le (h.nonneg t)) hδ.le)
        (fun p hp => hY₀ (y/p) ((le_max_right ..).trans (hrow p hp).2) p
          (child_valid valid (hS hp)).1 (child_valid valid (hS hp)).2.2)
      apply q.trans
      apply add_le_add _ le_rfl
      exact (major_kernel h hc.le hδ.le (sqrt_nonneg _) geo.2.2.2 geo.2.1).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left geo.2.2.1 hδ.le))
    · rw [not_nonempty_iff_eq_empty.mp hem,sum_empty,zero_mul]
      positivity
  have hb : (∑ p ∈ bad, f p)*sqrt L ≤ F/sqrt L := by
    by_cases hem : bad.Nonempty
    · have hS : bad ⊆ nextPrimes b y z := fun p hp => hlive (mem_filter.mp hp).1
      obtain ⟨w⟩ := live_window hy hem hS (fun p hp => pos (mem_filter.mp hp).1)
      have geo := window_geometry hy valid hS w
      let u := SieveIntegrals.sieveCoordinate L w.n
      let v := SieveIntegrals.sieveCoordinate L w.m
      have hv := residual_window hy hY w (le_of_not_ge (mem_filter.mp w.first_mem).2)
      have q := Q hy valid hS w (fun _ => B) continuous_const antitone_const (fun _ => hB)
        (fun p hp => HB (!b) (y/p) p (child_valid valid (hS hp)).2.1
          (child_valid valid (hS hp)).1 (child_valid valid (hS hp)).2.2)
      have heq : (∫ t in u..v, B/sqrt (1+t^2)) = B*(∫ t in u..v, 1/sqrt (1+t^2)) := by
        rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
        intro t _; ring
      change _ ≤ (∫ t in u..v, B/sqrt (1+t^2)) + C*K*B/sqrt L at q
      rw [heq] at q
      exact q.trans ((add_le_add (mul_le_mul_of_nonneg_left ((unit_kernel (sqrt_nonneg _) geo.2.1).trans hv) hB) le_rfl).trans_eq
        (by dsimp [F]; ring))
    · rw [not_nonempty_iff_eq_empty.mp hem,sum_empty,zero_mul]; positivity
  change _ ≤ c*R.f x + ε
  rw [he,add_mul]
  change (E+F)/sqrt L < ε/2 at herr
  rw [add_div] at herr
  linarith only [hg,hb,hδε,herr]
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.Comparison
section
open Finset Filter Real
open scoped ENNReal
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
theorem diagonal_of_comparison
    (finiteDepth : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop,
      terminalMass (2*n) false D D ≤ sieveEuler D *
        ((∑ j ∈ range n, ContinuousMass.evenEndpoint j).toReal + ε))
    (remainder : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ᶠ D : ℕ in atTop,
      terminalMass D false D D - terminalMass (2*n) false D D ≤ ε*sieveEuler D) :
    ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop,
      -(η/Real.sqrt (Real.log D)) ≤ lowerMain D D := by
  obtain ⟨c,hc,hlim⟩ := sieveEuler_limit
  intro η hη
  let ε := η/(4*c)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨n,hn⟩ := remainder ε hε
  have hsum : (∑ j ∈ range n, ContinuousMass.evenEndpoint j) ≤ 1 := by
    rw [← ContinuousMass.endpoint_budget n]
    exact le_add_self
  have hr : (∑ j ∈ range n, ContinuousMass.evenEndpoint j).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top hsum).trans_eq ENNReal.toReal_one
  filter_upwards [hn,finiteDepth n ε hε,hlim.eventually_lt_const (show c < 2*c by linarith),
    eventually_ge_atTop (2:ℕ)] with D ht hf he hD
  have hS := sieveEuler_pos D
  have hd2 : 1 < D := by omega
  have hd := Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hd2 : (1:ℝ)<D))
  apply (diagonal_iff_terminal D hd2 _).mpr
  have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hr ε) hS.le
  have h2 : (2*ε)*sieveEuler D ≤ η/Real.sqrt (Real.log D) := by
    apply (le_div_iff₀ hd).mpr
    change sieveEuler D * Real.sqrt (Real.log D) < 2*c at he
    have h := mul_le_mul_of_nonneg_left he.le (show 0 ≤ 2*ε by positivity)
    have eq : 2*ε*(2*c) = η := by dsimp [ε]; field_simp; norm_num
    rw [eq] at h
    linarith only [h]
  linarith only [ht,hf,h1,h2]
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.FiniteDepth
section
open Filter Finset Real
open scoped ENNReal
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
open ContinuousMass
private noncomputable def realOdd : ℕ → Row
  | 0 => triangle
  | j+1 => ((realOdd j).next 0).next 1
private theorem odd_embed (j : ℕ) : oddRow j = embedRow 0 (realOdd j) := by
  induction j with
  | zero => exact first_eq_triangle
  | succ j ih =>
    rw [oddRow,ih,step_eq_real (by norm_num) (by norm_num),
      step_eq_real (by norm_num) (by norm_num)]
    rfl
private theorem even_embed (j : ℕ) : evenEndpoint j = ENNReal.ofReal (((realOdd j).next 0).f 1) := by
  rw [evenEndpoint,odd_embed,step_eq_real (by norm_num) (by norm_num),embedRow,ite_eq_left le_rfl]
private theorem row_zero_flip {d : ℕ} (b : Bool) (h : ∀ y z, terminalRow d (!b) y z = 0)
    (y : ℝ) (z : ℕ) : terminalRow (d+1) b y z = 0 := by simp [terminalRow_succ,h]
private theorem even_lower_zero (j : ℕ) (y : ℝ) (z : ℕ) : terminalRow (2*j) false y z = 0 := by
  induction j generalizing y z with
  | zero => simp [terminalRow,terminalMass]
  | succ j ih =>
    rw [show 2*(j+1) = (2*j+1)+1 by omega]
    apply row_zero_flip false
    intro yy zz
    exact row_zero_flip true ih yy zz
private theorem row_approx_odd {c : ℝ} (hc : 0<c) (start : RowApprox c 0 true triangle)
    (j : ℕ) : RowApprox c (2*j) true (realOdd j) := by
  induction j with
  | zero => exact start
  | succ j ih =>
    rw [show 2*(j+1) = (2*j+1)+1 by omega]
    exact row_comparison_step hc true _ (row_comparison_step hc false _ ih)
private theorem fixed_rows {c : ℝ} (hc : 0<c)
    (start : RowApprox c 0 true triangle) (n : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ D : ℕ in atTop, terminalMass (2*n) false D D * sqrt (1+log D) ≤
      c*(∑ j ∈ range n, evenEndpoint j).toReal+ε := by
  induction n generalizing ε with
  | zero => exact Eventually.of_forall (fun D => by simp [terminalMass,hε.le])
  | succ n ih =>
    let h := (realOdd n).next 0
    have approx : RowApprox c (2*n+1) false h :=
      row_comparison_step hc false _ (row_approx_odd hc start n)
    have HA := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (approx (ε/2) (half_pos hε))
    filter_upwards [ih (ε/2) (half_pos hε),HA,eventually_ge_atTop (2:ℕ)] with D hd hrow h2
    have hdlog := log_pos (show (1:ℝ)<D by exact_mod_cast (show 1<D by omega))
    have hx : 1 ≤ sqrt ((1+log D)/log D) := le_sqrt_of_sq_le ((le_div_iff₀ hdlog).mpr (by linarith))
    have hrow' := (hrow D h2 (fun _ => le_rfl)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (h.anti hx) hc.le) le_rfl)
    have hsum : (∑ j ∈ range n, evenEndpoint j) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun j _ => by rw [even_embed]; exact ENNReal.ofReal_ne_top)
    rw [sum_range_succ,even_embed,ENNReal.toReal_add hsum ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (h.nonneg 1)]
    have ht : terminalMass (2*(n+1)) false D D =
        terminalMass (2*n) false D D + terminalRow (2*n+1) false D D := by
      have hz := even_lower_zero n D D
      unfold terminalRow at hz ⊢
      rw [show 2*(n+1)=2*n+1+1 by omega]
      linarith
    rw [ht,add_mul,mul_add]
    change _ ≤ _ + c*h.f 1 + ε
    linarith only [hd,hrow']
theorem finiteDepth (n : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ D : ℕ in atTop, terminalMass (2*n) false D D ≤
      sieveEuler D*((∑ j ∈ range n, evenEndpoint j).toReal+ε) := by
  obtain ⟨c,hc,he⟩ := sieveEuler_limit
  let A := (∑ j ∈ range n, evenEndpoint j).toReal
  have H := fixed_rows hc (first_comparison hc he) n (ε*c/2) (by positivity)
  have he' := he.mul_const (A+ε)
  filter_upwards [H,he'.eventually_const_lt (show c*A+ε*c/2 < c*(A+ε) by nlinarith [mul_pos hε hc]),
    eventually_ge_atTop (2:ℕ)] with D hd hE h2
  have hdlog := log_pos (show (1:ℝ)<D by exact_mod_cast (show 1<D by omega))
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hdlog)
  calc
    _ ≤ terminalMass (2*n) false D D * sqrt (1+log D) := mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (by linarith)) (terminal_nonneg ..)
    _ ≤ _ := hd
    _ ≤ sieveEuler D*sqrt (log D)*(A+ε) := hE.le
    _ = _ := by ring
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.Remainder
section
open Filter Finset Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
theorem remainder (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, ∀ᶠ D : ℕ in atTop,
    terminalMass D false D D - terminalMass (2*n) false D D ≤ ε*sieveEuler D := by
  obtain ⟨m,A,hA,H⟩ := geometric_rows
  obtain ⟨c,hc,hlim⟩ := sieveEuler_limit
  let r := (39/40:ℝ)
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hzero : Tendsto (fun k : ℕ => 40*A*r^k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (40*A)
  obtain ⟨k,hk⟩ := (hzero.eventually_lt_const (show 0 < ε*(c/2) by positivity)).exists
  let n := m+k
  refine ⟨n,?_⟩
  filter_upwards [eventually_ge_atTop (2*n),eventually_ge_atTop (2:ℕ),
    hlim.eventually_const_lt (show c/2 < c by linarith)] with D hDn h2 hE
  have hd : (1:ℝ)<D := by exact_mod_cast (show 1<D by omega)
  have hlog := log_pos hd
  have hs := sqrt_pos.mpr hlog
  let W := treeWeight false D D
  have hW := treeWeight_nonneg (b:=false) hd.le (show 1≤D by omega)
  have hweight : W ≤ 1/sqrt (log D) := by
    change (log D/(1+log D))/sqrt (1+log D) ≤ _
    exact div_le_div₀ zero_le_one ((div_le_one (by linarith)).mpr (by linarith))
      hs (sqrt_le_sqrt (by linarith))
  have htail (t j : ℕ) : terminalMass (m+j+t) false D D - terminalMass (m+j) false D D ≤
      (40*A*r^j)*W := by
    induction t generalizing j with
    | zero => simpa using (mul_nonneg (show 0≤40*A*r^j by positivity) hW)
    | succ t ih =>
      have h := ih (j+1)
      have hrow := H j false D D hd.le h2 (fun _ => le_rfl)
      change terminalMass (m+j+1) false D D - terminalMass (m+j) false D D ≤ (A*r^j)*W at hrow
      rw [show m+(j+1)+t=m+j+(t+1) by omega,show m+(j+1)=m+j+1 by omega,pow_succ] at h
      have he : (40*A*(r^j*r))*W + (A*r^j)*W = (40*A*r^j)*W := by
        change (40*A*(r^j*(39/40)))*W + _ = _
        ring
      linarith only [h,hrow,he]
  let j := 2*n-m
  have hj : k ≤ j := by dsimp [j,n]; omega
  have hj' : m+j = 2*n := by dsimp [j,n]; omega
  have H' := htail (D-2*n) j
  rw [hj',Nat.add_sub_of_le hDn] at H'
  have hp := pow_le_pow_of_le_one hr0 hr1.le hj
  have hscale : 40*A*r^j ≤ ε*(c/2) := (mul_le_mul_of_nonneg_left hp (by positivity)).trans hk.le
  have hE' : c/2 ≤ sieveEuler D*sqrt (log D) := hE.le
  calc
    _ ≤ _ := H'
    _ ≤ (ε*(c/2))*W := mul_le_mul_of_nonneg_right hscale hW
    _ ≤ (ε*(c/2))*(1/sqrt (log D)) := mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = ε*((c/2)/sqrt (log D)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mpr hE') hε.le
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.Diagonal
section
open Finset Filter Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
theorem lower_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop,
      C * Real.sqrt ε / Real.sqrt (Real.log N) ≤ lowerMain (level ε N) (cutoff ε N) := by
  have diagonal := diagonal_of_comparison finiteDepth remainder
  obtain ⟨C,hC,hgain⟩ := lower_gain_over_endpoint
  refine ⟨C/2,by positivity,?_⟩
  intro ε he he'
  let η := C * Real.sqrt ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hD : Tendsto (level ε) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < 1/2-ε/4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hD.eventually (diagonal η hη),hgain ε he he',cutoff_geometry he he',eventually_ge_atTop (2:ℕ)]
    with N hdiag hstep hg hN
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hlog := Real.log_pos hn
  have hDlog := Real.log_pos (by exact_mod_cast hg.1 : (1:ℝ) < level ε N)
  have hpow : (N:ℝ)^(1/2-ε) ≤ level ε N := (Nat.le_ceil _).trans (by exact_mod_cast hg.2.1)
  have hscale := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hpow
  rw [Real.log_rpow (by linarith)] at hscale
  have h4 : Real.log N ≤ 4*Real.log (level ε N) := by
    nlinarith only [hscale,mul_nonneg (by linarith : 0 ≤ 1/4-ε) hlog.le]
  have hroot : Real.sqrt (Real.log N) ≤ 2*Real.sqrt (Real.log (level ε N)) := by
    have := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt (4:ℝ)=2 by norm_num] at this
  have hratio : η / Real.sqrt (Real.log (level ε N)) ≤ 2*η / Real.sqrt (Real.log N) := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hDlog) (Real.sqrt_pos.mpr hlog)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hroot hη.le]
  change -(η / Real.sqrt (Real.log (level ε N))) ≤ lowerMain (level ε N) (level ε N) at hdiag
  have hconst : (C/2)*Real.sqrt ε/Real.sqrt (Real.log N) =
      C*Real.sqrt ε/Real.sqrt (Real.log N) - 2*η/Real.sqrt (Real.log N) := by dsimp [η]; ring
  rw [hconst]
  linarith only [hratio,hdiag,hstep]
end IwaniecShift.Mixed
end

-- PrimeMass.Colour
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open IwaniecShift.Mixed
variable (Q : Quad f)
def sigma (p : ℕ) := Q.label p = 1
def colour (a : ℕ) (w : ℝ) := (Ioc 2 ⌊w⌋₊).filter fun p => p.Prime ∧ Q.label p = a
def semi (z : ℕ) := @inertPrimes f Q.halves z
lemma zero_free {p a : ℕ} (ha : a ≠ 0) (h : Q.label p = a) : p.Coprime f := by
  by_contra hn
  exact ha (h.symm.trans (by simp [label,hn]))
lemma mem_colour (ha : a = 1 ∨ a = 3) (hw : 0 ≤ w) :
    p ∈ Q.colour a w ↔ p.Prime ∧ Q.label p = a ∧ (p:ℝ) ≤ w := by
  rw [colour,mem_filter,mem_Ioc,Nat.le_floor_iff hw]
  constructor
  · exact fun H => ⟨H.2.1,H.2.2,H.1.2⟩
  · rintro ⟨hp,h,hle⟩
    have := Q.free hp (Q.zero_free (by omega : a ≠ 0) h)
    exact ⟨⟨by omega,hle⟩,hp,h⟩
lemma mem_semi {Z : ℕ} :
    p ∈ Q.semi Z ↔ p.Prime ∧ Q.label p = 3 ∧ p < Z := by
  change p ∈ (range Z).filter (fun q => q.Prime ∧ min q (Q.label q) = 3) ↔ _
  rw [mem_filter,mem_range]
  constructor
  · rintro ⟨h,hp,he⟩
    exact ⟨hp,(Q.min_eq hp).symm.trans he,h⟩
  · rintro ⟨hp,he,h⟩
    exact ⟨h,hp,(Q.min_eq hp).trans he⟩
lemma primes (ha : a = 1 ∨ a = 3) (hw : 1 < w) : Brun.Primes (Q.colour a w) (w^2) := by
  intro p H
  obtain ⟨hp,he,hle⟩ := (Q.mem_colour ha (zero_le_one.trans hw.le)).mp H
  exact ⟨hp,Q.free hp (Q.zero_free (by omega : a ≠ 0) he),by nlinarith⟩
lemma semi_includes {Z : ℕ} (hw : 0 ≤ w) (hz : w < (Z:ℝ)) : Q.colour 3 w ⊆ Q.semi Z := by
  intro p H
  obtain ⟨hp,he,hle⟩ := (Q.mem_colour (Or.inr rfl) hw).mp H
  exact Q.mem_semi.mpr ⟨hp,he,by exact_mod_cast hle.trans_lt hz⟩
lemma semi_primes {Z : ℕ} : OGP.Model.PrimeSet (Q.semi Z) := fun _ H => (Q.mem_semi.mp H).1
end GLPrime.Mass.Quad
end
end

-- PrimeMass.Sharp
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.AP
variable {N q H b : ℕ} {X Y C : ℝ} {h : ℤ}
theorem sharp :
    ∀ᶠ X : ℝ in atTop, ∀ (N : ℕ) (h : ℤ), 0 < N → (N:ℝ) ≤ √X → (h.natAbs:ℝ) ≤ √X →
    ∀ q : ℕ, 0 < q → (q:ℝ) ≤ √X → ∀ b < q, ∀ Y : ℝ, 0 ≤ Y → Y ≤ X →
    |(∑ p ∈ line (valid N Y h) q b, log p) - primary q b Y| ≤ √X * log X^4 := by
  obtain ⟨C,hC,hu⟩ := raw
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_sqrt_atTop.eventually_ge_atTop 16,
    Real.tendsto_log_atTop.eventually_ge_atTop (9*C+10)]
    with X hx hs hl N h hn hn' hh q hq hr b hb Y hy hy'
  have hx₁ : 1 ≤ X := by linarith
  have hx₂ := Real.log_nonneg hx₁
  have ht : |(∑ n ∈ allLine ⌊Y⌋₊ q b, mark n) - primary q b ⌊Y⌋₊| ≤
      √X*log X + √X + C*√X*(3*log X)^2 := by
    rcases lt_or_ge ⌊Y⌋₊ 16 with he|he
    · exact (short hx₁ hs he hq b).trans (le_add_of_nonneg_right (by positivity))
    by_cases hbc : b.Coprime q
    · have hv := (Nat.floor_le hy).trans hy'
      refine (hu _ q b he hq hb hbc).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hC.le)
        (big_log hx he hv hq hr) (sq_nonneg _) (by positivity)
    exact (not_unit hx₁ hq hr hbc).trans
      ((le_add_of_nonneg_right (Real.sqrt_nonneg X)).trans (le_add_of_nonneg_right (by positivity)))
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add (drop_cost hx₁ hn hn' hh hy q b)
    ((abs_sub_le _ _ _).trans (add_le_add ht (adjust hq hy b)))) ?_)
  exact attend hC hl hs
end GLPrime.Law.AP
end
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Plain
variable {X x y z R B C E : ℝ} {M N n q a b p d r f : ℕ}
open GLPrime.Law GLPrime.Law.AP
theorem dyadic_sharp :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ √X →
      ∀ b < q, b.Coprime q →
        |amount (line (window X) q b) - X / (2*q.totient)| ≤ 2*(√X * log X^4) := by
  filter_upwards [sharp,eventually_ge_atTop 1,Real.tendsto_sqrt_atTop.eventually_ge_atTop 1]
    with X hp hx hm q hq hq' b hb hc
  have hx' : 0 ≤ X := by linarith
  have he := hp 1 0 one_pos (by simpa using hm) (by simp) q hq hq' b hb
  have ha := he X hx' le_rfl
  have ht := he (X/2) (by positivity) (by linarith)
  simp only [primary,density,ite_eq_left hc] at ha ht
  rw [dyadic hx',amount,amount,show X/(2*q.totient) =
    X*(q.totient:ℝ)⁻¹ - X/2*(q.totient:ℝ)⁻¹ by ring]
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp ht).1,(abs_le.mp ht).2]
def costX (X : ℝ) := 2*(√X * log X^4)
theorem uniform_sharp (hf : 0 < f) (h2 : 2 ∣ f) :
    ∀ᶠ X : ℝ in atTop, ∀ r d : ℕ, 0 < r → r.Coprime f → Squarefree d → d.Coprime f →
      (↑(f*(r*d)):ℝ) ≤ √X →
      |sample f (fun _ => 1) X r d - X / (2*(f*(r*d)).totient)| ≤ costX X := by
  filter_upwards [dyadic_sharp] with X h r d hr hc hd hd' hs
  have hn := Nat.mul_pos hr (Nat.pos_of_ne_zero hd.ne_zero)
  have hv : f.Coprime (r*d) := Nat.coprime_mul_iff_right.mpr ⟨hc.symm,hd'.symm⟩
  obtain ⟨b,hb,hb',he⟩ := residue h2 hf hn hv
  rw [sample_eq hr he]
  exact h _ (Nat.mul_pos hf hn) hs _ hb hb'
end GLPrime.Mass.Plain
end
end

-- PrimeMass.Weights
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP.Model Euler
structure Weights where
  support : Finset ℕ
  coeff : ℕ → ℝ
namespace Weights
variable {L U : Weights} {S : Finset (Finset ℕ)} {α : ℕ → ℝ} {κ : ℝ}
def Legal (L : Weights) (P : Finset ℕ) (R : ℝ) :=
  ∀ d ∈ L.support, Squarefree d ∧ d.primeFactors ⊆ P ∧ (d:ℝ) ≤ R ∧ |L.coeff d| ≤ 1
def actual (L : Weights) (v : ℕ) :=
  ∑ d ∈ L.support, if d ∣ v then L.coeff d else 0
def main (L : Weights) (α : ℕ → ℝ) :=
  ∑ d ∈ L.support, L.coeff d * ∏ p ∈ d.primeFactors, α p
def leftD (p : ℕ) := 1 / ((p:ℝ)-1)
def avoids (P : Finset ℕ) (v : ℕ) : ℝ := if ∀ p ∈ P, ¬ p ∣ v then 1 else 0
def ofFamily (S : Finset (Finset ℕ)) : Weights :=
  ⟨S.image index,fun d => (-1:ℝ)^d.primeFactors.card⟩
lemma Legal.card (h : Legal L P R) (hr : 0 ≤ R) : (L.support.card:ℝ) ≤ R := by
  have hs : L.support ⊆ Icc 1 ⌊R⌋₊ := by
    intro d H
    obtain ⟨hd,_,ht,_⟩ := h d H
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd.ne_zero,Nat.le_floor ht⟩
  have ht := card_le_card hs
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at ht
  exact (Nat.cast_le.mpr ht).trans (Nat.floor_le hr)
lemma actual_zero_le (P : Finset ℕ) (v : ℕ) : 0 ≤ avoids P v := by
  unfold avoids
  split <;> norm_num
lemma avoids_eq (P : Finset ℕ) (v : ℕ) : avoids P v = Brun.prod P (Brun.hit v) := by
  unfold avoids
  split
  next hh => exact (prod_eq_one (s := P) (f := fun p => 1-Brun.hit v p)
    fun p h => by simp [Brun.hit,hh p h]).symm
  next hh =>
    push Not at hh
    obtain ⟨p,H,h⟩ := hh
    exact (prod_eq_zero (f := fun p => 1-Brun.hit v p) H (by simp [Brun.hit,h])).symm
lemma legal_of_family (hp : PrimeSet P)
    (hS : ∀ D ∈ S, D ⊆ P ∧ (index D:ℝ) ≤ R) : Legal (ofFamily S) P R := by
  intro d hd
  obtain ⟨D,H,rfl⟩ := mem_image.mp (show d ∈ S.image index from hd)
  obtain ⟨h₁,h₂⟩ := hS D H
  have he := idx_prime (hp.sub h₁)
  refine ⟨?_,he.symm ▸ h₁,h₂,?_⟩
  · have h := Nat.squarefree_prod_primeFactors (index D)
    rw [he] at h
    exact h
  · simp [ofFamily,abs_pow]
lemma idx_inj (hp : PrimeSet P) (hS : ∀ D ∈ S, D ⊆ P) :
    Set.InjOn index S := fun A hA B hB h =>
      (idx_prime (hp.sub (hS A hA))).symm.trans
        ((congrArg Nat.primeFactors h).trans (idx_prime (hp.sub (hS B hB))))
lemma main_family (hp : PrimeSet P) (hS : ∀ D ∈ S, D ⊆ P) (α : ℕ → ℝ) :
    main (ofFamily S) α = Brun.value S α := by
  rw [main,ofFamily]
  simp only
  rw [sum_image (idx_inj hp hS)]
  exact sum_congr rfl fun D H => by rw [idx_prime (hp.sub (hS D H))]
lemma actual_family (hp : PrimeSet P) (hS : ∀ D ∈ S, D ⊆ P) (v : ℕ) :
    actual (ofFamily S) v = Brun.value S (Brun.hit v) := by
  rw [actual,ofFamily]
  simp only
  rw [sum_image (idx_inj hp hS)]
  refine sum_congr rfl fun D H => ?_
  have hh := hp.sub (hS D H)
  rw [idx_prime hh,Brun.hit_prod hh,index]
  split <;> simp
structure Approximates (P : Finset ℕ) (R κ : ℝ) (L U : Weights) : Prop where
  lower : Legal L P R
  upper : Legal U P R
  brackets (v : ℕ) : actual L v ≤ avoids P v ∧ avoids P v ≤ actual U v
  gap (α : ℕ → ℝ) : Brun.Local P α →
    main L α ≤ Brun.prod P α ∧ Brun.prod P α ≤ main U α ∧ main U α - main L α ≤ κ * Brun.prod P α
lemma approximate (hp : Brun.Primes P z) {l u : Finset (Finset ℕ)}
    (h : Brun.Precise P R l u κ) : Approximates P R κ (ofFamily l) (ofFamily u) := by
  obtain ⟨hu,h₁,h₂,h₃⟩ := h
  have hv : PrimeSet P := fun p H => (hp p H).1
  have hl (D) (H : D ∈ l) := (h₁ D H).1
  have hs (D) (H : D ∈ u) := hl D (hu H)
  refine ⟨legal_of_family hv h₁,legal_of_family hv (fun D H => h₁ D (hu H)),?_,?_⟩
  · intro v
    rw [actual_family hv hl,actual_family hv hs,avoids_eq]
    exact h₂ _ (fun p _ => by unfold Brun.hit;split <;> norm_num)
  · intro α ha
    rw [main_family hv hl,main_family hv hs]
    obtain ⟨ha₁,ha₂⟩ := h₂ α (fun p H => ⟨(ha p H).1,by linarith [(Brun.half hp ha p H).2]⟩)
    exact ⟨ha₁,ha₂,h₃ _ ha⟩
lemma power (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ X : ℝ, 1 < X → ∀ P, Brun.Primes P ((X^η)^2) →
        ∃ L U, Approximates P (X^δ) κ L U := by
  obtain ⟨n,hn,hs⟩ := Brun.precise hκ
  have ht : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨δ/(2*n),by positivity,?_⟩
  intro η he he' X hx P hp
  have hh := zero_lt_one.trans hx
  have hY := Real.one_lt_rpow hx he
  have hy' : 1 < (X^η)^2 := by nlinarith
  obtain ⟨l,u,hu,hL,hs'⟩ := hs _ _ hy' hp
  refine ⟨_,_,approximate (l:=l) (u:=u) hp ⟨hu,fun D H =>
    ⟨(hL D H).1,(hL D H).2.trans ?_⟩,hs'⟩⟩
  rw [← Real.rpow_mul_natCast hh.le,← Real.rpow_mul_natCast hh.le]
  apply Real.rpow_le_rpow_of_exponent_le hx.le
  push_cast
  rw [mul_assoc]
  exact (le_div_iff₀ (by positivity : (0:ℝ)<2*n)).mp he'
end Weights
end GLPrime.Mass
end
end

-- PrimeMass.Rosser
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Weights
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP.Model Euler IwaniecShift
variable {K Z : ℕ}
def rosser (K : ℕ) (P : Finset ℕ) : Weights :=
  ⟨(index P).divisors.filter (· ≤ K), IwaniecShift.Rosser.betaSieveLower 1 K⟩
lemma rosser_legal (K : ℕ) (h : PrimeSet P) : Legal (rosser K P) P K := by
  have he : Squarefree (index P) := by
    have hg := Nat.squarefree_prod_primeFactors (index P)
    rw [idx_prime h] at hg
    exact hg
  intro d hd
  obtain ⟨ha,hb⟩ := mem_filter.mp (show d ∈ (index P).divisors.filter (· ≤ K) from hd)
  have hv := (Nat.mem_divisors.mp ha).1
  have hs := Nat.primeFactors_mono hv (idx_pos h).ne'
  rw [idx_prime h] at hs
  refine ⟨he.squarefree_of_dvd hv,hs,by exact_mod_cast hb,?_⟩
  change |IwaniecShift.Rosser.betaSieveLower 1 K d| ≤ 1
  unfold IwaniecShift.Rosser.betaSieveLower IwaniecShift.Rosser.rosserWeightsMinus
  split
  · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
  · norm_num
lemma rosser_lower (h : PrimeSet P) (hk : 1 < K) (ht : ∀ p ∈ P, p < K) (v : ℕ) :
    (rosser K P).actual v ≤ avoids P v := by
  let g := v.gcd (index P)
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero (idx_pos h).ne' (Nat.gcd_dvd_right ..)
  have hset : ((index P).divisors.filter (· ≤ K)).filter (fun d => d ∣ v) =
      g.divisors.filter (· ≤ K) := by
    ext d
    have hn := (idx_pos h).ne'
    simp only [mem_filter,Nat.mem_divisors,hn,hg,ne_eq,not_false_eq_true,and_true,
      g,Nat.dvd_gcd_iff]
    tauto
  have hsupp : ∑ d ∈ g.divisors.filter (· ≤ K), IwaniecShift.Rosser.betaSieveLower 1 K d =
      ∑ d ∈ g.divisors, IwaniecShift.Rosser.betaSieveLower 1 K d := by
    apply sum_subset (filter_subset ..)
    intro d hd hdnot
    have hgt : K < d := by simpa [hd] using hdnot
    apply IwaniecShift.Rosser.betaSieveLower_eq_zero_of_le (le_refl 1) (by exact_mod_cast hk)
    · intro q hq
      have hdiv : q ∣ index P := (Nat.dvd_of_mem_primeFactors hq).trans
        ((Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_right ..))
      exact_mod_cast ht q ((idx_mem h (Nat.prime_of_mem_primeFactors hq)).mpr hdiv)
    · exact_mod_cast hgt.le
  have hsurv : g = 1 ↔ ∀ p ∈ P, ¬ p ∣ v := by
    constructor
    · intro he p hp hd
      have hg' : p ∣ g := Nat.dvd_gcd hd ((idx_mem h (h p hp)).mp hp)
      exact (h p hp).not_dvd_one (he ▸ hg')
    · intro he
      exact Nat.coprime_of_dvd (m:=v) (n:=index P)
        fun p hp hd ha => he p ((idx_mem h hp).mpr ha) hd
  change (∑ d ∈ (index P).divisors.filter (· ≤ K),
    if d ∣ v then IwaniecShift.Rosser.betaSieveLower 1 K d else 0) ≤ _
  rw [← sum_filter,hset,hsupp,avoids]
  simp only [← hsurv]
  exact IwaniecShift.Rosser.betaSieveLower_isLowerSieveWeights 1 K g
lemma leftD_eq (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, leftD p) = 1/(d.totient:ℝ) := by
  have he := Plain.ratio one_pos hd
  rw [one_mul,Nat.totient_one,Nat.cast_one,div_one,one_mul] at he
  refine Eq.trans ?_ he.symm
  refine prod_congr rfl fun p H => ?_
  have hp := Nat.prime_of_mem_primeFactors H
  rw [Plain.cases_local hp,ite_eq_right hp.not_dvd_one]
  rfl
lemma rosser_main (K : ℕ) (h : PrimeSet P) :
    (rosser K P).main leftD = ∑ d ∈ (index P).divisors.filter (· ≤ K),
      IwaniecShift.Rosser.betaSieveLower 1 K d / (d.totient:ℝ) := by
  refine sum_congr rfl fun d hd => ?_
  rw [leftD_eq (rosser_legal K h d hd).1,mul_one_div]
  rfl
lemma local_left (hp : Brun.Primes P z) : Brun.Local P leftD := by
  intro p H
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast (hp p H).2.1
  have ht : (0:ℝ) < p - (1:ℝ) := by linarith
  exact ⟨by unfold leftD; positivity,div_le_div_of_nonneg_right (by norm_num) ht.le⟩
end GLPrime.Mass.Weights
end
end

-- PrimeMass.Halving
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open IwaniecShift.Mixed Weights
variable (Q : Quad f)
lemma reciprocal (ha : a = 1 ∨ a = 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(∑ p ∈ Q.colour a x, (1:ℝ)/p) - log (log x)/2| ≤ C := by
  let _ : Halves f := Q.halves
  obtain ⟨K,hK,h⟩ := mertens_reciprocal ha
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  refine ⟨K/log 2 + |log (log 2)| + log 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4] with x hx
  let n := ⌊x⌋₊
  have hn : 2 ≤ n := Nat.le_floor (by norm_num;linarith)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < log n := Real.log_pos (by linarith)
  have hs := h 2 n le_rfl hn
  have he : (Ioc 2 n).filter (fun p => p.Prime ∧ min p (Halves.label p) = a) =
      Q.colour a x := by
    refine filter_congr fun p _ => and_congr_right fun hp => ?_
    change min p (Q.label p) = a ↔ Q.label p = a
    rw [Q.min_eq hp]
  rw [he] at hs
  push_cast at hs
  have h₁ := Real.log_le_log ht (Real.log_le_log (by linarith) (Nat.floor_le
    (by linarith : 0 ≤ x)))
  have h₂ : log (log x) ≤ log 2 + log (log n) := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) ht.ne']
    apply Real.log_le_log (Real.log_pos (by linarith))
    rw [← Real.log_rpow (by linarith : 0 < (n:ℝ)) (2:ℝ),Real.rpow_two]
    have hu : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
    exact Real.log_le_log (by linarith) (by nlinarith)
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h2,(abs_le.mp hs).1,(abs_le.mp hs).2,
    le_abs_self (log (log 2)),neg_le_abs (log (log 2))]
lemma split_local (hw : 1 < w) (r : ℕ) : Brun.Local (Q.colour 1 w) (Plain.localD r) := by
  intro p H
  have hp := Q.primes (Or.inl rfl) hw p H
  exact (Plain.dimension f).local_le r p hp.1 hp.2.1
    (hp.1.coprime_iff_not_dvd.mp (Q.zero_free one_ne_zero (mem_filter.mp H).2.2))
lemma split_prod :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ r : ℕ,
      c/√(log x) ≤ Brun.prod (Q.colour 1 x) (Plain.localD r) := by
  obtain ⟨C,_,hc⟩ := Q.reciprocal (Or.inl rfl)
  refine ⟨exp (-C-2*Euler.squareMass-2*4^2*Euler.squareMass),Real.exp_pos _,?_⟩
  filter_upwards [eventually_gt_atTop 1,hc] with x hx hh r
  have hp := Q.primes (Or.inl rfl) hx
  have hv := Q.split_local hx r
  have ht (p) (H : p ∈ Q.colour 1 x) := Brun.half hp hv p H
  have hs : ∀ p ∈ Q.colour 1 x,
      -(1/2:ℝ) ≤ -Plain.localD r p ∧ |-Plain.localD r p| ≤ 4/p := by
    intro p H
    have h5 : (5:ℝ) ≤ p := by exact_mod_cast (hp p H).2.1
    rw [abs_neg,abs_of_nonneg (ht p H).1]
    exact ⟨neg_le_neg (ht p H).2,(hv p H).2.trans
      ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith))⟩
  have hl := Real.log_pos hx
  have hb : 0 < Brun.prod (Q.colour 1 x) (Plain.localD r) :=
    prod_pos fun p H => by linarith [(ht p H).2]
  rw [← Real.log_le_log_iff (by positivity) hb,Real.log_div (Real.exp_pos _).ne'
    (Real.sqrt_pos.mpr hl).ne',Real.log_exp,Real.log_sqrt hl.le,Brun.prod]
  have he := Euler.log_prod_lower (a := fun p => -Plain.localD r p) hs
  rw [sum_neg_distrib,Euler.full] at he
  simp only [← sub_eq_add_neg] at he
  have hu := sum_le_sum (s:=Q.colour 1 x) (fun p H => (Plain.upper r (hp p H).1).2.2)
  rw [sum_add_distrib,← mul_sum] at hu
  linarith only [he,(abs_le.mp hh).2,hu,Euler.sq_bound (Q.colour 1 x)]
lemma inert_prod :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      Brun.prod (Q.colour 3 x) leftD ≤ c/√(log x) := by
  obtain ⟨C,_,hc⟩ := Q.reciprocal (Or.inr rfl)
  refine ⟨exp C,Real.exp_pos _,?_⟩
  filter_upwards [eventually_gt_atTop 1,hc] with x hx hh
  have hp := Q.primes (Or.inr rfl) hx
  have hv := local_left hp
  have hpos (p) (H : p ∈ Q.colour 3 x) : 0 < 1-leftD p := by
    linarith [(Brun.half hp hv p H).2]
  have hl := Real.log_pos hx
  rw [Brun.prod,← Real.log_le_log_iff (prod_pos hpos) (by positivity),
    Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hl).ne',Real.log_exp,
    Real.log_sqrt hl.le,Real.log_prod (fun p H => (hpos p H).ne')]
  refine le_trans (b := ∑ p ∈ Q.colour 3 x, -(1/(p:ℝ))) (sum_le_sum (fun p H => ?_)) ?_
  · refine (Real.log_le_sub_one_of_pos (hpos p H)).trans ?_
    have h5 : (5:ℝ) ≤ p := by exact_mod_cast (hp p H).2.1
    have hu : 1/(p:ℝ) ≤ leftD p := div_le_div_of_nonneg_left zero_le_one
      (by linarith) (by linarith)
    linarith only [hu]
  rw [sum_neg_distrib]
  linarith only [(abs_le.mp hh).1]
end GLPrime.Mass.Quad
end
end

-- PrimeMass.Vector
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Weights
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
variable {L U A₁ B₁ : Weights} {S P₀ : Finset ℕ} {R₁ R₂ : ℝ}
  {α γ : ℕ → ℝ}
def action (f : ℕ) (X : ℝ) (r : ℕ) (L U : Weights) :=
  ∑ p ∈ base f X r, log p * (L.actual (co r p) * U.actual (co r p))
def both (f : ℕ) (X : ℝ) (r : ℕ) (P S : Finset ℕ) :=
  (base f X r).filter fun p => (∀ q ∈ P, ¬ q ∣ co r p) ∧ (∀ q ∈ S, ¬ q ∣ co r p)
lemma avoids_mono (h : P₀ ⊆ P) (v : ℕ) : avoids P v ≤ avoids P₀ v := by
  unfold avoids
  split
  next hs => rw [ite_eq_left (fun q H => hs q (h H))]
  next => split <;> norm_num
lemma vector {x y l u a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : l ≤ x) (hu : x ≤ u) (ha : a ≤ y) (hb : y ≤ b) :
    l*b - u*b + u*a ≤ x*y := by
  linarith only [mul_le_mul_of_nonneg_right hl (hy.trans hb),
    mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (ha.trans hb)),mul_le_mul_of_nonneg_left ha hx]
lemma vector_sum (f : ℕ) (r : ℕ) (X : ℝ)
    (hl : ∀ v, L.actual v ≤ avoids P v) (hu : ∀ v, avoids P v ≤ U.actual v)
    (ha : ∀ v, A₁.actual v ≤ avoids S v ∧ avoids S v ≤ B₁.actual v) :
    action f X r L B₁ - action f X r U B₁ + action f X r U A₁ ≤
    amount (both f X r P S) := by
  rw [action,action,action,amount,both,← sum_sub_distrib,← sum_add_distrib,sum_filter]
  refine sum_le_sum fun p _ => ?_
  let v := co r p
  have h := vector (actual_zero_le P v) (actual_zero_le S v) (hl v) (hu v)
    (ha v).1 (ha v).2
  rw [← mul_sub,← mul_add]
  refine (mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg p)).trans_eq ?_
  unfold avoids v
  split_ifs <;> first | tauto | ring
lemma expansion (hc : ∀ d ∈ L.support, ∀ e ∈ U.support, d.Coprime e) (f r : ℕ) (X : ℝ) :
    action f X r L U = ∑ d ∈ L.support, ∑ e ∈ U.support,
      L.coeff d * U.coeff e * sample f (fun _ => 1) X r (d*e) := by
  simp only [action,actual,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  simp only [sample,Brun.count,sum_filter,mul_one,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [show d*e ∣ co r p ↔ d ∣ co r p ∧ e ∣ co r p from
    ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,
      fun h => (hc d hd e he).mul_dvd_of_dvd_of_dvd h.1 h.2⟩]
  by_cases h : d ∣ co r p <;> by_cases h' : e ∣ co r p <;> simp [h,h',mul_comm]
lemma main_mul (L U : Weights) (α γ : ℕ → ℝ) (B : ℝ) :
    B * L.main α * U.main γ = ∑ d ∈ L.support, ∑ e ∈ U.support,
      L.coeff d * U.coeff e * (B * (∏ p ∈ d.primeFactors, α p) *
        ∏ p ∈ e.primeFactors, γ p) := by
  simp only [main,mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  ring
lemma approx (hl : Legal L P R₁) (hu : Legal U S R₂) (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂)
    (hE : 0 ≤ E) (hc : ∀ d ∈ L.support, ∀ e ∈ U.support, d.Coprime e)
    (hs : ∀ d ∈ L.support, ∀ e ∈ U.support,
      |sample f (fun _ => 1) X r (d*e) - B * (∏ p ∈ d.primeFactors, α p) *
        ∏ p ∈ e.primeFactors, γ p| ≤ E) :
    |action f X r L U - B * L.main α * U.main γ| ≤ R₁ * R₂ * E := by
  rw [expansion hc,main_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : (∑ _ ∈ L.support, ∑ _ ∈ U.support, E) ≤ R₁ * R₂ * E := by
    simp only [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hl.card h₁) (hu.card h₂) (Nat.cast_nonneg _) h₁) hE
  refine le_trans (sum_le_sum fun d hd => ?_) hb
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  rw [← mul_sub,abs_mul,abs_mul]
  have ht := mul_le_mul (hl d hd).2.2.2 (hu e he).2.2.2 (abs_nonneg _) zero_le_one
  rw [one_mul] at ht
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (hs d hd e he)
end GLPrime.Mass.Weights
end
end

-- PrimeMass.Pairing
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open Weights Plain
variable (Q : Quad f) {L U : Weights} {Z : ℕ}
def weight (f : ℕ) (X : ℝ) (r : ℕ) := (1/(2*f.totient:ℝ))*X/r.totient
def rate (τ : ℝ) := τ/100
def capacity (τ : ℝ) := 1/2-τ/4
lemma off (h : d.primeFactors ⊆ Q.semi Z) (he : n.primeFactors ⊆ Q.colour 1 w)
    (hd : Squarefree d) (hn : Squarefree n) : d.Coprime n := by
  refine Nat.coprime_of_dvd fun p hp h₁ h₂ => ?_
  have hu := (Q.mem_semi.mp (h (Nat.mem_primeFactors.mpr ⟨hp,h₁,hd.ne_zero⟩))).2.1
  have hv := (mem_filter.mp (he (Nat.mem_primeFactors.mpr ⟨hp,h₂,hn.ne_zero⟩))).2.2
  exact absurd (hu.symm.trans hv) (by decide)
lemma factorization (hr : Ready f Q.sigma r) (h : d.primeFactors ⊆ Q.semi Z)
    (hd : Squarefree d) (hn : Squarefree n) (hc : d.Coprime n) (ht : (d*n).Coprime f) :
    X/(2*(f*(r*(d*n))).totient) = weight f X r * (∏ p ∈ d.primeFactors, leftD p) *
      ∏ p ∈ n.primeFactors, localD r p := by
  have hh : f.Coprime (r*(d*n)) := Nat.coprime_mul_iff_right.mpr ⟨hr.2.1.symm,ht.symm⟩
  have he : (∏ p ∈ d.primeFactors, localD r p) = ∏ p ∈ d.primeFactors, leftD p := by
    refine prod_congr rfl fun p H => ?_
    have hp := Nat.prime_of_mem_primeFactors H
    have hf : ¬ p ∣ r := fun hv => absurd ((Q.mem_semi.mp (h H)).2.1.symm.trans
      (hr.2.2.2 p hp hv)) (by decide)
    rw [cases_local hp,ite_eq_right hf]
    rfl
  rw [id_main hr.1 ((Nat.squarefree_mul hc).mpr ⟨hd,hn⟩) hh,hc.primeFactors_mul,
    prod_union hc.disjoint_primeFactors,he,← mul_assoc,weight]
lemma coprime (h : d.primeFactors ⊆ Q.semi Z) (he : n.primeFactors ⊆ Q.colour 1 w)
    (hd : Squarefree d) (hn : Squarefree n) : (d*n).Coprime f := by
  apply Nat.coprime_mul_iff_left.mpr
  constructor
  · refine Nat.coprime_of_dvd fun p hp h₁ => hp.coprime_iff_not_dvd.mp ?_
    exact Q.zero_free (by decide : (3:ℕ) ≠ 0) (Q.mem_semi.mp
      (h (Nat.mem_primeFactors.mpr ⟨hp,h₁,hd.ne_zero⟩))).2.1
  · refine Nat.coprime_of_dvd fun p hp h₁ => hp.coprime_iff_not_dvd.mp ?_
    exact Q.zero_free one_ne_zero (mem_filter.mp
      (he (Nat.mem_primeFactors.mpr ⟨hp,h₁,hn.ne_zero⟩))).2.2
theorem paired :
    ∀ᶠ X : ℝ in atTop, ∀ (r Z : ℕ) (w R Y : ℝ), Ready f Q.sigma r →
      0 ≤ R → 0 ≤ Y → f * (r * (R * Y)) ≤ √X → ∀ L U : Weights,
      Legal L (Q.semi Z) R → Legal U (Q.colour 1 w) Y →
      |action f X r L U - weight f X r * L.main leftD * U.main (localD r)| ≤
        R * Y * costX X := by
  filter_upwards [uniform_sharp Q.pos Q.even] with X hu r Z w R Y hr hR hY hs L U hl hU
  have hc (d) (hd : d ∈ L.support) (n) (hn : n ∈ U.support) :=
    Q.off (hl d hd).2.1 (hU n hn).2.1 (hl d hd).1 (hU n hn).1
  apply approx hl hU hR hY (by unfold costX; positivity) hc
  intro d hd n hn
  obtain ⟨hd',h₁,ha,_⟩ := hl d hd
  obtain ⟨hn',h₂,hb,_⟩ := hU n hn
  have ht := Q.coprime h₁ h₂ hd' hn'
  have hh := hc d hd n hn
  rw [← Q.factorization hr h₁ hd' hn' hh ht]
  refine hu _ _ hr.1 hr.2.1 ((Nat.squarefree_mul hh).mpr ⟨hd',hn'⟩) ht ?_
  push_cast
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul ha hb (Nat.cast_nonneg _) hR) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hs
lemma room {τ : ℝ} (hτ : 0 < τ) (f : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ r : ℕ, 0 < r → (r:ℝ) ≤ X^(rate τ) →
      f * (r * (X^(capacity τ)*X^(rate τ))) ≤ √X ∧
      3 * (X^(capacity τ)*X^(rate τ)*costX X) ≤ unitSize X r := by
  have hβ : 0 < rate τ := by unfold rate; positivity
  filter_upwards [eventually_gt_atTop 1,saving hβ f 0,saving hβ 6 4,
    saving hβ 1 1] with X hx hf hs hl r hr hr'
  rw [pow_zero,mul_one] at hf
  rw [pow_one,one_mul] at hl
  have hx₀ := zero_lt_one.trans hx
  have he : 0 ≤ X^(capacity τ)*X^(rate τ) := by positivity
  constructor
  · refine le_trans (mul_le_mul hf (mul_le_mul_of_nonneg_right hr' he)
      (by positivity) (by positivity)) ?_
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hx₀,← Real.rpow_add hx₀,← Real.rpow_add hx₀]
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    unfold rate capacity
    linarith
  · refine le_trans ?_ (level_room hx hr hr' hl)
    rw [costX,show 3*(X^(capacity τ)*X^(rate τ)*(2*(√X * log X^4))) =
      X^(capacity τ)*X^(rate τ)*√X*(6*log X^4) by ring]
    refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hx₀,← Real.rpow_add hx₀,
      ← Real.rpow_add hx₀,← Real.rpow_add hx₀]
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    unfold rate capacity
    linarith
end GLPrime.Mass.Quad
end
end

-- PrimeMass.Inert
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open Weights IwaniecShift.Mixed
variable (Q : Quad f) {τ : ℝ}
def height (τ X : ℝ) := IwaniecShift.Mixed.cutoff τ ⌊X⌋₊
def depth (τ X : ℝ) := IwaniecShift.Mixed.level τ ⌊X⌋₊
lemma legal_extend {L : Weights} (h : Legal L P R) (hs : P ⊆ D) (hr : R ≤ Y) :
    Legal L D Y := by
  intro d hd
  obtain ⟨he,hs',hr',hh⟩ := h d hd
  exact ⟨he,hs'.trans hs,hr'.trans hr,hh⟩
lemma high (hτ : 0 < τ) (ht : τ < 1/16) :
    ∀ᶠ X : ℝ in atTop, X^(1/2-2*τ) ≤ (height τ X:ℝ) := by
  filter_upwards [eventually_gt_atTop 4,saving hτ 2 0] with X hx hs
  rw [pow_zero,mul_one] at hs
  have hx₀ : 0 < X := by linarith
  have hf : X/2 ≤ (⌊X⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one X]
  have ha : 0 ≤ 1/2-τ := by linarith
  refine le_trans ?_ (Nat.le_ceil ((⌊X⌋₊:ℝ)^(1/2-τ)))
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hf ha)
  rw [Real.div_rpow hx₀.le (by norm_num : (0:ℝ) ≤ 2),le_div_iff₀ (by positivity)]
  have hb : (2:ℝ)^(1/2-τ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : 1/2-τ ≤ 1)
  refine le_trans (mul_le_mul_of_nonneg_left (hb.trans hs) (by positivity)) ?_
  rw [← Real.rpow_add hx₀,show 1/2-2*τ+τ = 1/2-τ by ring]
lemma inert_lower :
    ∃ A : ℝ, 0 < A ∧ ∀ τ : ℝ, 0 < τ → τ < 1/16 → ∀ᶠ X : ℝ in atTop,
      ∃ L : Weights, Legal L (Q.semi (height τ X)) (X^(capacity τ)) ∧
        (∀ v, L.actual v ≤ avoids (Q.semi (height τ X)) v) ∧
        A*√τ/√(log X) ≤ L.main leftD := by
  let _ : Halves f := Q.halves
  obtain ⟨A,hA,ha⟩ := lower_scale
  refine ⟨A,hA,?_⟩
  intro τ hτ ht
  have ht' : τ < 1/6 := by linarith
  have hf : Tendsto (fun X : ℝ => ⌊X⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [hf.eventually (ha τ hτ ht'),hf.eventually (IwaniecShift.Mixed.cutoff_geometry hτ ht'),
    hf.eventually_gt_atTop 1,eventually_gt_atTop 1] with X hm hg hn hx
  have hn' : (1:ℝ) < ⌊X⌋₊ := by exact_mod_cast hn
  have hx₀ := zero_lt_one.trans hx
  have hle := Nat.floor_le hx₀.le
  let P := Q.semi (height τ X)
  have hp : OGP.Model.PrimeSet P := Q.semi_primes
  have hk : 1 < depth τ X := hg.1
  refine ⟨rosser (depth τ X) P,legal_extend (rosser_legal _ hp) (Subset.refl _) ?_,
    rosser_lower hp hk (fun p H => lt_of_lt_of_le (Q.mem_semi.mp H).2.2 hg.2.1),?_⟩
  · exact hg.2.2.1.trans (Real.rpow_le_rpow (by positivity) hle (by linarith))
  rw [rosser_main _ hp]
  refine le_trans ?_ hm
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (Real.log_pos hn'))
    (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hle))
lemma inert_upper :
    ∃ B : ℝ, 0 < B ∧ ∀ τ : ℝ, 0 < τ → τ < 1/16 → ∀ᶠ X : ℝ in atTop,
      ∃ U : Weights, Legal U (Q.semi (height τ X)) (X^(capacity τ)) ∧
        (∀ v, avoids (Q.semi (height τ X)) v ≤ U.actual v) ∧
        0 ≤ U.main leftD ∧ U.main leftD ≤ B/√(log X) := by
  obtain ⟨C,hC,hc⟩ := Q.inert_prod
  obtain ⟨η₀,hη₀,hη'⟩ := power (by norm_num : (0:ℝ) < 1/8) zero_lt_one
  let η := min η₀ (1/4)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  refine ⟨2*C/√η,by positivity,?_⟩
  intro τ hτ ht
  filter_upwards [(tendsto_rpow_atTop hη).eventually hc,high hτ ht,
    eventually_gt_atTop 1] with X hm hh hx
  have hx₀ := zero_lt_one.trans hx
  have hw := Real.one_lt_rpow hx hη
  have hp := Q.primes (Or.inr rfl) hw
  obtain ⟨L,U,h⟩ := hη' η hη (min_le_left _ _) X hx _ hp
  have hz : X^η < (height τ X:ℝ) := lt_of_lt_of_le
    (Real.rpow_lt_rpow_of_exponent_lt hx ((min_le_right _ _).trans_lt (by linarith))) hh
  have hv := Q.semi_includes (zero_lt_one.trans hw).le hz
  have hl := local_left hp
  obtain ⟨h₁,h₂,h₃⟩ := h.gap leftD hl
  refine ⟨U,legal_extend h.upper hv (Real.rpow_le_rpow_of_exponent_le hx.le
      (by unfold capacity;linarith)),fun v => (avoids_mono hv v).trans (h.brackets v).2,
    le_trans ?_ h₂,?_⟩
  · exact prod_nonneg fun p H => sub_nonneg.mpr (by linarith [(Brun.half hp hl p H).2])
  · rw [Real.log_rpow hx₀,Real.sqrt_mul hη.le] at hm
    rw [show 2*C/√η/√(log X) = 2*(C/(√η*√(log X))) by ring]
    linarith only [h₁,h₃,hm]
end GLPrime.Mass.Quad
end
end

-- PrimeMass.Combined
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open Weights Plain
variable (Q : Quad f) {τ : ℝ}
def retained (τ δ X : ℝ) (r : ℕ) :=
  both f X r (Q.semi (height τ X)) (Q.colour 1 (X^δ))
lemma product_lower {a b l u t s κ V : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : a ≤ l) (hu : 0 ≤ u) (hu' : u ≤ b) (hv : 0 < V)
    (ht : V ≤ t) (hs : t - s ≤ κ * V) (he : b*κ = a/2) :
    (a/2)*V ≤ l*t-u*t+u*s := by
  have hk : 0 < κ := pos_of_mul_pos_right (he.symm ▸ half_pos ha) hb.le
  have hc := (mul_le_mul_of_nonneg_left hs hu).trans
    (mul_le_mul_of_nonneg_right hu' (mul_pos hk hv).le)
  rw [← mul_assoc b,he] at hc
  linarith only [hc,mul_le_mul hl ht hv.le (ha.le.trans hl)]
lemma root_main (hx : 1 < X) :
    weight f X r * (A*√τ/√(log X)/2 * (C/√(log (X^δ)))) =
      (1/(2*f.totient:ℝ)*A*C/2) * (√τ/√δ) * unitSize X r := by
  have hl := Real.log_pos hx
  rw [weight,unitSize,Real.log_rpow (zero_lt_one.trans hx),
    Real.sqrt_mul' _ hl.le]
  calc
    _ = (1/(2*f.totient:ℝ)*A*C/2) * (√τ/√δ) * (X/(r.totient*(√(log X))^2)) := by ring
    _ = _ := by rw [Real.sq_sqrt hl.le]
theorem abundant :
    ∃ D : ℝ, 0 < D ∧ ∀ τ : ℝ, 0 < τ → τ < 1/16 → ∃ η : ℝ, 0 < η ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ η → ∀ᶠ X : ℝ in atTop,
        ∀ r : ℕ, Ready f Q.sigma r → (r:ℝ) ≤ X^(rate τ) →
        D*(√τ/√δ)*unitSize X r - unitSize X r ≤ amount (Q.retained τ δ X r) := by
  obtain ⟨A,hA,hl⟩ := Q.inert_lower
  obtain ⟨B,hB,hu⟩ := Q.inert_upper
  obtain ⟨C,hC,hc⟩ := Q.split_prod
  have hf := Nat.totient_pos.mpr Q.pos
  refine ⟨1/(2*f.totient:ℝ)*A*C/2,by positivity,?_⟩
  intro τ hτ ht
  let κ := A*√τ/(2*B)
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨η,hη,h⟩ := power (by unfold rate;positivity : 0 < rate τ) hk
  refine ⟨η,hη,?_⟩
  intro δ hδ hd
  filter_upwards [hl τ hτ ht,hu τ hτ ht,Q.paired,room hτ f,(tendsto_rpow_atTop hδ).eventually hc,
    eventually_gt_atTop 1] with X h₁ h₂ h₃ h₄ h₅ hx r hr hr'
  have hx₀ := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hw := Real.one_lt_rpow hx hδ
  obtain ⟨L,hL,hLa,hLm⟩ := h₁
  obtain ⟨U,hU,hUa,hUp,hUm⟩ := h₂
  obtain ⟨S,T,hST⟩ := h δ hδ hd X hx _ (Q.primes (Or.inl rfl) hw)
  obtain ⟨hm,he⟩ := h₄ r hr.1 hr'
  have hh := h₃ r (height τ X) (X^δ) _ _ hr (by positivity) (by positivity) hm
  obtain ⟨_,ht',hs⟩ := hST.gap _ (Q.split_local hw r)
  have hv := h₅ r
  have hw' := Real.log_pos hw
  have hg := product_lower (by positivity) (by positivity) hLm hUp hUm
    (lt_of_lt_of_le (by positivity) hv) ht' hs (by unfold κ; field_simp)
  have hpos : 0 ≤ weight f X r := by unfold weight;positivity
  have hmain := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ A*√τ/√(log X)/2)).trans hg) hpos
  rw [root_main hx] at hmain
  refine le_trans ?_ (vector_sum f r X hLa hUa hST.brackets)
  linarith only [(abs_le.mp (hh L T hL hST.upper)).1,(abs_le.mp (hh U T hU hST.upper)).2,
    (abs_le.mp (hh U S hU hST.lower)).1,hmain,he]
end GLPrime.Mass.Quad
end
end

-- PrimeMass.Band
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open IwaniecShift.Mixed
variable (Q : Quad f) {τ : ℝ}
def band (τ X : ℝ) := (Ioc ⌊X^(1/2-3*τ)⌋₊ ⌊X^(1/2+3*τ)⌋₊).filter
  fun q => q.Prime ∧ Q.label q = 3
lemma band_mem (hx : 0 < X) :
    q ∈ Q.band τ X ↔ q.Prime ∧ Q.label q = 3 ∧ X^(1/2-3*τ) < (q:ℝ) ∧
      (q:ℝ) ≤ X^(1/2+3*τ) := by
  rw [band,mem_filter,mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity)]
  tauto
lemma floor_buffer {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    ∀ᶠ X : ℝ in atTop, X^a ≤ (⌊X^b⌋₊:ℝ) := by
  filter_upwards [eventually_gt_atTop 1,saving (sub_pos.mpr hb) 2 0] with X hx hh
  rw [pow_zero,mul_one] at hh
  have hh' := Real.one_lt_rpow hx ha
  have h := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ X^a)
  rw [← Real.rpow_add (zero_lt_one.trans hx),add_sub_cancel] at h
  linarith [Nat.lt_floor_add_one (X^b)]
lemma band_sum (hτ : 0 < τ) (ht : τ < 1/16) :
    ∀ᶠ X : ℝ in atTop, (∑ p ∈ Q.band τ X, (1:ℝ)/p) ≤ 15*τ := by
  let _ : Halves f := Q.halves
  obtain ⟨K,hK,h⟩ := mertens_reciprocal (Or.inr rfl)
  have ha : 0 < 1/2-4*τ := by linarith
  filter_upwards [eventually_gt_atTop 1,floor_buffer ha (by linarith : 1/2-4*τ < 1/2-3*τ),
    Real.tendsto_log_atTop.eventually_ge_atTop (K/(τ*(1/2-4*τ)))]
    with X hx hm hX
  let m := ⌊X^(1/2-3*τ)⌋₊
  let n := ⌊X^(1/2+3*τ)⌋₊
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hm' : 1 < m := by exact_mod_cast (Real.one_lt_rpow hx ha).trans_le hm
  have hmn : m ≤ n := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
  have hs := h m n hm' hmn
  have he : (Ioc m n).filter (fun p => p.Prime ∧ min p (Halves.label p) = 3) =
      Q.band τ X := by
    refine filter_congr fun p _ => and_congr_right fun hp => ?_
    change min p (Q.label p) = 3 ↔ Q.label p = 3
    rw [Q.min_eq hp]
  rw [he] at hs
  have hm₁ : (1/2-4*τ)*log X ≤ log m := by
    rw [← Real.log_rpow hx₀]
    exact Real.log_le_log (by positivity) hm
  have hm₂ : 0 < log m := lt_of_lt_of_le (by positivity) hm₁
  have hn : log n ≤ (1/2+3*τ)*log X := by
    rw [← Real.log_rpow hx₀]
    have hnn : 0 < n := by omega
    exact Real.log_le_log (by positivity) (Nat.floor_le (by positivity))
  have hn₂ : 0 < log n := Real.log_pos (by exact_mod_cast hm'.trans_le hmn)
  have hu : K/log m ≤ τ := by
    rw [div_le_iff₀ hm₂]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm₁ hτ.le)
    rw [← mul_assoc,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hX
  have hd : log (log n) - log (log m) ≤ 28*τ := by
    rw [← Real.log_div hn₂.ne' hm₂.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hn₂ hm₂)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hm₂]
    refine hn.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm₁ (by positivity)))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hl.le
    nlinarith
  linarith only [(abs_le.mp hs).2,hu,hd]
end GLPrime.Mass.Quad
end
end

-- PrimeMass.Strip
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open Weights Euler OGP.Model
variable (Q : Quad f) {τ : ℝ}
def strip (τ δ X : ℝ) := Q.colour 1 (X^(5*τ)) \ Q.colour 1 (X^δ)
lemma strip_mem (hx : 0 < X) :
    p ∈ Q.strip τ δ X ↔ p.Prime ∧ Q.label p = 1 ∧ X^δ < (p:ℝ) ∧ (p:ℝ) ≤ X^(5*τ) := by
  rw [strip,Finset.mem_sdiff,Q.mem_colour (Or.inl rfl) (by positivity),
    Q.mem_colour (Or.inl rfl) (by positivity)]
  grind
lemma strip_prime (τ δ X : ℝ) : PrimeSet (Q.strip τ δ X) :=
  fun _ h => (mem_filter.mp (Finset.mem_sdiff.mp h).1).2.1
lemma left_upper (hp : p.Prime) :
    0 < leftD p ∧ leftD p ≤ 1/(p:ℝ)+2*(1/(p:ℝ)^2) := by
  have he : Plain.localD 1 p = leftD p := by
    rw [Plain.cases_local hp,ite_eq_right hp.not_dvd_one]
    rfl
  exact ⟨div_pos one_pos (sub_pos.mpr (by exact_mod_cast hp.one_lt)),he ▸ (Plain.upper 1 hp).2.2⟩
lemma strip_prod :
    ∃ C : ℝ, 0 < C ∧ ∀ τ δ : ℝ, 0 < τ → 0 < δ → δ ≤ τ →
      ∀ᶠ X : ℝ in atTop, full leftD (Q.strip τ δ X) ≤ C * (√τ/√δ) := by
  obtain ⟨K,_,h⟩ := Q.reciprocal (Or.inl rfl)
  let C := exp (2*K+2*squareMass+log 5/2)
  refine ⟨C,Real.exp_pos _,?_⟩
  intro τ δ hτ hδ hd
  filter_upwards [(tendsto_rpow_atTop (show 0 < 5*τ by positivity)).eventually h,
    (tendsto_rpow_atTop hδ).eventually h,eventually_gt_atTop 1] with X h₁ h₂ hx
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hi : Q.colour 1 (X^δ) ⊆ Q.colour 1 (X^(5*τ)) := by
    intro p H
    obtain ⟨hp,he,hu⟩ := (Q.mem_colour (Or.inl rfl) (by positivity)).mp H
    exact (Q.mem_colour (Or.inl rfl) (by positivity)).mpr ⟨hp,he,
      hu.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))⟩
  let P := Q.strip τ δ X
  have hpos (p) (H : p ∈ P) : 0 < 1+leftD p := add_pos one_pos
    (left_upper (Q.strip_prime _ _ _ p H)).1
  have hC : 0 < C := Real.exp_pos _
  rw [full,← Real.log_le_log_iff (prod_pos hpos) (by positivity),Real.log_prod
    (fun p H => (hpos p H).ne'),Real.log_mul hC.ne' (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_sqrt hτ.le,
    Real.log_sqrt hδ.le]
  refine le_trans (b := ∑ p ∈ P, (1/(p:ℝ)+2*(1/(p:ℝ)^2))) (sum_le_sum ?_) ?_
  · intro p H
    exact (Real.log_le_sub_one_of_pos (hpos p H)).trans
      ((by ring : 1+leftD p-1=leftD p).le.trans (left_upper (Q.strip_prime _ _ _ p H)).2)
  rw [sum_add_distrib,← mul_sum,show (∑ p ∈ P, 1/(p:ℝ)) =
    (∑ p ∈ Q.colour 1 (X^(5*τ)), 1/(p:ℝ)) -
    (∑ p ∈ Q.colour 1 (X^δ), 1/(p:ℝ)) from sum_sdiff_eq_sub hi]
  rw [Real.log_rpow hx₀,Real.log_mul (by positivity) hl.ne',
    Real.log_mul (by norm_num : (5:ℝ) ≠ 0) hτ.ne'] at h₁
  rw [Real.log_rpow hx₀,Real.log_mul hδ.ne' hl.ne'] at h₂
  unfold C
  rw [Real.log_exp]
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,sq_bound P]
lemma term_index (hp : PrimeSet D) :
    term leftD D = 1/((index D).totient:ℝ) := by
  have hs : Squarefree (index D) := by
    have ht := Nat.squarefree_prod_primeFactors (index D)
    rw [idx_prime hp] at ht
    exact ht
  rw [← leftD_eq hs,idx_prime hp]
  rfl
end GLPrime.Mass.Quad
end
end

-- PrimeMass.Parity
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
variable (Q : Quad f) {τ : ℝ}
lemma split_value (hn : Squarefree n) (h : Factors Q.sigma n) : Q.ψ n = 1 := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  rw [Nat.cast_prod,map_prod]
  refine prod_eq_one fun p H => ?_
  have hh : Q.label p = 1 := h p (Nat.prime_of_mem_primeFactors H)
    (Nat.dvd_of_mem_primeFactors H)
  have ht := Q.zero_free one_ne_zero hh
  by_contra h'
  rw [label,ite_eq_left ht,ite_eq_right h'] at hh
  contradiction
lemma co_value (hr : Ready f Q.sigma r) (hp : p ∈ base f X r) : Q.ψ (co r p) = 1 := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hp
  have he : ((p+2:ℕ) : ZMod f) = 1 := by
    rw [show p+2=p+1+1 by omega,Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr h₁]
    simp
  rw [← co_spec h₂,Nat.cast_mul] at he
  have hv := congrArg Q.ψ he
  rw [map_mul,map_one,Q.split_value hr.2.2.1 hr.2.2.2,one_mul] at hv
  exact hv
lemma colour_cases (h : n.Coprime f) (hd : p ∣ n) : Q.sigma p ∨ Q.label p = 3 := by
  unfold sigma label
  rw [ite_eq_left (h.of_dvd_left hd)]
  split <;> simp
lemma nonsplit (h : n.Coprime f) (hn : ¬ Factors Q.sigma n) :
    ∃ q, q.Prime ∧ q ∣ n ∧ Q.label q = 3 := by
  unfold Factors at hn
  push Not at hn
  obtain ⟨q,hq,hd,hs⟩ := hn
  exact ⟨q,hq,hd,(Q.colour_cases h hd).resolve_left hs⟩
lemma pair (h : n.Coprime f) (hn : Squarefree n) (hv : Q.ψ n = 1)
    (hs : ¬ Factors Q.sigma n) :
    ∃ a b d : ℕ, n = a*(b*d) ∧ a.Prime ∧ b.Prime ∧ Q.label a = 3 ∧ Q.label b = 3 := by
  obtain ⟨q,hq,hq',he⟩ := Q.nonsplit h hs
  obtain ⟨m,hm⟩ := hq'
  have hh : m ∣ n := ⟨q,hm.trans (mul_comm _ _)⟩
  have ht := h.of_dvd_left (show q ∣ n from ⟨_,hm⟩)
  have hqv : Q.ψ q = -1 := (Q.dichotomy ht).resolve_left fun h₁ => by
    rw [label,ite_eq_left ht,ite_eq_left h₁] at he
    contradiction
  have hu : ¬ Factors Q.sigma m := by
    intro h₁
    rw [hm,Nat.cast_mul,map_mul,hqv,Q.split_value (hn.squarefree_of_dvd hh) h₁,
      mul_one] at hv
    norm_num at hv
  obtain ⟨b,hb,⟨d,hbd⟩,hb'⟩ := Q.nonsplit (h.of_dvd_left hh) hu
  exact ⟨q,b,d,hm.trans (by rw [hbd]),hq,hb,he,hb'⟩
lemma retained_base (hp : p ∈ Q.retained τ δ X r) : p ∈ base f X r :=
  (mem_filter.mp hp).1
lemma inert_large (hp : p ∈ Q.retained τ δ X r) (hq : q.Prime) (he : Q.label q = 3)
    (hd : q ∣ co r p) : height τ X ≤ q :=
  le_of_not_gt fun h => (mem_filter.mp hp).2.1 q (Q.mem_semi.mpr ⟨hq,he,h⟩) hd
lemma retained_rough (hx : 0 < X) (hw : X^δ < (height τ X:ℝ)) :
    Q.retained τ δ X r ⊆ rough f X (X^δ) r := by
  intro p H
  have hp := Q.retained_base H
  refine mem_filter.mpr ⟨hp,?_⟩
  intro q hq hd
  rcases Q.colour_cases (co_free hp) hd with hs | hs
  · by_contra! hh
    exact (mem_filter.mp H).2.2 q
      ((Q.mem_colour (Or.inl rfl) (by positivity)).mpr ⟨hq,hs,hh⟩) hd
  · exact lt_of_lt_of_le hw (by exact_mod_cast Q.inert_large H hq hs hd)
end GLPrime.Mass.Quad
end
end

-- PrimeMass.Exceptions
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open Euler
variable (Q : Quad f) {τ : ℝ}
def lost (τ δ X : ℝ) (r : ℕ) :=
  (Q.retained τ δ X r).filter fun p => Squarefree (co r p) ∧ ¬ Factors Q.sigma (co r p)
lemma pair_size {a b d : ℝ} (hx : 1 < X) (h : a*(b*d) ≤ 2*X)
    (ha : X^(1/2-2*τ) ≤ a) (hb : X^(1/2-2*τ) ≤ b) (hd : 1 ≤ d)
    (hs : 2 ≤ X^τ) : a ≤ X^(1/2+3*τ) ∧ d ≤ X^(5*τ) := by
  have hx₀ := zero_lt_one.trans hx
  have hz : 0 < X^(1/2-2*τ) := by positivity
  have h' := h.trans (mul_le_mul_of_nonneg_right hs hx₀.le)
  have ha₀ := hz.trans_le ha
  constructor
  · apply le_of_mul_le_mul_right _ hz
    refine le_trans (mul_le_mul_of_nonneg_left
      (hb.trans (le_mul_of_one_le_right (hz.trans_le hb).le hd)) ha₀.le) (h'.trans ?_)
    rw [← Real.rpow_add hx₀,show 1/2+3*τ+(1/2-2*τ) = τ+1 by ring,
      Real.rpow_add hx₀,Real.rpow_one]
  · apply le_of_mul_le_mul_left _ (mul_pos hz hz)
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul ha hb hz.le ha₀.le)
      (zero_le_one.trans hd)) ?_
    rw [mul_assoc a]
    refine h'.trans ?_
    rw [← Real.rpow_add hx₀,← Real.rpow_add hx₀,show 1/2-2*τ+(1/2-2*τ)+5*τ = τ+1 by ring,
      Real.rpow_add hx₀,Real.rpow_one]
lemma large_pow (hx : 1 < X) (ht : τ < 1/16) (hd : δ ≤ τ)
    (hh : X^(1/2-2*τ) ≤ (height τ X:ℝ)) : X^δ < (height τ X:ℝ) :=
  (Real.rpow_lt_rpow_of_exponent_lt hx (show δ < 1/2-2*τ by linarith)).trans_le hh
lemma lost_cover (hx : 2 ≤ X) (hτ : 0 < τ) (ht : τ < 1/16) (hd : δ ≤ τ)
    (hh : X^(1/2-2*τ) ≤ (height τ X:ℝ)) (hs : 2 ≤ X^τ)
    (hr : Ready f Q.sigma r) (hp : p ∈ Q.lost τ δ X r) :
    ∃ D ∈ (Q.strip τ δ X).powerset, ∃ q ∈ Q.band τ X,
      p ∈ fragment X (X^(1/4:ℝ)) (r*index D*q) := by
  have hx' : 1 < X := by linarith
  have hx₀ := zero_lt_one.trans hx'
  obtain ⟨h,hv,hn⟩ := mem_filter.mp hp
  have hu := Q.retained_base h
  obtain ⟨hw,_,hrd⟩ := mem_filter.mp hu
  have hrgh := (mem_filter.mp (Q.retained_rough hx₀ (large_pow hx' ht hd hh) h)).2
  obtain ⟨a,b,d,he,ha,hb,ha',hb'⟩ := Q.pair (co_free hu) hv (Q.co_value hr hu) hn
  have hdv : d ∣ co r p := by rw [he];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hd₁ := Nat.pos_of_dvd_of_pos hdv (co_pos hrd)
  have hd₂ : (1:ℝ) ≤ d := by exact_mod_cast hd₁
  have ha₁ : X^(1/2-2*τ) ≤ (a:ℝ) := hh.trans (Nat.cast_le.mpr (Q.inert_large h ha ha'
    (by rw [he];exact dvd_mul_right _ _)))
  have hb₁ : X^(1/2-2*τ) ≤ (b:ℝ) := hh.trans (Nat.cast_le.mpr (Q.inert_large h hb hb'
    (by rw [he];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)))
  have hc : (a:ℝ)*(b*d) ≤ 2*X := by
    rw [← Nat.cast_mul,← Nat.cast_mul,← he]
    refine (co_bounds hx hr.1 hw hrd).2.trans ?_
    exact div_le_self (by positivity) (by exact_mod_cast hr.1)
  obtain ⟨ha₂,hd₃⟩ := pair_size hx' hc ha₁ hb₁ hd₂ hs
  refine ⟨d.primeFactors,mem_powerset.mpr ?_,a,(Q.band_mem hx₀).mpr ⟨ha,ha',
    (Real.rpow_lt_rpow_of_exponent_lt hx' (by linarith)).trans_le ha₁,ha₂⟩,?_⟩
  · intro q H
    have hq := Nat.prime_of_mem_primeFactors H
    have hq' := Nat.dvd_of_mem_primeFactors H
    have hqv := dvd_trans hq' hdv
    have ht' : (q:ℝ) ≤ X^(5*τ) := (Nat.cast_le.mpr (Nat.le_of_dvd hd₁ hq')).trans hd₃
    refine (Q.strip_mem hx₀).mpr ⟨hq,?_,hrgh q hq hqv,ht'⟩
    refine (Q.colour_cases (co_free hu) hqv).resolve_right fun he' => ?_
    have hh' := (Real.rpow_lt_rpow_of_exponent_lt hx' (show 5*τ < 1/2-2*τ by linarith)).trans_le hh
    exact (ht'.trans_lt hh').not_ge (Nat.cast_le.mpr (Q.inert_large h hq he' hqv))
  · rw [index,Nat.prod_primeFactors_of_squarefree (hv.squarefree_of_dvd hdv)]
    have heq : p+2 = r*d*a*b := by rw [← co_spec hrd,he];ring
    have hm : r*d*a ∣ p+2 := ⟨_,heq⟩
    have he' : co (r*d*a) p = b := Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (Nat.mul_pos hr.1 hd₁) ha.pos) ((co_spec hm).trans heq)
    have hb₂ : X^(1/4:ℝ) < (b:ℝ) :=
      (Real.rpow_lt_rpow_of_exponent_lt hx' (by linarith)).trans_le hb₁
    exact mem_filter.mpr ⟨hw,hm,he'.symm ▸ hb₂.le,he'.symm ▸ prime_rough hb hb₂⟩
end GLPrime.Mass.Quad
end
end

-- PrimeMass.Charge
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open Euler Weights
variable (Q : Quad f) {τ : ℝ}
lemma unit_index (hx : 1 < X) (hr : 0 < r) (hp : OGP.Model.PrimeSet D) :
    unitSize X (r*index D) ≤ term leftD D * unitSize X r := by
  have hh := idx_pos hp
  have ht := Nat.totient_pos.mpr hr
  have hu := Nat.totient_pos.mpr hh
  have hv := Nat.totient_pos.mpr (Nat.mul_pos hr hh)
  have hf : (r.totient:ℝ)*(index D).totient ≤ (r*index D).totient :=
    by exact_mod_cast Nat.totient_super_multiplicative r (index D)
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [term_index hp,unitSize,unitSize]
  field_simp
  linarith only [hf]
lemma lost_sum (hx : 2 ≤ X) (hτ : 0 < τ) (ht : τ < 1/16) (hd : δ ≤ τ)
    (hh : X^(1/2-2*τ) ≤ (height τ X:ℝ)) (hs : 2 ≤ X^τ)
    (hr : Ready f Q.sigma r) (hC : 0 < C)
    (h : ∀ s : ℕ, 0 < s → amount (fragment X (X^(1/4:ℝ)) s) ≤ C*unitSize X s) :
    amount (Q.lost τ δ X r) ≤ full leftD (Q.strip τ δ X) *
      (∑ p ∈ Q.band τ X, (1:ℝ)/p) * (2*C*unitSize X r) := by
  have hx' : 1 < X := by linarith
  let S := (Q.strip τ δ X).powerset ×ˢ Q.band τ X
  let U (x : Finset ℕ × ℕ) := fragment X (X^(1/4:ℝ)) (r*index x.1*x.2)
  have hcov : ∀ p ∈ Q.lost τ δ X r, ∃ q ∈ S, p ∈ U q := by
    intro p H
    obtain ⟨D,hD,q,hq,hp⟩ := Q.lost_cover hx hτ ht hd hh hs hr H
    exact ⟨(D,q),mem_product.mpr ⟨hD,hq⟩,hp⟩
  refine (amount_cover_any hcov).trans ?_
  unfold S
  rw [full_eq,sum_product,sum_mul_sum,sum_mul]
  refine sum_le_sum fun D hD => ?_
  rw [sum_mul]
  refine sum_le_sum fun q hq => ?_
  have hP := (Q.strip_prime τ δ X).sub (mem_powerset.mp hD)
  have hp := (mem_filter.mp hq).2.1
  have hu := Nat.mul_pos hr.1 (idx_pos hP)
  refine (h _ (Nat.mul_pos hu hp.pos)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ((unit_mul hx' hu hp).trans
    (mul_le_mul_of_nonneg_left (unit_index hx' hr.1 hP) (by positivity))) hC.le) ?_
  apply le_of_eq
  ring
theorem lost_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ τ δ : ℝ, 0 < τ → τ < 1/16 → 0 < δ → δ ≤ τ →
      ∀ᶠ X : ℝ in atTop, ∀ r : ℕ, Ready f Q.sigma r →
        amount (Q.lost τ δ X r) ≤ B*τ*(√τ/√δ)*unitSize X r := by
  obtain ⟨A,hA,ha⟩ := Q.strip_prod
  obtain ⟨C,hC,hc⟩ := fragment_bound (by norm_num : (0:ℝ)<1/4) (by norm_num)
  refine ⟨30*A*C,by positivity,?_⟩
  intro τ δ hτ ht hδ hd
  filter_upwards [ha τ δ hτ hδ hd,Q.band_sum hτ ht,hc,high hτ ht,
    saving hτ 2 0,eventually_ge_atTop 2] with X h₁ h₂ hu hh hs hx r hr
  rw [pow_zero,mul_one] at hs
  refine (Q.lost_sum hx hτ ht hd hh hs hr hC hu).trans ?_
  have hv := unit_pos (by linarith : 1 < X) hr.1
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂
    (sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity :
      0 ≤ 2*C*unitSize X r)).trans_eq ?_
  ring
end GLPrime.Mass.Quad
end
end

end Ogp01PrimeMassProof
