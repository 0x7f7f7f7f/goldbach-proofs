import Conjectures.Goldbach.LiLiuRampFloor.Reflection
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Density
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Characters
import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.ExplicitFormula

section

/-! Explicit error for a central prime progression, with real endpoints. -/

open Finset ArithmeticFunction Conjectures.Goldbach
open Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Explicit
noncomputable section

def apSet (t : ℝ) (d a : ℕ) : Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter fun n => Nat.ModEq d n a

def band (X d : ℕ) := apSet (2*X/3) d X \ apSet (X/3) d X

def powers (X d : ℕ) :=
  ∑ n ∈ (band X d).filter (fun n => ¬ n.Prime), vonMangoldt n

theorem mem_band {X d n : ℕ} :
    n ∈ band X d ↔ X < 3*n ∧ 3*n ≤ 2*X ∧ Nat.ModEq d n X := by
  have left : n ≤ ⌊(X:ℝ)/3⌋₊ ↔ 3*n ≤ X := by
    rw [Nat.le_floor_iff (by positivity),le_div_iff₀ (by norm_num),mul_comm]
    norm_cast
  have right : n ≤ ⌊2*(X:ℝ)/3⌋₊ ↔ 3*n ≤ 2*X := by
    rw [Nat.le_floor_iff (by positivity),le_div_iff₀ (by norm_num),mul_comm]
    norm_cast
  simp only [band,apSet,mem_sdiff,mem_filter,mem_Icc,left,right]
  constructor
  · rintro ⟨⟨⟨hn,h⟩,hm⟩,hl⟩
    exact ⟨lt_of_not_ge (fun h' => hl ⟨⟨hn,h'⟩,hm⟩),h,hm⟩
  · rintro ⟨hl,h,hm⟩
    exact ⟨⟨⟨by omega,h⟩,hm⟩,fun ha => hl.not_ge ha.1.2⟩

theorem psi_difference {X : ℕ} (hx : 128 ≤ X) (he : Even X) (d : ℕ) :
    psiAP (2*(X:ℝ)/3) d X - psiAP (X/3) d X = theta X d + powers X d := by
  have sub : apSet ((X:ℝ)/3) d X ⊆ apSet (2*X/3) d X :=
    filter_subset_filter _ (Icc_subset_Icc_right
      (Nat.floor_mono (by linarith [Nat.cast_nonneg (α := ℝ) X])))
  change (∑ n ∈ apSet (2*(X:ℝ)/3) d X, vonMangoldt n) -
    (∑ n ∈ apSet (X/3) d X, vonMangoldt n) = _
  rw [← sum_sdiff_eq_sub sub,← sum_filter_add_sum_filter_not _ Nat.Prime]
  refine congrArg (· + powers X d) (sum_congr ?_ ?_)
  · ext p
    change p ∈ (band X d).filter Nat.Prime ↔ _
    simp only [mem_filter,mem_band,window,mem_Icc]
    obtain ⟨k,hk⟩ := he
    constructor
    · rintro ⟨⟨hl,hu,hm⟩,hp⟩
      exact ⟨⟨⟨by omega,by omega⟩,hp⟩,hm⟩
    · rintro ⟨⟨⟨hl,hu⟩,hp⟩,hm⟩
      have ho := hp.eq_two_or_odd
      exact ⟨⟨by omega,by omega,hm⟩,hp⟩
  · intro n hn
    exact vonMangoldt_apply_prime (mem_filter.mp (mem_filter.mp hn).1).2

theorem powers_bound {X : ℕ} (hx : 128 ≤ X) (d : ℕ) :
    0 ≤ powers X d ∧ powers X d ≤
      Real.log 4 * Real.sqrt X + 2 * root X * Real.log X := by
  have sub : band X d ⊆ Icc 1 ⌊(X:ℝ)⌋₊ := by
    intro n hn
    obtain ⟨h1,h2,_⟩ := mem_band.mp hn
    rw [mem_Icc,Nat.floor_natCast]
    omega
  refine ⟨sum_nonneg fun _ _ => vonMangoldt_nonneg,?_⟩
  have h := (ExplicitPsiSubTheta X (by exact_mod_cast (show 2 ≤ X by omega))).2
  refine le_trans ?_ h
  dsimp only
  rw [← sum_filter_add_sum_filter_not _ Nat.Prime]
  have hpr : (∑ p ∈ (Icc 1 ⌊(X:ℝ)⌋₊).filter Nat.Prime, vonMangoldt p) =
      ∑ p ∈ (Icc 1 ⌊(X:ℝ)⌋₊).filter Nat.Prime, Real.log (p:ℝ) :=
    sum_congr rfl fun p hp => vonMangoldt_apply_prime (mem_filter.mp hp).2
  rw [hpr,add_sub_cancel_left]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
    (fun _ _ _ => vonMangoldt_nonneg)

theorem endpoint {X d : ℕ} (he : Even X) (hd : d ∈ moduli X)
    {t : ℝ} (ht : 100 ≤ t) :
    |psiAP t d X - t / (d.totient : ℝ)| ≤ rhsBound t d := by
  obtain ⟨h,hco⟩ := mem_filter.mp hd
  have hd1 := (mem_Icc.mp h).1
  by_cases h3 : 3 ≤ d
  · exact GmUnsmoothPsiAp LFunction_ne_zero_of_half_lt_re t d X ht h3 hco.symm
  have hd2 : d ≠ 2 := by
    intro heq
    have h := Nat.eq_one_of_dvd_coprimes hco (dvd_refl d) (heq ▸ even_iff_two_dvd.mp he)
    omega
  have hone : d = 1 := by omega
  subst d
  have h := RhSchoenfeldPsi (grh_implies_rh LFunction_ne_zero_of_half_lt_re) t (by linarith)
  have hf : (Icc 1 ⌊t⌋₊).filter (fun n => Nat.ModEq 1 n X) = Icc 1 ⌊t⌋₊ := by
    ext n
    rw [mem_filter]
    simp [Nat.ModEq,Nat.mod_one]
  rw [psiAP,hf,Nat.totient_one,Nat.cast_one,div_one]
  apply h.trans
  have hl := Real.log_nonneg (show 1 ≤ t by linarith)
  simp only [rhsBound,Nat.cast_one,Real.log_one,zero_mul,zero_div,add_zero,mul_zero]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)

def coeff (L : ℝ) :=
  L^2/(8*Real.pi) + (L/3)*L/(2*Real.pi) + 3/4*L + 1/2*(L/3)

theorem coeff_nonneg {L : ℝ} (hl : 0 ≤ L) : 0 ≤ coeff L := by
  unfold coeff
  positivity

theorem rhs_le {X d : ℕ} (hd : d ∈ moduli X)
    {t : ℝ} (ht : 1 ≤ t) (hX : t ≤ X) :
    rhsBound t d ≤ Real.sqrt t * coeff (Real.log X) := by
  obtain ⟨hd1,hd3⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hd1' : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hd3' : (d:ℝ)^3 ≤ X := by exact_mod_cast (root_cut X d).mp hd3
  have hlog := Real.log_le_log (by positivity : 0 < (d:ℝ)^3) hd3'
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hld : Real.log d ≤ Real.log X / 3 := by linarith
  have hlt := Real.log_le_log (by linarith) hX
  have ht0 := Real.log_nonneg ht
  have hd0 := Real.log_nonneg hd1'
  have hx0 := Real.log_nonneg (ht.trans hX)
  unfold rhsBound coeff
  gcongr

theorem sqrt_endpoints (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (2*x/3) + Real.sqrt (x/3) ≤ 7/5 * Real.sqrt x := by
  have ha : Real.sqrt (2*x/3) ≤ 49/60 * Real.sqrt x := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hx]
    linarith
  have hb : Real.sqrt (x/3) ≤ 7/12 * Real.sqrt x := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hx]
    linarith
  linarith

def rowCost (X : ℕ) :=
  7/5 * Real.sqrt X * coeff (Real.log X) +
    (Real.log 4 * Real.sqrt X + 2 * root X * Real.log X)

theorem row_error {X d : ℕ} (hx : 300 ≤ X) (he : Even X) (hd : d ∈ moduli X) :
    |theta X d - (X:ℝ)/3/(d.totient:ℝ)| ≤ rowCost X := by
  have hx' : (300:ℝ) ≤ X := by exact_mod_cast hx
  have cost (t : ℝ) (ht : 100 ≤ t) (hu : t ≤ X) :=
    (endpoint he hd ht).trans (rhs_le hd (by linarith) hu)
  have hh := cost (2*X/3) (by linarith) (by linarith)
  have hl := cost (X/3) (by linarith) (by linarith)
  have hs := mul_le_mul_of_nonneg_right (sqrt_endpoints X (Nat.cast_nonneg X))
    (coeff_nonneg (Real.log_nonneg (by linarith : (1:ℝ) ≤ X)))
  have hdiff := psi_difference (by omega : 128 ≤ X) he d
  have hp := powers_bound (by omega : 128 ≤ X) d
  have eq : 2*(X:ℝ)/3/(d.totient:ℝ) = 2 * ((X:ℝ)/3/(d.totient:ℝ)) := by ring
  rw [eq] at hh
  unfold rowCost
  rw [abs_le] at hh hl ⊢
  constructor <;> linarith only [hdiff,hp.1,hp.2,hh.1,hh.2,hl.1,hl.2,hs]

end
end CentralRamp.Explicit

end

section

/-! Quadratic edges of the common triangular window. An exact integral
of level sets permits signed weights in the interval bound. -/

open Finset MeasureTheory
open GoldbachR581

namespace CentralRamp.Edge
noncomputable section

def taper (u : ℝ) := max 0 (1-u) ^ 2 / 2

theorem taper_nonneg (u : ℝ) : 0 ≤ taper u := by
  unfold taper
  positivity

theorem affine_integral (B C : ℝ) :
    (∫ t in (0:ℝ)..1, t * (B*(1-t)+C)) = B/6 + C/2 := by
  have he (t : ℝ) : t * (B*(1-t)+C) = (B+C)*t - B*t^2 := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · norm_num
    ring
  · exact (by fun_prop : Continuous (fun t : ℝ => (B+C)*t)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun t : ℝ => B*t^2)).intervalIntegrable _ _

theorem layers {ι : Type*} {S : Finset ι} (r f : ι → ℝ) {B C : ℝ}
    (hr : ∀ i ∈ S, 0 ≤ r i)
    (h : ∀ u : ℝ, 0 < u → u < 1 → ∑ i ∈ S.filter (fun i => r i ≤ u), f i ≤ B*u+C) :
    ∑ i ∈ S, taper (r i) * f i ≤ B/6+C/2 := by
  let g (i : ι) := Set.indicator {t | t ≤ max 0 (1-r i)} (fun t : ℝ => t*f i)
  have gi (i : ι) (_hi : i ∈ S) : IntervalIntegrable (g i) volume 0 1 := by
    have ht : IntervalIntegrable (fun t : ℝ => t*f i) volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ => t*f i)).intervalIntegrable _ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at ht ⊢
    exact ht.indicator measurableSet_Iic
  have val (i : ι) (hi : i ∈ S) : (∫ t in (0:ℝ)..1, g i t) = taper (r i) * f i := by
    have hm : max 0 (1-r i) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨le_max_left _ _,max_le zero_le_one (by linarith only [hr i hi])⟩
    unfold g taper
    rw [intervalIntegral.integral_indicator hm, intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [← Finset.sum_congr rfl val, ← intervalIntegral.integral_finsetSum gi,
    ← affine_integral B C]
  have hgi : IntervalIntegrable (fun t => ∑ i ∈ S, g i t) volume 0 1 := by
    have hg : (fun t => ∑ i ∈ S, g i t) = ∑ i ∈ S, g i := by
      funext t
      rw [Finset.sum_apply]
    rw [hg]
    exact IntervalIntegrable.sum S gi
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hgi
    ((by fun_prop : Continuous (fun t : ℝ => t*(B*(1-t)+C))).intervalIntegrable _ _) ?_
  intro t ht
  have hp := ht.1
  have hu := ht.2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (h (1-t) (by linarith) (by linarith)) hp.le)
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hc : t ∈ {s | s ≤ max 0 (1-r i)} ↔ r i ≤ 1-t := by
    rw [Set.mem_ofPred_eq, le_max_iff, or_iff_right hp.not_ge]
    constructor <;> intro h' <;> linarith
  simp only [g, Set.indicator, hc,mul_ite,mul_zero]

def dist (δ c p : ℝ) := |Real.log p - Real.log c| / δ

def radius (δ : ℝ) := δ * (1+2*δ)

theorem close {δ c p u : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/40)
    (hc : 0 < c) (hp : 0 < p) (hu : 0 < u) (hu' : u < 1) (h : dist δ c p ≤ u) :
    c - c*radius δ*u < p ∧ p < c + c*radius δ*u := by
  let z := Real.log p - Real.log c
  have hz : |z| ≤ u*δ := (div_le_iff₀ hδ).mp h
  have hus : u*δ ≤ δ := mul_le_of_le_one_left hδ.le hu'.le
  have hζ := Real.abs_exp_sub_one_sub_id_le (by linarith : |z| ≤ 1)
  have hzz : z^2 ≤ (u*δ)*δ := by
    rw [← sq_abs,pow_two]
    exact mul_le_mul hz (hz.trans hus) (abs_nonneg _) (by positivity)
  have hres : |Real.exp z - 1| < radius δ*u := by
    have ht := abs_sub_le (Real.exp z - 1) z 0
    rw [sub_zero, sub_zero] at ht
    unfold radius
    nlinarith only [ht,hζ,hz,hzz,show 0 < u * δ^2 by positivity]
  have hmul := mul_lt_mul_of_pos_left hres hc
  have he : c*(Real.exp z-1) = p-c := by
    rw [show z = Real.log (p/c) by rw [Real.log_div hp.ne' hc.ne'], Real.exp_log (by positivity)]
    field_simp
  rw [← abs_of_pos hc,← abs_mul,abs_of_pos hc, he] at hmul
  rcases abs_lt.mp hmul with ⟨hl,hh⟩
  constructor <;> linarith

theorem window_distance {δ w : ℝ} (hδ : 0 < δ) :
    |(if w ≤ 0 then (1:ℝ) else 0) - Triangular.window δ w| = taper (|w|/δ) := by
  by_cases h : w ≤ 0
  · rw [ite_eq_left h, abs_of_nonpos h]
    by_cases hl : w ≤ -δ
    · have hh : 1 - -w/δ ≤ 0 := sub_nonpos.mpr ((one_le_div hδ).mpr (by linarith))
      rw [Triangular.window_eq_one hl,sub_self,abs_zero,taper,max_eq_left hh]
      norm_num
    · have hh : 0 ≤ 1 - -w/δ := sub_nonneg.mpr ((div_le_one hδ).mpr (by linarith))
      rw [Triangular.window,ite_eq_right hl,ite_eq_left h,sub_sub_cancel,
        abs_of_nonneg (by positivity),taper,max_eq_right hh]
      field_simp
      ring
  · have hp : 0 < w := lt_of_not_ge h
    rw [ite_eq_right h,abs_of_pos hp,zero_sub,abs_neg]
    by_cases hh : w < δ
    · have h' := sub_nonneg.mpr ((div_le_one hδ).mpr hh.le)
      rw [Triangular.window, ite_eq_right (by linarith : ¬ w ≤ -δ), ite_eq_right h,
        ite_eq_left hh,abs_of_nonneg (by positivity),taper,max_eq_right h']
      field_simp
    · have hs := sub_nonpos.mpr ((one_le_div hδ).mpr (le_of_not_gt hh))
      rw [Triangular.window_eq_zero hδ (le_of_not_gt hh),abs_zero,taper,max_eq_left hs]
      norm_num

theorem edge_distance {δ c p : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hp : 0 < p) :
    |(if p ≤ c then (1:ℝ) else 0) - Triangular.window δ (Real.log p - Real.log c)| =
      taper (dist δ c p) := by
  simpa only [dist,sub_nonpos,Real.log_le_log_iff hp hc] using
    (window_distance (w := Real.log p - Real.log c) hδ)

end
end CentralRamp.Edge

end

section

/-! Endpoint control by Cauchy-Schwarz with a Selberg second moment.
The prime side and the reflected-integer side use the same level sets. -/

open Finset ArithmeticFunction Conjectures.Goldbach
open Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Edge
noncomputable section

def psiCost (X : ℕ) := Real.sqrt X * (Real.log X)^2 / 25

theorem psi_cost {X : ℕ} {v : ℝ} (h : 74 ≤ v) (hu : v ≤ X) :
    |(∑ n ∈ Icc 1 ⌊v⌋₊, vonMangoldt n) - v| ≤ psiCost X := by
  have hs := RhSchoenfeldPsi (grh_implies_rh LFunction_ne_zero_of_half_lt_re) v (by linarith)
  have hl := Real.log_nonneg (by linarith : 1 ≤ v)
  have hu' := Real.log_le_log (by linarith : 0 < v) hu
  have hp : (25:ℝ) ≤ 8*Real.pi := by linarith [Real.pi_gt_d2]
  refine hs.trans ?_
  unfold psiCost
  gcongr

theorem prime_interval {X : ℕ} {a b : ℝ} {s : Finset ℕ}
    (ha : 74 ≤ a) (hab : a ≤ b) (hb : b ≤ X)
    (hp : ∀ p ∈ s, p.Prime ∧ a < (p:ℝ) ∧ (p:ℝ) ≤ b) :
    ∑ p ∈ s, Real.log p ≤ (b-a) + 2 * psiCost X := by
  have hsub : s ⊆ Icc 1 ⌊b⌋₊ \ Icc 1 ⌊a⌋₊ := by
    intro p h
    obtain ⟨hpr,h1,h2⟩ := hp p h
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hpr.pos,(Nat.le_floor_iff (by linarith)).mpr h2⟩,
      fun h' => h1.not_ge ((Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp h').2)⟩
  have e : (∑ p ∈ s, Real.log (p:ℝ)) = ∑ p ∈ s, vonMangoldt p :=
    sum_congr rfl fun p h => (vonMangoldt_apply_prime (hp p h).1).symm
  rw [e]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
  rw [sum_sdiff_eq_sub (Icc_subset_Icc_right (Nat.floor_mono hab))]
  linarith only [(abs_le.mp (psi_cost ha (hab.trans hb))).1,
    (abs_le.mp (psi_cost (ha.trans hab) hb)).2]

theorem reflected_square {X : ℕ} (hx : 0 < X) {a b : ℝ} {s : Finset ℕ}
    (hab : a ≤ b) (hb : b ≤ X)
    (hp : ∀ p ∈ s, a < (p:ℝ) ∧ (p:ℝ) < b) :
    ∑ p ∈ s, short X (X-p) ^ 2 ≤ (b-a)*(21/20 * (Real.log X/3)) + root X ^ 2 := by
  have h := Hybrid.short_square hx (sub_nonneg.mpr hb) (sub_le_sub_left hab (X:ℝ))
  rw [show ((X:ℝ)-a) - (X-b) = b-a by ring] at h
  have hpx (p : ℕ) (h : p ∈ s) : p ≤ X := by
    exact_mod_cast ((hp p h).2.le.trans hb)
  refine le_trans (sum_le_sum_of_injOn (fun p => X-p) ?_ ?_ (fun _ _ => le_rfl)
    (fun _ _ _ => sq_nonneg _)) h
  · intro p hp' q hq' he
    have hp1 := hpx p hp'
    have hq1 := hpx q hq'
    dsimp only at he
    omega
  · intro m hm
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hm
    obtain ⟨hp1,hp2⟩ := hp p hp'
    rw [mem_Ioc, Nat.floor_lt (sub_nonneg.mpr hb),
      Nat.le_floor_iff (by linarith),Nat.cast_sub (hpx p hp')]
    constructor <;> linarith

theorem radius_bound {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/40) :
    0 < radius δ ∧ radius δ ≤ 1/30 := by
  unfold radius
  exact ⟨by positivity, by nlinarith⟩

theorem edge_range {X : ℕ} {δ c u : ℝ} (hX : 300 ≤ X)
    (hδ : 0 < δ) (hd : δ ≤ 1/40) (hl : (X:ℝ)/3 ≤ c) (hh : c ≤ 2*X/3)
    (hu : 0 < u) (hu' : u < 1) :
    74 ≤ c - c*radius δ*u ∧ c - c*radius δ*u ≤ c + c*radius δ*u ∧
    c + c*radius δ*u ≤ X := by
  have hx : (300:ℝ) ≤ X := by exact_mod_cast hX
  have hc : 0 < c := by linarith
  obtain ⟨hr,hb⟩ := radius_bound hδ hd
  have hw : c * radius δ * u ≤ c * (1/30) * 1 := by gcongr
  have hp : 0 ≤ c * radius δ * u := by positivity
  constructor
  · linarith
  exact ⟨by linarith, by linarith⟩

def primeBound (X : ℕ) (ρ : ℝ) := (X:ℝ)*ρ/3 + 2*psiCost X

def squareBound (X : ℕ) (ρ : ℝ) := (X:ℝ)*ρ/3 * (21/20 * (Real.log X/3)) + root X ^ 2

def shoulder (δ c : ℝ) (p : ℕ) := taper (dist δ c p)

def ends (X : ℕ) (δ : ℝ) (p : ℕ) :=
  shoulder δ ((X:ℝ)/3) p + shoulder δ (2*(X:ℝ)/3) p

theorem ends_nonneg (X : ℕ) (δ : ℝ) (p : ℕ) : 0 ≤ ends X δ p := add_nonneg (taper_nonneg _) (taper_nonneg _)

theorem shoulder_estimate {X : ℕ} {δ c : ℝ} {s : Finset ℕ}
    (hX : 300 ≤ X) (hδ : 0 < δ) (hd : δ ≤ 1/40)
    (hl : (X:ℝ)/3 ≤ c) (hh : c ≤ 2*X/3) (hp : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, shoulder δ c p * Real.log p) ≤ c*radius δ/3 + psiCost X ∧
    (∑ p ∈ s, shoulder δ c p * short X (X-p)^2) ≤
      c*radius δ/3 * (21/20 * (Real.log X/3)) + root X^2/2 := by
  have hc : 0 < c := by
    have : (300:ℝ) ≤ X := by exact_mod_cast hX
    linarith
  let r (p : ℕ) := dist δ c p
  have hr (p : ℕ) (_ : p ∈ s) : 0 ≤ r p := by unfold r dist; positivity
  have mem {u : ℝ} (hu : 0 < u) (hv : u < 1) (p : ℕ)
      (hm : p ∈ s.filter (fun p => r p ≤ u)) :
      c - c*radius δ*u < p ∧ (p:ℝ) < c + c*radius δ*u := by
    obtain ⟨h,h'⟩ := mem_filter.mp hm
    exact close hδ hd hc (Nat.cast_pos.mpr (hp p h).pos) hu hv h'
  constructor
  · refine le_trans (layers r _ (B := 2*c*radius δ) (C := 2*psiCost X) hr ?_) (by linarith)
    intro u hu hv
    obtain ⟨ha,hab,hb⟩ := edge_range hX hδ hd hl hh hu hv
    refine (prime_interval ha hab hb (fun p h => ?_)).trans_eq (by ring)
    exact ⟨hp p (mem_filter.mp h).1,(mem hu hv p h).1,(mem hu hv p h).2.le⟩
  · refine le_trans (layers r _ (B := 2*c*radius δ*(21/20 * (Real.log X/3)))
      (C := root X^2) hr ?_) (by linarith)
    intro u hu hv
    obtain ⟨_,hab,hb⟩ := edge_range hX hδ hd hl hh hu hv
    exact (reflected_square (by omega : 0 < X) hab hb (mem hu hv)).trans_eq (by ring)

theorem ends_bounds {X : ℕ} {δ : ℝ} {s : Finset ℕ}
    (hX : 300 ≤ X) (hδ : 0 < δ) (hd : δ ≤ 1/40) (hp : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, ends X δ p * Real.log p) ≤ primeBound X (radius δ) ∧
    (∑ p ∈ s, ends X δ p * short X (X-p)^2) ≤ squareBound X (radius δ) := by
  have hl : (X:ℝ)/3 ≤ 2*X/3 := by linarith [Nat.cast_nonneg (α := ℝ) X]
  obtain ⟨a,b⟩ := shoulder_estimate hX hδ hd le_rfl hl hp
  obtain ⟨c,d⟩ := shoulder_estimate hX hδ hd hl le_rfl hp
  simp only [ends,add_mul,sum_add_distrib,primeBound,squareBound]
  constructor
  · linarith only [a,c]
  · linarith only [b,d]

end
end CentralRamp.Edge

end

section

/-! A common finite prime support for the smooth and sharp central sums. -/
open Finset ArithmeticFunction
open GoldbachR581
open CentralRamp.Hybrid CentralRamp.Explicit CentralRamp.ZeroBridge

namespace CentralRamp.Edge
noncomputable section

def box (X : ℕ) := (Icc 1 X).filter fun n => 4*X ≤ 15*n ∧ 36*n ≤ 25*X

def support (X : ℕ) := (box X).filter Nat.Prime

theorem box_ratio {X : ℕ} (n : ℕ) (hn : n ∈ box X) (k : ℕ) (hk : k ∈ box X) : n < 3*k := by
  simp only [box,mem_filter,mem_Icc] at hn hk
  omega

theorem box_upper {X : ℕ} (n : ℕ) (hn : n ∈ box X) : (n:ℝ) ≤ 25*X/36 := by
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact_mod_cast (mem_filter.mp hn).2.2

theorem within {X p : ℕ} (hX : 128 ≤ X) (hp : p ∈ support X) :
    p.Prime ∧ p < X ∧ ⌊root X⌋₊ < p := by
  simp only [support,box,mem_filter,mem_Icc] at hp
  have hsq : 4*p ≤ p*p := Nat.mul_le_mul_right p (by omega)
  have hcu : p*p ≤ p^3 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_one] using
      Nat.mul_le_mul_left (p*p) (by omega : 1 ≤ p)
  exact ⟨hp.2,by omega, lt_of_not_ge (fun h => by have := (root_cut X p).mp h; omega)⟩

theorem sharp_subset (X : ℕ) : window X ⊆ support X := by
  intro p hp
  simp only [support,box,window,mem_filter,mem_Icc] at hp ⊢
  have := hp.2.pos
  exact ⟨⟨⟨by omega,by omega⟩,by omega,by omega⟩,hp.2⟩

theorem unit_hit {X p d : ℕ} (hX : 128 ≤ X) (hp : p ∈ support X)
    (hd : 1 ≤ d) (hc : d ≤ ⌊root X⌋₊) (h : d ∣ X-p) : d.Coprime X := by
  obtain ⟨hpr,hle,hgt⟩ := within hX hp
  have hco := (Nat.coprime_of_lt_prime (by omega) (hc.trans_lt hgt) hpr).symm
  refine Nat.coprime_of_dvd fun q hq hqd hqX => ?_
  have hpq : q ∣ p := by
    have hx := Nat.dvd_sub hqX (dvd_trans hqd h)
    rwa [Nat.sub_sub_self hle.le] at hx
  exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hco hqd hpq)

theorem short_row {X p : ℕ} (hX : 128 ≤ X) (hp : p ∈ support X) :
    short X (X-p) = ∑ d ∈ (moduli X).filter (fun d => Nat.ModEq d p X), weight X d := by
  have hpX := (within hX hp).2.1
  refine sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [mem_filter, Nat.mem_divisors, moduli, mem_Icc,
    Nat.modEq_iff_dvd' hpX.le, ← root_cut]
  constructor
  · rintro ⟨⟨hd,_⟩,hc⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
    exact ⟨⟨⟨hd1,hc⟩, unit_hit hX hp hd1 hc hd⟩, hd⟩
  · rintro ⟨⟨⟨_,hc⟩,_⟩,hd⟩
    exact ⟨⟨hd, by omega⟩,hc⟩

def smooth (X : ℕ) (δ : ℝ) :=
  ∑ p ∈ support X, (Real.log p * thirds X δ (Real.log p)) * short X (X-p)

def primeTwist (X : ℕ) (δ : ℝ) :=
  twist (support X) (fun p => ((Real.log p * thirds X δ (Real.log p):ℝ):ℂ))

theorem smooth_projection {X : ℕ} (hX : 128 ≤ X) (δ : ℝ) :
    (smooth X δ:ℂ) = traces X (root X) (primeTwist X δ) := by
  let w := fun p : ℕ => Real.log p * thirds X δ (Real.log p)
  have hs : ∀ p ∈ support X, p.Prime ∧ ⌊root X⌋₊ < p :=
    fun p hp => ⟨(within hX hp).1,(within hX hp).2.2⟩
  have heq : smooth X δ = ∑ d ∈ moduli X, weight X d *
      ∑ p ∈ (support X).filter (fun p => Nat.ModEq d p X), w p := by
    unfold smooth
    simp_rw [sum_filter (s := support X),mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [short_row hX hp,sum_filter,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold w
    split <;> ring
  rw [heq,traces,primeTwist,Complex.ofReal_sum,
    ← weighted_primes (support X) _ X (root X) hs]
  refine sum_congr rfl fun d _ => ?_
  rw [weight,log_root (show 0 < X by omega),ap,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_sum]

theorem thirds_unit {δ : ℝ} (hd : 0 < δ) (X : ℕ) (n : ℕ) :
    |thirds X δ (Real.log n)| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact Triangular.norm_difference_le_one hd hd _

theorem drops_left {δ p c : ℝ} (hd : δ ≤ 1/40) (hp : 0 < p) (hc : 0 < c)
    (h : 5*p ≤ 4*c) : Triangular.window δ (Real.log p - Real.log c) = 1 := by
  apply Triangular.window_eq_one
  rw [← Real.log_div hp.ne' hc.ne']
  have hz : p/c ≤ 4/5 := (div_le_iff₀ hc).mpr (by linarith)
  linarith [Real.log_le_sub_one_of_pos (show 0 < p/c by positivity)]

theorem drops_right {δ p c : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/40) (hp : 0 < p) (hc : 0 < c)
    (h : 25*c ≤ 24*p) : Triangular.window δ (Real.log p - Real.log c) = 0 := by
  apply Triangular.window_eq_zero hδ
  have hz : c/p ≤ 24/25 := (div_le_iff₀ hp).mpr (by linarith)
  have hl := Real.log_le_sub_one_of_pos (show 0 < c/p by positivity)
  rw [Real.log_div hc.ne' hp.ne'] at hl
  linarith

theorem off_box {X : ℕ} {δ : ℝ} (hx : 0 < X) (hδ : 0 < δ) (hd : δ ≤ 1/40)
    (n : ℕ) (hn : n ∉ box X) :
    vonMangoldt n * thirds X δ (Real.log n) = 0 := by
  by_cases hz : n = 0
  · simp [hz]
  have hpos := Nat.pos_of_ne_zero hz
  have hp : (0:ℝ) < n := by exact_mod_cast hpos
  unfold thirds tri Triangular.difference
  by_cases hl : 4*X ≤ 15*n
  · have hu : (25:ℝ)*X ≤ 36*n := by
      simp only [box,mem_filter,mem_Icc] at hn
      exact_mod_cast (show 25*X ≤ 36*n by omega)
    rw [drops_right hδ hd hp (by positivity : 0 < 2*(X:ℝ)/3) (by linarith),
      drops_right hδ hd hp (by positivity : 0 < (X:ℝ)/3) (by linarith),sub_self,mul_zero]
  · have ht : (15:ℝ)*n ≤ 4*X := by exact_mod_cast (le_of_not_ge hl)
    rw [drops_left hd hp (by positivity : 0 < 2*(X:ℝ)/3) (by linarith),
      drops_left hd hp (by positivity : 0 < (X:ℝ)/3) (by linarith),sub_self,mul_zero]

end
end CentralRamp.Edge

end

section

/-! Error in replacing the closed central prime interval by a smooth window.
The argument treats negative short divisor sums with the same quadratic bound. -/

open Finset CentralRamp.ZeroBridge GoldbachR581

namespace CentralRamp.Edge
noncomputable section

def indicator (X p : ℕ) : ℝ := if p ∈ window X then 1 else 0

theorem sharp_value {X p : ℕ} (hX : 128 ≤ X) (he : Even X) (hp : p.Prime) :
    indicator X p =
      (if (p:ℝ) ≤ 2*X/3 then (1:ℝ) else 0) - (if (p:ℝ) ≤ X/3 then (1:ℝ) else 0) := by
  have ha : (p:ℝ) ≤ 2*X/3 ↔ 3*p ≤ 2*X := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    norm_cast
  have hb : (p:ℝ) ≤ X/3 ↔ 3*p ≤ X := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    norm_cast
  have ho := hp.eq_two_or_odd
  obtain ⟨k,hk⟩ := he
  simp only [indicator,window,mem_filter,mem_Icc,hp,and_true,ha,hb]
  split_ifs <;> norm_num1
  all_goals omega

theorem sharp_distance {X p : ℕ} {δ : ℝ}
    (hx : 128 ≤ X) (he : Even X) (hp : p.Prime) (hδ : 0 < δ) :
    |indicator X p - thirds X δ (Real.log p)| ≤ ends X δ p := by
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [sharp_value hx he hp,thirds,tri,Triangular.difference, sub_sub_sub_comm]
  refine (abs_sub _ _).trans_eq ?_
  rw [edge_distance hδ (by positivity) hp', edge_distance hδ (by positivity) hp', add_comm]
  rfl

theorem sharp_formula (X : ℕ) :
    total X (short X) =
      ∑ p ∈ support X, (Real.log p * indicator X p) * short X (X-p) := by
  rw [total,← sum_subset (sharp_subset X) (f := fun p : ℕ =>
    (Real.log p * indicator X p) * short X (X-p)) (fun p _ h => by simp [indicator,h])]
  exact sum_congr rfl fun p hp => by simp [indicator,hp]

def loss (X : ℕ) (δ : ℝ) :=
  Real.sqrt (primeBound X (radius δ) * (Real.log X * squareBound X (radius δ)))

theorem error_sq {X : ℕ} {δ : ℝ}
    (hx : 300 ≤ X) (he : Even X) (hδ : 0 < δ) (hd : δ ≤ 1/40) :
    (total X (short X) - smooth X δ)^2 ≤
      primeBound X (radius δ) * (Real.log X * squareBound X (radius δ)) := by
  have hc := show 128 ≤ X by omega
  have hp (p : ℕ) (h : p ∈ support X) := (within hc h).1
  have hl (p : ℕ) (h : p ∈ support X) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (hp p h).one_le)
  have hu (p : ℕ) (h : p ∈ support X) : Real.log p ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr (hp p h).pos) (Nat.cast_le.mpr (within hc h).2.1.le)
  let f (p : ℕ) := ends X δ p * Real.log p
  let g (p : ℕ) := Real.log X * (ends X δ p * short X (X-p)^2)
  have hf (p : ℕ) (h : p ∈ support X) : 0 ≤ f p := mul_nonneg (ends_nonneg _ _ _) (hl p h)
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hg (p : ℕ) (_ : p ∈ support X) : 0 ≤ g p :=
    mul_nonneg hlog (mul_nonneg (ends_nonneg _ _ _) (sq_nonneg _))
  obtain ⟨h1,h2⟩ := ends_bounds hx hδ hd hp
  have h3 : (∑ p ∈ support X, g p) ≤ Real.log X * squareBound X (radius δ) := by
    unfold g
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h2 hlog
  rw [sharp_formula, smooth, ← sum_sub_distrib]
  refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul _ hf hg ?_)
    (mul_le_mul h1 h3 (sum_nonneg hg) ((sum_nonneg hf).trans h1))
  intro p h
  have herr := sharp_distance hc he (hp p h) hδ
  let H := short X (X-p)
  have hl' := hl p h
  have hn := ends_nonneg X δ p
  have sq1 := pow_le_pow_left₀ (abs_nonneg _) herr 2
  rw [sq_abs] at sq1
  change ((Real.log p * indicator X p) * H -
    (Real.log p * thirds X δ (Real.log p)) * H)^2 ≤ f p * g p
  rw [← sub_mul,← mul_sub,mul_pow,mul_pow]
  calc
    _ ≤ (Real.log p * Real.log X) * ends X δ p ^ 2 * H^2 := by
      have hll : Real.log p ^ 2 ≤ Real.log p * Real.log X := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hu p h) hl'
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hll sq1 (sq_nonneg _) (by positivity)) (sq_nonneg _)
    _ = _ := by unfold f g H; ring

theorem error_abs {X : ℕ} {δ : ℝ}
    (hx : 300 ≤ X) (he : Even X) (hδ : 0 < δ) (hd : δ ≤ 1/40) :
    |total X (short X) - smooth X δ| ≤ loss X δ := by
  unfold loss
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact error_sq hx he hδ hd)

end
end CentralRamp.Edge

end

section

/-! A uniform explicit estimate, without an asymptotic error constant. -/

open Finset
namespace CentralRamp.Explicit
noncomputable section

theorem cost_nonneg {X : ℕ} (hx : 1 ≤ X) : 0 ≤ rowCost X := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx)
  have hc := coeff_nonneg hl
  have hu : 0 ≤ root X := by unfold root; positivity
  have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  unfold rowCost
  positivity

theorem weighted_estimate {X : ℕ} (hx : 300 ≤ X) (he : Even X) :
    |total X (short X) - (X:ℝ)/3 * density X| ≤
      (root X + Real.log X / 3) / 2 * rowCost X := by
  rw [signed_error (by omega)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ moduli X, |weight X d| * rowCost X := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (row_error hx he hd) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [variation (by omega : 0 < X) he])
        (cost_nonneg (by omega))

/-- Write X = r^12. Parameters b, c dominate 1/r and log(X)/r. -/
def rowFactor (b c : ℝ) :=
  (7/5)*((7/(24 * 3.14))*c^2 + 11/12*c*b) + 2*b^2 + 2*c*b^3

def normalized (b c : ℝ) := (3/2) * (1+c*b^3/3) * rowFactor b c

theorem coeff_bound {L r b c : ℝ} (hl : 0 ≤ L) (h1 : 1 ≤ b*r) (hc : L ≤ c*r) :
    coeff L ≤ ((7/(24*3.14))*c^2 + 11/12*c*b)*r^2 := by
  have hp : (3.14:ℝ) ≤ Real.pi := Real.pi_gt_d2.le
  have hq : 7/(24*Real.pi) * L^2 ≤ 7/(24*3.14)*(c*r)^2 := by gcongr
  have hlin : L ≤ c*r*(b*r) := hc.trans (le_mul_of_one_le_right (hl.trans hc) h1)
  have eq : coeff L = 7/(24*Real.pi) * L^2 + 11/12*L := by
    unfold coeff
    field_simp
    ring
  rw [eq]
  linarith only [hq,hlin]

theorem twelfth_root {X : ℕ} (hx : 1 ≤ X) :
    ∃ r : ℝ, 0 < r ∧ (X:ℝ) = r^12 ∧ root X = r^4 ∧ Real.sqrt X = r^6 ∧
      Real.log X = 12 * Real.log r := by
  let r := (X:ℝ)^(1/12:ℝ)
  have xp : (0:ℝ) < X := by exact_mod_cast hx
  have hr : 0 < r := Real.rpow_pos_of_pos xp _
  have eq : (X:ℝ) = r^12 := by
    unfold r
    rw [← Real.rpow_mul_natCast xp.le]
    norm_num
  refine ⟨r,hr,eq,?_,?_,?_⟩
  · unfold root r
    rw [← Real.rpow_mul_natCast xp.le]
    norm_num
  · unfold r
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast xp.le]
    norm_num
  · rw [eq,Real.log_pow]
    norm_num

theorem cost_bound {X : ℕ} {r b c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hu : root X = r^4) (hs : Real.sqrt X = r^6)
    (hl : 0 ≤ Real.log X) (h1 : 1 ≤ b*r) (hL : Real.log X ≤ c*r) :
    rowCost X ≤ rowFactor b c * r^8 := by
  have hc' := coeff_bound hl h1 hL
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have ha : Real.log 4 ≤ 2*(b*r)^2 :=
    h4.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h1))
  have hd : Real.log X ≤ c*r*(b*r)^3 :=
    hL.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
  rw [rowCost,hs,hu,rowFactor]
  linarith only [mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ r^6),
    mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ r^6),
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ r^4)]

theorem normalized_error {X : ℕ} (hx : 300 ≤ X) (he : Even X)
    {A b c : ℝ} (ha : 0 < A) (hb : 0 < b) (hc : 0 < c)
    (hA : A^12 ≤ (X:ℝ)) (hab : 1 ≤ b*A) (hlog : 12*Real.log A ≤ c*A)
    (hac : 12 ≤ c*A) :
    |total X (short X) - (X:ℝ)/3 * density X| ≤ (X:ℝ)/3 * normalized b c := by
  obtain ⟨r,hr,hx',hu,hs,hL⟩ := twelfth_root (show 1 ≤ X by omega)
  have har : A ≤ r := by
    rw [hx'] at hA
    exact (pow_le_pow_iff_left₀ ha.le hr.le (by decide : 12 ≠ 0)).mp hA
  have h1 := hab.trans (mul_le_mul_of_nonneg_left har hb.le)
  have hle : Real.log X ≤ c*r := by
    have h := Real.log_le_sub_one_of_pos (div_pos hr ha)
    rw [Real.log_div hr.ne' ha.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 12)
    have k := mul_le_mul_of_nonneg_right hac (sub_nonneg.mpr ((one_le_div ha).mpr har))
    rw [mul_sub (c*A),mul_one,show c*A*(r/A) = c*r by field_simp] at k
    linarith only [hL,hlog,h',k]
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega))
  have hw : (root X + Real.log X/3)/2 ≤ (1+c*b^3/3)*r^4/2 := by
    rw [hu]
    linarith only [hle.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1 : 1 ≤ (b*r)^3))]
  refine (weighted_estimate hx he).trans ?_
  exact (mul_le_mul hw (cost_bound hr hc hu hs hl h1 hle)
    (cost_nonneg (by omega)) (by positivity)).trans_eq (by rw [hx',normalized]; ring)

theorem floor_of_explicit {X : ℕ} (hx : 300 ≤ X) (he : Even X)
    {A b c : ℝ} (ha : 0 < A) (hb : 0 < b) (hc : 0 < c)
    (hA : A^12 ≤ (X:ℝ)) (hab : 1 ≤ b*A) (hlog : 12*Real.log A ≤ c*A)
    (hac : 12 ≤ c*A) (hd : 1 + normalized b c ≤ density X) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  have h := (abs_le.mp (normalized_error hx he ha hb hc hA hab hlog hac)).1
  linarith only [h,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) X)]

end
end CentralRamp.Explicit

end

section

/-! A numerical budget with separate inputs from the smoothed explicit
formula, the signed average, and the two edges of the interval. -/

open CentralRamp.Edge Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Explicit.Budget
noncomputable section

def edgeSquare (ρ r l : ℝ) :=
  (ρ + 54/25*l^2/r^3) * (3*l * (ρ*(21/20*l) + 3/r^2))

def charge (r l P c : ℝ) := 3/r * (P + c*l/r^2)

def enough (r l P c ρ m : ℝ) : Prop :=
  charge r l P c ≤ m ∧ edgeSquare ρ r l ≤ (m - charge r l P c)^2

structure Scale (X : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  sixth : (X:ℝ) = r^6
  second : root X = r^2
  third : Real.sqrt X = r^3
  log : Real.log X = 3 * Real.log (root X)

theorem scale_exists {X : ℕ} (hx : 1 ≤ X) : ∃ r, Scale X r := by
  obtain ⟨t,ht,ht6,ht2,ht3,hL⟩ := twelfth_root hx
  refine ⟨t^2,by positivity,?_,?_,?_,?_⟩
  · rw [ht6]; ring
  · rw [ht2]; ring
  · rw [ht3]; ring
  · rw [hL,ht2,Real.log_pow]
    push_cast
    ring

theorem edge_identity {X : ℕ} {r : ℝ} (h : Scale X r) (ρ : ℝ) :
    primeBound X ρ * (Real.log X * squareBound X ρ) =
      ((X:ℝ)/3)^2 * edgeSquare ρ r (Real.log (root X)) := by
  have hr := h.pos
  rw [primeBound,squareBound,psiCost,h.log,h.third,h.second,h.sixth,edgeSquare]
  field_simp
  ring

theorem edge_le {X : ℕ} {r a l δ e : ℝ} (h : Scale X r) (ha : 0 < a)
    (har : a ≤ r) (hδ : 0 ≤ δ) (hl : 0 ≤ Real.log (root X))
    (hu : Real.log (root X) ≤ l) (he : 0 ≤ e) (hcost : edgeSquare (radius δ) a l ≤ e^2) :
    loss X δ ≤ (X:ℝ)/3 * e := by
  have hr := h.pos
  have hρ : 0 ≤ radius δ := by unfold radius; positivity
  have hl' := hl.trans hu
  rw [loss,edge_identity h,Real.sqrt_le_iff,mul_pow]
  refine ⟨by positivity,mul_le_mul_of_nonneg_left (le_trans ?_ hcost) (sq_nonneg _)⟩
  unfold edgeSquare
  gcongr

def Estimate (X : ℕ) (δ α β c : ℝ) : Prop :=
  (X:ℝ)/3 * density X ≤ total X (short X) +
    Real.sqrt X * (prices (root X) α β + Real.log (root X)*c) + loss X δ

theorem use_budget {X : ℕ} {r a l δ α β c P m : ℝ}
    (h : Scale X r) (ha : 0 < a) (har : a ≤ r)
    (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hp : 0 ≤ P)
    (hl : 0 ≤ Real.log (root X)) (hu : Real.log (root X) ≤ l)
    (hd : 1 + m ≤ density X) (ht : Estimate X δ α β c)
    (hb : prices (root X) α β ≤ root X * P) (hs : enough a l P c (radius δ) m) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  have hr := h.pos
  have hl' := hl.trans hu
  have hedge := edge_le h ha har hδ hl hu (sub_nonneg.mpr hs.1) hs.2
  have hscale : Real.sqrt X * (root X * P + Real.log (root X)*c) =
      (X:ℝ)/3 * charge r (Real.log (root X)) P c := by
    rw [h.third,h.second,h.sixth,charge]
    field_simp
  have hprice : Real.sqrt X * (prices (root X) α β + Real.log (root X)*c) ≤
      (X:ℝ)/3 * charge a l P c := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (Real.sqrt_nonneg X)).trans ?_
    rw [hscale]
    unfold charge
    gcongr
  have hden := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (X:ℝ)/3)
  unfold Estimate at ht
  linarith only [hden,ht,hprice,hedge]

theorem scale_bounds {X a b k : ℕ} {r : ℝ} (s : Scale X r) (hx : a^6 ≤ X)
    (hx' : X ≤ b^6) (hb : 1 ≤ b) (hk : 2 * logHi b ≤ 1000*k) :
    (a:ℝ) ≤ r ∧ r ≤ b ∧ Real.log (root X) ≤ (k:ℝ)/1000 := by
  have ha : (a:ℝ) ≤ r := by
    rw [← pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ a) s.pos.le (by decide : 6 ≠ 0),← s.sixth]
    exact_mod_cast hx
  have hu : r ≤ (b:ℝ) := by
    rw [← pow_le_pow_iff_left₀ s.pos.le (by positivity : (0:ℝ) ≤ b) (by decide : 6 ≠ 0),← s.sixth]
    exact_mod_cast hx'
  have hl := Real.log_le_log s.pos hu
  have hg := (logLo_le_log_le_logHi hb).2
  have hk' : 2*(logHi b:ℝ) ≤ 1000*k := by exact_mod_cast hk
  refine ⟨ha,hu,?_⟩
  rw [s.second,Real.log_pow]
  push_cast
  linarith only [hl,hg,hk']

end
end CentralRamp.Explicit.Budget

end

section

/-! The same finite prime support works for each smaller logarithmic
sieve cutoff. A telescoping identity pairs each change in the smoothing
width with the tail of the divisor weight at that cutoff. -/

open Finset ArithmeticFunction CentralRamp.Explicit CentralRamp.Hybrid
open CentralRamp.Edge CentralRamp.ZeroBridge GoldbachR581

namespace CentralRamp.Cascade
noncomputable section

def portion (X : ℕ) (y δ : ℝ) :=
  ∑ p ∈ support X, (Real.log p * thirds X δ (Real.log p)) * divisorSum y (X-p)

theorem portion_root {X : ℕ} (hx : 128 ≤ X) (δ : ℝ) :
    portion X (root X) δ = smooth X δ := by
  refine sum_congr rfl fun p hp => ?_
  have := (within hx hp).2.1
  rw [eq_short (by omega) (by omega)]

theorem portion_projection {X : ℕ} {y : ℝ} (hx : 128 ≤ X) (hy : y ≤ root X) (δ : ℝ) :
    (traces X y (primeTwist X δ)).re = portion X y δ := by
  let w := fun p : ℕ => Real.log p * thirds X δ (Real.log p)
  have hs : ∀ p ∈ support X, p.Prime ∧ ⌊y⌋₊ < p := fun p hp =>
    ⟨(within hx hp).1, (Nat.floor_mono hy).trans_lt (within hx hp).2.2⟩
  have heq : portion X y δ = ∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => d.Coprime X),
      lam y d * ∑ p ∈ (support X).filter (fun p => Nat.ModEq d p X), w p := by
    unfold portion
    simp_rw [sum_filter (s := support X),mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hpx := (within hx hp).2.1
    rw [divisorSum,sum_filter,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    simp only [Nat.modEq_iff_dvd' hpx.le]
    by_cases h : d ∣ X-p
    · have hd' := mem_Icc.mp hd
      have hc := unit_hit hx hp hd'.1 (hd'.2.trans (Nat.floor_mono hy)) h
      simp only [h,↓reduceIte,w]
      split
      · ring
      · contradiction
    · simp [h]
  have hc : (portion X y δ:ℂ) = traces X y (primeTwist X δ) := by
    rw [heq,traces,primeTwist,Complex.ofReal_sum,← weighted_primes _ _ X _ hs]
    refine sum_congr rfl fun d _ => ?_
    rw [ap,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sum]
    rfl
  rw [← hc,Complex.ofReal_re]

def series (X : ℕ) (F : ℝ → ℝ → ℝ) (A B C δ : ℝ) :=
  F (root X) (8*δ) + (F A δ - F A (2*δ)) +
    (F B (2*δ) - F B (4*δ)) + (F C (4*δ) - F C (8*δ))

def tail (X : ℕ) (y δ : ℝ) :=
  ∑ p ∈ support X, Real.log p * (thirds X δ (Real.log p) - thirds X (2*δ) (Real.log p)) *
    (divisorSum (root X) (X-p) - divisorSum y (X-p))

theorem tail_eq (X : ℕ) (y δ : ℝ) :
    tail X y δ = portion X (root X) δ - portion X (root X) (2*δ) -
      (portion X y δ - portion X y (2*δ)) := by
  simp only [tail, portion, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

def primeTrace (X : ℕ) (y δ : ℝ) := (traces X y (primeTwist X δ)).re
def mangoldtTrace (X : ℕ) (y δ : ℝ) :=
  (traces X y (fun _ χ => mangoldtSum χ (thirds X δ))).re

theorem telescope {X : ℕ} (hx : 128 ≤ X) {A B C : ℝ}
    (hA : A ≤ root X) (hB : B ≤ root X) (hC : C ≤ root X) (δ : ℝ) :
    total X (short X) - series X (primeTrace X) A B C δ =
      total X (short X) - smooth X δ + tail X A δ + tail X B (2*δ) + tail X C (4*δ) := by
  simp only [series, primeTrace, portion_projection hx hA, portion_projection hx hB,
    portion_projection hx hC, portion_projection hx le_rfl, tail_eq, portion_root hx,
    show 2*(2*δ) = 4*δ by ring,show 2*(4*δ) = 8*δ by ring]
  ring

end
end CentralRamp.Cascade

end

section

/-! An explicit starting point for the large range of the frozen ramp. -/

namespace CentralRamp.Explicit

theorem floor_large {X : ℕ} (hx : 10^24 ≤ X) (he : Even X) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  have hx' : (100:ℝ)^12 ≤ X := by
    exact_mod_cast (show 100^12 ≤ X by omega)
  have hlog : 12 * Real.log 100 ≤ 553/1000 * 100 := by
    rw [show (100:ℝ) = 10^2 by norm_num,Real.log_pow,Real.log_ten_eq]
    push_cast
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have hnum : 1 + normalized (1/100) (553/1000) ≤ 1071/1000 := by
    norm_num [normalized,rowFactor]
  exact floor_of_explicit (by omega) he (by norm_num : (0:ℝ) < 100)
    (by norm_num : (0:ℝ) < 1/100) (by norm_num : (0:ℝ) < 553/1000)
    hx' (by norm_num) hlog (by norm_num)
    (hnum.trans (density_explicit (by omega) he))

end CentralRamp.Explicit

end
