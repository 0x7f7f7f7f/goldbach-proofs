import Conjectures.Goldbach.LiLiuRampFloor.Reflection
import Mathlib

section

/-! Total variation of a logarithmic sieve ramp supported on odd integers. -/

open Finset

namespace CentralRamp.Explicit
noncomputable section

theorem log_sum_le (n : ℕ) {u : ℝ} (hu : 0 < u) :
    (∑ d ∈ Icc 1 n, (Real.log u - Real.log d)) ≤ u := by
  induction n generalizing u with
  | zero => simpa using hu.le
  | succ n ih =>
    let a := ((n+1:ℕ):ℝ)
    have ha : 0 < a := by unfold a; positivity
    have hlog : a * (Real.log u - Real.log a) ≤ u - a := by
      rw [← Real.log_div hu.ne' ha.ne']
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu ha)) ha.le
      rwa [mul_sub,mul_div_cancel₀ _ ha.ne',mul_one] at h
    calc
      _ = (∑ d ∈ Icc 1 (n+1), (Real.log a - Real.log d)) +
          ∑ _d ∈ Icc 1 (n+1), (Real.log u - Real.log a) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ u := by
        rw [sum_Icc_succ_top (by omega),sum_const,nsmul_eq_mul,Nat.card_Icc]
        have idn : n + 1 + 1 - 1 = n + 1 := by omega
        rw [idn]
        change (∑ d ∈ Icc 1 n, (Real.log a - Real.log d)) +
          (Real.log a - Real.log a) + a * (Real.log u - Real.log a) ≤ u
        linarith only [ih ha,hlog]

theorem odd_log_sum_le {n : ℕ} {u : ℝ} (hu : (n:ℝ) ≤ u) (hu1 : 1 ≤ u)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 n) (ho : ∀ d ∈ S, ¬ Even d) :
    2 * (∑ d ∈ S, (Real.log u - Real.log d)) ≤ u + Real.log u := by
  let w := fun d : ℕ => Real.log u - Real.log d
  let T := S.erase 1
  let pred := fun d : ℕ => d - 1
  have hmem : ∀ d ∈ T, 2 ≤ d ∧ d ≤ n := by
    intro d hd
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    have := mem_Icc.mp (hs hd)
    omega
  have inj : Set.InjOn pred T := by
    intro a ha b hb he
    have := hmem a ha
    have := hmem b hb
    unfold pred at he
    omega
  have disj : Disjoint S (T.image pred) := by
    rw [disjoint_left]
    intro a ha h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    have hone := ho _ ha
    have htwo := ho d (mem_erase.mp hd).2
    have hd2 := hmem d hd
    rw [Nat.even_iff] at hone htwo
    unfold pred at hone
    omega
  have sub : S ∪ T.image pred ⊆ Icc 1 n := by
    intro d hd
    rcases mem_union.mp hd with hd | hd
    · exact hs hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    have := hmem t ht
    rw [mem_Icc]
    unfold pred
    omega
  have ht : (∑ d ∈ T, w d) ≤ ∑ d ∈ T.image pred, w d := by
    rw [sum_image inj]
    apply sum_le_sum
    intro d hd
    have := hmem d hd
    apply sub_le_sub_left
    exact Real.log_le_log (by exact_mod_cast (show 0 < pred d by unfold pred; omega))
      (Nat.cast_le.mpr (Nat.sub_le _ _))
  have all : (∑ d ∈ S ∪ T.image pred, w d) ≤ u := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) (log_sum_le n (by linarith))
    intro d hd _
    obtain ⟨hl,hh⟩ := mem_Icc.mp hd
    exact sub_nonneg.mpr (Real.log_le_log
      (by exact_mod_cast (show 0 < d by omega)) ((Nat.cast_le.mpr hh).trans hu))
  have ht' : (∑ d ∈ S, w d) ≤ (∑ d ∈ T, w d) + Real.log u := by
    by_cases hs1 : 1 ∈ S
    · have eq : w 1 = Real.log u := by simp [w]
      rw [← eq,sum_erase_add _ _ hs1]
    · rw [show T = S from erase_eq_of_notMem hs1]
      exact le_add_of_nonneg_right (Real.log_nonneg hu1)
  rw [sum_union disj] at all
  change 2 * (∑ d ∈ S, w d) ≤ _
  linarith only [all,ht,ht']

theorem log_root {X : ℕ} (hx : 0 < X) : Real.log (root X) = Real.log X / 3 := by
  rw [root,Real.log_rpow (by exact_mod_cast hx)]
  ring

theorem variation {X : ℕ} (hx : 0 < X) (he : Even X) :
    2 * ∑ d ∈ moduli X, |weight X d| ≤ root X + Real.log X / 3 := by
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hr : 1 ≤ root X := Real.one_le_rpow hx1 (by norm_num)
  have sub : moduli X ⊆ Icc 1 ⌊root X⌋₊ := filter_subset _ _
  have odd : ∀ d ∈ moduli X, ¬ Even d := by
    intro d hd hd2
    have hco := (mem_filter.mp hd).2
    have h := Nat.eq_one_of_dvd_coprimes hco (even_iff_two_dvd.mp hd2) (even_iff_two_dvd.mp he)
    omega
  rw [← log_root hx]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num : (0:ℝ) ≤ 2))
    (odd_log_sum_le (Nat.floor_le (by linarith : 0 ≤ root X)) hr sub odd)
  intro d hd
  obtain ⟨hl,hh⟩ := mem_Icc.mp (sub hd)
  have hle := (Nat.cast_le.mpr hh).trans (Nat.floor_le (by linarith : 0 ≤ root X))
  have hlog := Real.log_le_log (by exact_mod_cast (show 0 < d by omega)) hle
  have hmu : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  rw [weight,← log_root hx,abs_mul,abs_of_nonneg (sub_nonneg.mpr hlog)]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hlog) hmu

end
end CentralRamp.Explicit

end

section

/-! Elementary two-sided harmonic bounds for the logarithmic sieve kernel. -/

open Finset Filter Real
open scoped Topology

namespace CentralRamp.Explicit
noncomputable section

private theorem log_taylor {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1/3) :
    2*w + 2*w^3/3 ≤ Real.log ((1+w)/(1-w)) ∧
    Real.log ((1+w)/(1-w)) ≤ 2*w + 2*w^3/(3*(1-w^2)) := by
  have hl := Real.sum_range_le_log_div hw (by linarith : w < 1) 2
  have hh := Real.log_div_le_sum_range_add hw (by linarith : w < 1) 3
  norm_num [Finset.sum_range_succ] at hl hh
  have hw2 : w^2 ≤ 1/9 := by nlinarith
  have hw' : 0 < 1-w^2 := by linarith
  have h : w^3/3 + w^5/5 + w^7/(1-w^2) ≤ w^3/(3*(1-w^2)) := by
    field_simp
    nlinarith only [mul_nonneg (pow_nonneg hw 5) (show 0 ≤ 1-6*w^2 by linarith)]
  rw [mul_div_assoc 2 (w^3) (3*(1-w^2))]
  constructor <;> linarith

theorem log_segment {n r : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hrn : r ≤ n) :
    2*r/(2*n+r) + 2*r^3/(3*(2*n+r)^3) ≤ Real.log (n+r) - Real.log n ∧
    Real.log (n+r) - Real.log n ≤ 2*r/(2*n+r) + r^3/(6*n*(n+r)*(2*n+r)) := by
  let w := r/(2*n+r)
  have hw : 0 ≤ w := by unfold w; positivity
  have hu : w ≤ 1/3 := (div_le_iff₀ (by positivity : 0 < 2*n+r)).mpr (by linarith)
  have hd : 1-w ≠ 0 := by linarith
  have hs : 1-w^2 ≠ 0 := by nlinarith
  have hratio : (1+w)/(1-w) = (n+r)/n := by
    rw [div_eq_div_iff hd hn.ne']
    unfold w
    field_simp
    ring
  have hsmall : 2*w + 2*w^3/3 = 2*r/(2*n+r) + 2*r^3/(3*(2*n+r)^3) := by
    unfold w
    field_simp
  have hbig : 2*w + 2*w^3/(3*(1-w^2)) =
      2*r/(2*n+r) + r^3/(6*n*(n+r)*(2*n+r)) := by
    congr 1
    · unfold w
      ring
    · rw [div_eq_div_iff (mul_ne_zero (by norm_num) hs) (by positivity)]
      unfold w
      field_simp
      ring
  have h := log_taylor hw hu
  rwa [hratio,Real.log_div (by positivity) hn.ne',hsmall,hbig] at h

private def adjusted (a : ℝ) (n : ℕ) : ℝ :=
  harmonic n - Real.log n - 1/(2*n) + a/(n:ℝ)^2

private theorem adjusted_step {n : ℕ} (hn : 1 ≤ n) :
    adjusted (2/27) n ≤ adjusted (2/27) (n+1) ∧
    adjusted (1/12) (n+1) ≤ adjusted (1/12) n := by
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  obtain ⟨hl,hu⟩ := log_segment h0 (by norm_num) hx
  have low : 0 ≤ 1/(2*(n:ℝ)) + 1/(2*(n+1)) -
      (2*1/(2*n+1) + 1^3/(6*n*(n+1)*(2*n+1))) -
      (2/27/(n:ℝ)^2 - 2/27/((n:ℝ)+1)^2) := by
    convert (show (0:ℝ) ≤ ((n:ℝ)-1)*(n+2)/(27*(n:ℝ)^2*(n+1)^2*(2*n+1)) from
      div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)) using 1
    field_simp
    ring
  have high : 0 ≤ 2*1/(2*(n:ℝ)+1) + 2*1^3/(3*(2*n+1)^3) +
      (1/12/(n:ℝ)^2 - 1/12/((n:ℝ)+1)^2) - (1/(2*n)+1/(2*(n+1))) := by
    convert (show (0:ℝ) ≤ (2*(n:ℝ)^2+2*n+1)/(12*(n:ℝ)^2*(n+1)^2*(2*n+1)^3)
      by positivity) using 1
    field_simp
    ring
  unfold adjusted
  rw [harmonic_succ]
  push_cast
  simp only [← one_div]
  rw [show (1:ℝ)/(n+1) = 2 * (1/(2*((n:ℝ)+1))) by field_simp]
  constructor <;> linarith

private theorem adjusted_limit (a : ℝ) :
    Tendsto (adjusted a) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hs : Tendsto (fun n : ℕ => 1/(2*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ht.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hq : Tendsto (fun n : ℕ => a/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht)
  unfold adjusted
  simpa only [sub_zero,add_zero] using (Real.tendsto_harmonic_sub_log.sub hs).add hq

theorem harmonic_estimate {n : ℕ} (hn : 1 ≤ n) :
    Real.eulerMascheroniConstant + 1/(2*n) - 1/12/(n:ℝ)^2 ≤
        harmonic n - Real.log n ∧
    (harmonic n:ℝ) - Real.log n ≤
        Real.eulerMascheroniConstant + 1/(2*n) - 2/27/(n:ℝ)^2 := by
  have hstep : ∀ m ≥ n, adjusted (2/27) n ≤ adjusted (2/27) m ∧
      adjusted (1/12) m ≤ adjusted (1/12) n := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ m hm ih =>
      have h := adjusted_step (hn.trans hm)
      exact ⟨ih.1.trans h.1,h.2.trans ih.2⟩
  have h1 := le_of_tendsto (adjusted_limit (1/12))
    ((eventually_ge_atTop n).mono fun m hm => (hstep m hm).2)
  have h2 := ge_of_tendsto (adjusted_limit (2/27))
    ((eventually_ge_atTop n).mono fun m hm => (hstep m hm).1)
  unfold adjusted at h1 h2
  constructor <;> linarith

theorem gamma_interval :
    31/54 ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ 7/12 := by
  obtain ⟨l,u⟩ := harmonic_estimate (by decide : 1 ≤ 1)
  norm_num [harmonic_succ] at l u
  constructor <;> linarith

end
end CentralRamp.Explicit

end

section

/-! Homogeneous certificates for the truncated harmonic approximation.
For the fractional part r between 0 and 1 we can take r = v/(v+w),
then clear denominators. The relevant coefficients are all nonnegative
in v, w and n-2. The first interval n=1 needs four pieces. -/

namespace CentralRamp.Explicit
noncomputable section

def qa (g : ℝ) := 27/4 - 12*g
def qb (g : ℝ) := 24*g - 69/4
def qc (g : ℝ) := 19/2 - 12*g

def poly (upper : Bool) (n r s g D : ℝ) :=
  let t := n*s+r
  let z := 2*n*s+r
  let a := (60*n^2*g + 30*n - 60*D) * t^4*z^3*s
      + 30*qa g*n^3*(n+1)*t^2*z^3*s^3
      + 10*qb g*n^3*(n+1)*(2*n+1)*t*z^3*s^4
      + 15*qc g*n^4*(n+1)^2*z^3*s^5
      - 120*n^2*r*t^4*z^2*s
  3*n^2*t^3*z^3*s^2 +
    if upper then -a + 40*n^2*r^3*t^4*s else a - 10*n*r^3*t^3*z^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem loLlarge {x v w : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ poly false (2+x) v (v+w) (31/54) (1/12) := by
  simp [poly,qa,qb,qc]
  ring_nf
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem loRlarge {x v w : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ poly false (2+x) v (v+w) (7/12) (1/12) := by
  simp [poly,qa,qb,qc]
  ring_nf
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem hiLlarge {x v w : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ poly true (2+x) v (v+w) (31/54) (2/27) := by
  simp [poly,qa,qb,qc]
  ring_nf
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem hiRlarge {x v w : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ poly true (2+x) v (v+w) (7/12) (2/27) := by
  simp [poly,qa,qb,qc]
  ring_nf
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem split_unit (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    ∃ v w : ℝ, 0 ≤ v ∧ 0 ≤ w ∧ v+w = 1 ∧
      (r = v/4 ∨ r = (2*v+w)/4 ∨ r = (3*v+2*w)/4 ∨ r = (4*v+3*w)/4) := by
  by_cases h1 : 4*r ≤ 1
  · exact ⟨4*r,1-4*r,by linarith,by linarith,by ring,Or.inl (by ring)⟩
  by_cases h2 : 4*r ≤ 2
  · exact ⟨4*r-1,2-4*r,by linarith,by linarith,by ring,Or.inr (Or.inl (by ring))⟩
  by_cases h3 : 4*r ≤ 3
  · exact ⟨4*r-2,3-4*r,by linarith,by linarith,by ring,
      Or.inr (Or.inr (Or.inl (by ring)))⟩
  exact ⟨4*r-3,4-4*r,by linarith,by linarith,by ring,Or.inr (Or.inr (Or.inr (by ring)))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem first_certificates {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    (0 ≤ poly true 1 r 1 (31/54) (31/54 - 1/2) ∧
      0 ≤ poly true 1 r 1 (7/12) (7/12 - 1/2)) ∧
    (0 ≤ poly false 1 r 1 (31/54) (31/54 - 1/2) ∧
      0 ≤ poly false 1 r 1 (7/12) (7/12 - 1/2)) := by
  obtain ⟨v,w,hv,hw,hvw,h⟩ := split_unit r hr hu
  suffices (0 ≤ poly true 1 r (v+w) (31/54) (31/54 - 1/2) ∧
      0 ≤ poly true 1 r (v+w) (7/12) (7/12 - 1/2)) ∧
      (0 ≤ poly false 1 r (v+w) (31/54) (31/54 - 1/2) ∧
      0 ≤ poly false 1 r (v+w) (7/12) (7/12 - 1/2)) by rwa [hvw] at this
  rcases h with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    all_goals
      simp [poly,qa,qb,qc]
      ring_nf
      positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem interpolate {b : Bool} {n r g e f d : ℝ}
    (hg : 31/54 ≤ g) (hg' : g ≤ 7/12)
    (hd : d = 108*((7/12-g)*e + (g-31/54)*f))
    (h1 : 0 ≤ poly b n r 1 (31/54) e) (h2 : 0 ≤ poly b n r 1 (7/12) f) :
    0 ≤ poly b n r 1 g d := by
  have h : poly b n r 1 g d =
      108*((7/12-g)*poly b n r 1 (31/54) e + (g-31/54)*poly b n r 1 (7/12) f) := by
    rw [hd]
    cases b <;> simp [poly,qa,qb,qc] <;> ring
  rw [h]
  exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (sub_nonneg.mpr hg') h1)
    (mul_nonneg (sub_nonneg.mpr hg) h2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem first_pair {r g : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    (hg : 31/54 ≤ g) (hg' : g ≤ 7/12) :
    0 ≤ poly true 1 r 1 g (g-1/2) ∧ 0 ≤ poly false 1 r 1 g (g-1/2) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := first_certificates hr hu
  exact ⟨interpolate hg hg' (by ring) a b,interpolate hg hg' (by ring) c d⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem later_pair {n r g : ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hg : 31/54 ≤ g) (hg' : g ≤ 7/12) :
    0 ≤ poly true n r 1 g (2/27) ∧ 0 ≤ poly false n r 1 g (1/12) := by
  have hx : 0 ≤ n-2 := by linarith
  have hw : 0 ≤ 1-r := by linarith
  have a := hiLlarge hx hr hw
  have b := hiRlarge hx hr hw
  have c := loLlarge hx hr hw
  have d := loRlarge hx hr hw
  rw [show 2+(n-2) = n by ring,show r+(1-r) = 1 by ring] at a b c d
  exact ⟨interpolate hg hg' (by ring) a b,interpolate hg hg' (by ring) c d⟩

end
end CentralRamp.Explicit

end

section

/-! A polynomial cutoff for the logarithmic Möbius sum. -/

open Finset Real
namespace CentralRamp.Explicit
noncomputable section

def shape (s : ℝ) :=
  1 + qa eulerMascheroniConstant * s^2 + qb eulerMascheroniConstant * s^3 +
      qc eulerMascheroniConstant * s^4

def tails (g n t : ℝ) :=
  qa g * n*(n+1)/(2*t^2) + qb g * n*(n+1)*(2*n+1)/(6*t^3) +
    qc g * n^2*(n+1)^2/(4*t^4)

private theorem upper {n r g D : ℝ} (hn : 0 < n) (hr : 0 ≤ r)
    (h : 0 ≤ poly true n r 1 g D) :
    g + 1/(2*n) - D/n^2 + tails g n (n+r) -
        (2*r/(2*n+r) + 2*r^3/(3*(2*n+r)^3)) ≤ 1/(20*(n+r)) := by
  rw [← sub_nonneg]
  apply le_of_mul_le_mul_left _ (show 0 < 60*n^2*(n+r)^4*(2*n+r)^3 by positivity)
  rw [mul_zero]
  refine h.trans_eq ?_
  simp [poly,tails]
  field_simp
  ring

private theorem lower {n r g D : ℝ} (hn : 0 < n) (hr : 0 ≤ r)
    (h : 0 ≤ poly false n r 1 g D) :
    -(1/(20*(n+r))) ≤ g + 1/(2*n) - D/n^2 + tails g n (n+r) -
        (2*r/(2*n+r) + r^3/(6*n*(n+r)*(2*n+r))) := by
  rw [← sub_nonneg]
  apply le_of_mul_le_mul_left _ (show 0 < 60*n^2*(n+r)^4*(2*n+r)^3 by positivity)
  rw [mul_zero]
  refine h.trans_eq ?_
  simp [poly,tails]
  field_simp
  ring

theorem harmonic_kernel {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    |(harmonic n:ℝ) + tails eulerMascheroniConstant n (n+r) - Real.log (n+r)| ≤
      1/(20*(n+r)) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨hl,hh⟩ := log_segment hn0 hr (hu.trans hn1)
  obtain ⟨hg,hg'⟩ := gamma_interval
  rw [abs_le]
  by_cases heq : n = 1
  · subst n
    obtain ⟨a,b⟩ := first_pair hr hu hg hg'
    have ha := upper (by norm_num) hr a
    have hb := lower (by norm_num) hr b
    norm_num [harmonic_succ] at hl hh ha hb ⊢
    constructor <;> linarith
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  obtain ⟨a,b⟩ := later_pair hn2 hr hu hg hg'
  have ha := upper hn0 hr a
  have hb := lower hn0 hr b
  obtain ⟨h1,h2⟩ := harmonic_estimate hn
  constructor <;> linarith only [hl,hh,ha,hb,h1,h2]

theorem smoothed_sum (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ k ∈ Icc 1 n, shape (k/t) / k) =
      (harmonic n : ℝ) + tails eulerMascheroniConstant n t := by
  induction n with
  | zero => simp [tails]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,harmonic_succ]
    push_cast
    unfold tails shape
    field_simp
    ring

theorem kernel_error {t : ℝ} (ht : 1 ≤ t) :
    |(∑ k ∈ Icc 1 ⌊t⌋₊, shape (k/t) / k) - Real.log t| ≤ 1/(20*t) := by
  have ht' : 0 < t := by linarith
  have h := harmonic_kernel ((Nat.one_le_floor_iff t).mpr ht)
    (sub_nonneg.mpr (Nat.floor_le ht'.le)) (by linarith [Nat.lt_floor_add_one t])
  rw [add_sub_cancel] at h
  rwa [smoothed_sum _ ht']

end
end CentralRamp.Explicit

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Finite Euler factors, convolution, and the finite Möbius hinge, excerpted from
Conjectures.Goldbach.AlpogeAquilaHingeMobiusTotientPowerSaving, SHA256
c39444653b45714c4edcd72169120ea9dd2ac7464d09a1ce7ec91220044ea212.
Only the finite identities are needed for an explicit estimate. -/

open scoped BigOperators

namespace AquilaHinge

/-- The correction Euler coefficient at a positive prime power. The
factor is geometric after its first term. -/
noncomputable def correction (excluded : Bool) (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (if excluded then (p : ℝ)⁻¹ else (p : ℝ)⁻¹ - ((p : ℝ) - 1)⁻¹) *
      ((p : ℝ)⁻¹)^j

noncomputable def kernel (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => -((p : ℝ)⁻¹)
  | _ + 2 => 0

/-- Convolution with the two nonzero coefficients of the local Möbius
factor recovers the coprime Möbius–totient factor at exponent one,
and cancels identically at higher exponents. -/
theorem primePower (excluded : Bool) (p : ℕ) (j : ℕ) :
    correction excluded p (j+1) + kernel p 1 * correction excluded p j =
      if j = 0 ∧ excluded = false then -((p : ℝ)-1)⁻¹ else 0 := by
  cases j with
  | zero => cases excluded <;> simp [correction,kernel]; ring
  | succ j => simp only [correction,kernel,Nat.succ_ne_zero,false_and,ite_false,pow_succ]; ring

end AquilaHinge

namespace AquilaHinge
open ArithmeticFunction

noncomputable def mobiusKernel : ArithmeticFunction ℝ where
  toFun n := (moebius n : ℝ) / (n : ℝ)
  map_zero' := by simp

noncomputable def sievedCoefficient (N : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n.Coprime N then (moebius n : ℝ)/(n.totient : ℝ) else 0
  map_zero' := by simp

noncomputable def correctionSequence (N : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else n.factorization.prod
    (fun p k => correction (decide (p ∣ N)) p k)
  map_zero' := by simp

theorem correctionSequence_apply_prime_pow (N p k : ℕ) (hp : p.Prime) :
    correctionSequence N (p^k) = correction (decide (p ∣ N)) p k := by
  change (if p^k = 0 then 0 else (p^k).factorization.prod _) = _
  rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), hp.factorization_pow, Finsupp.prod_single_index]
  rfl

theorem correctionSequence_mult (N : ℕ) : (correctionSequence N).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [correctionSequence], ?_⟩
  intro m n hm hn hcop
  change (if m*n = 0 then 0 else (m*n).factorization.prod _) =
    (if m = 0 then 0 else m.factorization.prod _) * (if n = 0 then 0 else n.factorization.prod _)
  rw [ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn, Nat.factorization_mul_of_coprime hcop,
    Finsupp.prod_add_index_of_disjoint hcop.disjoint_primeFactors]

theorem mobiusKernel_mult : mobiusKernel.IsMultiplicative := by
  refine ⟨by simp [mobiusKernel], ?_⟩
  intro m n hcop
  change (moebius (m*n) : ℝ) / ((m*n : ℕ) : ℝ) = _
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul, Nat.cast_mul, mul_div_mul_comm]
  rfl

theorem sievedCoefficient_mult (N : ℕ) : (sievedCoefficient N).IsMultiplicative := by
  refine ⟨by simp [sievedCoefficient], ?_⟩
  intro m n hcop
  change (if (m*n).Coprime N then (moebius (m*n) : ℝ)/((m*n).totient : ℝ) else 0) =
    (if m.Coprime N then (moebius m : ℝ)/(m.totient : ℝ) else 0) *
    (if n.Coprime N then (moebius n : ℝ)/(n.totient : ℝ) else 0)
  by_cases hm : m.Coprime N
  · by_cases hn : n.Coprime N
    · have hmn : (m*n).Coprime N := Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩
      simp only [ite_eq_left hmn, ite_eq_left hm, ite_eq_left hn]
      rw [isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul, Nat.totient_mul hcop,
        Nat.cast_mul, mul_div_mul_comm]
    · have hmn : ¬ (m*n).Coprime N := fun h => hn (Nat.coprime_mul_iff_left.mp h).2
      simp only [ite_eq_right hmn, ite_eq_right hn, mul_zero]
  · have hmn : ¬ (m*n).Coprime N := fun h => hm (Nat.coprime_mul_iff_left.mp h).1
    simp only [ite_eq_right hmn, ite_eq_right hm, zero_mul]

private theorem mobiusKernel_apply_prime_pow {p k : ℕ} (hp : p.Prime) :
    mobiusKernel (p^k) = kernel p k := by
  rcases k with _ | _ | k
  · simp [mobiusKernel, kernel]
  · simp [mobiusKernel, kernel, moebius_apply_prime hp, neg_div, one_div]
  · simp [mobiusKernel, kernel, moebius_apply_prime_pow hp (by omega : k+2 ≠ 0),
      show k+2 ≠ 1 by omega]

theorem correctionConvolution (N : ℕ) : mobiusKernel * correctionSequence N = sievedCoefficient N := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (mobiusKernel_mult.mul (correctionSequence_mult N)) _ (sievedCoefficient_mult N)).mpr
  intro p k hp
  cases k with
  | zero =>
    simp only [pow_zero]
    exact (mobiusKernel_mult.mul (correctionSequence_mult N)).map_one.trans
      (sievedCoefficient_mult N).map_one.symm
  | succ j =>
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun d e => mobiusKernel d * correctionSequence N e), Nat.sum_divisors_prime_pow hp]
    rw [Finset.sum_range_succ']
    have hsingle : (∑ r ∈ Finset.range (j+1),
        mobiusKernel (p^(r+1)) * correctionSequence N (p^(j+1)/p^(r+1))) =
        mobiusKernel p * correctionSequence N (p^j) := by
      rw [Finset.sum_eq_single 0]
      · simp only [zero_add, pow_one]
        rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
      · intro r _ hr
        rw [mobiusKernel_apply_prime_pow hp, show r+1 = (r-1)+2 by omega]
        simp [kernel]
      · simp
    have hb : mobiusKernel p = kernel p 1 := by
      simpa only [pow_one] using (mobiusKernel_apply_prime_pow (k := 1) hp)
    rw [hsingle, pow_zero, Nat.div_one, mobiusKernel_mult.map_one, one_mul, hb,
      correctionSequence_apply_prime_pow _ _ _ hp, correctionSequence_apply_prime_pow _ _ _ hp]
    rw [add_comm, primePower]
    have hcop : (p^(j+1)).Coprime N ↔ ¬ p ∣ N :=
      (Nat.coprime_pow_left_iff (Nat.succ_pos _) _ _).trans hp.coprime_iff_not_dvd
    by_cases hd : p ∣ N
    · simp [sievedCoefficient, hcop, hd]
    · cases j with
      | zero =>
        have hR : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := Nat.cast_sub hp.one_le
        simp [sievedCoefficient, hd, hp.coprime_iff_not_dvd, Nat.totient_prime hp, hR,
          moebius_apply_prime hp, neg_div, one_div]
      | succ j =>
        simp [sievedCoefficient, hd, hcop, moebius_apply_prime_pow hp (by omega : j+1+1 ≠ 0)]

end AquilaHinge

namespace AquilaHinge

theorem hingeConvolution (g b : ℕ → ℝ) (X : ℝ) (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      (∑ p ∈ n.divisorsAntidiagonal, g p.1 * b p.2) * (Real.log X - Real.log n)) =
    ∑ j ∈ Finset.Icc 1 ⌊X⌋₊,
      g j * (∑ k ∈ Finset.Icc 1 ⌊X / (j : ℝ)⌋₊,
        b k * (Real.log (X / (j : ℝ)) - Real.log k)) := by
  classical
  let A := Finset.Icc 1 ⌊X⌋₊
  let F (j k : ℕ) := g j * (b k * (Real.log (X / (j : ℝ)) - Real.log k))
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hmul (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (hjk : j * k ∈ A) :
      j ∈ A ∧ k ∈ Finset.Icc 1 ⌊X / (j : ℝ)⌋₊ := by
    have hjk' := (Finset.mem_Icc.mp hjk).2
    have hX' : (j : ℝ) * (k : ℝ) ≤ X := by
      exact_mod_cast (Nat.le_floor_iff hX0.le).mp hjk'
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj
    refine ⟨Finset.mem_Icc.mpr ⟨hj, (Nat.le_mul_of_pos_right j hk).trans hjk'⟩,
      Finset.mem_Icc.mpr ⟨hk, (Nat.le_floor_iff (div_nonneg hX0.le hjr.le)).mpr
        ((le_div_iff₀ hjr).mpr ?_)⟩⟩
    simpa only [mul_comm] using hX'
  have hback (j k : ℕ) (hj : j ∈ A) (hk : k ∈ Finset.Icc 1 ⌊X / (j : ℝ)⌋₊) :
      j * k ∈ A := by
    have hj0 : 0 < j := (Finset.mem_Icc.mp hj).1
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
    have hkr : (k : ℝ) ≤ X / (j : ℝ) :=
      (Nat.le_floor_iff (div_nonneg hX0.le hjr.le)).mp (Finset.mem_Icc.mp hk).2
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hj0 hk0, (Nat.le_floor_iff hX0.le).mpr ?_⟩
    rw [Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ hjr).mp hkr
  calc
    _ = ∑ a ∈ A.sigma Nat.divisorsAntidiagonal,
        g a.2.1 * b a.2.2 * (Real.log X - Real.log a.1) := by
      rw [Finset.sum_sigma]
      simp only [A, Finset.sum_mul]
    _ = ∑ a ∈ A.sigma (fun j => Finset.Icc 1 ⌊X / (j : ℝ)⌋₊), F a.1 a.2 := by
      refine Finset.sum_bij (fun a _ => ⟨a.2.1, a.2.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨n, j, k⟩ ha
        obtain ⟨hn, hp⟩ := Finset.mem_sigma.mp ha
        obtain ⟨he : j * k = n, h0 : n ≠ 0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        subst n
        exact Finset.mem_sigma.mpr (hmul j k
          (Nat.pos_of_ne_zero (fun hj => h0 (by simp [hj])))
          (Nat.pos_of_ne_zero (fun hk => h0 (by simp [hk]))) hn)
      · rintro ⟨n, j, k⟩ ha ⟨m, u, v⟩ hb he
        have h₁ : j * k = n := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ha).2).1
        have h₂ : u * v = m := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hb).2).1
        have h : (j,k) = (u,v) := congrArg (fun x : Sigma (fun _ : ℕ => ℕ) => (x.1,x.2)) he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        subst n
        subst m
        rfl
      · rintro ⟨j, k⟩ ha
        obtain ⟨hj, hk⟩ := Finset.mem_sigma.mp ha
        have hh := hback j k hj hk
        refine ⟨⟨j*k, j, k⟩, Finset.mem_sigma.mpr ⟨hh, Nat.mem_divisorsAntidiagonal.mpr
          ⟨rfl, Nat.ne_zero_of_lt (Finset.mem_Icc.mp hh).1⟩⟩, rfl⟩
      · rintro ⟨n, j, k⟩ ha
        obtain ⟨he : j * k = n, h0 : n ≠ 0⟩ := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ha).2
        subst n
        have hj : (j : ℝ) ≠ 0 := by
          exact_mod_cast (show j ≠ 0 from fun hj => h0 (by simp [hj]))
        have hk : (k : ℝ) ≠ 0 := by
          exact_mod_cast (show k ≠ 0 from fun hk => h0 (by simp [hk]))
        dsimp [F]
        rw [Nat.cast_mul, Real.log_mul hj hk, Real.log_div hX0.ne' hj]
        ring
    _ = _ := by
      rw [Finset.sum_sigma]
      simp only [A, F, Finset.mul_sum]

end AquilaHinge

namespace AquilaHinge
open scoped BigOperators

noncomputable def baseHinge (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, mobiusKernel n * (Real.log x - Real.log n)

end AquilaHinge

end

section

-- SPDX-License-Identifier: Apache-2.0
/- The private regrouping lemma below is reproduced from
Conjectures.Goldbach.FixedModulusZeroClassSquare, SHA256
551cc2c1210b25fab919277ffd6a462943517ffe3e88e0a10dfd91b1e99def3e.
The original credits include muxkin (PR #2458) and DFQDZZ (PR #316).
The proof of the effective error bound that follows is new. -/

open Finset ArithmeticFunction AquilaHinge
open scoped ArithmeticFunction.Moebius

namespace CentralRamp.Explicit
noncomputable section

/-- Regroup the divisor sum of the Möbius function along the product of a pair. -/
private theorem sum_moebius_pairs (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N/d), (moebius d : ℝ)*f (d*m)) = f 1 := by
  classical
  let A := (Icc 1 N).sigma (fun d => Icc 1 (N/d))
  let B := (Icc 1 N).sigma Nat.divisorsAntidiagonal
  have hPair : (∑ a ∈ A, (moebius a.1 : ℝ)*f (a.1*a.2)) =
      ∑ b ∈ B, (moebius b.2.1 : ℝ)*f b.1 := by
    refine sum_bij (fun a _ => ⟨a.1*a.2, (a.1,a.2)⟩) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨hd,hm⟩ := mem_sigma.mp ha
      obtain ⟨hd₀,_⟩ := mem_Icc.mp hd
      obtain ⟨hm₀,hm₁⟩ := mem_Icc.mp hm
      have hdm : a.1*a.2 ≤ N := by
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.zero_lt_one.trans_le hd₀)).mp hm₁
      have hp : 0 < a.1*a.2 := Nat.mul_pos (Nat.zero_lt_one.trans_le hd₀) (Nat.zero_lt_one.trans_le hm₀)
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,hdm⟩,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp.ne'⟩⟩
    · rintro ⟨d,m⟩ _ ⟨d',m'⟩ _ h
      have hp := congrArg (fun b : Σ _ : ℕ, ℕ × ℕ => b.2) h
      change (d,m) = (d',m') at hp
      cases hp
      rfl
    · rintro ⟨n,⟨d,m⟩⟩ hb
      obtain ⟨hn,hdm⟩ := mem_sigma.mp hb
      obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hdm
      have hd := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hdm)
      have hm := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hdm)
      have hn₁ := (mem_Icc.mp hn).2
      have hdN : d ≤ N := (Nat.le_mul_of_pos_right _ hm).trans (he.trans_le hn₁)
      have hmN : m ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm,he])
      refine ⟨⟨d,m⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,hdN⟩,mem_Icc.mpr ⟨hm,hmN⟩⟩,?_⟩
      change (⟨d*m,(d,m)⟩ : Σ _ : ℕ, ℕ × ℕ) = ⟨n,(d,m)⟩
      rw [he]
    · intro a _
      rfl
  have hInner (n : ℕ) : (∑ a ∈ n.divisorsAntidiagonal, (moebius a.1 : ℝ)) =
      (1 : ArithmeticFunction ℝ) n := by
    rw [← coe_moebius_mul_coe_zeta,ArithmeticFunction.mul_apply]
    apply sum_congr rfl
    intro a ha
    rw [natCoe_apply,zeta_apply_ne (Nat.right_ne_zero_of_mem_divisorsAntidiagonal ha),Nat.cast_one,mul_one]
    rfl
  have hB : (∑ b ∈ B, (moebius b.2.1 : ℝ)*f b.1) = f 1 := by
    dsimp only [B]
    rw [sum_sigma]
    simp_rw [← sum_mul,hInner,ArithmeticFunction.one_apply,ite_mul,one_mul,zero_mul]
    simp [mem_Icc,hN]
  exact (sum_sigma' _ _ _).trans (hPair.trans hB)

private theorem kernel_sum {x : ℝ} (hx : 1 ≤ x) :
    (∑ d ∈ Icc 1 ⌊x⌋₊, mobiusKernel d *
      ∑ k ∈ Icc 1 ⌊x / (d:ℝ)⌋₊, shape (k/(x/d)) / k) = shape (1/x) := by
  have hN := (Nat.one_le_floor_iff x).mpr hx
  have h := sum_moebius_pairs ⌊x⌋₊ hN (fun n => shape (n/x)/n)
  rw [Nat.cast_one,div_one] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.floor_div_natCast,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change ((moebius d:ℝ) / (d:ℝ)) * (shape (k/(x/d)) / k) = _
  rw [Nat.cast_mul,div_div_eq_mul_div,mul_comm (k:ℝ) (d:ℝ)]
  ring

theorem base_approx {x : ℝ} (hx : 1 ≤ x) :
    |baseHinge x - shape (1/x)| ≤ 1/20 := by
  have h0 : 0 < x := by linarith
  have hn := (Nat.one_le_floor_iff x).mpr hx
  rw [← kernel_sum hx,baseHinge,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Icc 1 ⌊x⌋₊, 1/(20*x) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd1,hu⟩ := mem_Icc.mp hd
      have dp : (0:ℝ) < d := by exact_mod_cast hd1
      have hu' := (Nat.le_floor_iff h0.le).mp hu
      have h := kernel_error ((one_le_div dp).mpr hu')
      have hm : |mobiusKernel d| ≤ 1/(d:ℝ) := by
        change |(moebius d:ℝ)/(d:ℝ)| ≤ _
        rw [abs_div,abs_of_pos dp]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)) dp.le
      rw [← mul_sub,abs_mul,← Real.log_div h0.ne' dp.ne',abs_sub_comm]
      exact (mul_le_mul hm h (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      calc
        _ ≤ x * (1/(20*x)) := mul_le_mul_of_nonneg_right (Nat.floor_le h0.le) (by positivity)
        _ = _ := by field_simp

theorem shape_bounds {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    1 - (s^2+13*s^3)/4 ≤ shape s ∧ shape s ≤ 1 := by
  obtain ⟨hg,hg'⟩ := gamma_interval
  have lower : shape s = 1 - (s^2+13*s^3)/4 + 5/2*s^4 +
      12*(7/12-Real.eulerMascheroniConstant)*s^2*(1-s)^2 := by
    unfold shape qa qb qc
    ring
  have upper : shape s = 1 + qa Real.eulerMascheroniConstant*s^2 +
      (qb Real.eulerMascheroniConstant+qc Real.eulerMascheroniConstant)*s^3 -
      qc Real.eulerMascheroniConstant*s^3*(1-s) := by
    unfold shape
    ring
  have ha : qa Real.eulerMascheroniConstant ≤ 0 := by unfold qa; linarith
  have hb : qb Real.eulerMascheroniConstant + qc Real.eulerMascheroniConstant ≤ 0 := by
    unfold qb qc
    linarith
  have hc : 0 ≤ qc Real.eulerMascheroniConstant := by unfold qc; linarith
  constructor
  · rw [lower]
    have hγ := sub_nonneg.mpr hg'
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · rw [upper]
    have hu' := sub_nonneg.mpr hu
    refine (sub_le_self _ (by positivity)).trans ?_
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hb (by positivity))).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)))

theorem base_upper {x : ℝ} (hx : 1 ≤ x) : baseHinge x ≤ 21/20 := by
  have h := (shape_bounds (by positivity) ((div_le_one (by linarith : 0 < x)).mpr hx)).2
  linarith only [h,(abs_le.mp (base_approx hx)).2]

theorem base_lower {x t : ℝ} (ht : 1 ≤ t) (hx : t ≤ x) :
    19/20 - ((1/t)^2+13*(1/t)^3)/4 ≤ baseHinge x := by
  have h1 := ht.trans hx
  have h := (shape_bounds (by positivity) ((div_le_one (by linarith : 0 < x)).mpr h1)).1
  have hbound : (1/x)^2 + 13*(1/x)^3 ≤ (1/t)^2 + 13*(1/t)^3 := by gcongr
  linarith only [h,(abs_le.mp (base_approx h1)).1,hbound]

theorem base_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ baseHinge x := by
  rcases lt_or_ge x 2 with h | h
  · have hf : ⌊x⌋₊ = 1 := Nat.floor_eq_iff (by linarith : 0 ≤ x) |>.mpr
      ⟨by simpa using hx,by push_cast; linarith⟩
    simpa [baseHinge,hf,mobiusKernel] using Real.log_nonneg hx
  · linarith only [base_lower (by norm_num : (1:ℝ) ≤ 2) h]

theorem base_three {x : ℝ} (hx : 3 ≤ x) : 819/2000 ≤ baseHinge x := by
  linarith only [base_lower (by norm_num : (1:ℝ) ≤ 3) hx]

theorem base_sixteen {x : ℝ} (hx : 16 ≤ x) : 237/250 ≤ baseHinge x := by
  linarith only [base_lower (by norm_num : (1:ℝ) ≤ 16) hx]

end
end CentralRamp.Explicit

end

section

open Finset

namespace CentralRamp.Explicit

private theorem prime_mass_tail_step (x : ℝ) (hx : 0 < x) :
    1 / (x + 1)^2 + 1 / (2 * (x + 2)) ≤ 1 / (2 * x) := by
  field_simp
  nlinarith

private theorem prime_mass_odd (k : ℕ) :
    (∑ p ∈ (Icc 3 (2 * k + 23)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)^2) +
      1 / (2 * ((2 * k + 23 : ℕ) : ℝ)) ≤ 39 / 100 := by
  induction k with
  | zero =>
    rw [show 2 * (0 : ℕ) + 23 = 23 by decide,
        show (Icc 3 23).filter Nat.Prime = {3, 5, 7, 11, 13, 17, 19, 23} by decide]
    norm_num [Finset.sum_insert]
  | succ k ih =>
    let m := 2 * k + 23
    rw [show 2 * k.succ + 23 = m + 2 by dsimp [m]; omega]
    have hsub : (Icc 3 (m + 2)).filter Nat.Prime ⊆
        insert (m + 2) ((Icc 3 m).filter Nat.Prime) := by
      intro p hp
      obtain ⟨hi, hprime⟩ := mem_filter.mp hp
      obtain ⟨h3, hu⟩ := mem_Icc.mp hi
      rw [mem_insert]
      by_cases he : p = m + 2
      · exact Or.inl he
      · refine Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨h3, ?_⟩, hprime⟩)
        dsimp [m] at hu he ⊢
        have h := hprime.eq_two_or_odd
        omega
    have hnot : m + 2 ∉ (Icc 3 m).filter Nat.Prime := by
      intro hp
      have := (mem_Icc.mp (mem_filter.mp hp).1).2
      omega
    have hs :
        (∑ p ∈ (Icc 3 (m + 2)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)^2) ≤
          ∑ p ∈ insert (m + 2) ((Icc 3 m).filter Nat.Prime),
            (1 : ℝ) / ((p : ℝ) - 1)^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    rw [sum_insert hnot] at hs
    have ht : (1 : ℝ) / (((m + 2 : ℕ) : ℝ) - 1)^2 +
        1 / (2 * ((m + 2 : ℕ) : ℝ)) ≤ 1 / (2 * (m : ℝ)) := by
      push_cast
      rw [show (m : ℝ) + 2 - 1 = m + 1 by ring]
      exact prime_mass_tail_step m (by dsimp [m]; positivity)
    change (∑ p ∈ (Icc 3 m).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)^2) +
      1 / (2 * (m : ℝ)) ≤ 39 / 100 at ih
    linarith only [hs, ht, ih]

theorem prime_mass (N : ℕ) :
    (∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)^2) ≤
      39 / 100 := by
  have hsub : (Icc 3 N).filter Nat.Prime ⊆ (Icc 3 (2 * N + 23)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hi, hprime⟩ := mem_filter.mp hp
    obtain ⟨h3, hu⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h3, by omega⟩, hprime⟩
  calc
    _ ≤ ∑ p ∈ (Icc 3 (2 * N + 23)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (∑ p ∈ (Icc 3 (2 * N + 23)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)^2) +
        1 / (2 * ((2 * N + 23 : ℕ) : ℝ)) := le_add_of_nonneg_right (by positivity)
    _ ≤ 39 / 100 := prime_mass_odd N

end CentralRamp.Explicit

end

section

open Finset AquilaHinge

namespace CentralRamp.Explicit

private noncomputable def chargeWeight (p a : ℕ) : ℝ :=
  ((p : ℝ)⁻¹)^a / ((p : ℝ) - 1)

private theorem chargeWeight_nonneg {p : ℕ} (hp : p.Prime) (a : ℕ) :
    0 ≤ chargeWeight p a := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold chargeWeight
  exact div_nonneg (by positivity) (sub_nonneg.mpr h.le)

private theorem chargeWeight_sum {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (∑ a ∈ Ico 1 (N + 1), chargeWeight p a) ≤ (1 : ℝ) / ((p : ℝ) - 1)^2 := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0 : ℝ) < p := zero_lt_one.trans h
  have hgeo : (∑ a ∈ Ico 1 (N + 1), ((p : ℝ)⁻¹)^a) ≤
      ((p : ℝ)⁻¹)^1 / (1 - (p : ℝ)⁻¹) :=
    geom_sum_Ico_le_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h)
  have hden : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by
    rw [sub_div, div_self h0.ne', one_div]
  unfold chargeWeight
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right hgeo (sub_nonneg.mpr h.le)).trans_eq ?_
  rw [pow_one, hden, div_div_eq_mul_div, inv_mul_cancel₀ h0.ne', div_div, sq]

private theorem correction_eq_neg_charge {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    correction false p a = -chargeWeight p a := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0 : ℝ) < p := zero_lt_one.trans h
  have h1 : 0 < (p : ℝ) - 1 := sub_pos.mpr h
  have hfirst : (p : ℝ)⁻¹ - ((p : ℝ) - 1)⁻¹ = -((p : ℝ)⁻¹ / ((p : ℝ) - 1)) := by
    field_simp
    ring
  cases a with
  | zero => omega
  | succ k =>
    simp only [correction, Bool.false_eq_true, ite_false, hfirst, chargeWeight, pow_succ]
    ring

/-- If all prime factors of n divide X, every local coefficient is nonnegative. -/
private theorem negative_has_prime {X n : ℕ} (hn : n ≠ 0)
    (hneg : correctionSequence X n < 0) :
    ∃ p ∈ n.primeFactors, ¬ p ∣ X := by
  by_contra hall
  apply (not_le.mpr hneg)
  change 0 ≤ (if n = 0 then 0 else n.factorization.prod
    (fun p a => correction (decide (p ∣ X)) p a))
  rw [ite_eq_right hn]
  change 0 ≤ ∏ p ∈ n.primeFactors, correction (decide (p ∣ X)) p (n.factorization p)
  refine prod_nonneg fun p hp => ?_
  have hd : p ∣ X := by
    by_contra h
    exact hall ⟨p, hp, h⟩
  rw [show decide (p ∣ X) = true by simp [hd]]
  cases n.factorization p with
  | zero => exact zero_le_one
  | succ k =>
    change (0 : ℝ) ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹)^k
    positivity

/-- Remove the full p-part, so the remaining factor is coprime to p. -/
private theorem charge_factor {X N n : ℕ} (he : Even X) (hn : n ∈ Icc 1 N)
    (hneg : correctionSequence X n < 0) :
    ∃ p a m : ℕ, p ∈ (Icc 3 N).filter Nat.Prime ∧ a ∈ Ico 1 (N + 1) ∧
      m ∈ Icc 1 (N / 3) ∧ p^a * m = n ∧
      -correctionSequence X n ≤ chargeWeight p a * max 0 (correctionSequence X m) := by
  obtain ⟨h1, hN⟩ := mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hp, hx⟩ := negative_has_prime hn0 hneg
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hp3 : 3 ≤ p := by
    have hp2 : p ≠ 2 := by
      intro h
      apply hx
      rw [h]
      exact even_iff_two_dvd.mp he
    have := hprime.two_le
    omega
  let a := n.factorization p
  let m := n / p^a
  have ha : 1 ≤ a := (hprime.dvd_iff_one_le_factorization hn0).mp hd
  have haN : a < N + 1 := (Nat.factorization_lt p hn0).trans_le (by omega)
  have hm : 1 ≤ m := Nat.ordCompl_pos p hn0
  have hrec : p^a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpow : 3 ≤ p^a := hp3.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hprime.pos ha)
  have hmN : m ≤ N / 3 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 3), Nat.mul_comm]
    exact (Nat.mul_le_mul_right m hpow).trans (hrec.le.trans hN)
  refine ⟨p, a, m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp3, (Nat.le_of_dvd h1 hd).trans hN⟩,
    hprime⟩, mem_Ico.mpr ⟨ha, haN⟩, mem_Icc.mpr ⟨hm, hmN⟩, hrec, ?_⟩
  have hcop : (p^a).Coprime m := (Nat.coprime_ordCompl hprime hn0).pow_left a
  have heq : correctionSequence X n = -chargeWeight p a * correctionSequence X m := by
    calc
      _ = correctionSequence X (p^a * m) := congrArg (correctionSequence X) hrec.symm
      _ = _ := by
        rw [(correctionSequence_mult X).map_mul_of_coprime hcop,
          correctionSequence_apply_prime_pow X p a hprime,
          show decide (p ∣ X) = false by simp [hx], correction_eq_neg_charge hprime ha]
  rw [heq, neg_mul, neg_neg]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (chargeWeight_nonneg hprime a)

/-- Charge each negative coefficient to a triple (p,a,m). The reconstruction
p^a * m = n makes the chosen triples injective, even when n has several choices. -/
theorem negative_charge (X N : ℕ) (he : Even X) :
    (∑ n ∈ Icc 1 N, max (0 : ℝ) (-(correctionSequence X n))) ≤
      39/100 * ∑ m ∈ Icc 1 (N/3), max (0 : ℝ) (correctionSequence X m) := by
  classical
  let A := (Icc 1 N).filter (fun n => correctionSequence X n < 0)
  let P := (Icc 3 N).filter Nat.Prime
  let K := Ico 1 (N + 1)
  let M := Icc 1 (N / 3)
  let B := P ×ˢ (K ×ˢ M)
  let pos (m : ℕ) := max (0 : ℝ) (correctionSequence X m)
  let cost (t : ℕ × ℕ × ℕ) := chargeWeight t.1 t.2.1 * pos t.2.2
  let recover (t : ℕ × ℕ × ℕ) := t.1 ^ t.2.1 * t.2.2
  have hex : ∀ n ∈ A, ∃ t ∈ B, recover t = n ∧ -correctionSequence X n ≤ cost t := by
    intro n hn
    obtain ⟨hi, hneg⟩ := mem_filter.mp hn
    obtain ⟨p, a, m, hp, ha, hm, hrec, hcost⟩ := charge_factor he hi hneg
    exact ⟨(p, a, m), mem_product.mpr ⟨hp, mem_product.mpr ⟨ha, hm⟩⟩, hrec, hcost⟩
  choose! key hkey using hex
  have hinj : Set.InjOn key A := by
    intro i hi j hj hij
    exact (hkey i hi).2.1.symm.trans ((congrArg recover hij).trans (hkey j hj).2.1)
  have hmass : (∑ p ∈ P, ∑ a ∈ K, chargeWeight p a) ≤ (39 : ℝ)/100 := by
    refine le_trans (sum_le_sum ?_) (prime_mass N)
    intro p hp
    exact chargeWeight_sum (mem_filter.mp hp).2 N
  calc
    _ = ∑ n ∈ A, -correctionSequence X n := by
      unfold A
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      split_ifs with h
      · exact max_eq_right (neg_nonneg.mpr h.le)
      · exact max_eq_left (neg_nonpos.mpr (not_lt.mp h))
    _ ≤ ∑ t ∈ B, cost t := by
      refine sum_le_sum_of_injOn key hinj ?_ (fun n hn => (hkey n hn).2.2) ?_
      · intro t ht
        obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
        exact (hkey n hn).1
      · intro t ht _
        have hp : t.1.Prime := (mem_filter.mp (mem_product.mp ht).1).2
        exact mul_nonneg (chargeWeight_nonneg hp _) (le_max_left _ _)
    _ = (∑ p ∈ P, ∑ a ∈ K, chargeWeight p a) * ∑ m ∈ M, pos m := by
      unfold B
      rw [sum_product, sum_mul]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_product, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      simp only [cost, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (sum_nonneg fun _ _ => le_max_left _ _)

end CentralRamp.Explicit

end

section

/-! Explicit lower bounds for the main term.
A negative correction with parent m has m ≤ x/3, where the
Möbius hinge at the parent pays for the whole family. -/

open Finset AquilaHinge
namespace CentralRamp.Explicit
noncomputable section

def mass (X : ℕ) (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, correctionSequence X n * baseHinge (x/n)

def plus (X n : ℕ) := max 0 (correctionSequence X n)

theorem density_mass {X : ℕ} (hx : 1 ≤ X) : density X = mass X (root X) := by
  have hr : 1 ≤ root X := Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)
  unfold mass baseHinge
  rw [← hingeConvolution (correctionSequence X) mobiusKernel (root X) hr]
  rw [density,moduli,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  have h : (∑ p ∈ d.divisorsAntidiagonal,
      correctionSequence X p.1 * mobiusKernel p.2) = sievedCoefficient X d := by
    rw [← correctionConvolution,mul_comm mobiusKernel,ArithmeticFunction.mul_apply]
  rw [h,log_root hx]
  have hf : sievedCoefficient X d = if d.Coprime X then
      (ArithmeticFunction.moebius d:ℝ) / (d.totient:ℝ) else 0 := rfl
  rw [hf,ite_mul,zero_mul]
  congr 1
  unfold weight
  ring

theorem parent_account {X : ℕ} {x : ℝ} (he : Even X) (hx : 1 ≤ x) :
    (∑ n ∈ Icc 1 (⌊x⌋₊/3), plus X n * (baseHinge (x/n) - 819/2000)) ≤ mass X x := by
  let N := ⌊x⌋₊
  let small := Icc 1 (N/3)
  let full := Icc 1 N
  have dom (n : ℕ) (hn : n ∈ full) : 1 ≤ x/n := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast h1
    exact (one_le_div hn0).mpr ((Nat.le_floor_iff (by linarith : 0 ≤ x)).mp h2)
  have bound : (∑ n ∈ full, plus X n * baseHinge (x/n)) -
      (∑ n ∈ full, max (0:ℝ) (-(correctionSequence X n))) * (21/20) ≤ mass X x := by
    rw [sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun n hn => ?_
    have h := base_upper (dom n hn)
    unfold plus
    rcases le_total 0 (correctionSequence X n) with hp | hp
    · rw [max_eq_right hp,max_eq_left (neg_nonpos.mpr hp),zero_mul,sub_zero]
    · rw [max_eq_left hp,max_eq_right (neg_nonneg.mpr hp),zero_mul]
      linarith only [mul_le_mul_of_nonpos_left h hp]
  have sub : small ⊆ full := Icc_subset_Icc_right (Nat.div_le_self N 3)
  have h1 := sum_le_sum_of_subset_of_nonneg (f := fun n => plus X n * baseHinge (x/n))
    sub (fun n hn _ => mul_nonneg (le_max_left _ _) (base_nonneg (dom n hn)))
  have h2 : (∑ n ∈ full, max (0:ℝ) (-(correctionSequence X n))) ≤
      39/100 * ∑ n ∈ small, plus X n := negative_charge X N he
  change (∑ n ∈ small, plus X n * (baseHinge (x/n) - 819/2000)) ≤ _
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul]
  linarith only [bound,h1,h2]

theorem parent_nonneg {X n : ℕ} {x : ℝ} (hx : 1 ≤ x) (hn : n ∈ Icc 1 (⌊x⌋₊/3)) :
    0 ≤ plus X n * (baseHinge (x/n) - 819/2000) := by
  obtain ⟨hn0,hu⟩ := mem_Icc.mp hn
  have h : (n:ℝ) * 3 ≤ x := by
    have hh := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp hu
    exact_mod_cast (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hh
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have h' : 3 ≤ x/(n:ℝ) := (le_div_iff₀ hn').mpr (by linarith)
  exact mul_nonneg (le_max_left _ _) (sub_nonneg.mpr (base_three h'))

theorem mass_nonneg {X : ℕ} {x : ℝ} (he : Even X) (hx : 1 ≤ x) :
    0 ≤ mass X x :=
  (sum_nonneg fun _ hn => parent_nonneg hx hn).trans (parent_account he hx)

theorem plus_two {X : ℕ} (he : Even X) (j : ℕ) :
    plus X (2^j) = (2:ℝ)⁻¹^j := by
  rw [plus,correctionSequence_apply_prime_pow X 2 j Nat.prime_two,
    show decide (2 ∣ X) = true by simp [even_iff_two_dvd.mp he]]
  cases j with
  | zero => norm_num [correction]
  | succ j =>
    simp only [correction,ite_true,Nat.cast_ofNat,pow_succ]
    rw [max_eq_right (by positivity)]
    ring

theorem mass_large {X : ℕ} {x : ℝ} (he : Even X) (hx : 2048 ≤ x) :
    1071/1000 ≤ mass X x := by
  let T := (range 8).image (fun j : ℕ => 2^j)
  have hp : ∀ j ∈ range 8, 1 ≤ 2^j ∧ 2^j ≤ 128 := by decide
  have hT : ∀ n ∈ T, 1 ≤ n ∧ n ≤ 128 := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact hp j hj
  have sub : T ⊆ Icc 1 (⌊x⌋₊/3) := by
    intro n hn
    have hm : 2048 ≤ ⌊x⌋₊ :=
      (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr (by norm_num; exact hx)
    have := hT n hn
    rw [mem_Icc]
    omega
  have hs : (∑ n ∈ T, plus X n) = (255:ℝ)/128 := by
    unfold T
    rw [sum_image (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective.injOn]
    simp_rw [plus_two he]
    norm_num [sum_range_succ]
  have hx1 : 1 ≤ x := by linarith
  refine le_trans ?_ (parent_account he hx1)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ hn _ => parent_nonneg hx1 hn))
  calc
    _ ≤ (∑ n ∈ T, plus X n) * (237/250 - 819/2000) := by rw [hs]; norm_num
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h1,h2⟩ := hT n hn
      have hpos : (0:ℝ) < n := by exact_mod_cast h1
      have hbound : (n:ℝ) ≤ 128 := by exact_mod_cast h2
      have hlarge := base_sixteen ((le_div_iff₀ hpos).mpr (by linarith : 16*(n:ℝ) ≤ x))
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hlarge _) (le_max_left _ _)

theorem density_explicit {X : ℕ} (hx : 2048^3 ≤ X) (he : Even X) : 1071/1000 ≤ density X := by
  rw [density_mass (by omega)]
  apply mass_large he
  have hu := (Nat.le_floor_iff (by unfold root; positivity : 0 ≤ root X)).mp
    ((root_cut X 2048).mpr hx)
  norm_num at hu
  exact hu

end
end CentralRamp.Explicit

end

section

/-! Regroup a logarithmic Möbius weight by primitive conductor.
The key sign is exact for every even exclusion parameter, at every scale. -/

open Finset AquilaHinge ArithmeticFunction

namespace CentralRamp.Explicit
noncomputable section

theorem mass_formula (m : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    mass m y = ∑ n ∈ Icc 1 ⌊y⌋₊, sievedCoefficient m n * (Real.log y - Real.log n) := by
  unfold mass baseHinge
  rw [← hingeConvolution (correctionSequence m) mobiusKernel y hy]
  refine sum_congr rfl fun n _ => ?_
  rw [← correctionConvolution,mul_comm mobiusKernel,ArithmeticFunction.mul_apply]

theorem sieved_factor (m q k : ℕ) :
    sievedCoefficient m (q*k) = sievedCoefficient m q * sievedCoefficient (m*q) k := by
  by_cases h : q.Coprime k
  · rw [(sievedCoefficient_mult m).map_mul_of_coprime h]
    have he : k.Coprime (m*q) ↔ k.Coprime m := by
      exact Nat.coprime_mul_iff_right.trans (and_iff_left h.symm)
    simp only [sievedCoefficient, ArithmeticFunction.coe_mk, he]
  · have hn : ¬ Squarefree (q*k) := fun h' => h (Nat.coprime_of_squarefree_mul h')
    have hk : ¬ k.Coprime (m*q) := fun hc => h (Nat.coprime_mul_iff_right.mp hc).2.symm
    simp [sievedCoefficient, moebius_eq_zero_of_not_squarefree hn, hk]

theorem sum_multiples {r : ℕ} (hr : 0 < r) (x : ℝ) (f : ℕ → ℝ) :
    (∑ d ∈ (Icc 1 ⌊x⌋₊).filter (fun d => r ∣ d), f d) =
      ∑ k ∈ Icc 1 ⌊x / r⌋₊, f (r*k) := by
  rw [Nat.floor_div_natCast]
  symm
  refine sum_bij (fun k _ => r*k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hk1, hku⟩ := mem_Icc.mp hk
    have h := (Nat.le_div_iff_mul_le hr).mp hku
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hk1, by rwa [mul_comm]⟩,
      dvd_mul_right r k⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr h
  · intro d hd
    obtain ⟨h, k, rfl⟩ := mem_filter.mp hd
    obtain ⟨h1, hu⟩ := mem_Icc.mp h
    refine ⟨k, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hr).mpr (by rwa [mul_comm])⟩, rfl⟩
    exact Nat.pos_of_ne_zero (fun hk => by simp [hk] at h1)

theorem divisor_filter {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    (Icc 1 N).filter (fun r => r ∣ n) = n.divisors := by
  ext r
  rw [mem_filter, mem_Icc, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2, hn.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,
    (Nat.le_of_dvd hn h.1).trans hN⟩, h.1⟩⟩

def conductorCoeff (m : ℕ) (y : ℝ) (q : ℕ) :=
  ∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => q ∣ d),
    sievedCoefficient m d * (Real.log y - Real.log d)

theorem real_column_mem {y : ℝ} {q : ℕ} (hq : q ∈ Icc 1 ⌊y⌋₊) :
    0 < q ∧ 0 < y ∧ 1 ≤ y/q := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  have h1 := (Nat.one_le_floor_iff y).mp (hl.trans hu)
  have hy : 0 < y := lt_of_lt_of_le zero_lt_one h1
  have hp : (0:ℝ) < q := by exact_mod_cast hl
  exact ⟨hl,hy,(one_le_div hp).mpr ((Nat.le_floor_iff hy.le).mp hu)⟩

theorem conductor_factor (m : ℕ) {y : ℝ} {q : ℕ} (hq : q ∈ Icc 1 ⌊y⌋₊) :
    conductorCoeff m y q = sievedCoefficient m q * mass (m*q) (y/q) := by
  obtain ⟨hp,hy,h1⟩ := real_column_mem hq
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [conductorCoeff, sum_multiples hp, mass_formula _ h1, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk0 : 0 < k := (mem_Icc.mp hk).1
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  rw [sieved_factor, Nat.cast_mul, Real.log_mul hq' hk', Real.log_div hy.ne' hq']
  ring

theorem conductor_abs {m : ℕ} {y : ℝ} {q : ℕ} (he : Even m) (hq : q ∈ Icc 1 ⌊y⌋₊) :
    |conductorCoeff m y q| = (moebius q : ℝ) * conductorCoeff m y q := by
  have hn := mass_nonneg (he.mul_right q) (real_column_mem hq).2.2
  rw [conductor_factor m hq, abs_mul, abs_of_nonneg hn, ← mul_assoc]
  congr 1
  change |if q.Coprime m then (moebius q:ℝ) / (q.totient:ℝ) else 0| = _
  by_cases h : q.Coprime m
  · have heq : |(moebius q:ℝ)| = (moebius q:ℝ) * (moebius q:ℝ) := by
      by_cases hs : Squarefree q
      · rw [← pow_two]
        exact_mod_cast (abs_moebius_eq_one_of_squarefree hs).trans
          (moebius_sq_eq_one_of_squarefree hs).symm
      · simp [moebius_eq_zero_of_not_squarefree hs]
    simp only [sievedCoefficient, ArithmeticFunction.coe_mk, ite_eq_left h, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.totient), heq, mul_div_assoc]
  · simp [sievedCoefficient,h]

theorem conductor_exchange {R : Type*} [AddCommMonoid R] [Module ℝ R]
    (m : ℕ) (y : ℝ) (f : ℕ → R) :
    (∑ d ∈ Icc 1 ⌊y⌋₊, (sievedCoefficient m d * (Real.log y - Real.log d)) •
      ∑ q ∈ d.divisors, f q) =
      ∑ q ∈ Icc 1 ⌊y⌋₊, conductorCoeff m y q • f q := by
  symm
  simp_rw [conductorCoeff, sum_smul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hp,hu⟩ := mem_Icc.mp hd
  rw [← sum_filter, divisor_filter hp hu, smul_sum]

theorem conductor_cost {m : ℕ} {y : ℝ} (he : Even m) (f : ℕ → ℝ) :
    (∑ q ∈ Icc 1 ⌊y⌋₊, |conductorCoeff m y q| * f q) =
      ∑ d ∈ Icc 1 ⌊y⌋₊, sievedCoefficient m d * (Real.log y - Real.log d) *
        ∑ q ∈ d.divisors, (moebius q:ℝ) * f q := by
  have h := conductor_exchange m y (fun q => (moebius q:ℝ) * f q)
  simp only [smul_eq_mul] at h
  rw [h]
  refine sum_congr rfl fun q hq => ?_
  rw [conductor_abs he hq]
  ring

theorem conductor_l1 {m : ℕ} {y : ℝ} (he : Even m) (hy : 1 ≤ y) :
    ∑ q ∈ Icc 1 ⌊y⌋₊, |conductorCoeff m y q| = Real.log y := by
  have h := conductor_cost (y := y) he (fun _ => 1)
  simp only [mul_one] at h
  rw [h, sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, (Nat.one_le_floor_iff y).mpr hy⟩)]
  · simp [sievedCoefficient]
  · intro d hd hn
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hn,
      Int.cast_zero,mul_zero]

end
end CentralRamp.Explicit

end

section

-- SPDX-License-Identifier: Apache-2.0
/-!
A weighted version of the Selberg diagonal for the signed logarithmic ramp.
The convolution and the linearization below use the nonnegative base hinge.
The gcd and lcm summations are related to the Apache-2.0 contribution of
34245621 in Conjectures.Goldbach.Type2MovingDiagonalMoment, proposal #2834.
-/

open Finset ArithmeticFunction AquilaHinge
open CentralRamp.Explicit

namespace CentralRamp.Hybrid
noncomputable section

def lam (x : ℝ) (d : ℕ) := (moebius d : ℝ) * (Real.log x - Real.log d)

def hinge (m : ℕ) (x : ℝ) :=
  ∑ d ∈ Icc 1 ⌊x⌋₊, if m.Coprime d then lam x d / d else 0

def column (x : ℝ) (r : ℕ) :=
  ∑ d ∈ Icc 1 ⌊x⌋₊, if r ∣ d then lam x d / d else 0

def diagonal (x : ℝ) :=
  ∑ d ∈ Icc 1 ⌊x⌋₊, ∑ e ∈ Icc 1 ⌊x⌋₊, lam x d * lam x e / (d.lcm e : ℝ)

def divisorSum (x : ℝ) (n : ℕ) :=
  ∑ d ∈ Icc 1 ⌊x⌋₊, if d ∣ n then lam x d else 0

theorem eq_short {X n : ℕ} (hX : 0 < X) (hn : 0 < n) :
    divisorSum (root X) n = short X n := by
  have heq : (Icc 1 ⌊root X⌋₊).filter (fun d => d ∣ n) =
      n.divisors.filter (fun d => d^3 ≤ X) := by
    ext d
    simp only [mem_filter, mem_Icc, root_cut, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2, hn.ne'⟩, h.1.2⟩,
      fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn, h.2⟩, h.1.1⟩⟩
  rw [divisorSum, ← sum_filter, heq, short]
  simp only [lam, weight, log_root hX]

private theorem one_hinge (x : ℝ) : hinge 1 x = baseHinge x := by
  unfold hinge baseHinge
  refine sum_congr rfl fun d _ => ?_
  rw [ite_eq_left (Nat.coprime_one_left d)]
  change (moebius d : ℝ) * (Real.log x - Real.log d) / d =
    ((moebius d : ℝ) / d) * (Real.log x - Real.log d)
  ring

private theorem multiple_hinge {m r : ℕ} (hr : 0 < r) (hc : m.Coprime r)
    {x : ℝ} (hx : 0 < x) :
    (∑ d ∈ (Icc 1 ⌊x⌋₊).filter (fun d => r ∣ d),
      if m.Coprime d then lam x d / d else 0) =
      ((moebius r : ℝ) / r) * hinge (m*r) (x/r) := by
  rw [sum_multiples hr, hinge, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk0 : 0 < k := (mem_Icc.mp hk).1
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  by_cases hmk : m.Coprime k
  · by_cases hrk : r.Coprime k
    · have hl := Nat.coprime_mul_iff_right.mpr ⟨hc, hmk⟩
      have hr'k := Nat.coprime_mul_iff_left.mpr ⟨hmk, hrk⟩
      rw [ite_eq_left hl, ite_eq_left hr'k]
      simp only [lam, Nat.cast_mul,
        isMultiplicative_moebius.map_mul_of_coprime hrk, Int.cast_mul,
        Real.log_mul hr' hk', Real.log_div hx.ne' hr']
      ring
    · have hn : ¬ Squarefree (r*k) := fun h => hrk (Nat.coprime_of_squarefree_mul h)
      simp [Nat.coprime_mul_iff_left, hrk, lam, moebius_eq_zero_of_not_squarefree hn]
  · simp [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, hmk]

private theorem remove_prime {m p : ℕ} (hp : p.Prime) (hc : m.Coprime p)
    {x : ℝ} (hx : 0 < x) :
    hinge (m*p) x = hinge m x + hinge (m*p) (x/p) / p := by
  let f := fun d : ℕ => if m.Coprime d then lam x d / d else 0
  have heq : hinge m x =
      ((moebius p : ℝ) / p) * hinge (m*p) (x/p) + hinge (m*p) x := by
    change (∑ d ∈ Icc 1 ⌊x⌋₊, f d) = _
    rw [← sum_filter_add_sum_filter_not _ (fun d => p ∣ d)]
    refine congrArg₂ (· + ·) (multiple_hinge hp.pos hc hx) ?_
    rw [sum_filter, hinge]
    refine sum_congr rfl fun d _ => ?_
    simp only [Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, f]
    by_cases hd : p ∣ d <;> simp [hd]
  rw [moebius_apply_prime hp, Int.cast_neg, Int.cast_one] at heq
  rw [heq]
  ring

/-- Removing a prime costs at most its Euler factor, including when x/p < 1. -/
theorem hinge_bounds (m : ℕ) : Squarefree m → ∀ x : ℝ, 0 < x →
    0 ≤ hinge m x ∧ (m.totient : ℝ) * hinge m x ≤ 21/20 * m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm x hx
    by_cases hm1 : m = 1
    · subst m
      rw [one_hinge, Nat.totient_one, Nat.cast_one, one_mul, mul_one]
      by_cases h1 : 1 ≤ x
      · exact ⟨base_nonneg h1, base_upper h1⟩
      · have hn : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge h1)
        norm_num [baseHinge, hn]
    obtain ⟨p, hp, s, rfl⟩ := Nat.exists_prime_and_dvd hm1
    rw [mul_comm p s] at hm ⊢
    have hs := hm.squarefree_of_dvd (dvd_mul_right s p)
    have hsp := Nat.coprime_of_squarefree_mul hm
    have sp := Nat.pos_of_ne_zero hs.ne_zero
    have sl : s < p*s := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt sp
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have pp : 0 < (p : ℝ) := by linarith
    have loop : ∀ n : ℕ, ∀ t : ℝ, 0 < t → ⌊t⌋₊ = n →
        0 ≤ hinge (s*p) t ∧ ((s*p).totient : ℝ) * hinge (s*p) t ≤
          21/20 * ((s*p : ℕ) : ℝ) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n prev =>
        intro t ht hfloor
        by_cases hn : n = 0
        · have hzero := hfloor.trans hn
          simp only [hinge, hzero, Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1),
            sum_empty, mul_zero]
          exact ⟨le_rfl, by positivity⟩
        obtain ⟨h0, hu⟩ := ih s sl hs t ht
        have hn' : ⌊t / (p:ℝ)⌋₊ < n := by
          rw [Nat.floor_div_natCast, hfloor]
          exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
        obtain ⟨hv, hv'⟩ := prev _ hn' _ (div_pos ht pp) rfl
        rw [remove_prime hp hsp ht, mul_add, mul_div_assoc']
        refine ⟨add_nonneg h0 (div_nonneg hv pp.le), ?_⟩
        have bound := div_le_div_of_nonneg_right hv' pp.le
        rw [Nat.cast_mul, ← mul_assoc (21/20 : ℝ) (s : ℝ) (p : ℝ),
          mul_div_cancel_right₀ _ pp.ne'] at bound
        have hφ : ((s*p).totient : ℝ) = (s.totient : ℝ) * ((p : ℝ)-1) := by
          rw [Nat.totient_mul hsp, Nat.cast_mul, Nat.totient_prime hp,
            Nat.cast_sub hp.pos, Nat.cast_one]
        rw [hφ] at bound
        rw [hφ, Nat.cast_mul]
        have hmain := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hpR.le)
        linarith only [bound, hmain]
    exact loop _ x hx rfl

theorem column_eq {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    column x r = ((moebius r : ℝ) / r) * hinge r (x/r) := by
  rw [column, ← sum_filter]
  have h := multiple_hinge hr (Nat.coprime_one_left r) hx
  rw [one_mul] at h
  rw [← h]
  exact sum_congr rfl fun d _ => (ite_eq_left (Nat.coprime_one_left d)).symm

private theorem single_column {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    (r.totient : ℝ) * column x r ^ 2 ≤ 21/20 * ((moebius r : ℝ) * column x r) := by
  rw [column_eq hr hx]
  by_cases hs : Squarefree r
  · have hr' : (0:ℝ) < r := by exact_mod_cast hr
    obtain ⟨h0, hu⟩ := hinge_bounds r hs _ (div_pos hx hr')
    have bound := mul_le_mul_of_nonneg_right hu (mul_nonneg
      (sq_nonneg (moebius r : ℝ)) h0)
    field_simp
    linarith only [bound]
  · simp [moebius_eq_zero_of_not_squarefree hs]

theorem signed_columns {x : ℝ} (hx : 1 ≤ x) :
    ∑ r ∈ Icc 1 ⌊x⌋₊, (moebius r : ℝ) * column x r = Real.log x := by
  unfold column
  simp_rw [mul_sum]
  rw [sum_comm]
  have h1 := (Nat.one_le_floor_iff x).mpr hx
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, h1⟩)]
  · simp [Nat.dvd_one, lam, h1, mul_ite]
  · intro d hd hn
    obtain ⟨hp, hlu⟩ := mem_Icc.mp hd
    have hμ : (∑ r ∈ d.divisors, (moebius r : ℝ)) = 0 := by
      rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hn,
        Int.cast_zero]
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, divisor_filter hp hlu, ← sum_mul, hμ, zero_mul]

theorem selberg_eq (x : ℝ) :
    diagonal x = ∑ r ∈ Icc 1 ⌊x⌋₊, (r.totient : ℝ) * column x r ^ 2 := by
  let I := Icc 1 ⌊x⌋₊
  let f := fun (r d : ℕ) => if r ∣ d then lam x d / d else 0
  let g := fun (r d e : ℕ) => (r.totient : ℝ) * f r d * f r e
  have entry (d e : ℕ) (hd : d ∈ I) (he : e ∈ I) :
      lam x d * lam x e / (d.lcm e : ℝ) = ∑ r ∈ I, g r d e := by
    obtain ⟨dp, du⟩ := mem_Icc.mp hd
    have ep := (mem_Icc.mp he).1
    have hpos := Nat.gcd_pos_of_pos_left e dp
    have hle := (Nat.le_of_dvd dp (Nat.gcd_dvd_left d e)).trans du
    have htot : (∑ r ∈ I, if r ∣ d.gcd e then (r.totient : ℝ) else 0) = d.gcd e := by
      rw [← sum_filter, divisor_filter hpos hle]
      exact_mod_cast Nat.sum_totient (d.gcd e)
    have prod : (d.gcd e : ℝ) * (d.lcm e : ℝ) = d*e := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    have d0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show 0 < d from dp).ne'
    have e0 : (e : ℝ) ≠ 0 := by exact_mod_cast (show 0 < e from ep).ne'
    have l0 : (d.lcm e : ℝ) ≠ 0 := by
      exact_mod_cast Nat.lcm_ne_zero (show 0 < d from dp).ne' (show 0 < e from ep).ne'
    calc
      _ = (lam x d / d) * (lam x e / e) * (d.gcd e : ℝ) := by
        field_simp
        linear_combination -(lam x d * lam x e) * prod
      _ = _ := by
        rw [← htot, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        by_cases hd' : r ∣ d <;> by_cases he' : r ∣ e <;>
          simp [Nat.dvd_gcd_iff, g, f, hd', he']
        ring
  calc
    diagonal x = ∑ i ∈ I ×ˢ I, ∑ r ∈ I, g r i.1 i.2 := by
      rw [sum_product]
      exact sum_congr rfl fun d hd => sum_congr rfl fun e he => entry d e hd he
    _ = ∑ r ∈ I, ∑ i ∈ I ×ˢ I, g r i.1 i.2 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun r _ => ?_
      rw [sum_product, column, pow_two, sum_mul, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      dsimp [g, f]
      ring

/-- This bound is uniform in the real cutoff and has no asymptotic constant. -/
theorem selberg_le {x : ℝ} (hx : 1 ≤ x) : diagonal x ≤ 21/20 * Real.log x := by
  rw [selberg_eq, ← signed_columns hx, mul_sum]
  exact sum_le_sum fun _ hr => single_column (mem_Icc.mp hr).1 (zero_lt_one.trans_le hx)

private theorem l1_bound {x : ℝ} (hx : 1 ≤ x) :
    ∑ d ∈ Icc 1 ⌊x⌋₊, |lam x d| ≤ x := by
  have hx0 := zero_lt_one.trans_le hx
  refine le_trans (sum_le_sum ?_) (log_sum_le ⌊x⌋₊ hx0)
  intro d hd
  obtain ⟨h, hu⟩ := mem_Icc.mp hd
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d from h)
  have hlog := Real.log_le_log hd' ((Nat.cast_le.mpr hu).trans (Nat.floor_le hx0.le))
  have hμ : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  rw [lam, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlog)]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hlog) hμ

private theorem prefix_count (t : ℝ) (l : ℕ) (c : ℝ) :
    (∑ n ∈ Ioc 0 ⌊t⌋₊, if l ∣ n then c else 0) = (⌊t/l⌋₊ : ℝ)*c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.floor_div_natCast]

private theorem row_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (l : ℕ) (c : ℝ) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, if l ∣ n then c else 0) ≤
      (b-a)*(c/l) + |c| := by
  have h := sum_Ioc_consecutive (fun n : ℕ => if l ∣ n then c else 0)
    (Nat.zero_le _) (Nat.floor_mono hab)
  rw [prefix_count, prefix_count] at h
  have ha' := Nat.floor_le (div_nonneg ha (Nat.cast_nonneg (α := ℝ) l))
  have hb' := Nat.floor_le (div_nonneg (ha.trans hab) (Nat.cast_nonneg (α := ℝ) l))
  have err : |(⌊b/l⌋₊ : ℝ) - ⌊a/l⌋₊ - (b/l - a/l)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [ha', hb', Nat.lt_floor_add_one (b/l),
      Nat.lt_floor_add_one (a/l)]
  have bound := (abs_le.mp (show |((⌊b/l⌋₊ : ℝ) - ⌊a/l⌋₊ - (b/l-a/l))*c| ≤ |c| by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg c) err)).2
  rw [show (b-a)*(c/l) = (b/l-a/l)*c by ring]
  linarith only [h, bound]

/-- Applies to both endpoint differences after reflecting n = X - p.
    The argument retains all signed cross terms up to the floor error. -/
theorem interval_square {x a b : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, divisorSum x n ^ 2 ≤
      (b-a)*(21/20 * Real.log x) + x^2 := by
  let I := Icc 1 ⌊x⌋₊
  let J := Ioc ⌊a⌋₊ ⌊b⌋₊
  let w := fun (i : ℕ × ℕ) (n : ℕ) =>
    if i.1.lcm i.2 ∣ n then lam x i.1 * lam x i.2 else 0
  have expand (n : ℕ) : divisorSum x n ^ 2 = ∑ i ∈ I ×ˢ I, w i n := by
    rw [divisorSum, pow_two, sum_mul, sum_product]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;>
      simp [w, Nat.lcm_dvd_iff, hd, he]
  calc
    _ = ∑ n ∈ J, ∑ i ∈ I ×ˢ I, w i n := sum_congr rfl fun n _ => expand n
    _ = ∑ i ∈ I ×ˢ I, ∑ n ∈ J, w i n := sum_comm
    _ ≤ (b-a)*diagonal x + (∑ d ∈ I, |lam x d|)^2 := by
      rw [sum_product, diagonal, mul_sum, pow_two, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun d _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun e _ => ?_
      rw [← abs_mul]
      exact row_bound ha hab (d.lcm e) (lam x d * lam x e)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (selberg_le hx) (sub_nonneg.mpr hab))
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (l1_bound hx) 2)

theorem short_square {X : ℕ} (hx : 0 < X) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, short X n ^ 2 ≤
      (b-a)*(21/20 * (Real.log X/3)) + root X ^ 2 := by
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X from hx)
  have hr : 1 ≤ root X := Real.one_le_rpow hx1 (by norm_num)
  rw [← log_root hx]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (interval_square hr ha hab)
  intro n hn
  rw [eq_short hx (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1)]

end
end CentralRamp.Hybrid

end
