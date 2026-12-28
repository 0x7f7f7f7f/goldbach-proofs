import Conjectures.GaussianBeal.KleinFull.Field
import Conjectures.GaussianBeal.KleinFull.Metric
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination

/- The determinant invariant needs only products involving the first four
   polar coefficients. A common prime outside 2, 3, 5 would divide all four,
   and hence would divide a nonzero constant supported on these primes. -/

open OAI.NumberTheory.Beal.Edwards
namespace GKlein.Support
open Ed
set_option maxHeartbeats 3000000 in
lemma sextic (P Q : Point) :
    20 * (polar P Q).a3 ^ 2 =
       12 * (polar P Q).a1 * (polar P Q).a5 +
       15 * (polar P Q).a2 * (polar P Q).a4 -
       (polar P Q).a0 * (polar P Q).a6 := by
  dsimp only [polar, Z, polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6]
  ring

set_option maxHeartbeats 4000000 in
lemma invariant (P Q : Point) :
    3110400 * det P Q ^ 12 =
    29 * (polar P Q).a0 * (polar P Q).a12 -
    150 * (polar P Q).a1 * (polar P Q).a11 +
    231 * (polar P Q).a2 * (polar P Q).a10 -
    110 * (polar P Q).a3 * (polar P Q).a9 := by
  dsimp only [polar, det, Z, polarCoeff1, polarCoeff2, polarCoeff3]
  ring

private lemma divides {p a b d : G} (ha : p ∣ a) : p ∣ d * a * b :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _

private lemma identify {P Q : Point} (hd : det P Q = 1)
    (f : Form G) (hf : f.map GaussianInt.toComplex = polar P Q)
    {c x : G} (hc : Z P = -(c : ℂ)) (hx : Y P = -(x : ℂ))
    (p : G) (hp : Prime p) (hpc : p ∣ c) (hpx : p ∣ x) :
    p ∣ 2 ∨ p ∣ 3 ∨ p ∣ 5 := by
  by_cases h2 : p ∣ 2
  · exact .inl h2
  by_cases h3 : p ∣ 3
  · exact .inr (.inl h3)
  by_cases h5 : p ∣ 5
  · exact .inr (.inr h5)
  have ha : f.a0 = -c := by
    apply GaussianInt.toComplex_injective
    have e := congrArg Form.a0 hf
    rw [map_neg]
    exact e.trans hc
  have hb : f.a1 ^ 2 = f.a0 * f.a2 + x := by
    apply GaussianInt.toComplex_injective
    simp only [map_add, map_mul, map_pow]
    have e : - (x : ℂ) = (polar P Q).a0 * (polar P Q).a2 - (polar P Q).a1 ^ 2 := by
      rw [← hx]
      simpa only [polar, hd, one_pow, mul_one] using hessian P Q
    rw [← hf] at e
    dsimp only [Form.map] at e
    linear_combination e
  have hc' : 3 * f.a2 ^ 2 = 4 * f.a1 * f.a3 - f.a0 * f.a4 := by
    apply GaussianInt.toComplex_injective
    simp only [map_ofNat, map_sub, map_mul, map_pow]
    have e : (polar P Q).a0 * (polar P Q).a4 -
        4 * (polar P Q).a1 * (polar P Q).a3 + 3 * (polar P Q).a2 ^ 2 = 0 :=
      transvectant P Q
    rw [← hf] at e
    dsimp only [Form.map] at e
    linear_combination e
  have hd' : 20 * f.a3 ^ 2 =
      12 * f.a1 * f.a5 + 15 * f.a2 * f.a4 - f.a0 * f.a6 := by
    apply GaussianInt.toComplex_injective
    simp only [map_ofNat, map_sub, map_add, map_mul, map_pow]
    have e := sextic P Q
    rw [← hf] at e
    exact e
  have he : 3110400 = 29 * f.a0 * f.a12 - 150 * f.a1 * f.a11 +
      231 * f.a2 * f.a10 - 110 * f.a3 * f.a9 := by
    apply GaussianInt.toComplex_injective
    simp only [map_ofNat, map_sub, map_add, map_mul]
    have e := invariant P Q
    rw [← hf, hd, one_pow, mul_one] at e
    exact e
  have h0 : p ∣ f.a0 := ha.symm ▸ dvd_neg.mpr hpc
  have h1 : p ∣ f.a1 := hp.dvd_of_dvd_pow (show p ∣ f.a1 ^ 2 by
    rw [hb]
    exact dvd_add (dvd_mul_of_dvd_left h0 _) hpx)
  have h2' : p ∣ f.a2 := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd
      (show p ∣ 3 * f.a2 ^ 2 by
        rw [hc']
        exact dvd_sub (divides h1) (dvd_mul_of_dvd_left h0 _))).resolve_left h3)
  have h20 : ¬ p ∣ 20 := by
    rw [show (20:G) = 2^2 * 5 by norm_num]
    exact fun hh => h2 (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hh).resolve_right h5))
  have h3' : p ∣ f.a3 := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd
      (show p ∣ 20 * f.a3 ^ 2 by
        rw [hd']
        exact dvd_sub (dvd_add (divides h1) (divides h2')) (dvd_mul_of_dvd_left h0 _))).resolve_left h20)
  have hh : p ∣ 3110400 := by
    rw [he]
    exact dvd_sub (dvd_add (dvd_sub (divides h0) (divides h1)) (divides h2')) (divides h3')
  rw [show (3110400:G) = 2^9 * 3^5 * 5^2 by norm_num] at hh
  have hz := (hp.dvd_or_dvd hh).resolve_right (fun h => h5 (hp.dvd_of_dvd_pow h))
  exact (h2 (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hz).resolve_right
    (fun h => h3 (hp.dvd_of_dvd_pow h))))).elim

private lemma raiseDiv {p z : G} {a n : ℕ} (hp : Prime p) (hz : p^a ∣ z)
    (hh : p^(a*n+1) ∣ z^n) : p^(a+1) ∣ z := by
  obtain ⟨t,rfl⟩ := hz
  rw [mul_pow, ← pow_mul, pow_succ] at hh
  have ht := hp.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hh)
  rw [pow_succ]
  exact mul_dvd_mul_left _ ht

theorem valuation {p c x y : G} (hp : Prime p) (hc : p ∣ c) (hx : p ∣ x)
    (he : y^2 = x^3 + c^5) : p^2 ∣ c ∧ p^2 ∣ x ∧ p^3 ∣ y := by
  have hc5 := pow_dvd_pow_of_dvd hc 5
  have h3 : p^3 ∣ y^2 := by
    rw [he]
    exact dvd_add (pow_dvd_pow_of_dvd hx 3)
      ((pow_dvd_pow p (by decide : 3 ≤ 5)).trans hc5)
  have hy := hp.dvd_of_dvd_pow ((dvd_pow_self p (by decide : 3 ≠ 0)).trans h3)
  have hy2 : p^2 ∣ y := raiseDiv (a:=1) (n:=2) hp (by simpa only [pow_one]) h3
  have hx2 : p^2 ∣ x := by
    apply raiseDiv (a:=1) (n:=3) hp (by simpa only [pow_one])
    rw [show x^3 = y^2 - c^5 by rw [he, add_sub_cancel_right]]
    exact dvd_sub (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hy2 2)
      ((pow_dvd_pow p (by decide : 4 ≤ 5)).trans hc5)
  have hx6 : p^6 ∣ x^3 := by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hx2 3
  have hy3 : p^3 ∣ y := by
    apply raiseDiv (a:=2) (n:=2) hp hy2
    rw [he]
    exact dvd_add ((pow_dvd_pow p (by decide : 5 ≤ 6)).trans hx6) hc5
  refine ⟨?_, hx2, hy3⟩
  apply raiseDiv (a:=1) (n:=5) hp (by simpa only [pow_one])
  rw [show c^5 = y^2 - x^3 by rw [he, add_sub_cancel_left]]
  exact dvd_sub (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hy3 2) hx6

private lemma equation {P Q : Point} (hd : det P Q = 1)
    (hi : Integral P Q) {c x : G} (hc : Z P = -(c:ℂ)) (hx : Y P = -(x:ℂ)) :
    ∃ y : G, y^2 = x^3 + c^5 := by
  obtain ⟨f, hf⟩ := hi
  obtain ⟨y, _, _, _, _, hy⟩ := integral_values P Q hd f hf
  refine ⟨y, GaussianInt.toComplex_injective ?_⟩
  simp only [map_pow, map_add]
  have h := syzygy P
  rw [hc, hx, hy] at h
  linear_combination h

theorem restrict {P Q : Point} (hd : det P Q = 1) (hi : Integral P Q)
    {c x : G} (hc : Z P = -(c:ℂ)) (hx : Y P = -(x:ℂ))
    (p : G) (hp : Prime p) (hpc : p ∣ c) (hpx : p ∣ x) :
    p ∣ 2 ∨ ((p ∣ 3 ∨ p ∣ 5) ∧ p^2 ∣ c) := by
  obtain ⟨y, he⟩ := equation hd hi hc hx
  obtain ⟨f, hf⟩ := hi
  exact (identify hd f hf hc hx p hp hpc hpx).imp_right
    (fun h => ⟨h, (valuation hp hpc hpx he).1⟩)

open GKlein.Cub (N dy rt lf Bound Usable)

private lemma reverse {p z : G} (hp : Prime p) (hz : (N z).Prime) (hd : p ∣ z) :
    z ∣ p := by
  obtain ⟨a, rfl⟩ := hd
  rw [N, Zsqrtd.norm_mul, Int.natAbs_mul] at hz
  have h := (Nat.dvd_prime hz).mp (dvd_mul_right p.norm.natAbs a.norm.natAbs)
  have e := h.resolve_left (fun h => hp.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h))
  have hn : 0 < p.norm.natAbs := Int.natAbs_pos.mpr (mt GaussianInt.norm_eq_zero.mp hp.ne_zero)
  have ha : a.norm.natAbs = 1 :=
    Nat.eq_of_mul_eq_mul_left hn (by rw [← e, mul_one])
  have hu := Zsqrtd.norm_eq_one_iff.mp ha
  simpa only [mul_one] using mul_dvd_mul_left p (hu.dvd : a ∣ (1:G))

theorem bound {P Q : Point} (hd : det P Q = 1) (hi : Integral P Q)
    {c x : G} (hc : Z P = -(c:ℂ)) (hx : Y P = -(x:ℂ))
    (hn : 1 ≤ N c) (hC : N c ≤ 570^2) (hX : N x ≤ 63000^2)
    (hπ : dy ∣ c → dy ∣ x → dy^6 ∣ c) : Bound c x := by
  refine ⟨hn, hC, hX, ?_, ?_⟩
  · intro g hg
    obtain ⟨hgc, hg3, hdy, hrt, hlf⟩ := hg
    apply isCoprime_of_prime_dvd
    · intro h
      have hc0 : c = 0 := zero_dvd_iff.mp (h.2 ▸ hgc)
      rw [hc0] at hn
      exact (by decide : ¬ 1 ≤ N 0) hn
    intro p hp hpx hpg
    have hpc := hpg.trans hgc
    rcases restrict hd hi hc hx p hp hpc hpx with h2 | ⟨h3|h5, hsq⟩
    · have hpd := hp.dvd_of_dvd_pow (h2.trans (show (2:G) ∣ dy^2 from
        ⟨(⟨0,1⟩ : G), by decide⟩))
      have hdp := reverse hp (by decide : (N dy).Prime) hpd
      exact hdy.elim (fun h => h (hdp.trans hpg))
        (fun h => h (hπ (hdp.trans hpc) (hdp.trans hpx)))
    · exact hp.not_isUnit (hg3.isUnit_of_dvd' hpg h3)
    · have ht := hp.dvd_or_dvd (h5.trans (show (5:G) ∣ rt * lf from
        ⟨(⟨0,1⟩ : G), by decide⟩))
      rcases ht with ht|ht
      · have hrp := reverse hp (by decide : (N rt).Prime) ht
        exact hrt.elim (fun h => h (hrp.trans hpg))
          (fun h => h ((pow_dvd_pow_of_dvd hrp 2).trans hsq))
      · have hlp := reverse hp (by decide : (N lf).Prime) ht
        exact hlf.elim (fun h => h (hlp.trans hpg))
          (fun h => h ((pow_dvd_pow_of_dvd hlp 2).trans hsq))
  · intro hc3 hn9 hx3
    have hp : Prime (3 : G) := by
      letI : Fact (Nat.Prime 3) := ⟨by decide⟩
      simpa using GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)
    obtain ⟨y, he⟩ := equation hd hi hc hx
    exact hn9 (by rw [show (9:G) = 3^2 by norm_num]; exact (valuation hp hc3 hx3 he).1)

end GKlein.Support
