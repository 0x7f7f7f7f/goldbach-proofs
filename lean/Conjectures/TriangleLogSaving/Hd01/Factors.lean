import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.Bertrand

-- Base
section
/-!
Finite averages for a packing of weighted four-cycles.
The value at zero is excluded from divisor counts.
-/
open Finset
open scoped BigOperators

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

def mass (D : Finset ℕ) : ℝ := ∑ t ∈ D, (t : ℝ)⁻¹

def mults (D : Finset ℕ) (x : ZMod P) : ℝ :=
  ∑ t ∈ D, if x.val ≠ 0 ∧ t ∣ x.val then (1 : ℝ) else 0

def nu (D : Finset ℕ) (x : ZMod P) : ℝ := mults D x / mass D

def cube (f : ZMod P → ℝ) : ℝ :=
  𝔼 h : ZMod P, 𝔼 k : ZMod P,
    (𝔼 x : ZMod P, f x * f (x+h) * f (x+k) * f (x+h+k)) ^ 2

def coeff (f : ZMod P → ℝ) (i : ZMod P) : ℂ :=
  𝔼 x : ZMod P, (f x : ℂ) * ZMod.stdAddChar (-(x*i))

def kernel (Z : ℕ) (y : ZMod P) : ℝ :=
  ‖∑ j ∈ range Z, ZMod.stdAddChar ((j : ZMod P) * y)‖ ^ 2 / (Z : ℝ)

def form (H K : ZMod P → ℝ) (z x y : ZMod P) : ℝ :=
  H (3*x + (z-1)*y) * K (2*x + z*y)

def box (ρ : ZMod P → ℝ) (A : ZMod P → ZMod P → ℝ) : ℝ :=
  𝔼 x : ZMod P, 𝔼 x' : ZMod P,
    (𝔼 y : ZMod P, ρ y * A x y * A x' y) ^ 2

def count4 (F G : ZMod P → ℝ) (A : ZMod P → ZMod P → ℝ) : ℝ :=
  𝔼 x : ZMod P, 𝔼 y : ZMod P, F x * G y * A x y

end HD01
end
end

-- PrimeWindow
section
/-! Local prime supply from the theta form of the prime number theorem. -/
open Finset Filter Real
noncomputable section
namespace HD01

def smallC : ℝ := 1 / 20000

theorem smallC_pos : 0 < smallC := by norm_num [smallC]

def band (Y a b : ℕ) := (Ioc (Y^a) (Y^b)).filter Nat.Prime

theorem mem_band {Y a b p : ℕ} :
    p ∈ band Y a b ↔ p.Prime ∧ Y^a < p ∧ p ≤ Y^b := by
  simp only [band,mem_filter,mem_Ioc,and_comm]

def win (x : ℝ) : Finset ℕ := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime

theorem mem_win {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    p ∈ win x ↔ p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2*x := by
  rw [win, mem_filter, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by positivity)]
  tauto

theorem theta_diff (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.theta (2*x) - Chebyshev.theta x = ∑ p ∈ win x, log p := by
  have he : (Ioc 0 ⌊x⌋₊).filter Nat.Prime ⊆ (Ioc 0 ⌊2*x⌋₊).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_Ioc] at *
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (by linarith))⟩, hp.2⟩
  rw [Chebyshev.theta, Chebyshev.theta, ← sum_sdiff_eq_sub he]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff, win]
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hp,hq⟩, hpr⟩, hnot⟩
    exact ⟨⟨lt_of_not_ge (fun le => hnot ⟨⟨hp,le⟩, hpr⟩),hq⟩, hpr⟩
  · rintro ⟨⟨hp,hq⟩, hpr⟩
    exact ⟨⟨⟨hpr.pos,hq⟩,hpr⟩,fun h => hp.not_ge h.1.2⟩

def PrimeSupply (Y : ℕ) : Prop := ∀ x : ℝ, Y ≤ x → 2*x ≤ (Y:ℝ)^2000 →
    1 / (10000 * log Y) ≤ mass (win x)

theorem primeSupply_eventually : ∀ᶠ Y : ℕ in atTop, PrimeSupply Y := by
  have he := Chebyshev.tendsto_theta_div_atTop.eventually
    ((eventually_gt_nhds (show (4:ℝ)/5 < 1 by norm_num)).and
      (eventually_lt_nhds (show (1:ℝ) < 6/5 by norm_num)))
  obtain ⟨R,hR⟩ := he.exists_forall_of_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    eventually_ge_atTop (2:ℕ)] with Y hY h2
  intro x hx htop
  have hy : 1 < (Y:ℝ) := by exact_mod_cast h2
  have hl := Real.log_pos hy
  have hp : 0 < x := by linarith
  have hm := (lt_div_iff₀ (by positivity : 0 < 2*x)).mp
    (hR (2*x) (by change R ≤ (Y : ℝ) at hY; linarith)).1
  have hn := (div_lt_iff₀ hp).mp (hR x (hY.trans hx)).2
  have ht : 2/5*x ≤ ∑ p ∈ win x, log p := by
    rw [← theta_diff x hp.le]
    linarith
  have hu : (∑ p ∈ win x, log p) ≤ (2000*log Y * (2*x)) * mass (win x) := by
    rw [mass, mul_sum]
    apply sum_le_sum
    intro p h
    have hq := (mem_win hp.le p).mp h
    have hpp : 0 < (p:ℝ) := hp.trans hq.2.1
    calc
      log p ≤ log ((Y : ℝ)^2000) := log_le_log hpp (hq.2.2.trans htop)
      _ = 2000 * log Y := by rw [Real.log_pow]; norm_num
      _ ≤ 2000 * log Y * (2*x) * (p:ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpp]
        exact mul_le_mul_of_nonneg_left hq.2.2 (by positivity)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  linarith [ht.trans hu]

private theorem natlog_bound (Y : ℕ) (hy : 2 ≤ Y) :
    log Y ≤ 2 * (Nat.log 2 Y : ℝ) := by
  have h : (Y:ℝ) < 2 ^ (Nat.log 2 Y + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < 2 by decide) Y
  have h1 : 1 ≤ (Nat.log 2 Y : ℝ) :=
    Nat.one_le_cast.mpr (Nat.log_pos (by decide) hy)
  have h2 := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) h.le
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h2
  have : log 2 ≤ (1:ℝ) := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

theorem PrimeSupply.band_lower {Y a b : ℕ} (h : PrimeSupply Y) (hy : 2 ≤ Y)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 2000) : smallC ≤ mass (band Y a b) := by
  let m := Nat.log 2 Y
  let u (j : ℕ) : ℝ := (Y:ℝ)^a * 2^j
  have h1 : (1:ℝ) < Y := by exact_mod_cast hy
  have h2 : (1:ℝ) ≤ Y := h1.le
  have hlog : 0 < log Y := Real.log_pos h1
  have hor (i j : ℕ) (hij : i < j) : 2*u i ≤ u j := by
    calc
      2*u i = (Y:ℝ)^a * 2^(i+1) := by simp only [u, pow_succ];ring
      _ ≤ u j := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij) (by positivity)
  have hlo (j : ℕ) : (Y:ℝ)^a ≤ u j := le_mul_of_one_le_right
    (by positivity) (one_le_pow₀ (by norm_num))
  have hhi (j : ℕ) (hj : j ∈ range m) : 2*u j ≤ (Y:ℝ)^b := by
    calc
      2*u j ≤ u m := hor _ _ (mem_range.mp hj)
      _ ≤ (Y:ℝ)^a * Y := mul_le_mul_of_nonneg_left (by
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega : Y ≠ 0))) (by positivity)
      _ = (Y:ℝ)^(a+1) := (pow_succ _ _).symm
      _ ≤ (Y:ℝ)^b := pow_le_pow_right₀ h2 hab
  have hup (j : ℕ) : 0 ≤ u j := by unfold u; positivity
  have dis : (↑(range m) : Set ℕ).PairwiseDisjoint (fun j => win (u j)) := by
    intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro p hi hj
    have hpi := (mem_win (hup i) p).mp hi
    have hpj := (mem_win (hup j) p).mp hj
    rcases lt_or_gt_of_ne hij with lt|lt
    · exact hpj.2.1.not_ge (hpi.2.2.trans (hor _ _ lt))
    · exact hpi.2.1.not_ge (hpj.2.2.trans (hor _ _ lt))
  have sub : (range m).biUnion (fun j => win (u j)) ⊆ band Y a b := by
    intro p hp
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hlo',hhi'⟩ := (mem_win (hup j) p).mp hp
    exact mem_band.mpr ⟨hp, by exact_mod_cast (hlo j).trans_lt hlo',
      by exact_mod_cast hhi'.trans (hhi j hj)⟩
  calc
    smallC ≤ (m:ℝ) * (1 / (10000 * log Y)) := by
      rw [smallC, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      unfold m
      linarith [natlog_bound Y hy]
    _ = ∑ _j ∈ range m, (1 / (10000 * log Y)) := by simp
    _ ≤ ∑ j ∈ range m, mass (win (u j)) := by
      refine sum_le_sum fun j hj => h (u j) ?_ ((hhi j hj).trans (pow_le_pow_right₀ h2 hb))
      exact (le_self_pow₀ h2 (by omega : a ≠ 0)).trans (hlo j)
    _ = mass ((range m).biUnion (fun j => win (u j))) := by
      unfold mass
      rw [sum_biUnion dis]
    _ ≤ mass (band Y a b) := sum_le_sum_of_subset_of_nonneg sub (by intros;positivity)

end HD01
end
end

-- FactorMass
section
open Finset Filter Real
noncomputable section
namespace HD01


/-- Each cofactor in the second slot is a larger prime. -/
def appendPrimes (S : Finset ℕ) (T : ℕ → Finset ℕ) : Finset ℕ :=
  S.biUnion fun i => (T i).image (i * ·)

theorem mem_appendPrimes {S : Finset ℕ} {T : ℕ → Finset ℕ} {t : ℕ} :
    t ∈ appendPrimes S T ↔ ∃ i ∈ S, ∃ j ∈ T i, i * j = t := by
  simp [appendPrimes]

private theorem pair_unique {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : p.Prime) (hq : q.Prime) (ha' : a < p) (hb' : b < q)
    (he : a * p = b * q) : a = b := by
  have : p = q := by
    rcases lt_trichotomy p q with h|h|h
    · have hd : q ∣ a * p := he.symm ▸ dvd_mul_left q b
      rcases hq.dvd_mul.mp hd with hd|hd
      · exact False.elim ((ha'.trans h).not_ge (Nat.le_of_dvd ha hd))
      · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
    · exact h
    · have hd : p ∣ b * q := he ▸ dvd_mul_left p a
      rcases hp.dvd_mul.mp hd with hd|hd
      · exact False.elim ((hb'.trans h).not_ge (Nat.le_of_dvd hb hd))
      · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
  subst q
  exact Nat.eq_of_mul_eq_mul_right hp.pos he

theorem mass_appendPrimes (S : Finset ℕ) (T : ℕ → Finset ℕ)
    (hs : ∀ i ∈ S, 0 < i) (ht : ∀ i ∈ S, ∀ j ∈ T i, j.Prime ∧ i < j) :
    mass (appendPrimes S T) = ∑ i ∈ S, (i : ℝ)⁻¹ * mass (T i) := by
  have dis : (↑S : Set ℕ).PairwiseDisjoint (fun i => (T i).image (i * ·)) := by
    intro a ha b hb hab
    refine disjoint_left.mpr ?_
    intro t h1 h2
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h1
    obtain ⟨q,hq,he⟩ := mem_image.mp h2
    exact hab (pair_unique (hs a ha) (hs b hb) (ht a ha p hp).1 (ht b hb q hq).1
      (ht a ha p hp).2 (ht b hb q hq).2 he.symm)
  rw [mass, appendPrimes, sum_biUnion dis]
  refine sum_congr rfl ?_
  intro i hi
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (hs i hi) h), mass, mul_sum]
  simp only [Nat.cast_mul, mul_inv]

def addBand (S : Finset ℕ) (Y a b : ℕ) :=
  appendPrimes S (fun _ => band Y a b)

theorem mem_addBand {S : Finset ℕ} {Y a b x : ℕ} :
    x ∈ addBand S Y a b ↔ ∃ i ∈ S, ∃ j ∈ band Y a b, i * j = x :=
  mem_appendPrimes

theorem mass_addBand {S : Finset ℕ} {Y a b : ℕ}
    (h : ∀ i ∈ S, 0 < i ∧ i ≤ Y^a) :
    mass (addBand S Y a b) = mass S * mass (band Y a b) := by
  unfold addBand
  rw [mass_appendPrimes _ _ (fun i hi => (h i hi).1) (by
    intro i hi j hj
    obtain ⟨p,q,_⟩ := mem_band.mp hj
    exact ⟨p, (h i hi).2.trans_lt q⟩)]
  unfold mass
  rw [sum_mul]

theorem mass_cut {S : Finset ℕ} {c : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1/2) (hs : c ≤ mass S) (hh : ∀ t ∈ S, 2 ≤ t) :
    ∃ D : Finset ℕ, D ⊆ S ∧ c ≤ mass D ∧ mass D ≤ 1 := by
  classical
  let W := S.powerset.filter fun D => c ≤ mass D
  have hn : W.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs⟩⟩
  obtain ⟨D,hD,hmin⟩ := exists_min_image W Finset.card hn
  obtain ⟨sub,hlo⟩ := mem_filter.mp hD
  have hd := mem_powerset.mp sub
  refine ⟨D,hd,hlo,?_⟩
  have hne : D.Nonempty := by
    by_contra hm
    have hd0 := not_nonempty_iff_eq_empty.mp hm
    simp [mass,hd0] at hlo
    exact hc.not_ge hlo
  obtain ⟨t,ht⟩ := hne
  have hsmall : mass (D.erase t) < c := by
    by_contra! hx
    exact (card_erase_lt_of_mem ht).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset t D).trans hd), hx⟩))
  have hw : (t : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hh t (hd ht))
  have he : mass (D.erase t) + (t : ℝ)⁻¹ = mass D :=
    sum_erase_add D (fun x => (x:ℝ)⁻¹) ht
  linarith

end HD01
end
end

-- ThinBand
section
open Finset Filter Real
noncomputable section
namespace HD01


/-- Primes at the cutoff, thinned only to cap their reciprocal mass. -/
structure Thin (Y d : ℕ) (D : Finset ℕ) : Prop where
  shape : ∀ t ∈ D, d < 2*t ∧ t ≤ d ∧ t.Prime
  lower : 1 / (200000000 * log Y) ≤ mass D
  upper : mass D ≤ 1

variable {Y d : ℕ} {D : Finset ℕ}

theorem Thin.pos (h : Thin Y d D) (hy : 2 ≤ Y) : 0 < mass D :=
  lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos (by exact_mod_cast hy)))) h.lower

theorem Thin.large (h : Thin Y d D) (hy : 2 ≤ Y) (hl : 2*Y^125 ≤ d)
    (t : ℕ) (ht : t ∈ D) : Y^52 < t := by
  have hpow : Y^52 ≤ Y^125 :=
    Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hy) (by decide)
  have hlt := hl.trans_lt (h.shape t ht).1
  omega

theorem thin_exists (hy : 2 ≤ Y) (hl : 2*Y^125 ≤ d) (hu : d ≤ Y^126)
    (hlog : 1 ≤ log Y) (hs : PrimeSupply Y) : ∃ D, Thin Y d D := by
  let S := win ((d : ℝ)/2)
  have shape : ∀ t ∈ S, d < 2*t ∧ t ≤ d ∧ t.Prime := by
    intro t ht
    obtain ⟨hp,h1,h2⟩ := (mem_win (x := (d : ℝ)/2) (by positivity) t).mp ht
    exact ⟨by exact_mod_cast (show (d:ℝ) < 2*t by linarith),
      by exact_mod_cast (show (t:ℝ) ≤ d by linarith),hp⟩
  have hlow : Y ≤ (d:ℝ)/2 := by
    have hh : 2*Y ≤ d := (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide : 125 ≠ 0) Y)).trans hl
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast hh
  have hup : 2*((d:ℝ)/2) ≤ (Y:ℝ)^2000 := by
    have hbase : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
    have hd : (d:ℝ) ≤ (Y:ℝ)^126 := by exact_mod_cast hu
    have hh := hd.trans (pow_le_pow_right₀ hbase (by decide : 126 ≤ 2000))
    have he : 2*((d:ℝ)/2) = d := by ring
    exact he.trans_le hh
  have hh : 0 < log Y := by linarith
  have hmass : 1/(200000000 * log Y) ≤ mass S :=
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10000 * log Y)
      (by linarith)).trans (hs _ hlow hup)
  obtain ⟨D,hD,h1,h2⟩ := mass_cut (by positivity) (by
    rw [div_le_iff₀ (by positivity)];linarith) hmass (fun t ht => (shape t ht).2.2.one_lt)
  exact ⟨D,fun t ht => shape t (hD ht),h1,h2⟩

end HD01
end
end

-- Packets
section
open Finset Filter Real
noncomputable section
namespace HD01


/-- The auxiliary divisor is either 1 or a prime near the cutoff. -/
structure AuxDiv (Y t : ℕ) : Prop where
  pos : 0 < t
  hi : t ≤ Y^126
  large : ∀ r : ℕ, r.Prime → r ∣ t → Y^52 < r

theorem AuxDiv.one {Y : ℕ} (hy : 2 ≤ Y) : AuxDiv Y 1 := by
  refine ⟨Nat.zero_lt_one, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  intro r pr hr
  exact (pr.ne_one (Nat.eq_one_of_dvd_one hr)).elim

theorem Thin.aux {Y d : ℕ} {D : Finset ℕ} (ht : Thin Y d D) (hy : 2 ≤ Y)
    (hl : 2*Y^125 ≤ d) (hd : d ≤ Y^126) {t : ℕ} (h : t ∈ D) : AuxDiv Y t := by
  obtain ⟨_,hu,hp⟩ := ht.shape t h
  refine ⟨hp.pos,hu.trans hd,?_⟩
  intro r hr hrt
  rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hrt]
  exact ht.large hy hl t h

theorem AuxDiv.odd {Y t : ℕ} (h : AuxDiv Y t) (hy : 2 ≤ Y) : Odd t := by
  apply Nat.not_even_iff_odd.mp
  intro hev
  have := h.large 2 Nat.prime_two (even_iff_two_dvd.mp hev)
  exact this.not_ge (hy.trans (Nat.le_self_pow (by decide : 52 ≠ 0) _))

theorem AuxDiv.cop {Y t h : ℕ} (ht : AuxDiv Y t) (hy : 2 ≤ Y)
    (hh : 0 < h) (hs : h ≤ Y^25) : t.Coprime h := by
  by_contra hc
  obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact (ht.large p hp h1).not_ge
    ((Nat.le_of_dvd hh h2).trans (hs.trans (Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hy) (by decide))))

/-- Separation of the large prime, the medium prime, and the residual multiplier. -/
structure Packet (Y t r p h : ℕ) : Prop where
  base : AuxDiv Y t
  rp : r.Prime
  rlo : Y^400 < r
  rhi : r ≤ Y^604
  pp : p.Prime
  plo : Y^1376 < p
  hpos : 0 < h
  hhi : h ≤ Y^25

theorem powUp {x y n m : ℕ} (h : x ≤ y^n) (hy : 2 ≤ y) (hle : n ≤ m) :
    x ≤ y^m := h.trans (Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hy) hle)

theorem powBelow {x y n m : ℕ} (h : y^n < x) (hy : 2 ≤ y) (hle : m ≤ n) :
    y^m < x := (Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hy) hle).trans_lt h

namespace Packet
variable {Y t r p h t' r' p' h' : ℕ}

theorem small (u : Packet Y t r p h) (hy : 2 ≤ Y) : t * h ≤ Y^400 := by
  have hu := Nat.mul_le_mul u.base.hi u.hhi
  rw [← pow_add] at hu
  exact powUp hu hy (by decide)

theorem smaller (u : Packet Y t r p h) (hy : 2 ≤ Y) : t * r * h ≤ Y^1376 := by
  have hu := Nat.mul_le_mul (Nat.mul_le_mul u.base.hi u.rhi) u.hhi
  rw [← pow_add, ← pow_add] at hu
  exact powUp hu hy (by decide)

theorem unique (hy : 2 ≤ Y) (u : Packet Y t r p h) (v : Packet Y t' r' p' h')
    (he : (t*r*p)*h = (t'*r'*p')*h') : t*r*p = t'*r'*p' := by
  have hp : p = p' := by
    have hd : p ∣ t'*r'*h'*p' := by
      rw [mul_right_comm _ h' p', ← he]
      exact dvd_mul_of_dvd_left (dvd_mul_left p _) _
    rcases u.pp.dvd_mul.mp hd with hd|hd
    · exact ((u.plo.trans_le (Nat.le_of_dvd
        (Nat.mul_pos (Nat.mul_pos v.base.pos v.rp.pos) v.hpos) hd)).not_ge (v.smaller hy)).elim
    · exact (Nat.prime_dvd_prime_iff_eq u.pp v.pp).mp hd
  subst p'
  rw [mul_right_comm _ p h, mul_right_comm _ p h'] at he
  have he1 := Nat.eq_of_mul_eq_mul_right u.pp.pos he
  rw [mul_right_comm _ r h, mul_right_comm _ r' h'] at he1
  have hr : r = r' := by
    have hd : r ∣ t'*h'*r' := he1 ▸ dvd_mul_left r _
    rcases u.rp.dvd_mul.mp hd with hd|hd
    · exact ((u.rlo.trans_le (Nat.le_of_dvd (Nat.mul_pos v.base.pos v.hpos) hd)).not_ge
        (v.small hy)).elim
    · exact (Nat.prime_dvd_prime_iff_eq u.rp v.rp).mp hd
  subst r'
  have he2 := Nat.eq_of_mul_eq_mul_right u.rp.pos he1
  have hd1 := (u.base.cop hy v.hpos v.hhi).dvd_of_dvd_mul_right (show t ∣ t'*h' by
    rw [← he2];exact dvd_mul_right _ _)
  have hd2 := (v.base.cop hy u.hpos u.hhi).dvd_of_dvd_mul_right (show t' ∣ t*h by
    rw [he2];exact dvd_mul_right _ _)
  rw [Nat.dvd_antisymm hd1 hd2]

end Packet

theorem mults_nonneg {P : ℕ} [Fact P.Prime] (S : Finset ℕ) (x : ZMod P) :
    0 ≤ mults S x := by
  unfold mults
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem mults_mem_iff {P : ℕ} [Fact P.Prime] {S : Finset ℕ} {x : ZMod P} :
    0 < mults S x ↔ ∃ b ∈ S, x.val ≠ 0 ∧ b ∣ x.val := by
  rw [mults, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_pos, card_pos]
  exact ⟨fun ⟨a,ha⟩ => ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩,
    fun ⟨a,h1,h2⟩ => ⟨a,mem_filter.mpr ⟨h1,h2⟩⟩⟩

theorem mults_le_one {Y P : ℕ} [Fact P.Prime] (hy : 2 ≤ Y) (S : Finset ℕ)
    (x : ZMod P) (hs : ∀ b ∈ S, x.val ≠ 0 → b ∣ x.val →
      ∃ t r p h, Packet Y t r p h ∧ t*r*p = b ∧ b*h = x.val) :
    mults S x ≤ 1 := by
  rw [mults, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one]
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,h1,h2⟩ := mem_filter.mp ha
  obtain ⟨hb,h3,h4⟩ := mem_filter.mp hb
  obtain ⟨t,r,p,h,u,rfl,he⟩ := hs a ha h1 h2
  obtain ⟨t',r',p',h',v,rfl,he'⟩ := hs b hb h3 h4
  exact Packet.unique hy u v (he.trans he'.symm)

end HD01
end
end

-- Products
section
open Finset Filter Real
noncomputable section
namespace HD01


def products (Y : ℕ) (S : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  addBand (addBand S Y a (a+4)) Y b (b+4)

theorem mem_products {Y a b m : ℕ} {S : Finset ℕ} :
    m ∈ products Y S a b ↔ ∃ t ∈ S, ∃ r ∈ band Y a (a+4),
      ∃ p ∈ band Y b (b+4), t*r*p = m := by
  rw [products, mem_addBand]
  constructor
  · rintro ⟨x,hx,p,hp,rfl⟩
    obtain ⟨t,ht,r,hr,rfl⟩ := mem_addBand.mp hx
    exact ⟨t,ht,r,hr,p,hp,rfl⟩
  · rintro ⟨t,ht,r,hr,p,hp,rfl⟩
    exact ⟨t*r,mem_addBand.mpr ⟨t,ht,r,hr,rfl⟩,p,hp,rfl⟩

structure RangeData (Y : ℕ) (S : Finset ℕ) (a b : ℕ) : Prop where
  hy : 2 ≤ Y
  rmin : 400 ≤ a
  rmax : a+4 ≤ 604
  pmin : 1376 ≤ b
  pmax : b+4 ≤ 1460
  aux : ∀ t ∈ S, AuxDiv Y t
  lo : ∀ t ∈ S, Y^1976 ≤ t * Y^a * Y^b
  hi : ∀ t ∈ S, t * Y^(a+4) * Y^(b+4) ≤ Y^1990

namespace RangeData
variable {Y a b d : ℕ} {S : Finset ℕ}

theorem dense (hy : 2 ≤ Y) (_ha : 520 ≤ a) (_ha' : a ≤ 600)
    (hb : 1376 ≤ b) (hb' : b ≤ 1456) (he : a+b = 1976) :
    RangeData Y {1} a b := by
  refine ⟨hy,by omega,by omega,hb,by omega,?_,?_,?_⟩
  · intro t ht
    rw [mem_singleton.mp ht]
    exact AuxDiv.one hy
  · intro t ht
    rw [mem_singleton.mp ht,one_mul,← pow_add,he]
  · intro t ht
    rw [mem_singleton.mp ht,one_mul,← pow_add]
    gcongr
    omega

theorem sparse (hy : 2 ≤ Y) (hl : 2*Y^125 ≤ d) (hu : d ≤ Y^126)
    (ht : Thin Y d S) (ha : 400 ≤ a) (ha' : a ≤ 480)
    (hb : 1376 ≤ b) (_hb' : b ≤ 1456) (he : a+b = 1856) :
    RangeData Y S a b := by
  refine ⟨hy,ha,by omega,hb,by omega,fun _ h => ht.aux hy hl hu h,?_,?_⟩
  · intro t h
    have hp : Y^125 ≤ t := (Nat.le_of_mul_le_mul_left (hl.trans (ht.shape t h).1.le) (by decide))
    calc
      Y^1976 ≤ Y^(125+a+b) := by gcongr; omega
      _ = Y^125 * Y^a * Y^b := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
  · intro t h
    have hp := (ht.shape t h).2.1.trans hu
    calc
      _ ≤ Y^126 * Y^(a+4) * Y^(b+4) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
      _ = Y^1990 := by rw [← pow_add, ← pow_add, show 126+(a+4)+(b+4) = 1990 by omega]

variable (u : RangeData Y S a b)
include u

theorem bounds {t r p : ℕ} (ht : t ∈ S)
    (hr : r ∈ band Y a (a+4)) (hp : p ∈ band Y b (b+4)) :
    Y^1976 < t*r*p ∧ t*r*p ≤ Y^1990 := by
  obtain ⟨pr,lr,ur⟩ := mem_band.mp hr
  obtain ⟨pp,lp,up⟩ := mem_band.mp hp
  have ht' := (u.aux t ht).pos
  constructor
  · refine (u.lo t ht).trans_lt ?_
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t lr.le))
      ((Nat.mul_lt_mul_left (Nat.mul_pos ht' pr.pos)).mpr lp)
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_left t ur) up).trans (u.hi t ht)

theorem packet {t r p h : ℕ} (ht : t ∈ S)
    (hr : r ∈ band Y a (a+4)) (hp : p ∈ band Y b (b+4))
    (hh : 0 < h) (hu : t*r*p*h ≤ Y^2001) :
    Packet Y t r p h := by
  obtain ⟨pr,lr,ur⟩ := mem_band.mp hr
  obtain ⟨pp,lp,up⟩ := mem_band.mp hp
  have hy := Nat.zero_lt_two.trans_le u.hy
  have hl := (u.bounds ht hr hp).1
  refine ⟨u.aux t ht,pr,powBelow lr u.hy u.rmin,
    powUp ur u.hy u.rmax,pp,
    powBelow lp u.hy u.pmin,hh,?_⟩
  have hpow (m : ℕ) : 0 < Y^m := Nat.pow_pos hy
  apply Nat.le_of_mul_le_mul_left _ (hpow 1976)
  rw [← pow_add, show 1976+25 = 2001 by rfl]
  exact (Nat.mul_le_mul_right h hl.le).trans hu

theorem odd_size {m : ℕ} (hm : m ∈ products Y S a b) :
    Odd m ∧ Y^1976 < m ∧ m ≤ Y^1990 := by
  obtain ⟨t,ht,r,hr,p,hp,rfl⟩ := mem_products.mp hm
  have hr2 : 2 < r := (u.hy.trans (Nat.le_self_pow (by have := u.rmin;omega) _)).trans_lt
    (mem_band.mp hr).2.1
  have hp2 : 2 < p := (u.hy.trans (Nat.le_self_pow (by have := u.pmin;omega) _)).trans_lt
    (mem_band.mp hp).2.1
  exact ⟨(((u.aux t ht).odd u.hy).mul ((mem_band.mp hr).1.odd_of_ne_two hr2.ne')).mul
    ((mem_band.mp hp).1.odd_of_ne_two hp2.ne'),u.bounds ht hr hp⟩

theorem mass_lower (hs : PrimeSupply Y) :
    mass S * smallC * smallC ≤ mass (products Y S a b) := by
  have hy := Nat.zero_lt_two.trans_le u.hy
  have h1 : ∀ i ∈ S, 0 < i ∧ i ≤ Y^a := by
    intro i hi
    exact ⟨(u.aux i hi).pos,(u.aux i hi).hi.trans
      (Nat.pow_le_pow_right hy ((by decide : 126 ≤ 400).trans u.rmin))⟩
  have h2 : ∀ i ∈ addBand S Y a (a+4), 0 < i ∧ i ≤ Y^b := by
    intro i hi
    obtain ⟨t,ht,r,hr,rfl⟩ := mem_addBand.mp hi
    refine ⟨Nat.mul_pos (u.aux t ht).pos (mem_band.mp hr).1.pos,?_⟩
    have hb := Nat.mul_le_mul (u.aux t ht).hi (mem_band.mp hr).2.2
    rw [← pow_add] at hb
    exact hb.trans (Nat.pow_le_pow_right hy (by have := u.rmax; have := u.pmin;omega))
  rw [products, mass_addBand h2, mass_addBand h1]
  have h3 : 0 ≤ mass S := sum_nonneg (by intros;positivity)
  have h4 := smallC_pos
  have ha := u.rmin
  have hb := u.pmin
  have ha' := u.rmax
  have hb' := u.pmax
  have h5 := hs.band_lower u.hy (by omega : 1 ≤ a) (by omega : a < a+4) (by omega)
  have h6 := hs.band_lower u.hy (by omega : 1 ≤ b) (by omega : b < b+4) (by omega)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h5 h3) h6 h4.le
    (mul_nonneg h3 (h4.le.trans h5))

theorem le_one {P : ℕ} [Fact P.Prime] (hp : P ≤ Y^2001) (x : ZMod P) :
    mults (products Y S a b) x ≤ 1 := by
  apply mults_le_one u.hy
  intro m hm hz hdiv
  obtain ⟨t,ht,r,hr,p,hpr,rfl⟩ := mem_products.mp hm
  obtain ⟨h,he⟩ := hdiv
  have hh : 0 < h := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at he
    exact hz he)
  exact ⟨t,r,p,h,u.packet ht hr hpr hh (he.symm ▸ (x.val_lt.le.trans hp)),rfl,he.symm⟩

end RangeData

end HD01
end
end

-- Scale
section
open Finset Filter Real
noncomputable section
namespace HD01


/-- For fixed Z all the size conditions below hold on a tail of the integers. -/
structure Scale (Y Z d P : ℕ) : Prop where
  big : 10000 * Z^3 ≤ Y
  z : 4 ≤ Z
  err : 2 * 10^30 * Z^9 * 200000000^8 ≤ Y
  logs : 2002 + 75*(Z:ℝ) ≤ log Y
  supply : PrimeSupply Y
  dlow : 2*Y^125 ≤ d
  dup : d ≤ Y^126
  dval : d^16 ≥ Z * Y^2000
  plow : 100 * Y^2000 < P
  pup : P ≤ 200 * Y^2000

namespace Scale
variable {Y Z d P : ℕ}

theorem eventually (Z k : ℕ) (hz : 4 ≤ Z) (hkz : Z ≤ k) :
    ∀ᶠ Y : ℕ in atTop, ∃ P : ℕ, P.Prime ∧ Scale Y Z (k*Y^125) P := by
  have hk : 2 ≤ k := (by decide : 2 ≤ 4).trans (hz.trans hkz)
  have hlim : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [primeSupply_eventually, eventually_ge_atTop k,
    eventually_ge_atTop (10000 * Z^3), eventually_ge_atTop (2*10^30*Z^9*200000000^8),
    hlim.eventually (eventually_ge_atTop (2002 + 75*(Z:ℝ)))] with Y hs hy hb he hlg
  have h : 0 < Y := Nat.zero_lt_two.trans_le (hk.trans hy)
  have powpos (m : ℕ) : 0 < Y^m := Nat.pow_pos h
  obtain ⟨P,hP,hlo,hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (100 * Y^2000)
      (Nat.mul_pos (by decide) (powpos 2000)).ne'
  refine ⟨P,hP,hb,hz,he,hlg,hs,Nat.mul_le_mul_right _ hk,?_,?_,hlo,?_⟩
  · refine (Nat.mul_le_mul_right _ hy).trans ?_
    rw [mul_comm, ← pow_succ]
  · have hk16 : Z ≤ k^16 := hkz.trans (Nat.le_self_pow (by decide : 16 ≠ 0) k)
    have hmul := Nat.mul_le_mul_right (Y^2000) hk16
    rw [mul_pow,← pow_mul,show (125:ℕ)*16=2000 by decide]
    exact hmul
  · rw [← mul_assoc] at hhi
    exact hhi

variable (s : Scale Y Z d P)
include s

theorem zpos : 0 < Z := (by decide : 0 < 4).trans_le s.z
theorem zone : 1 ≤ Z := s.zpos
theorem scaleZ : 10000*Z ≤ Y :=
  (Nat.mul_le_mul_left 10000 (Nat.le_self_pow (by decide : 3 ≠ 0) Z)).trans s.big
theorem ybig : 200 ≤ Y := by
  have := s.scaleZ
  have := s.z
  omega
theorem hy : 2 ≤ Y := le_trans (by decide) s.ybig
theorem ypos : 0 < Y := Nat.zero_lt_two.trans_le s.hy
theorem ypow (m : ℕ) : 0 < Y^m := Nat.pow_pos s.ypos
theorem dpos : 0 < d := (Nat.mul_pos Nat.zero_lt_two (s.ypow 125)).trans_le s.dlow
theorem hlog : 1 ≤ log Y := by linarith [s.logs,Nat.cast_nonneg (α := ℝ) Z]
theorem plarge : P ≤ Y^2001 := by
  refine s.pup.trans ((Nat.mul_le_mul_right _ s.ybig).trans ?_)
  rw [mul_comm, ← pow_succ]
theorem pupper : P ≤ Y^2010 :=
  powUp s.plarge s.hy (by decide)
theorem dset : ∃ D, Thin Y d D :=
  thin_exists s.hy s.dlow s.dup s.hlog s.supply

theorem mod_lt (x : ℕ) (hx : x ≤ 100*Y^2000) : x < P := hx.trans_lt s.plow

theorem rangeSize {a m : ℕ} (ha : a ≤ Z) (hm : m ≤ Y^1990) :
    16*a*m ≤ Y^2000 := by
  have h1 : 16*a ≤ Y := (Nat.mul_le_mul (by decide) ha).trans s.scaleZ
  have h2 := Nat.mul_le_mul h1 hm
  rw [mul_comm Y, ← pow_succ] at h2
  exact powUp h2 s.hy (by decide)

end Scale

end HD01
end
end
