import Conjectures.TriangleLogSaving.Hd01.ThinMass
import Mathlib.Algebra.BigOperators.Intervals

-- DCMass
section
open Finset Filter Real

noncomputable section

namespace HD01.DC

theorem mass_nn (D : Finset ℕ) : 0 ≤ mass D :=
  sum_nonneg fun _ _ => by positivity

private theorem reciprocal {D : Finset ℕ} {r c : ℕ} (hr : 0 < r)
    (h : ∀ p ∈ D, r ≤ c*p) :
    mass D * (r:ℝ) ≤ (D.card:ℝ)*c := by
  rw [mass, sum_mul, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  have h0 := h p hp
  have h1 : 0 < p := by by_contra! ht; rw [Nat.eq_zero_of_le_zero ht,mul_zero] at h0; omega
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr h1),mul_comm]
  exact_mod_cast h0

theorem thin_mass :
    ∀ᶠ Y : ℕ in atTop, ∀ d : ℕ, ∀ D : Finset ℕ, 2*Y^125 ≤ d →
      Thin Y d D → mass D * log Y ≤ 8 := by
  filter_upwards [thin_card,eventually_ge_atTop (2:ℕ)] with Y hc hy
  intro d D hd hD
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hlog : 0 < log Y := log_pos (by exact_mod_cast hy)
  have h1 := (le_div_iff₀ hlog).mp (hc d D hd hD)
  have h2 := reciprocal hd0 (D := D) (c := 2) (fun p hp => (hD.shape p hp).1.le)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hd0 : 0 < (d:ℝ))
  push_cast at h2
  linarith [mul_le_mul_of_nonneg_right h2 hlog.le]

def band_primes (R : ℕ) : Finset ℕ := (Icc R (4*R)).filter Nat.Prime

theorem band_mass :
    ∀ᶠ R : ℕ in atTop, mass (band_primes R) * log R ≤ 16 := by
  filter_upwards [card_control,eventually_ge_atTop (2:ℕ)] with R hc hr
  have hd (p : ℕ) (hp : p ∈ band_primes R) : p.Prime ∧ R ≤ p ∧ p ≤ 4*R :=
    ⟨(mem_filter.mp hp).2, mem_Icc.mp (mem_filter.mp hp).1⟩
  have hlog : 0 < log R := log_pos (by exact_mod_cast hr)
  have hr0 : 0 < R := by omega
  have h1 := (le_div_iff₀ hlog).mp (hc (4*R) (by omega) _ hd)
  have h2 := reciprocal hr0 (D := band_primes R) (c := 1) (fun p hp => by
    simpa only [one_mul] using (hd p hp).2.1)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hr0 : 0 < (R:ℝ))
  push_cast at h1 h2
  linarith [mul_le_mul_of_nonneg_right h2 hlog.le]

theorem band_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, mass (band_primes R) ≤ c := by
  filter_upwards [band_mass,eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (16/c))] with R hu hr hl
  have hlog : 0 < log R := log_pos (by exact_mod_cast hr)
  change 16/c ≤ log R at hl
  apply le_of_mul_le_mul_right _ hlog
  exact hu.trans (by rw [mul_comm]; exact (div_le_iff₀ hc).mp hl)

end HD01.DC
end
end

-- DCMultiples
section
open Finset

noncomputable section

namespace HD01.DC

theorem card_union_bound {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((A ∪ B).card:ℝ) ≤ (A.card:ℝ)+B.card := by
  exact_mod_cast card_union_le A B

theorem card_cover {α : Type*} [DecidableEq α] {I : Finset ℕ} {A : ℕ → Finset α}
    {f : ℕ → ℝ} (h : ∀ i ∈ I, ((A i).card:ℝ) ≤ f i) :
    ((I.biUnion A).card:ℝ) ≤ ∑ i ∈ I, f i := by
  refine le_trans ?_ (sum_le_sum h)
  exact_mod_cast (card_biUnion_le (s := I) (t := A))

def multiples (X t : ℕ) : Finset ℕ :=
  (Icc 1 (X/t)).image fun j => t*j

theorem mem_multiples {X t x : ℕ} (ht : 0 < t) (hx : 0 < x) (hu : x ≤ X)
    (hd : t ∣ x) : x ∈ multiples X t := by
  obtain ⟨j,rfl⟩ := hd
  have hj : 0 < j := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hx
    omega
  exact mem_image.mpr ⟨j,mem_Icc.mpr
    ⟨hj,(Nat.le_div_iff_mul_le ht).mpr (by rwa [Nat.mul_comm])⟩,rfl⟩

theorem multiples_card (X : ℕ) {t : ℕ} (ht : 0 < t) :
    ((multiples X t).card:ℝ) ≤ (X:ℝ)*(t:ℝ)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr ht)]
  have h : (multiples X t).card ≤ X/t := by
    simpa only [multiples,Nat.card_Icc,Nat.add_sub_cancel] using
      (card_image_le (s := Icc 1 (X/t)) (f := fun j => t*j))
  exact_mod_cast (Nat.le_div_iff_mul_le ht).mp h

def cluster (X : ℕ) (D : Finset ℕ) (g : ℕ) : Finset ℕ :=
  D.biUnion fun t => multiples X (g*t)

theorem mem_cluster {X t g x : ℕ} {D : Finset ℕ} (ht : t ∈ D) (hpt : t.Prime)
    (hx : 0 < x) (hu : x ≤ X) (htx : t ∣ x)
    (hg : 0 < g) (hgx : g ∣ x) (hne : ¬t ∣ g) : x ∈ cluster X D g := by
  have hcp := (hpt.coprime_iff_not_dvd.mpr hne).symm
  exact mem_biUnion.mpr ⟨t,ht,mem_multiples (Nat.mul_pos hg hpt.pos) hx hu
    (hcp.mul_dvd_of_dvd_of_dvd hgx htx)⟩

theorem cluster_card (X : ℕ) {D : Finset ℕ} (hD : ∀ t ∈ D, t.Prime)
    {g : ℕ} (hg : 0 < g) :
    ((cluster X D g).card:ℝ) ≤ (X:ℝ)*mass D*(g:ℝ)⁻¹ := by
  unfold cluster mass
  rw [mul_sum,sum_mul]
  refine card_cover fun t ht => ?_
  refine (multiples_card X (Nat.mul_pos hg (hD t ht).pos)).trans_eq ?_
  rw [Nat.cast_mul,mul_inv_rev,mul_assoc]

private theorem square_recip {i : ℕ} (hi : 0 < i) :
    (((i+1:ℕ):ℝ)⁻¹)^2 ≤ -(((i+1:ℕ):ℝ)⁻¹) - (-((i:ℝ)⁻¹)) := by
  have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  push_cast
  field_simp
  linarith

theorem square_tail {H : ℕ} (hH : 1 ≤ H) (X : ℕ) :
    (∑ i ∈ Ico H X, (((i+1:ℕ):ℝ)⁻¹)^2) ≤ (H:ℝ)⁻¹ := by
  rcases le_total H X with h|h
  · calc
      _ ≤ ∑ i ∈ Ico H X, (-(((i+1:ℕ):ℝ)⁻¹) - (-((i:ℝ)⁻¹))) :=
        sum_le_sum fun i hi => square_recip (hH.trans (mem_Ico.mp hi).1)
      _ = -((X:ℝ)⁻¹) - (-((H:ℝ)⁻¹)) := sum_Ico_sub (fun i => -((i:ℝ)⁻¹)) h
      _ ≤ _ := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) X)]
  · rw [Ico_eq_empty_of_le h,sum_empty]
    positivity

end HD01.DC
end
end

-- DCBad
section
open Finset

noncomputable section

namespace HD01.DC

def same (X : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  D.biUnion fun t => multiples X t ×ˢ multiples X t

def high (X H : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Ico H X).biUnion fun i => cluster X D (i+1) ×ˢ cluster X D (i+1)

def forbidden (X R : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (band_primes R).biUnion fun p =>
    (cluster X D p ×ˢ cluster X D 1) ∪ (cluster X D 1 ×ˢ cluster X D p)

def bad (X H R : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (same X D ∪ high X H D) ∪ forbidden X R D

private theorem together {X u v : ℕ} {D : Finset ℕ}
    (hu : 0 < u) (hu' : u ≤ X) (hv : 0 < v) (hv' : v ≤ X)
    (hn : (u,v) ∉ same X D) {t : ℕ} (ht : t ∈ D) (hp : t.Prime) :
    ¬ t ∣ Nat.gcd u v := by
  intro h
  have h1 := h.trans (Nat.gcd_dvd_left u v)
  have h2 := h.trans (Nat.gcd_dvd_right u v)
  apply hn
  exact mem_biUnion.mpr ⟨t,ht,mem_product.mpr
    ⟨mem_multiples hp.pos hu hu' h1,mem_multiples hp.pos hv hv' h2⟩⟩

theorem outside_bad {X H R u v : ℕ} {D : Finset ℕ}
    (hD : ∀ t ∈ D, t.Prime ∧ 4*R < t)
    (hu : 0 < u) (hu' : u ≤ X) (hv : 0 < v) (hv' : v ≤ X)
    (huD : ∃ t ∈ D, t ∣ u) (hvD : ∃ s ∈ D, s ∣ v)
    (hn : (u,v) ∉ bad X H R D) :
    Nat.gcd u v ≤ H ∧ ∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬p ∣ u ∧ ¬p ∣ v := by
  obtain ⟨t,ht,htu⟩ := huD
  obtain ⟨s,hs,hsv⟩ := hvD
  obtain ⟨pt,lt⟩ := hD t ht
  obtain ⟨ps,ls⟩ := hD s hs
  simp only [bad,mem_union,not_or] at hn
  constructor
  · by_contra! h
    have hg : 0 < Nat.gcd u v := lt_of_le_of_lt (Nat.zero_le H) h
    have hl := Nat.gcd_dvd_left u v
    have hr := Nat.gcd_dvd_right u v
    have hx := (Nat.le_of_dvd hu hl).trans hu'
    have ht' := together hu hu' hv hv' hn.1.1 ht pt
    have hs' := together hu hu' hv hv' hn.1.1 hs ps
    have mu := mem_cluster ht pt hu hu' htu hg hl ht'
    have mv := mem_cluster hs ps hv hv' hsv hg hr hs'
    let i := Nat.gcd u v - 1
    apply hn.1.2
    refine mem_biUnion.mpr ⟨i, mem_Ico.mpr (by unfold i; omega), ?_⟩
    rw [show i+1 = Nat.gcd u v by unfold i; omega]
    exact mem_product.mpr ⟨mu,mv⟩
  · intro p hp hpR hR
    have hpb : p ∈ band_primes R := mem_filter.mpr ⟨mem_Icc.mpr ⟨hpR,hR⟩,hp⟩
    have mu := mem_cluster ht pt hu hu' htu one_pos (one_dvd _) pt.not_dvd_one
    have mv := mem_cluster hs ps hv hv' hsv one_pos (one_dvd _) ps.not_dvd_one
    constructor
    · intro h
      have h' := mem_cluster ht pt hu hu' htu hp.pos h
        (Nat.not_dvd_of_pos_of_lt hp.pos (hR.trans_lt lt))
      exact hn.2 (mem_biUnion.mpr ⟨p,hpb,mem_union.mpr (Or.inl (mem_product.mpr ⟨h',mv⟩))⟩)
    · intro h
      have h' := mem_cluster hs ps hv hv' hsv hp.pos h
        (Nat.not_dvd_of_pos_of_lt hp.pos (hR.trans_lt ls))
      exact hn.2 (mem_biUnion.mpr ⟨p,hpb,mem_union.mpr (Or.inr (mem_product.mpr ⟨mu,h'⟩))⟩)

end HD01.DC
end
end

-- DCLoss
section
open Finset

namespace HD01.DC

private theorem same_card {Y d : ℕ} {D : Finset ℕ}
    (hy : 2 ≤ Y) (hd : 2*Y^125 ≤ d) (hD : Thin Y d D) (X : ℕ) :
    ((same X D).card:ℝ) ≤ (X:ℝ)^2 * ((Y:ℝ)^52)⁻¹ := by
  calc
    _ ≤ ∑ t ∈ D, (X:ℝ)^2*((Y:ℝ)^52)⁻¹*(t:ℝ)⁻¹ := by
      unfold same
      refine card_cover fun t ht => ?_
      rw [card_product,Nat.cast_mul]
      have hpr := (hD.shape t ht).2.2
      have h1 := multiples_card X hpr.pos
      have h2 : (t:ℝ)⁻¹ ≤ ((Y:ℝ)^52)⁻¹ := by
        rw [← one_div, ← one_div ((Y:ℝ)^52)]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hD.large hy hd t ht).le)
      calc
        _ ≤ (X:ℝ)*(t:ℝ)⁻¹*((X:ℝ)*(t:ℝ)⁻¹) :=
          mul_le_mul h1 h1 (by positivity) (by positivity)
        _ ≤ (X:ℝ)*((Y:ℝ)^52)⁻¹*((X:ℝ)*(t:ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
        _ = _ := by ring
    _ = (X:ℝ)^2 * ((Y:ℝ)^52)⁻¹ * mass D := by rw [mass,mul_sum]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hD.upper

private theorem high_card {H : ℕ} {D : Finset ℕ}
    (hH : 1 ≤ H) (hD : ∀ t ∈ D, t.Prime) (X : ℕ) :
    ((high X H D).card:ℝ) ≤ ((X:ℝ)*mass D)^2 * (H:ℝ)⁻¹ := by
  calc
    _ ≤ ∑ i ∈ Ico H X, ((X:ℝ)*mass D)^2 * (((i+1:ℕ):ℝ)⁻¹)^2 := by
      unfold high
      refine card_cover fun i _ => ?_
      rw [card_product,Nat.cast_mul,← sq, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (cluster_card X hD (Nat.succ_pos i)) 2
    _ = ((X:ℝ)*mass D)^2 * ∑ i ∈ Ico H X, (((i+1:ℕ):ℝ)⁻¹)^2 := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (square_tail hH X) (sq_nonneg _)

private theorem forbidden_card {D : Finset ℕ} (hD : ∀ t ∈ D, t.Prime) (X R : ℕ) :
    ((forbidden X R D).card:ℝ) ≤ 2*((X:ℝ)*mass D)^2 * mass (band_primes R) := by
  unfold forbidden
  rw [show mass (band_primes R) = ∑ p ∈ band_primes R, (p:ℝ)⁻¹ from rfl,mul_sum]
  refine card_cover fun p hp => ?_
  have hpr := (mem_filter.mp hp).2
  have hm := mass_nn D
  have hp1 := cluster_card X hD hpr.pos
  have hp2 : ((cluster X D 1).card:ℝ) ≤ (X:ℝ)*mass D := by
    simpa using cluster_card X hD (show 0 < 1 by decide)
  refine (card_union_bound _ _).trans ?_
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  exact (add_le_add
    (mul_le_mul hp1 hp2 (by positivity) (by positivity))
    (mul_le_mul hp2 hp1 (by positivity) (by positivity))).trans_eq (by ring)

theorem bad_card {Y d H : ℕ} {D : Finset ℕ} (hy : 2 ≤ Y) (hd : 2*Y^125 ≤ d)
    (hD : Thin Y d D) (hH : 1 ≤ H) (X R : ℕ) :
    ((bad X H R D).card:ℝ) ≤ (X:ℝ)^2 * ((Y:ℝ)^52)⁻¹ +
      ((X:ℝ)*mass D)^2 * (H:ℝ)⁻¹ + 2*((X:ℝ)*mass D)^2 * mass (band_primes R) := by
  have hp : ∀ t ∈ D, t.Prime := fun t ht => (hD.shape t ht).2.2
  exact (card_union_bound _ _).trans (add_le_add
    ((card_union_bound _ _).trans (add_le_add (same_card hy hd hD X) (high_card hH hp X)))
    (forbidden_card hp X R))

end HD01.DC
end

-- DCBound
section
open Finset Filter Real

namespace HD01.DC

theorem inv_eventually (c : ℝ) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, (Y:ℝ)⁻¹ ≤ c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/c)),
    eventually_ge_atTop (2:ℕ)] with Y h hy
  change 1/c ≤ (Y:ℝ) at h
  rw [← one_div,div_le_iff₀ (by positivity)]
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp h

private theorem log_ratio {Y : ℕ} (hy : 2 ≤ Y) :
    (log Y)^2 * ((Y:ℝ)^52)⁻¹ ≤ (Y:ℝ)⁻¹ := by
  have hh : 1 ≤ (Y:ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hy' : 0 < (Y:ℝ) := by positivity
  have hl : log Y ≤ (Y:ℝ) := by linarith [log_le_sub_one_of_pos hy']
  have h2 := pow_le_pow_left₀ (log_nonneg hh) hl 2
  rw [← div_eq_mul_inv, ← one_div (Y:ℝ),div_le_div_iff₀ (by positivity) hy',one_mul]
  calc
    _ ≤ (Y:ℝ)^2*Y := mul_le_mul_of_nonneg_right h2 hy'.le
    _ = (Y:ℝ)^3 := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hh (by decide)

private theorem error_control {A h k l w : ℝ} (ha : 0 < A)
    (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hu : h ≤ A/4096) (ku : k ≤ A/4096) (lu : l ≤ A/4096) (wu : w^2 ≤ 64) :
    4*l + 4*w^2*h + 8*w^2*k ≤ A/2 := by
  linarith [mul_le_mul_of_nonneg_right wu hh,mul_le_mul_of_nonneg_right wu hk]

theorem total_bound {A : ℝ} {Y d H R : ℕ} {D : Finset ℕ}
    (ha : 0 < A) (hH : 1 ≤ H) (hy : 2 ≤ Y)
    (hu : (H:ℝ)⁻¹ ≤ A/4096) (ku : mass (band_primes R) ≤ A/4096)
    (yu : (Y:ℝ)⁻¹ ≤ A/4096)
    (hd : 2*Y^125 ≤ d) (hD : Thin Y d D) (hm : mass D * log Y ≤ 8) :
    ((bad (2*Y^2000) H R D).card:ℝ)*(log Y)^2 ≤ (A/2)*(Y:ℝ)^4000 := by
  have hw : (mass D * log Y)^2 ≤ 64 := by
    have hlog : 0 ≤ log Y := log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
    have h := pow_le_pow_left₀ (mul_nonneg (mass_nn D) hlog) hm 2
    norm_num at h
    exact h
  have ht := error_control ha (by positivity) (mass_nn _) hu ku ((log_ratio hy).trans yu) hw
  refine (mul_le_mul_of_nonneg_right (bad_card hy hd hD hH (2*Y^2000) R)
    (sq_nonneg (log Y))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (Y:ℝ)^4000))
  apply le_of_eq
  push_cast
  ring

end HD01.DC
end

-- DC
section
open Finset Filter Real

namespace HD01.DC

theorem clean (A : ℝ) (ha : 0 < A) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ Y : ℕ in atTop,
      ∀ (d : ℕ) (D : Finset ℕ) (S : Finset (ℕ × ℕ)),
      2*Y^125 ≤ d → Thin Y d D →
      (∀ x ∈ S, 0 < x.1 ∧ x.1 ≤ 2*Y^2000 ∧ 0 < x.2 ∧ x.2 ≤ 2*Y^2000 ∧
        (∃ t ∈ D, t ∣ x.1) ∧ (∃ s ∈ D, s ∣ x.2)) →
      A*(Y:ℝ)^4000 ≤ (S.card:ℝ)*(log Y)^2 →
      ∃ T : Finset (ℕ × ℕ), T ⊆ S ∧
        (A/2)*(Y:ℝ)^4000 ≤ (T.card:ℝ)*(log Y)^2 ∧
        ∀ x ∈ T, Nat.gcd x.1 x.2 ≤ H ∧
          ∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬p ∣ x.1 ∧ ¬p ∣ x.2 := by
  have hc : 0 < A/4096 := by positivity
  obtain ⟨H,hH,hu⟩ := ((eventually_ge_atTop (1:ℕ)).and (inv_eventually _ hc)).exists
  refine ⟨H,hH,?_⟩
  filter_upwards [band_small _ hc] with R hr
  filter_upwards [inv_eventually _ hc, thin_mass, eventually_ge_atTop (2:ℕ),
    eventually_gt_atTop (4*R)] with Y hy' hw hy hR
  intro d D S hd hD hs hl
  let F := bad (2*Y^2000) H R D
  refine ⟨S \ F,sdiff_subset,?_,?_⟩
  · have hbad : (F.card:ℝ)*(log Y)^2 ≤ (A/2)*(Y:ℝ)^4000 :=
      total_bound ha hH hy hu hr hy' hd hD (hw d D hd hD)
    have hsub : S ⊆ (S \ F) ∪ F := by
      intro x hx
      by_cases h : x ∈ F
      · exact mem_union.mpr (Or.inr h)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,h⟩))
    have hle := (Nat.cast_le.mpr (card_le_card hsub)).trans (card_union_bound _ _)
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (log Y))
    linarith only [hbad,hmul,hl]
  · intro x hx
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    obtain ⟨u1,u2,v1,v2,ut,vs⟩ := hs x hx'
    have hpr : ∀ t ∈ D, t.Prime ∧ 4*R < t := fun t ht =>
      ⟨(hD.shape t ht).2.2,hR.trans_le (thin_size hy hd hD t ht)⟩
    exact outside_bad hpr u1 u2 v1 v2 ut vs hn

end HD01.DC
end
