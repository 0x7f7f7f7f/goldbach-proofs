import Mathlib
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Uniform
import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.Partition
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassCheck
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassTail
import Conjectures.TwinPrimes.LiLiuRampFloor.Price170

/-!
Analytic proof of `TwinPrimes.LiLiuRampFloor` for `X ≥ 5046272`.
Uses `Y = 3 * X` so `[X, 2 * X] = [Y / 3, 2 * Y / 3]` reuses the merged
compact explicit-formula spectrum `CentralRamp.Cascade.Spectra Y` with
modulus `m = 2` and character twist `χ(-1)` for the `p + 2` congruence.
-/

open Finset ArithmeticFunction
open CentralRamp CentralRamp.Explicit CentralRamp.Hybrid CentralRamp.Edge
open CentralRamp.ZeroBridge CentralRamp.Spectrum CentralRamp.Cascade
open GoldbachR581 GoldbachR581.Triangular

namespace TwinRamp.Large
noncomputable section

def twinWindow (X : Nat) : Finset Nat := (Ico X (2 * X)).filter Nat.Prime

def twinTarget (X : Nat) : ℝ :=
  ∑ p ∈ twinWindow X, Real.log p * short X (p + 2)

def twinOpenClosed (X : Nat) : ℝ :=
  ∑ p ∈ (Ioc X (2 * X)).filter Nat.Prime, Real.log p * short X (p + 2)

def twinSmooth (X : Nat) (δ : ℝ) : ℝ :=
  ∑ p ∈ support (3 * X), (Real.log p * thirds (3 * X) δ (Real.log p)) * short X (p + 2)

def twinTwist (X : Nat) (δ : ℝ) (q : Nat) (χ : chars q) : ℂ :=
  χ (-1 : ZMod q) * primeTwist (3 * X) δ q χ

private theorem norm_short_X_add_two {X : Nat} (hX : 128 ≤ X) (hXp : X.Prime) :
    |short X (X + 2)| ≤ (root X + Real.log X / 3) / 2 := by
  have hXodd : Odd X := hXp.odd_of_ne_two (by omega)
  let S := (X + 2).divisors.filter (fun d => d ^ 3 ≤ X)
  have hsub : S ⊆ Icc 1 ⌊root X⌋₊ := by
    intro d hd
    obtain ⟨hdv, hdc⟩ := mem_filter.mp hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdv).1 (by omega)
    exact mem_Icc.mpr ⟨hd1, (root_cut X d).mpr hdc⟩
  have hodd : ∀ d ∈ S, ¬ Even d := by
    intro d hd he
    have hdvd := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have h2 : 2 ∣ X + 2 := (even_iff_two_dvd.mp he).trans hdvd
    obtain ⟨k, hk⟩ := hXodd
    omega
  have hr : 1 ≤ root X := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  have hsum := odd_log_sum_le (Nat.floor_le (by linarith : 0 ≤ root X)) hr hsub hodd
  rw [log_root (by omega : 0 < X)] at hsum
  unfold short
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∑ d ∈ S, |weight X d| ≤ ∑ d ∈ S, (Real.log X / 3 - Real.log d) := by
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd1, hdy⟩ := mem_Icc.mp (hsub hd)
    have hl := Real.log_le_log (by exact_mod_cast hd1 : (0 : ℝ) < d)
      ((Nat.le_floor_iff (by linarith : 0 ≤ root X)).mp hdy)
    rw [log_root (by omega : 0 < X)] at hl
    have hmu : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
    rw [weight, abs_mul, abs_of_nonneg (sub_nonneg.mpr hl)]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hl) hmu
  linarith

theorem twinTarget_ge_openClosed {X : Nat} (hX : 128 ≤ X) :
    twinOpenClosed X - Real.log X * ((root X + Real.log X / 3) / 2) ≤ twinTarget X := by
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hr_nn : 0 ≤ root X := by unfold root; positivity
  have hset : (Ioc X (2 * X)).filter Nat.Prime = (twinWindow X).erase X := by
    ext p
    simp only [mem_erase, twinWindow, mem_filter, mem_Ioc, mem_Ico]
    constructor
    · rintro ⟨⟨hl, hu⟩, hpr⟩
      have hne2 : p ≠ 2 * X := fun h2 => by have := (h2 ▸ hpr).eq_two_or_odd; omega
      exact ⟨by omega, ⟨by omega, by omega⟩, hpr⟩
    · rintro ⟨hne, ⟨hl, hu⟩, hpr⟩
      exact ⟨⟨by omega, by omega⟩, hpr⟩
  by_cases hXp : X.Prime
  · have hX_in : X ∈ twinWindow X := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, hXp⟩
    have hbd : -((root X + Real.log X / 3) / 2) ≤ short X (X + 2) :=
      (abs_le.mp (norm_short_X_add_two hX hXp)).1
    have hmul := mul_le_mul_of_nonneg_left hbd hlog_nn
    unfold twinOpenClosed twinTarget
    rw [hset, ← sum_erase_add (twinWindow X) _ hX_in]
    linarith only [hmul]
  · have heq : (Ioc X (2 * X)).filter Nat.Prime = twinWindow X := by
      rw [hset, erase_eq_of_notMem]
      simp [twinWindow, hXp]
    unfold twinOpenClosed twinTarget
    rw [heq]
    linarith [mul_nonneg hlog_nn (show 0 ≤ (root X + Real.log X / 3) / 2 by positivity)]

private theorem twin_short_square {X : Nat} (hx : 0 < X) {a b : ℝ} {s : Finset Nat}
    (ha : 0 ≤ a) (hab : a ≤ b) (hp : ∀ p ∈ s, a < (p : ℝ) ∧ (p : ℝ) < b) :
    ∑ p ∈ s, short X (p + 2) ^ 2 ≤ (b - a) * (21 / 20 * (Real.log X / 3)) + root X ^ 2 := by
  have h := short_square hx (show 0 ≤ a + 2 by linarith) (show a + 2 ≤ b + 2 by linarith)
  rw [show (b + 2) - (a + 2) = b - a by ring] at h
  refine le_trans (sum_le_sum_of_injOn (fun p => p + 2) ?_ ?_ (fun _ _ => le_rfl)
    (fun _ _ _ => sq_nonneg _)) h
  · intro p _ q _ he
    dsimp only at he
    omega
  · intro m hm
    obtain ⟨p, hp', rfl⟩ := mem_image.mp hm
    obtain ⟨hp1, hp2⟩ := hp p hp'
    rw [mem_Ioc, Nat.floor_lt (by linarith), Nat.le_floor_iff (by linarith)]
    push_cast
    constructor <;> linarith

private theorem twin_shoulder_estimate {X : Nat} {δ c : ℝ} {s : Finset Nat}
    (hX : 300 ≤ X) (hδ : 0 < δ) (hd : δ ≤ 1 / 40)
    (hl : (3 * X : ℝ) / 3 ≤ c) (hh : c ≤ 2 * (3 * X : ℝ) / 3) (hp : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, shoulder δ c p * Real.log p) ≤ c * radius δ / 3 + psiCost (3 * X) ∧
    (∑ p ∈ s, shoulder δ c p * short X (p + 2) ^ 2) ≤
      c * radius δ / 3 * (21 / 20 * (Real.log X / 3)) + root X ^ 2 / 2 := by
  have hc : 0 < c := by
    have : (300 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  let r (p : Nat) := Edge.dist δ c p
  have hr (p : Nat) (_ : p ∈ s) : 0 ≤ r p := by unfold r Edge.dist; positivity
  have mem {u : ℝ} (hu : 0 < u) (hv : u < 1) (p : Nat)
      (hm : p ∈ s.filter (fun p => r p ≤ u)) :
      c - c * radius δ * u < p ∧ (p : ℝ) < c + c * radius δ * u := by
    obtain ⟨h, h'⟩ := mem_filter.mp hm
    exact close hδ hd hc (Nat.cast_pos.mpr (hp p h).pos) hu hv h'
  have h1 : (∑ p ∈ s, shoulder δ c p * Real.log p) ≤ c * radius δ / 3 + psiCost (3 * X) := by
    have hl' : ((3 * X : Nat) : ℝ) / 3 ≤ c := by push_cast; exact hl
    have hh' : c ≤ 2 * ((3 * X : Nat) : ℝ) / 3 := by push_cast; exact hh
    exact (Edge.shoulder_estimate (X := 3 * X) (by omega) hδ hd hl' hh' hp).1
  refine ⟨h1, ?_⟩
  refine le_trans (layers r _ (B := 2 * c * radius δ * (21 / 20 * (Real.log X / 3)))
    (C := root X ^ 2) hr ?_) (by linarith)
  intro u hu hv
  obtain ⟨ha, hab, _⟩ := edge_range (X := 3 * X) (by omega) hδ hd (by push_cast; exact hl) (by push_cast; exact hh) hu hv
  exact (twin_short_square (by omega : 0 < X) (by linarith) hab (mem hu hv)).trans_eq (by ring)

def twinSquareBound (X : Nat) (ρ : ℝ) : ℝ :=
  X * ρ * (21 / 20 * (Real.log X / 3)) + root X ^ 2

def twinLoss (X : Nat) (δ : ℝ) : ℝ :=
  Real.sqrt (primeBound (3 * X) (radius δ) * (Real.log (3 * X) * twinSquareBound X (radius δ)))

theorem twin_error_abs {X : Nat} {δ : ℝ} (hX : 300 ≤ X) (hδ : 0 < δ) (hd : δ ≤ 1 / 40) :
    |twinOpenClosed X - twinSmooth X δ| ≤ twinLoss X δ := by
  have hc : 128 ≤ 3 * X := by omega
  have hp (p : Nat) (h : p ∈ support (3 * X)) := (within hc h).1
  have hlogX : 0 ≤ Real.log (3 * X) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * X by omega))
  have hl (p : Nat) (h : p ∈ support (3 * X)) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (hp p h).one_le)
  have hu (p : Nat) (h : p ∈ support (3 * X)) : Real.log p ≤ Real.log (3 * X) :=
    Real.log_le_log (Nat.cast_pos.mpr (hp p h).pos)
      ((Nat.cast_le.mpr (within hc h).2.1.le).trans_eq (by push_cast; rfl))
  let oc := (Ioc X (2 * X)).filter Nat.Prime
  let ind (p : Nat) : ℝ := if p ∈ oc then 1 else 0
  have hsub : oc ⊆ support (3 * X) := by
    intro p hp'
    obtain ⟨hI, hpr⟩ := mem_filter.mp hp'
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hI
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, hpr⟩
  have hclosed : twinOpenClosed X =
      ∑ p ∈ support (3 * X), (Real.log p * ind p) * short X (p + 2) := by
    unfold twinOpenClosed
    rw [← sum_subset hsub
      (f := fun p : Nat => (Real.log p * ind p) * short X (p + 2))
      (fun p _ h => by simp [ind, h])]
    exact sum_congr rfl fun p hp' => by simp [ind, hp']
  have hdist (p : Nat) (hp' : p.Prime) :
      |ind p - thirds (3 * X) δ (Real.log p)| ≤ ends (3 * X) δ p := by
    have hval : ind p =
        (if (p : ℝ) ≤ 2 * (3 * X : ℝ) / 3 then (1 : ℝ) else 0) -
        (if (p : ℝ) ≤ (3 * X : ℝ) / 3 then (1 : ℝ) else 0) := by
      have ha : (p : ℝ) ≤ 2 * (3 * X : ℝ) / 3 ↔ p ≤ 2 * X := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast (show p * 3 ≤ 2 * (3 * X) ↔ p ≤ 2 * X by omega)
      have hb : (p : ℝ) ≤ (3 * X : ℝ) / 3 ↔ p ≤ X := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast (show p * 3 ≤ 3 * X ↔ p ≤ X by omega)
      simp only [ind, oc, mem_filter, mem_Ioc, hp', and_true, ha, hb]
      split_ifs <;> norm_num1 <;> omega
    have hx' : (0 : ℝ) < (3 * X : Nat) := by exact_mod_cast (show 0 < 3 * X by omega)
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp'.pos
    rw [hval, thirds, tri, Triangular.difference, sub_sub_sub_comm]
    refine (abs_sub _ _).trans_eq ?_
    have he1 := edge_distance hδ (show 0 < 2 * ((3 * X : Nat) : ℝ) / 3 by positivity) hpR
    have he2 := edge_distance hδ (show 0 < ((3 * X : Nat) : ℝ) / 3 by positivity) hpR
    push_cast at he1 he2 ⊢
    rw [he1, he2, add_comm]
    simp only [ends, shoulder, Nat.cast_mul, Nat.cast_ofNat]
  have hl1 : (3 * X : ℝ) / 3 ≤ 2 * (3 * X : ℝ) / 3 := by linarith [Nat.cast_nonneg (α := ℝ) X]
  have ⟨ha1, ha2⟩ := twin_shoulder_estimate hX hδ hd le_rfl hl1 hp
  have ⟨hb1, hb2⟩ := twin_shoulder_estimate hX hδ hd hl1 le_rfl hp
  have h1 : (∑ p ∈ support (3 * X), ends (3 * X) δ p * Real.log p) ≤
      primeBound (3 * X) (radius δ) := by
    simp only [ends, add_mul, sum_add_distrib, primeBound]
    push_cast at ha1 hb1 ⊢
    linarith only [ha1, hb1]
  have h2 : (∑ p ∈ support (3 * X), ends (3 * X) δ p * short X (p + 2) ^ 2) ≤
      twinSquareBound X (radius δ) := by
    simp only [ends, add_mul, sum_add_distrib, twinSquareBound]
    push_cast at ha2 hb2 ⊢
    linarith only [ha2, hb2]
  let f (p : Nat) := ends (3 * X) δ p * Real.log p
  let g (p : Nat) := Real.log (3 * X) * (ends (3 * X) δ p * short X (p + 2) ^ 2)
  have hf (p : Nat) (h : p ∈ support (3 * X)) : 0 ≤ f p := mul_nonneg (ends_nonneg _ _ _) (hl p h)
  have hg (p : Nat) (_ : p ∈ support (3 * X)) : 0 ≤ g p :=
    mul_nonneg hlogX (mul_nonneg (ends_nonneg _ _ _) (sq_nonneg _))
  have h3 : (∑ p ∈ support (3 * X), g p) ≤ Real.log (3 * X) * twinSquareBound X (radius δ) := by
    unfold g
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h2 hlogX
  have hsq : (twinOpenClosed X - twinSmooth X δ) ^ 2 ≤
      primeBound (3 * X) (radius δ) * (Real.log (3 * X) * twinSquareBound X (radius δ)) := by
    rw [hclosed, twinSmooth, ← sum_sub_distrib]
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul _ hf hg ?_)
      (mul_le_mul h1 h3 (sum_nonneg hg) ((sum_nonneg hf).trans h1))
    intro p h
    have herr := hdist p (hp p h)
    let H := short X (p + 2)
    have hl' := hl p h
    have sq1 := pow_le_pow_left₀ (abs_nonneg _) herr 2
    rw [sq_abs] at sq1
    change ((Real.log p * ind p) * H -
      (Real.log p * thirds (3 * X) δ (Real.log p)) * H) ^ 2 ≤ f p * g p
    rw [← sub_mul, ← mul_sub, mul_pow, mul_pow]
    calc _ ≤ (Real.log p * Real.log (3 * X)) * ends (3 * X) δ p ^ 2 * H ^ 2 := by
            have hll : Real.log p ^ 2 ≤ Real.log p * Real.log (3 * X) := by
              rw [pow_two]
              exact mul_le_mul_of_nonneg_left (hu p h) hl'
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hll sq1 (sq_nonneg _) (by positivity)) (sq_nonneg _)
      _ = _ := by unfold f g H; ring
  unfold twinLoss
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hsq)

private theorem twin_char_orthogonality {d : Nat} [NeZero d] (hd : d.Coprime 2) (p : Nat) :
    (∑ χ : chars d, star (χ (2 : ZMod d)) * (χ (-1 : ZMod d) * χ (p : ZMod d))) =
      if d ∣ p + 2 then (d.totient : ℂ) else 0 := by
  have hstar_m1 (χ : chars d) : star (χ (-1 : ZMod d)) = χ (-1 : ZMod d) := by
    have hsq : (-1 : ZMod d) * (-1 : ZMod d) = 1 := by ring
    have hc : χ (-1 : ZMod d) * χ (-1 : ZMod d) = 1 := by rw [← map_mul, hsq, map_one]
    have hn1 : ‖χ (-1 : ZMod d)‖ = 1 := by
      have hmul : ‖χ (-1 : ZMod d)‖ * ‖χ (-1 : ZMod d)‖ = 1 := by
        rw [← norm_mul, hc, norm_one]
      nlinarith [norm_nonneg (χ (-1 : ZMod d))]
    have hst : star (χ (-1 : ZMod d)) * χ (-1 : ZMod d) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hn1]; norm_num
    exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hc) (hst.trans hc.symm)
  have hcop : Nat.Coprime (d - 2) d := by
    by_cases hd1 : d = 1
    · subst hd1; simp
    · obtain ⟨k, hk⟩ := Nat.coprime_two_right.mp hd
      have hd2 : 2 < d := by have := NeZero.pos d; omega
      have hodd2 : Odd (d - 2) := ⟨k - 1, by omega⟩
      have heq : d = 2 + (d - 2) := by omega
      conv_rhs => rw [heq]
      exact Nat.coprime_add_self_right.mpr (Nat.coprime_two_right.mpr hodd2)
  have hcast : ((d - 2 : Nat) : ZMod d) = -(2 : ZMod d) := by
    by_cases hd1 : d = 1
    · subst hd1; exact Subsingleton.elim _ _
    · have hd2 : 2 ≤ d := by have := NeZero.pos d; omega
      rw [Nat.cast_sub hd2, ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
  have hterm (χ : chars d) :
      star (χ (2 : ZMod d)) * (χ (-1 : ZMod d) * χ (p : ZMod d)) =
        star (χ ((d - 2 : Nat) : ZMod d)) * χ (p : ZMod d) := by
    rw [hcast, show -(2 : ZMod d) = (-1 : ZMod d) * (2 : ZMod d) by ring, map_mul, star_mul,
      hstar_m1]
    ring
  simp_rw [hterm]
  rw [character_orthogonality hcop p]
  have hiff : Nat.ModEq d p (d - 2) ↔ d ∣ p + 2 := by
    rw [← ZMod.natCast_eq_natCast_iff, hcast, eq_neg_iff_add_eq_zero,
      show (p : ZMod d) + (2 : ZMod d) = ((p + 2 : Nat) : ZMod d) by push_cast; rfl,
      ZMod.natCast_eq_zero_iff]
  simp only [hiff]

private theorem weighted_primes_twin (s : Finset Nat) (f : Nat → ℂ) (y : ℝ)
    (hs : ∀ p ∈ s, p.Prime ∧ ⌊y⌋₊ < p) :
    (∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => d.Coprime 2),
      ((moebius d : ℝ) * (Real.log y - Real.log d)) •
        ∑ p ∈ s.filter (fun p => d ∣ p + 2), f p) =
      ∑ q ∈ Icc 1 ⌊y⌋₊, conductorCoeff 2 y q •
        primitiveBlock 2 (fun q χ => χ (-1 : ZMod q) * twist s f q χ) q := by
  have hblock (d : Nat) (hd : d ∈ Icc 1 ⌊y⌋₊) (hco : d.Coprime 2) :
      (d.totient : ℂ) * ∑ p ∈ s.filter (fun p => d ∣ p + 2), f p =
        liftedBlock 2 (fun q χ => χ (-1 : ZMod q) * twist s f q χ) d := by
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have : NeZero d := ⟨by omega⟩
    unfold liftedBlock
    have hprim (χ : chars d) :
        χ.primitiveCharacter (-1 : ZMod χ.conductor) *
          twist s f χ.conductor χ.primitiveCharacter =
        χ (-1 : ZMod d) * twist s f d χ := by
      have hm1 : χ.primitiveCharacter (-1 : ZMod χ.conductor) = χ (-1 : ZMod d) := by
        have h := primitive_nat (d := d) (a := d - 1) (by
          rw [show d = (d - 1) + 1 by omega]
          simp) χ
        have hc1 : ((d - 1 : Nat) : ZMod χ.conductor) = -1 := by
          rw [Nat.cast_sub hd1, Nat.cast_one,
            (ZMod.natCast_eq_zero_iff d χ.conductor).mpr χ.conductor_dvd_level, zero_sub]
        have hc2 : ((d - 1 : Nat) : ZMod d) = -1 := by
          rw [Nat.cast_sub hd1, ZMod.natCast_self, Nat.cast_one, zero_sub]
        rwa [hc1, hc2] at h
      have htw : twist s f χ.conductor χ.primitiveCharacter = twist s f d χ := by
        unfold twist
        refine sum_congr rfl fun p hp => ?_
        have hpd : p.Coprime d :=
          Nat.coprime_of_lt_prime (by omega) ((mem_Icc.mp hd).2.trans_lt (hs p hp).2) (hs p hp).1
        rw [primitive_nat hpd χ]
      rw [hm1, htw]
    simp_rw [hprim]
    calc (d.totient : ℂ) * ∑ p ∈ s.filter (fun p => d ∣ p + 2), f p
        = ∑ p ∈ s, (if d ∣ p + 2 then (d.totient : ℂ) else 0) * f p := by
            rw [sum_filter, mul_sum]
            refine sum_congr rfl fun p _ => by split_ifs <;> simp
      _ = ∑ p ∈ s, (∑ χ : chars d,
            star (χ (2 : ZMod d)) * (χ (-1 : ZMod d) * χ (p : ZMod d))) * f p := by
            refine sum_congr rfl fun p _ => by rw [twin_char_orthogonality hco p]
      _ = ∑ χ : chars d, star (χ (2 : ZMod d)) * (χ (-1 : ZMod d) * twist s f d χ) := by
            simp_rw [sum_mul]
            rw [sum_comm]
            refine sum_congr rfl fun χ _ => ?_
            unfold twist
            simp_rw [mul_sum]
            refine sum_congr rfl fun p _ => by ring
  rw [← weighted_conductor 2 y (fun q χ => χ (-1 : ZMod q) * twist s f q χ)]
  rw [← cancel_totient 2 y (fun d => ∑ p ∈ s.filter (fun p => d ∣ p + 2), f p)]
  refine sum_congr rfl fun d hd => ?_
  by_cases hc : d.Coprime 2
  · rw [hblock d hd hc]
  · have hno : ¬ Odd d := fun ho => hc (Nat.coprime_two_right.mpr ho)
    simp [AquilaHinge.sievedCoefficient, hno]

theorem twinSmooth_projection {X : Nat} (hX : 128 ≤ X) (δ : ℝ) :
    (twinSmooth X δ : ℂ) = traces 2 (root X) (twinTwist X δ) := by
  let w := fun p : Nat => Real.log p * thirds (3 * X) δ (Real.log p)
  have hs : ∀ p ∈ support (3 * X), p.Prime ∧ ⌊root X⌋₊ < p := by
    intro p hp
    have hw := within (show 128 ≤ 3 * X by omega) hp
    have hle : ⌊root X⌋₊ ≤ ⌊root (3 * X)⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg X)
        (by exact_mod_cast (show X ≤ 3 * X by omega)) (by norm_num))
    exact ⟨hw.1, hle.trans_lt hw.2.2⟩
  have heq : twinSmooth X δ = ∑ d ∈ (Icc 1 ⌊root X⌋₊).filter (fun d => d.Coprime 2),
      weight X d * ∑ p ∈ (support (3 * X)).filter (fun p => d ∣ p + 2), w p := by
    unfold twinSmooth
    simp_rw [sum_filter (s := support (3 * X)), mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hpr := (hs p hp).1
    have hp_ge : 3 ≤ p := by
      have hm := (mem_filter.mp (mem_filter.mp hp).1).2.1
      omega
    have hpodd : Odd p := hpr.odd_of_ne_two (by omega)
    have hfilt : (p + 2).divisors.filter (fun d => d ^ 3 ≤ X) =
        ((Icc 1 ⌊root X⌋₊).filter (fun d => d.Coprime 2)).filter (fun d => d ∣ p + 2) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_Icc, root_cut]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hdc⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hco : d.Coprime 2 := by
          rw [Nat.coprime_two_right, Nat.odd_iff]
          obtain ⟨k, hk⟩ := hpodd
          by_contra he
          have h2 : 2 ∣ p + 2 := (Nat.dvd_of_mod_eq_zero (by omega)).trans hdvd
          omega
        exact ⟨⟨⟨hd1, hdc⟩, hco⟩, hdvd⟩
      · rintro ⟨⟨⟨_, hdc⟩, _⟩, hdvd⟩
        exact ⟨⟨hdvd, by omega⟩, hdc⟩
    rw [short, hfilt, sum_filter, mul_sum]
    refine sum_congr rfl fun d _ => by unfold w; split <;> ring
  rw [heq, Complex.ofReal_sum]
  calc (∑ d ∈ (Icc 1 ⌊root X⌋₊).filter (fun d => d.Coprime 2),
          ((weight X d * ∑ p ∈ (support (3 * X)).filter (fun p => d ∣ p + 2), w p : ℝ) : ℂ))
      = ∑ d ∈ (Icc 1 ⌊root X⌋₊).filter (fun d => d.Coprime 2),
          ((moebius d : ℝ) * (Real.log (root X) - Real.log d)) •
            ∑ p ∈ (support (3 * X)).filter (fun p => d ∣ p + 2), (w p : ℂ) := by
          refine sum_congr rfl fun d _ => ?_
          rw [weight, log_root (by omega : 0 < X), Complex.real_smul, Complex.ofReal_mul,
            Complex.ofReal_sum]
    _ = traces 2 (root X) (twinTwist X δ) := by
          rw [weighted_primes_twin (support (3 * X)) (fun p => (w p : ℂ)) (root X) hs]
          unfold traces
          refine sum_congr rfl fun q _ => congrArg (conductorCoeff 2 (root X) q • ·) ?_
          unfold primitiveBlock
          refine sum_congr rfl fun χ _ => congrArg (star (χ (2 : ZMod q)) * ·) ?_
          unfold twinTwist primeTwist
          dsimp only
          congr 1
          unfold twist
          refine sum_congr rfl fun p _ => ?_
          dsimp only [w]
          push_cast
          rfl

private theorem twin_trace_cost {X : Nat} {a b c : ℝ}
    (hy : 1 ≤ root X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (F : ∀ q, chars q → ℂ) (M : ℂ)
    (h : ∀ (q : Nat) [NeZero q], Odd q →
      (∑ χ ∈ prim q, ‖F q χ - (if q = 1 then M else 0)‖) ≤
        Real.sqrt (3 * X) * (((prim q).card : ℝ) * (a * Real.log q + b) + c)) :
    mass 2 (root X) * M.re ≤ (traces 2 (root X) F).re +
      Real.sqrt (3 * X) * (prices (root X) a b + Real.log (root X) * c) := by
  have he : Even 2 := by decide
  have hq : ‖traces 2 (root X) F - mass 2 (root X) • M‖ ≤
      prices (root X) (Real.sqrt (3 * X) * a) (Real.sqrt (3 * X) * b) +
      Real.log (root X) * (Real.sqrt (3 * X) * c) := by
    rw [← principal_trace 2 hy M, traces_sub]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (add_le_add_left (projection_cost he
      (mul_nonneg (Real.sqrt_nonneg _) ha) (mul_nonneg (Real.sqrt_nonneg _) hb)) _)
    rw [← conductor_l1 he hy, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun q hm => ?_
    rw [norm_smul, Real.norm_eq_abs, ← mul_add]
    have hp := (real_column_mem hm).1
    have : NeZero q := ⟨hp.ne'⟩
    by_cases ho : Odd q
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (norm_primitiveBlock_le _ _ _).trans ((h q ho).trans_eq ?_)
      rw [card_prim hp]
      ring
    · have hn : ¬ q.Coprime 2 := by
        intro hc
        have hq2 := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
        have := Nat.eq_one_of_dvd_coprimes hc hq2 (dvd_refl 2)
        omega
      simp [conductor_factor 2 hm, AquilaHinge.sievedCoefficient, ho]
  rw [prices_scale, ← norm_neg, neg_sub] at hq
  have hu := (Complex.re_le_norm _).trans hq
  rw [Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul] at hu
  linarith only [hu]

private theorem twin_primeTwist_error {Y : Nat} (hY : 15138816 ≤ Y)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1 / 40) {q : Nat} (ψ : chars q) :
    ‖primeTwist Y δ q ψ - mangoldtSum ψ (thirds Y δ)‖ ≤ 0.667 * Real.sqrt Y := by
  have hb (n : Nat) (hn : n ∈ box Y) : (Y : ℝ) / 4 ≤ n ∧ (n : ℝ) ≤ 25 * Y / 36 := by
    have h := (mem_filter.mp hn).2.1
    refine ⟨?_, box_upper n hn⟩
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show Y ≤ n * 4 by omega)
  have h1 := theta_twist_error (s := box Y) (h := thirds Y δ)
    (off_box (by omega : 0 < Y) hδ hd) (fun n _ => thirds_unit hδ Y n) ψ
  let t := (box Y).filter (fun n => ¬ n.Prime)
  have hs := square_half (s := t.filter fun n => n.minFac ^ 2 = n)
    (by exact_mod_cast (show 144 ≤ Y by omega) : (144 : ℝ) ≤ Y)
    (fun n hn => hb n (mem_filter.mp (mem_filter.mp hn).1).1)
    (fun _ hn => (mem_filter.mp hn).2)
  have hu := high_powers_le (X := Y) (s := t.filter fun n => ¬ n.minFac ^ 2 = n)
    (fun n hn k hk => box_ratio n (mem_filter.mp (mem_filter.mp hn).1).1
      k (mem_filter.mp (mem_filter.mp hk).1).1)
    (fun n hn => by
      have := (mem_filter.mp (mem_filter.mp hn).1).1
      exact (mem_Icc.mp (mem_filter.mp this).1).2)
    (fun _ hn => ⟨(mem_filter.mp (mem_filter.mp hn).1).2, (mem_filter.mp hn).2⟩)
  have hsplit : (∑ n ∈ t, vonMangoldt n) ≤
      (5 * Real.sqrt Y / 6 + 2) * Real.log 2 + Real.log 4 * (root Y + 1) := by
    rw [← sum_filter_add_sum_filter_not t (fun n => n.minFac ^ 2 = n)]
    exact add_le_add hs hu
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 := Real.log_two_lt_d9
  have hS : 3890 ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 3890 ^ 2 ≤ Y by omega))
  have hR : 247 ≤ root Y := by
    have hr0 : 0 ≤ root Y := by unfold root; positivity
    rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 247) hr0 (by decide : 3 ≠ 0), root_cube]
    exact_mod_cast (show 247 ^ 3 ≤ Y by omega)
  have hRatio : 15.7 * root Y ≤ Real.sqrt Y := by
    refine Real.le_sqrt_of_sq_le ?_
    have hmul : (15.7 : ℝ) ^ 2 * root Y ^ 2 ≤ root Y ^ 3 := by
      have hsq : 0 ≤ root Y ^ 2 := sq_nonneg _
      nlinarith
    linarith only [hmul, root_cube Y]
  refine h1.trans (hsplit.trans ?_)
  rw [hlog4]
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right hlog2.le
    (show 0 ≤ 5 * Real.sqrt Y / 6 + 2 + 2 * (root Y + 1) by positivity)
  linarith only [h2, hS, hR, hRatio]

private theorem norm_twinTwist_sub {X : Nat} {δ : ℝ} {q : Nat} [NeZero q] (χ : chars q) (M : ℂ) :
    ‖twinTwist X δ q χ - (if q = 1 then M else 0)‖ =
      ‖primeTwist (3 * X) δ q χ - (if q = 1 then M else 0)‖ := by
  unfold twinTwist
  by_cases hq : q = 1
  · subst hq
    have hm1 : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _
    simp [hm1]
  · simp only [hq, ite_false, sub_zero, norm_mul]
    have hnorm : ‖χ (-1 : ZMod q)‖ = 1 := by
      have := χ.norm_le_one (-1 : ZMod q)
      have hinv : χ (-1 : ZMod q) * χ (-1 : ZMod q) = 1 := by
        rw [← map_mul, show (-1 : ZMod q) * (-1 : ZMod q) = 1 by ring, map_one]
      have hmul : ‖χ (-1 : ZMod q)‖ * ‖χ (-1 : ZMod q)‖ = 1 := by
        rw [← norm_mul, hinv, norm_one]
      nlinarith [norm_nonneg (χ (-1 : ZMod q))]
    rw [hnorm, one_mul]

private theorem spectra_all (Y : Nat) (hY : 0 < Y) : Spectra Y :=
  of_windows hY
    (fun d hd0 hdu z hz => norm_compact_diff_pos (by exact_mod_cast hY) d hd0 hdu z hz)
    (fun z hz => norm_compact_last (by exact_mod_cast hY) z hz)

theorem twin_large_smooth {X : Nat} (hX : 5046272 ≤ X) :
    (X : ℝ) * mass 2 (root X) ≤
      twinSmooth X (1 / 250) +
        Real.sqrt (3 * X) * (prices (root X) 2.49425 4.321 + Real.log (root X) * 2.17189) := by
  have hY : 15138816 ≤ 3 * X := by omega
  have hx1 : 1 ≤ X := by omega
  have hy : 1 ≤ root X := Real.one_le_rpow (by exact_mod_cast hx1) (by norm_num)
  have hs := spectra_all (3 * X) (by omega)
  have hS : 3890 ≤ Real.sqrt (3 * X) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show 3890 ^ 2 ≤ 3 * X by omega))
  have ht := twin_trace_cost (X := X) hy (a := 2.49425) (b := 4.321) (c := 2.17189)
    (by norm_num) (by norm_num) (twinTwist X (1 / 250)) (pole (3 * X) (1 / 250))
    (by
      intro q hq ho
      have h (χ : chars q) (hp : χ ∈ prim q) :
          ‖twinTwist X (1 / 250) q χ - (if q = 1 then pole (3 * X) (1 / 250) else 0)‖ ≤
            ‖criticals (3 * X) (1 / 250) q χ‖ + 0.66737 * Real.sqrt (3 * X) := by
        rw [norm_twinTwist_sub]
        have hpow := twin_primeTwist_error hY (δ := 1 / 250) (by norm_num) (by norm_num) χ
        have htr := compact_trivial (X := 3 * X) (by omega) (δ := 1 / 250)
          (by norm_num) (by norm_num) χ
        have hg := exact_gamma (X := 3 * X) (by omega) (δ := 1 / 250)
          (by norm_num) (by norm_num) (mem_prim.mp hp)
        have hm := dist_triangle (primeTwist (3 * X) (1 / 250) q χ)
          (mangoldtSum χ (thirds (3 * X) (1 / 250))) (Hybrid.gamma (3 * X) (1 / 250) q χ)
        rw [norm_sub_rev] at htr
        have hu := dist_triangle (primeTwist (3 * X) (1 / 250) q χ)
          (Hybrid.gamma (3 * X) (1 / 250) q χ)
          (if q = 1 then pole (3 * X) (1 / 250) else 0)
        simp only [dist_eq_norm] at hm hu
        have hk : ‖Hybrid.gamma (3 * X) (1 / 250) q χ -
            (if q = 1 then pole (3 * X) (1 / 250) else 0)‖ =
            ‖criticals (3 * X) (1 / 250) q χ‖ := by
          rw [hg, sub_right_comm, sub_self, zero_sub, norm_neg]
        push_cast at hpow htr
        linarith only [hS, hpow, htr, hm, hu, hk]
      refine (sum_le_sum h).trans ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      have hfull := hs.full q ho
      push_cast at hfull
      nlinarith only [hfull, Real.sqrt_nonneg (3 * (X : ℝ))])
  rw [← twinSmooth_projection (by omega), Complex.ofReal_re] at ht
  have hp : (X : ℝ) ≤ (pole (3 * X) (1 / 250)).re := by
    have := thirds_main_le (X := (3 * X : ℝ)) (by positivity) (d := 1 / 250) (by norm_num)
    unfold pole
    push_cast at this ⊢
    linarith
  have hm_nn := mass_nonneg (by decide : Even 2) hy
  linarith only [ht, mul_le_mul_of_nonneg_right hp hm_nn]

section ExplicitAndBands

open Conjectures.Goldbach Conjectures.Goldbach.GmUnsmoothPsiApAux

private theorem twin_exchange {X : Nat} (hX : 128 ≤ X) :
    twinTarget X = ∑ d ∈ (Icc 1 ⌊root X⌋₊).filter (fun d => d.Coprime 2),
      weight X d * ∑ p ∈ (twinWindow X).filter (fun p => d ∣ p + 2), Real.log p := by
  unfold twinTarget
  calc ∑ p ∈ twinWindow X, Real.log p * short X (p + 2)
      = ∑ p ∈ twinWindow X, ∑ d ∈ (Icc 1 ⌊root X⌋₊).filter (fun d => d.Coprime 2),
          if d ∣ p + 2 then Real.log p * weight X d else 0 := by
          refine sum_congr rfl fun p hp => ?_
          obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
          have hpl : X ≤ p := (mem_Ico.mp hmem).1
          have hpodd : Odd p := hpr.odd_of_ne_two (by omega)
          have hfilt : (p + 2).divisors.filter (fun d => d ^ 3 ≤ X) =
              ((Icc 1 ⌊root X⌋₊).filter (fun d => d.Coprime 2)).filter (fun d => d ∣ p + 2) := by
            ext d
            simp only [mem_filter, Nat.mem_divisors, mem_Icc, root_cut]
            constructor
            · rintro ⟨⟨hdvd, _⟩, hdc⟩
              have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
              have hco : d.Coprime 2 := by
                rw [Nat.coprime_two_right, Nat.odd_iff]
                obtain ⟨k, hk⟩ := hpodd
                by_contra he
                have h2 : 2 ∣ p + 2 := (Nat.dvd_of_mod_eq_zero (by omega)).trans hdvd
                omega
              exact ⟨⟨⟨hd1, hdc⟩, hco⟩, hdvd⟩
            · rintro ⟨⟨⟨_, hdc⟩, _⟩, hdvd⟩
              exact ⟨⟨hdvd, by omega⟩, hdc⟩
          rw [short, hfilt, mul_sum, sum_filter]
    _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun d _ => ?_
          rw [mul_sum, sum_filter]
          simp_rw [mul_comm (weight X d)]

private theorem twin_endpoint {d : Nat} (hd1 : 1 ≤ d) (hco : d.Coprime 2)
    {t : ℝ} (ht : 100 ≤ t) :
    |psiAP t d (d - 2) - t / (d.totient : ℝ)| ≤ rhsBound t d := by
  by_cases h3 : 3 ≤ d
  · have hcop : Nat.Coprime d (d - 2) := by
      have : Nat.Coprime 2 (d - 2) := by
        rw [Nat.coprime_comm]
        have ho : Odd d := Nat.coprime_two_right.mp hco
        obtain ⟨k, hk⟩ := ho
        rw [Nat.coprime_two_right, Nat.odd_iff]
        omega
      rw [show d = (d - 2) + 2 by omega]
      simpa [Nat.coprime_comm] using this.symm
    exact GmUnsmoothPsiAp LFunction_ne_zero_of_half_lt_re t d (d - 2) ht h3 hcop.symm
  · have hd_ne2 : d ≠ 2 := by
      intro h2; subst h2; simp at hco
    have hone : d = 1 := by omega
    subst hone
    have h := RhSchoenfeldPsi (grh_implies_rh LFunction_ne_zero_of_half_lt_re) t (by linarith)
    have hf : (Icc 1 ⌊t⌋₊).filter (fun n => Nat.ModEq 1 n 0) = Icc 1 ⌊t⌋₊ := by
      ext n; rw [mem_filter]; simp [Nat.ModEq, Nat.mod_one]
    simp only [Nat.reduceSubDiff, psiAP, hf, Nat.totient_one, Nat.cast_one, div_one]
    apply h.trans
    have hl := Real.log_nonneg (show 1 ≤ t by linarith)
    simp only [rhsBound, Nat.cast_one, Real.log_one, zero_mul, zero_div, add_zero, mul_zero]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)

private theorem twin_row_error {X d : Nat} (hX : 300 ≤ X)
    (hd : d ∈ (Icc 1 ⌊root X⌋₊).filter (fun d => d.Coprime 2)) :
    |(∑ p ∈ (twinWindow X).filter (fun p => d ∣ p + 2), Real.log p) -
      (X : ℝ) / (d.totient : ℝ)| ≤
      (5 / 2 : ℝ) * Real.sqrt X * coeff (Real.log (2 * X)) +
        Real.log 4 * Real.sqrt (2 * X) + 2 * root (2 * X) * Real.log (2 * X) + Real.log X := by
  obtain ⟨hdI, hco⟩ := mem_filter.mp hd
  obtain ⟨hd1, hdR⟩ := mem_Icc.mp hdI
  have hiff (n : Nat) : d ∣ n + 2 ↔ Nat.ModEq d n (d - 2) := by
    have : NeZero d := ⟨by omega⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    have hc : ((d - 2 : Nat) : ZMod d) = -(2 : ZMod d) := by
      by_cases h1 : d = 1
      · subst h1; exact Subsingleton.elim _ _
      · have h2 : 2 ≤ d := by
          have : d ≠ 2 := fun e => by subst e; simp at hco
          omega
        rw [Nat.cast_sub h2, ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
    rw [hc, eq_neg_iff_add_eq_zero,
      show (n : ZMod d) + (2 : ZMod d) = ((n + 2 : Nat) : ZMod d) by push_cast; rfl,
      ZMod.natCast_eq_zero_iff]
  have sub_ap : apSet (X : ℝ) d (d - 2) ⊆ apSet (2 * X : ℝ) d (d - 2) :=
    filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono (by linarith [Nat.cast_nonneg (α := ℝ) X])))
  let bandT := apSet (2 * X : ℝ) d (d - 2) \ apSet (X : ℝ) d (d - 2)
  have hmem_band (n : Nat) : n ∈ bandT ↔ X < n ∧ n ≤ 2 * X ∧ d ∣ n + 2 := by
    simp only [bandT, apSet, mem_sdiff, mem_filter, mem_Icc,
      show (2 * (X : ℝ)) = ((2 * X : Nat) : ℝ) by push_cast; rfl, Nat.floor_natCast, hiff]
    constructor
    · rintro ⟨⟨⟨_, hu⟩, hm⟩, hl⟩
      exact ⟨lt_of_not_ge (fun h => hl ⟨⟨by omega, h⟩, hm⟩), hu, hm⟩
    · rintro ⟨hl, hu, hm⟩
      exact ⟨⟨⟨by omega, hu⟩, hm⟩, fun h => hl.not_ge h.1.2⟩
  have hpsi : psiAP (2 * X : ℝ) d (d - 2) - psiAP (X : ℝ) d (d - 2) =
      (∑ p ∈ bandT.filter Nat.Prime, Real.log p) +
      (∑ n ∈ bandT.filter (fun n => ¬ n.Prime), vonMangoldt n) := by
    change (∑ n ∈ apSet (2 * X : ℝ) d (d - 2), vonMangoldt n) -
      (∑ n ∈ apSet (X : ℝ) d (d - 2), vonMangoldt n) = _
    rw [← sum_sdiff_eq_sub sub_ap, ← sum_filter_add_sum_filter_not bandT Nat.Prime]
    refine congrArg (· + _) (sum_congr rfl fun p hp =>
      vonMangoldt_apply_prime (mem_filter.mp hp).2)
  have hpow_le : (∑ n ∈ bandT.filter (fun n => ¬ n.Prime), vonMangoldt n) ≤
      Real.log 4 * Real.sqrt (2 * X) + 2 * root (2 * X) * Real.log (2 * X) := by
    have sub2 : bandT ⊆ Icc 1 ⌊((2 * X : Nat) : ℝ)⌋₊ := by
      intro n hn
      have ⟨h1, h2, _⟩ := (hmem_band n).mp hn
      rw [mem_Icc, Nat.floor_natCast]; omega
    have h := (ExplicitPsiSubTheta ((2 * X : Nat) : ℝ)
      (by exact_mod_cast (show 2 ≤ 2 * X by omega))).2
    dsimp only at h
    rw [← sum_filter_add_sum_filter_not _ Nat.Prime] at h
    have hpr : (∑ p ∈ (Icc 1 ⌊((2 * X : Nat) : ℝ)⌋₊).filter Nat.Prime, vonMangoldt p) =
        ∑ p ∈ (Icc 1 ⌊((2 * X : Nat) : ℝ)⌋₊).filter Nat.Prime, Real.log p :=
      sum_congr rfl fun p hp => vonMangoldt_apply_prime (mem_filter.mp hp).2
    rw [hpr, add_sub_cancel_left] at h
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub2)
      (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
    unfold root
    push_cast at h ⊢
    exact h
  have hpow_nn : 0 ≤ ∑ n ∈ bandT.filter (fun n => ¬ n.Prime), vonMangoldt n :=
    sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hpt_diff : |(∑ p ∈ (twinWindow X).filter (fun p => d ∣ p + 2), Real.log p) -
      (∑ p ∈ bandT.filter Nat.Prime, Real.log p)| ≤ Real.log X := by
    have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    have her : bandT.filter Nat.Prime = ((twinWindow X).filter (fun p => d ∣ p + 2)).erase X := by
      ext p
      simp only [mem_erase, mem_filter, hmem_band, twinWindow, mem_Ico]
      constructor
      · rintro ⟨⟨hl, hu, hdvd⟩, hpr⟩
        have hne2 : p ≠ 2 * X := fun h2 => by have := (h2 ▸ hpr).eq_two_or_odd; omega
        exact ⟨by omega, ⟨⟨by omega, by omega⟩, hpr⟩, hdvd⟩
      · rintro ⟨hne, ⟨⟨hl, hu⟩, hpr⟩, hdvd⟩
        exact ⟨⟨by omega, by omega, hdvd⟩, hpr⟩
    rw [her]
    by_cases hmemX : X ∈ (twinWindow X).filter (fun p => d ∣ p + 2)
    · rw [← sum_erase_add _ _ hmemX, add_sub_cancel_left, abs_of_nonneg hlog_nn]
    · rw [erase_eq_of_notMem hmemX, sub_self, abs_zero]
      exact hlog_nn
  have h2X_rhs : rhsBound (2 * X : ℝ) d ≤ Real.sqrt (2 * X) * coeff (Real.log (2 * X)) := by
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hd3' : (d : ℝ) ^ 3 ≤ X := by exact_mod_cast (root_cut X d).mp hdR
    have hd3_2 : (d : ℝ) ^ 3 ≤ 2 * X := by linarith
    have hl_d := Real.log_le_log (by positivity : 0 < (d : ℝ) ^ 3) hd3_2
    rw [Real.log_pow] at hl_d; push_cast at hl_d
    have hld : Real.log d ≤ Real.log (2 * X) / 3 := by linarith
    have hd0 := Real.log_nonneg hd1'
    have hx0 := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega) : (1 : ℝ) ≤ 2 * X)
    unfold rhsBound coeff
    gcongr
  have hX_rhs : rhsBound (X : ℝ) d ≤ Real.sqrt X * coeff (Real.log (2 * X)) := by
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hd3' : (d : ℝ) ^ 3 ≤ X := by exact_mod_cast (root_cut X d).mp hdR
    have hl_d := Real.log_le_log (by positivity : 0 < (d : ℝ) ^ 3) (by linarith : (d : ℝ) ^ 3 ≤ 2 * X)
    rw [Real.log_pow] at hl_d; push_cast at hl_d
    have hld : Real.log d ≤ Real.log (2 * X) / 3 := by linarith
    have hlx : Real.log X ≤ Real.log (2 * X) :=
      Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by linarith)
    have hd0 := Real.log_nonneg hd1'
    have ht0 := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega) : (1 : ℝ) ≤ X)
    have hx0 := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega) : (1 : ℝ) ≤ 2 * X)
    unfold rhsBound coeff
    gcongr
  have hsq_sum : Real.sqrt (2 * X) + Real.sqrt X ≤ (5 / 2 : ℝ) * Real.sqrt X := by
    have h1 : Real.sqrt (2 * X) ≤ (3 / 2 : ℝ) * Real.sqrt X := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg X)]
      linarith [Nat.cast_nonneg (α := ℝ) X]
    linarith
  have hc_nn := coeff_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega) : (1 : ℝ) ≤ 2 * X))
  have hh := (twin_endpoint hd1 hco (t := 2 * X) (by
    have : (300 : ℝ) ≤ X := by exact_mod_cast hX
    linarith)).trans h2X_rhs
  have hl := (twin_endpoint hd1 hco (t := X) (by
    have : (300 : ℝ) ≤ X := by exact_mod_cast hX
    linarith)).trans hX_rhs
  have hcs := mul_le_mul_of_nonneg_right hsq_sum hc_nn
  rw [abs_le] at hh hl hpt_diff ⊢
  have heq : 2 * (X : ℝ) / (d.totient : ℝ) - (X : ℝ) / (d.totient : ℝ) = (X : ℝ) / (d.totient : ℝ) := by ring
  constructor <;> linarith only [hpsi, hpow_nn, hpow_le, hh.1, hh.2, hl.1, hl.2, hpt_diff.1, hpt_diff.2, hcs, heq]

theorem twin_explicit_large {X : Nat} (hX : 10 ^ 24 ≤ X) :
    (3 / 4 : ℝ) * X ≤ twinTarget X := by
  have hX300 : 300 ≤ X := by omega
  have hXpos : 0 < X := by omega
  have he : Even 2 := by decide
  have hy : 1 ≤ root X := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  have hm : 6 / 5 ≤ mass 2 (root X) := by
    apply MassTail.mass_two_tail
    have hr0 : 0 ≤ root X := by unfold root; positivity
    rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 16384) hr0 (by decide : 3 ≠ 0), root_cube]
    exact_mod_cast (show 16384 ^ 3 ≤ X by omega)
  have hmass_eq : mass 2 (root X) =
      ∑ d ∈ (Icc 1 ⌊root X⌋₊).filter (fun d => d.Coprime 2), weight X d / (d.totient : ℝ) := by
    rw [mass_eq_sieved, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    change (if d.Coprime 2 then (moebius d : ℝ) / (d.totient : ℝ) else 0) *
      (Real.log (root X) - Real.log d) = _
    rw [log_root hXpos]
    by_cases hc : d.Coprime 2
    · rw [weight, ite_eq_left hc, ite_eq_left hc]; ring
    · rw [ite_eq_right hc, ite_eq_right hc]; ring
  let S := (Icc 1 ⌊root X⌋₊).filter (fun d => d.Coprime 2)
  let R := (5 / 2 : ℝ) * Real.sqrt X * coeff (Real.log (2 * X)) +
    Real.log 4 * Real.sqrt (2 * X) + 2 * root (2 * X) * Real.log (2 * X) + Real.log X
  have hR_nn : 0 ≤ R := by
    have := coeff_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega) : (1 : ℝ) ≤ 2 * X))
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega) : (1 : ℝ) ≤ 2 * X)
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega) : (1 : ℝ) ≤ X)
    have : 0 ≤ root (2 * X) := by unfold root; positivity
    dsimp [R]; positivity
  have hdiff : (X : ℝ) * mass 2 (root X) - twinTarget X ≤
      ((root X + Real.log X / 3) / 2) * R := by
    have hvar : 2 * ∑ d ∈ S, |weight X d| ≤ root X + Real.log X / 3 := by
      rw [← log_root hXpos]
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num : (0 : ℝ) ≤ 2))
        (odd_log_sum_le (Nat.floor_le (by linarith : 0 ≤ root X)) hy (filter_subset _ _)
          (fun d hd he2 => by
            have := Nat.eq_one_of_dvd_coprimes (mem_filter.mp hd).2 (even_iff_two_dvd.mp he2) (dvd_refl 2)
            omega))
      intro d hd
      obtain ⟨hd1, hdy⟩ := mem_Icc.mp (mem_filter.mp hd).1
      have hle := (Nat.cast_le.mpr hdy).trans (Nat.floor_le (by linarith : 0 ≤ root X))
      have hlog := Real.log_le_log (by exact_mod_cast hd1 : (0 : ℝ) < d) hle
      have hmu : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
      rw [weight, ← log_root hXpos, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlog)]
      exact mul_le_of_le_one_left (sub_nonneg.mpr hlog) hmu
    rw [twin_exchange (by omega), hmass_eq, mul_sum, ← sum_sub_distrib]
    refine le_trans (sum_le_sum (g := fun d => |weight X d| * R) fun d hd => ?_) ?_
    · have h3 : (X : ℝ) * (weight X d / d.totient) -
          weight X d * (∑ p ∈ (twinWindow X).filter (fun p => d ∣ p + 2), Real.log p) ≤
          |weight X d| * R := by
        rw [show (X : ℝ) * (weight X d / d.totient) = weight X d * ((X : ℝ) / d.totient) by ring,
          ← mul_sub]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (twin_row_error hX300 hd) (abs_nonneg _)
      exact h3
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hvar]) hR_nn
  -- Bound R <= 0.4 * r^8 and (root X + log X / 3) / 2 <= 0.51 * r^4 using X = r^12, r >= 100
  obtain ⟨r, hr, hx', hu, hs, hL⟩ := twelfth_root (show 1 ≤ X by omega)
  have hr100 : (100 : ℝ) ≤ r := by
    rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 100) hr.le (by decide : 12 ≠ 0), ← hx']
    exact_mod_cast hX
  have hlog2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hlog2X : Real.log (2 * X) ≤ 0.57 * r := by
    have hlog100 : 12 * Real.log 100 ≤ 0.553 * 100 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow, Real.log_ten_eq]
      push_cast; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have h := Real.log_le_sub_one_of_pos (div_pos hr (by norm_num : (0 : ℝ) < 100))
    rw [Real.log_div hr.ne' (by norm_num)] at h
    have hL' : Real.log X ≤ 0.553 * r := by
      have h12 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 12)
      linarith only [hL, hlog100, h12, hr100]
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hXpos.ne')]
    linarith only [hL', hlog2, hr100]
  have h1 : 1 ≤ (1 / 100 : ℝ) * r := by linarith
  have hc_bd := coeff_bound (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega) : (1 : ℝ) ≤ 2 * X))
    h1 hlog2X
  have hsqrt2 : Real.sqrt (2 * X) ≤ (3 / 2 : ℝ) * r ^ 6 := by
    rw [← hs, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg X)]
    linarith [Nat.cast_nonneg (α := ℝ) X]
  have hroot2 : root (2 * X) ≤ (4 / 3 : ℝ) * r ^ 4 := by
    have h0 : 0 ≤ root (2 * X) := by unfold root; positivity
    rw [← pow_le_pow_iff_left₀ h0 (by positivity) (by decide : 3 ≠ 0)]
    have hc : root (2 * X) ^ 3 = ((2 * X : Nat) : ℝ) := root_cube (2 * X)
    rw [hc, show ((2 * X : Nat) : ℝ) = 2 * (X : ℝ) by push_cast; rfl, hx']
    nlinarith [pow_nonneg hr.le 12]
  have h4 : Real.log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hlogX_le : Real.log X ≤ 0.57 * r :=
    (Real.log_le_log (by exact_mod_cast hXpos) (by linarith)).trans hlog2X
  have hR_le : R ≤ 0.4 * r ^ 8 := by
    have ha : (5 / 2 : ℝ) * r ^ 6 * coeff (Real.log (2 * X)) ≤
        (5 / 2 : ℝ) * (((7 / (24 * 3.14)) * 0.57 ^ 2 + 11 / 12 * 0.57 * (1 / 100)) * r ^ 8) := by
      have := mul_le_mul_of_nonneg_left hc_bd (by positivity : 0 ≤ (5 / 2 : ℝ) * r ^ 6)
      linarith only [this]
    have hb : Real.log 4 * Real.sqrt (2 * X) ≤ 2.1 * r ^ 6 := by
      nlinarith [h4, hsqrt2, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4), Real.sqrt_nonneg (2 * X)]
    have hc' : 2 * root (2 * X) * Real.log (2 * X) ≤ 1.6 * r ^ 5 := by
      have h0 : 0 ≤ root (2 * X) := by unfold root; positivity
      have h0' : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega))
      nlinarith [hroot2, hlog2X]
    have hr2 : (10000 : ℝ) ≤ r ^ 2 := by nlinarith only [hr100]
    have hr3 : (1000000 : ℝ) ≤ r ^ 3 := by
      have := mul_le_mul_of_nonneg_left hr2 hr.le; nlinarith only [this, hr100]
    have hr4 : (100000000 : ℝ) ≤ r ^ 4 := by
      have := mul_le_mul_of_nonneg_left hr2 (by positivity : (0 : ℝ) ≤ r ^ 2); nlinarith only [this, hr2]
    have hr7 : (100000000000000 : ℝ) ≤ r ^ 7 := by
      have := mul_le_mul_of_nonneg_left hr3 (by positivity : (0 : ℝ) ≤ r ^ 4); nlinarith only [this, hr4]
    have hpow6 : r ^ 6 ≤ (1 / 10000 : ℝ) * r ^ 8 := by
      have := mul_le_mul_of_nonneg_right hr2 (pow_nonneg hr.le 6)
      linarith only [this, show r ^ 2 * r ^ 6 = r ^ 8 by ring]
    have hpow5 : r ^ 5 ≤ (1 / 1000000 : ℝ) * r ^ 8 := by
      have := mul_le_mul_of_nonneg_right hr3 (pow_nonneg hr.le 5)
      linarith only [this, show r ^ 3 * r ^ 5 = r ^ 8 by ring]
    have hpow1 : r ≤ (1 / 100000000000000 : ℝ) * r ^ 8 := by
      have := mul_le_mul_of_nonneg_right hr7 hr.le
      linarith only [this, show r ^ 7 * r = r ^ 8 by ring]
    rw [show R = (5 / 2 : ℝ) * Real.sqrt X * coeff (Real.log (2 * X)) +
        Real.log 4 * Real.sqrt (2 * X) + 2 * root (2 * X) * Real.log (2 * X) + Real.log X from rfl, hs]
    nlinarith only [ha, hb, hc', hlogX_le, hpow6, hpow5, hpow1, pow_nonneg hr.le 8]
  have hw_le : (root X + Real.log X / 3) / 2 ≤ 0.51 * r ^ 4 := by
    rw [hu]
    have hr2 : (10000 : ℝ) ≤ r ^ 2 := by nlinarith only [hr100]
    have hr3 : (1000000 : ℝ) ≤ r ^ 3 := by
      have := mul_le_mul_of_nonneg_left hr2 hr.le; nlinarith only [this, hr100]
    have hpow1 : r ≤ (1 / 1000000 : ℝ) * r ^ 4 := by
      have := mul_le_mul_of_nonneg_right hr3 hr.le
      linarith only [this, show r ^ 3 * r = r ^ 4 by ring]
    linarith only [hlogX_le, hpow1, pow_nonneg hr.le 4]
  have hprod : ((root X + Real.log X / 3) / 2) * R ≤ 0.21 * (X : ℝ) := by
    have hmul := mul_le_mul hw_le hR_le hR_nn (by positivity)
    have hcoef : 0.51 * r ^ 4 * (0.4 * r ^ 8) ≤ 0.21 * r ^ 12 := by
      have : 0 ≤ r ^ 12 := pow_nonneg hr.le 12
      linarith only [this]
    have h12 : 0.21 * r ^ 12 = 0.21 * (X : ℝ) := by rw [← hx']
    linarith only [hmul, hcoef, h12]
  have hXnn : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  linarith only [hdiff, hprod, mul_le_mul_of_nonneg_right hm hXnn]

private theorem twin_band {X : Nat} {a b l m : ℝ} {fine : Bool}
    (hX : 5046272 ≤ X) (ha : 13.09 ≤ a) (hab : a ≤ b)
    (hlo : a ^ 6 ≤ (X : ℝ)) (hhi : (X : ℝ) ≤ b ^ 6)
    (hl : 2 * Real.log b ≤ l) (hm : 3 / 4 + m ≤ mass 2 (root X))
    (hfine : fine = true →
      prices (root X) 2.49425 4.321 ≤ 0.256 * root X * (2.49425 * (Real.log (root X) - 1.59) + 4.321))
    (hfit :
      let ρ := (1 / 250 : ℝ) * (1 + 2 / 250)
      let P := if fine then 0.256 * (2.49425 * (l - 1.59) + 4.321)
               else (2.49425 * l + 4.321) * (2 / 7 + l / a ^ 2)
      let pt := (3 * l) * (1 / a ^ 4 + l / a ^ 6) / 2
      let ch := 1.7321 / a * (P + 2.17189 * l / a ^ 2)
      let lY := 3 * l + 1.1
      let ed2 := (ρ + 2 * 1.7321 * lY ^ 2 / (25 * a ^ 3)) * (lY * (ρ * (21 / 20 * l) + 1 / a ^ 2))
      0 ≤ P ∧ pt + ch ≤ m ∧ ed2 ≤ (m - pt - ch) ^ 2) :
    (3 / 4 : ℝ) * X ≤ twinTarget X := by
  have hXpos : 0 < X := by omega
  have hX300 : 300 ≤ X := by omega
  let t : ℝ := (X : ℝ) ^ (1 / 6 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hXpos) _
  have ht6 : t ^ 6 = (X : ℝ) := by
    dsimp [t]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]; norm_num
  have ht2 : t ^ 2 = root X := by
    dsimp [t, root]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]; norm_num
  have ht3 : t ^ 3 = Real.sqrt X := by
    dsimp [t]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg X)]; norm_num
  have ha_pos : 0 < a := by linarith
  have hat : a ≤ t :=
    (pow_le_pow_iff_left₀ ha_pos.le ht_pos.le (by decide : 6 ≠ 0)).mp (by rwa [ht6])
  have htb : t ≤ b :=
    (pow_le_pow_iff_left₀ ht_pos.le (by linarith) (by decide : 6 ≠ 0)).mp (by rwa [ht6])
  have hlr : Real.log (root X) ≤ l := by
    rw [← ht2, Real.log_pow]; push_cast
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log ht_pos htb) (by norm_num)).trans hl
  have hlr_nn : 0 ≤ Real.log (root X) :=
    Real.log_nonneg (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num))
  have hl_nn : 0 ≤ l := hlr_nn.trans hlr
  have hlogX : Real.log X = 3 * Real.log (root X) := by
    have := log_root hXpos; linarith
  have hlog3 : Real.log 3 ≤ 1.1 := by linarith [Real.log_three_lt_d9]
  have hlog3X : Real.log (3 * X) ≤ 3 * l + 1.1 := by
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hXpos.ne'), hlogX]
    linarith
  have hsqrt3 : Real.sqrt 3 ≤ 1.7321 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hsqrt3X : Real.sqrt (3 * X) ≤ 1.7321 * t ^ 3 := by
    rw [Real.sqrt_mul (by norm_num), ht3]
    exact mul_le_mul_of_nonneg_right hsqrt3 (Real.sqrt_nonneg X)
  have hpt : Real.log X * ((root X + Real.log X / 3) / 2) ≤
      (X : ℝ) * ((3 * l) * (1 / a ^ 4 + l / a ^ 6) / 2) := by
    have h1 : Real.log X * ((root X + Real.log X / 3) / 2) ≤
        (3 * l) * ((t ^ 2 + l) / 2) := by
      rw [hlogX, ← ht2]
      have h3 : 3 * Real.log (t ^ 2) / 3 = Real.log (t ^ 2) := by ring
      rw [h3]
      have hlr' : Real.log (t ^ 2) ≤ l := by rwa [ht2]
      have hlr_nn' : 0 ≤ Real.log (t ^ 2) := by rwa [ht2]
      nlinarith only [hlr', hlr_nn', hl_nn, sq_nonneg t]
    have h2 : (3 * l) * ((t ^ 2 + l) / 2) =
        (X : ℝ) * ((3 * l) * (1 / t ^ 4 + l / t ^ 6) / 2) := by
      rw [← ht6]; field_simp
    have h3 : 1 / t ^ 4 + l / t ^ 6 ≤ 1 / a ^ 4 + l / a ^ 6 := by gcongr
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3 * l)]) (Nat.cast_nonneg X)))
  let P := if fine then 0.256 * (2.49425 * (l - 1.59) + 4.321)
           else (2.49425 * l + 4.321) * (2 / 7 + l / a ^ 2)
  have hpr : prices (root X) 2.49425 4.321 ≤ root X * P := by
    cases hf : fine
    · simp only [P, hf]
      have hr1 : 1 ≤ root X := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
      have hw := prices_wheel (a := 2.49425) (b := 4.321) hr1 (by norm_num) (by norm_num)
      have heq : (2.49425 * Real.log (root X) + 4.321) * (2 / 7 * root X + Real.log (root X)) =
          root X * ((2.49425 * Real.log (root X) + 4.321) * (2 / 7 + Real.log (root X) / t ^ 2)) := by
        rw [← ht2]; field_simp
      refine (hw.trans_eq heq).trans ?_
      have h0 : 0 ≤ root X := by unfold root; positivity
      have ha2 : a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ha_pos.le hat 2
      have hdiv : Real.log (root X) / t ^ 2 ≤ l / a ^ 2 :=
        (div_le_div_of_nonneg_right hlr (by positivity)).trans
          (div_le_div_of_nonneg_left hl_nn (by positivity) ha2)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)) h0
    · simp only [P, hf, ite_true]
      have hg := hfine hf
      have hr0 : 0 ≤ root X := by unfold root; positivity
      nlinarith only [hg, mul_le_mul_of_nonneg_left hlr hr0]
  have hch : Real.sqrt (3 * X) * (prices (root X) 2.49425 4.321 + Real.log (root X) * 2.17189) ≤
      (X : ℝ) * (1.7321 / a * (P + 2.17189 * l / a ^ 2)) := by
    have h1 : prices (root X) 2.49425 4.321 + Real.log (root X) * 2.17189 ≤
        root X * (P + 2.17189 * l / a ^ 2) := by
      have : Real.log (root X) * 2.17189 ≤ root X * (2.17189 * l / a ^ 2) := by
        have ha2 : a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ha_pos.le hat 2
        have hle2 : Real.log (root X) * 2.17189 ≤ 2.17189 * l := by linarith
        have hstep : 2.17189 * l ≤ t ^ 2 * (2.17189 * l / a ^ 2) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          nlinarith only [ha2, hl_nn]
        exact (hle2.trans hstep).trans_eq (by rw [ht2])
      linarith only [hpr, this]
    have hP_nn : 0 ≤ P := by simpa only [P] using hfit.1
    have h2 : Real.sqrt (3 * X) * (root X * (P + 2.17189 * l / a ^ 2)) ≤
        (1.7321 * t ^ 3) * (t ^ 2 * (P + 2.17189 * l / a ^ 2)) := by
      have hr_nn : 0 ≤ root X := by rw [← ht2]; exact pow_nonneg ht_pos.le 2
      have hfac := mul_le_mul_of_nonneg_right hsqrt3X
        (mul_nonneg hr_nn (add_nonneg hP_nn (div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2.17189 by norm_num) hl_nn) (sq_nonneg a))))
      simpa only [ht2] using hfac
    have h3 : (1.7321 * t ^ 3) * (t ^ 2 * (P + 2.17189 * l / a ^ 2)) =
        (X : ℝ) * (1.7321 / t * (P + 2.17189 * l / a ^ 2)) := by
      rw [← ht6]; field_simp
    have h4 : 1.7321 / t * (P + 2.17189 * l / a ^ 2) ≤
        1.7321 / a * (P + 2.17189 * l / a ^ 2) := by gcongr
    exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans
      (h2.trans (h3.le.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg X))))
  let ρ : ℝ := (1 / 250 : ℝ) * (1 + 2 / 250)
  have hed : twinLoss X (1 / 250) ≤
      (X : ℝ) * (m - (3 * l) * (1 / a ^ 4 + l / a ^ 6) / 2 -
        1.7321 / a * (P + 2.17189 * l / a ^ 2)) := by
    have he_nn : 0 ≤ m - (3 * l) * (1 / a ^ 4 + l / a ^ 6) / 2 -
        1.7321 / a * (P + 2.17189 * l / a ^ 2) := by
      have hsub : (3 * l) * (1 / a ^ 4 + l / a ^ 6) / 2 +
          1.7321 / a * (P + 2.17189 * l / a ^ 2) ≤ m := by
        simpa only [P] using hfit.2.1
      linarith only [hsub]
    rw [twinLoss, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hrad : radius (1 / 250) = ρ := by unfold radius; norm_num [ρ]
    have hpb : primeBound (3 * X) ρ ≤
        (X : ℝ) * (ρ + 2 * 1.7321 * (3 * l + 1.1) ^ 2 / (25 * a ^ 3)) := by
      unfold primeBound psiCost
      have hlog3X_nn : 0 ≤ Real.log (3 * X) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * X by omega))
      have hsq : Real.log (3 * X) ^ 2 ≤ (3 * l + 1.1) ^ 2 :=
        pow_le_pow_left₀ hlog3X_nn hlog3X 2
      have h1 : 2 * (Real.sqrt (3 * X) * Real.log (3 * X) ^ 2 / 25) ≤
          2 * (1.7321 * t ^ 3 * (3 * l + 1.1) ^ 2 / 25) := by gcongr
      have h2 : 2 * (1.7321 * t ^ 3 * (3 * l + 1.1) ^ 2 / 25) =
          (X : ℝ) * (2 * 1.7321 * (3 * l + 1.1) ^ 2 / (25 * t ^ 3)) := by
        rw [← ht6]; field_simp
      have h3 : 2 * 1.7321 * (3 * l + 1.1) ^ 2 / (25 * t ^ 3) ≤
          2 * 1.7321 * (3 * l + 1.1) ^ 2 / (25 * a ^ 3) := by gcongr
      push_cast at h1 ⊢
      linarith only [h1, h2.le, mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg X)]
    have hsb : twinSquareBound X ρ ≤ (X : ℝ) * (ρ * (21 / 20 * l) + 1 / a ^ 2) := by
      unfold twinSquareBound
      have h1 : root X ^ 2 = (X : ℝ) * (1 / t ^ 2) := by
        rw [← ht2, ← ht6]; field_simp
      have h2 : 1 / t ^ 2 ≤ 1 / a ^ 2 := by gcongr
      have h3 : (X : ℝ) * ρ * (21 / 20 * (Real.log X / 3)) ≤
          (X : ℝ) * (ρ * (21 / 20 * l)) := by
        rw [hlogX, show 3 * Real.log (root X) / 3 = Real.log (root X) by ring]
        nlinarith only [hlr, Nat.cast_nonneg (α := ℝ) X, show (0 : ℝ) < ρ by norm_num [ρ]]
      linarith only [h1, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg X), h3]
    have hlog3X_nn : 0 ≤ Real.log (3 * X) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * X by omega))
    have hsb_nn : 0 ≤ twinSquareBound X ρ := by
      unfold twinSquareBound
      have : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
      positivity
    rw [hrad]
    have hprod := mul_le_mul hpb (mul_le_mul hlog3X hsb hsb_nn (by positivity))
      (mul_nonneg hlog3X_nn hsb_nn) (by positivity)
    rw [mul_pow]
    have hsqX : (X : ℝ) ^ 2 * ((ρ + 2 * 1.7321 * (3 * l + 1.1) ^ 2 / (25 * a ^ 3)) *
        ((3 * l + 1.1) * (ρ * (21 / 20 * l) + 1 / a ^ 2))) ≤
        (X : ℝ) ^ 2 * (m - (3 * l) * (1 / a ^ 4 + l / a ^ 6) / 2 -
          1.7321 / a * (P + 2.17189 * l / a ^ 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left (by simpa only [P, ρ] using hfit.2.2) (sq_nonneg (X : ℝ))
    linarith only [hprod, hsqX]
  have hsm := twin_large_smooth hX
  have herr := (abs_le.mp (twin_error_abs hX300 (δ := 1 / 250) (by norm_num) (by norm_num))).1
  have hoc := twinTarget_ge_openClosed (show 128 ≤ X by omega)
  have hmX := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) X)
  linarith only [hsm, herr, hoc, hpt, hch, hed, hmX]

private theorem log_le_of_pow {b : Nat} {k : Nat} (hb : 1 ≤ b)
    (hk : Conjectures.Goldbach.GmUnsmoothPsiApAux.logHi b ≤ k) :
    2 * Real.log b ≤ (2 * k : ℝ) / 1000000 := by
  have h := (MassCheck.log_bounds hb).2.trans (Nat.cast_le.mpr hk)
  unfold MassCheck.L at h
  linarith

private theorem prices_fine_of_le {X : Nat} (hlo : 5046272 ≤ X) (hhi : X ≤ 156 ^ 6) :
    prices (root X) 2.49425 4.321 ≤
      0.256 * root X * (2.49425 * (Real.log (root X) - 1.59) + 4.321) := by
  have hr0 : 0 ≤ root X := by unfold root; positivity
  apply TwinRamp.Price170.prices_fine_all
  · rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 171) hr0 (by decide : 3 ≠ 0), root_cube]
    exact_mod_cast (show 171 ^ 3 ≤ X by omega)
  · rw [← pow_lt_pow_iff_left₀ hr0 (by norm_num : (0 : ℝ) ≤ 24576) (by decide : 3 ≠ 0), root_cube]
    exact_mod_cast (show X < 24576 ^ 3 by omega)

theorem twin_large {X : Nat} (hX : 5046272 ≤ X) : (3 / 4 : ℝ) * X ≤ twinTarget X := by
  rcases le_total X (100 ^ 6) with hu | hl
  · have hm : 3 / 4 + 0.57 ≤ mass 2 (root X) := by
      have hr0 : 0 ≤ root X := by unfold root; positivity
      have h1 := MassCheck.mass_fine (by decide : Even 2) (y := root X)
        (by
          rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 5) hr0 (by decide : 3 ≠ 0), root_cube]
          exact_mod_cast (show 5 ^ 3 ≤ X by omega))
        (by
          rw [← pow_le_pow_iff_left₀ hr0 (by norm_num : (0 : ℝ) ≤ 10000) (by decide : 3 ≠ 0), root_cube]
          exact_mod_cast (show X ≤ 10000 ^ 3 by omega))
      linarith
    have hfp := fun (_ : true = true) => prices_fine_of_le hX (by omega)
    rcases le_total X (14 ^ 6) with hb | ha
    · exact twin_band hX (a := 13.09) (b := 14) (l := 5.279) (m := 0.57) (fine := true)
        (by norm_num) (by norm_num)
        (by have h1 : (5046272 : ℝ) ≤ X := by exact_mod_cast hX
            have h2 : (13.09 : ℝ) ^ 6 ≤ 5046272 := by norm_num
            linarith only [h1, h2]) (by exact_mod_cast hb)
        ((log_le_of_pow (by decide) (by decide +kernel : logHi 14 ≤ 2639500)).trans (by norm_num))
        hm hfp (by norm_num)
    rcases le_total X (16 ^ 6) with hb | ha
    · exact twin_band hX (a := 14) (b := 16) (l := 5.546) (m := 0.57) (fine := true)
        (by norm_num) (by norm_num)
        (by exact_mod_cast ha) (by exact_mod_cast hb)
        ((log_le_of_pow (by decide) (by decide +kernel : logHi 16 ≤ 2773000)).trans (by norm_num))
        hm hfp (by norm_num)
    rcases le_total X (20 ^ 6) with hb | ha
    · exact twin_band hX (a := 16) (b := 20) (l := 5.992) (m := 0.57) (fine := true)
        (by norm_num) (by norm_num)
        (by exact_mod_cast ha) (by exact_mod_cast hb)
        ((log_le_of_pow (by decide) (by decide +kernel : logHi 20 ≤ 2996000)).trans (by norm_num))
        hm hfp (by norm_num)
    rcases le_total X (30 ^ 6) with hb | ha
    · exact twin_band hX (a := 20) (b := 30) (l := 6.803) (m := 0.57) (fine := true)
        (by norm_num) (by norm_num)
        (by exact_mod_cast ha) (by exact_mod_cast hb)
        ((log_le_of_pow (by decide) (by decide +kernel : logHi 30 ≤ 3401500)).trans (by norm_num))
        hm hfp (by norm_num)
    exact twin_band hX (a := 30) (b := 100) (l := 9.211) (m := 0.57) (fine := true)
      (by norm_num) (by norm_num)
      (by exact_mod_cast ha) (by exact_mod_cast hu)
      ((log_le_of_pow (by decide) (by decide +kernel : logHi 100 ≤ 4605500)).trans (by norm_num))
      hm hfp (by norm_num)
  rcases le_total X (128 ^ 6) with hu | hl
  · have hm : 3 / 4 + 0.56 ≤ mass 2 (root X) := by
      have hr0 : 0 ≤ root X := by unfold root; positivity
      have h1 := MassCheck.mass_through_65535 (by decide : Even 2) (y := root X)
        (by
          rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 5) hr0 (by decide : 3 ≠ 0), root_cube]
          exact_mod_cast (show 5 ^ 3 ≤ X by omega))
        (by
          rw [← pow_le_pow_iff_left₀ hr0 (by norm_num : (0 : ℝ) ≤ 65535) (by decide : 3 ≠ 0), root_cube]
          exact_mod_cast (show X ≤ 65535 ^ 3 by omega))
      linarith
    exact twin_band hX (a := 100) (b := 128) (l := 9.705) (m := 0.56) (fine := true)
      (by norm_num) (by norm_num)
      (by exact_mod_cast hl) (by exact_mod_cast hu)
      ((log_le_of_pow (by decide) (by decide +kernel : logHi 128 ≤ 4852500)).trans (by norm_num))
      hm (fun _ => prices_fine_of_le hX (by omega)) (by norm_num)
  rcases le_total X (10000 ^ 6) with hu | hl
  · have hm : 3 / 4 + 0.45 ≤ mass 2 (root X) := by
      have hr0 : 0 ≤ root X := by unfold root; positivity
      have h1 := MassTail.mass_two_tail (x := root X) (by
        rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 16384) hr0 (by decide : 3 ≠ 0), root_cube]
        exact_mod_cast (show 16384 ^ 3 ≤ X by omega))
      linarith
    rcases le_total X (156 ^ 6) with hb | ha
    · exact twin_band hX (a := 128) (b := 156) (l := 10.100) (m := 0.45) (fine := true)
        (by norm_num) (by norm_num)
        (by exact_mod_cast hl) (by exact_mod_cast hb)
        ((log_le_of_pow (by decide) (by decide +kernel : logHi 156 ≤ 5050000)).trans (by norm_num))
        hm (fun _ => prices_fine_of_le hX hb) (by norm_num)
    rcases le_total X (300 ^ 6) with hb | ha
    · exact twin_band hX (a := 156) (b := 300) (l := 11.408) (m := 0.45) (fine := false)
        (by norm_num) (by norm_num)
        (by exact_mod_cast ha) (by exact_mod_cast hb)
        ((log_le_of_pow (by decide) (by decide +kernel : logHi 300 ≤ 5704000)).trans (by norm_num))
        hm (by simp) (by norm_num)
    rcases le_total X (1000 ^ 6) with hb | ha
    · exact twin_band hX (a := 300) (b := 1000) (l := 13.816) (m := 0.45) (fine := false)
        (by norm_num) (by norm_num)
        (by exact_mod_cast ha) (by exact_mod_cast hb)
        ((log_le_of_pow (by decide) (by decide +kernel : logHi 1000 ≤ 6908000)).trans (by norm_num))
        hm (by simp) (by norm_num)
    exact twin_band hX (a := 1000) (b := 10000) (l := 18.421) (m := 0.45) (fine := false)
      (by norm_num) (by norm_num)
      (by exact_mod_cast ha) (by exact_mod_cast hu)
      ((log_le_of_pow (by decide) (by decide +kernel : logHi 10000 ≤ 9210500)).trans (by norm_num))
      hm (by simp) (by norm_num)
  exact twin_explicit_large (by omega)

end ExplicitAndBands
end
end TwinRamp.Large
