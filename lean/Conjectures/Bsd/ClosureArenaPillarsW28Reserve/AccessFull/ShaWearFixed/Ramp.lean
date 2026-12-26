import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W5OpAndGaugeAnchors
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Buckets

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Ported for Goldbach-Proofs by BSD-upstreamport.
Source: openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
  `OAI/NumberTheory/ShaFiniteness/Gauge/{Ramp,Widen,Short}.lean`, the upstream stamp
  menu file `Menu.lean`, and `OAI/NumberTheory/ShaFiniteness/Fee/Value.lean`.

# Faithful gauge ramps

Faithful (non-vacuous) replacements for the ramp layer used by the prior
`ShaInitialWear.GaugeOpeningFacts` chain (refuted in `ShaWearFixed.AuditOldFacts`):

* `Ramp.order`, `Ramp.l`, `Ramp.Eligible` are the verbatim upstream notions
  (no free `order`/`colOrder` parameters), with `slack` built on the fixed
  `scriptRdLogFixed` (`log |disc K| / [K : Q]`).
* `Ramp.probe` is the verbatim upstream probe (`A := G 0`, `B` the two-sided
  inverse, `extra := image (G i * B) (range (finrank + 1))`); no free probe data.
* `shorten` is the verbatim upstream `Fee.shorten` (it *decreases* the thickness).
* `GaugeOpening` is the verbatim upstream `Opening` (bounding the specific ramp
  fee `fee (r.fee h)` for eligible ramps), not the existential merged `Opening`.

Proved here (no placeholders): `Ramp.fits_slot` (from `padding`), `Ramp.valid_top`,
`CabinetFacts.fee_ordinary`, `CabinetFacts.fee_extra`, Stamp/`CoreStamp` arithmetic.
The hyperfinite buckets come from `ShaWearFixed.Buckets` (merged germ kit only).
-/

noncomputable section

namespace Conjectures.Bsd.ShaWearFixed

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.Fixed (scriptRdLogFixed)

/-! ## 1. Stamp arithmetic (verbatim upstream `Menu.lean`) -/

namespace StampFacts

variable (s : Stamp)

theorem width_pos : 0 < s.width := mul_pos s.t_pos s.toBand.ell_pos

theorem nu_pos : 0 < s.nu := mul_pos s.t_pos s.toBand.mu_pos

theorem rate_pos : 0 < s.rate := div_pos (nu_pos s) (width_pos s)

theorem rate_mul : s.rate * s.width = s.nu := div_mul_cancel₀ _ (width_pos s).ne'

theorem rate_eq : s.rate = s.toBand.mu / s.toBand.ell := by
  unfold Stamp.rate Stamp.nu Stamp.width Band.mu
  exact mul_div_mul_left _ _ s.t_pos.ne'

theorem thin_refl : s.Thin s := ⟨rfl, le_rfl⟩

variable {s}

theorem thin_trans {v u : Stamp} (h : s.Thin v) (k : v.Thin u) : s.Thin u :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem thin_width_le {v : Stamp} (h : s.Thin v) : s.width ≤ v.width := by
  unfold Stamp.width
  rw [h.1]
  exact mul_le_mul_of_nonneg_right h.2 v.toBand.ell_pos.le

theorem thin_rate {v : Stamp} (h : s.Thin v) : s.rate = v.rate := by
  rw [rate_eq s, rate_eq v, h.1]

/-- Verbatim `CoreStamp.width`. -/
theorem core_width (h : CoreStamp s) : s.width ≤ s.t := by
  have e : s.toBand.ell = 1 / 10 := h.2
  unfold Stamp.width
  rw [e]
  linarith [s.t_pos]

/-- Verbatim `CoreStamp.nu`. -/
theorem core_nu (h : CoreStamp s) : s.nu ≤ 1 := by
  have e : s.a = s.t := h.1
  have hb : 0 < s.b := s.toBand.pos'
  unfold Stamp.nu
  rw [e, mul_sub, mul_inv_cancel₀ s.t_pos.ne']
  have : 0 ≤ s.t * s.b⁻¹ := mul_nonneg s.t_pos.le (inv_nonneg.mpr hb.le)
  linarith

end StampFacts

/-! ## 2. Slack on the fixed log-root discriminant (verbatim `Ramp.slack`) -/

theorem rdLogFixed_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ scriptRdLogFixed K := by
  unfold scriptRdLogFixed
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
  have h2 : (((|NumberField.discr K| : ℤ)) : ℝ) = |((NumberField.discr K : ℤ) : ℝ)| :=
    Int.cast_abs
  rw [← h2]
  exact_mod_cast h1

/-- Verbatim `Gauge.Ramp.slack`, over the fixed `rdLog`. -/
def slack (D : Script) : ℝ := (1 + scriptRdLogFixed D.K)⁻¹

theorem slack_pos (D : Script) : 0 < slack D :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (rdLogFixed_nonneg D.K))

theorem slack_le (D : Script) : slack D ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (rdLogFixed_nonneg D.K))

/-! ## 3. Verbatim `Fee.shorten` (decreases the thickness) -/

def shorten (δ : ℝ) : Option Stamp → Option Stamp
  | none => none
  | some s => if h : δ < s.t then some { s with t := s.t - δ, t_pos := by linarith } else none

/-! ## 4. Ramps (verbatim `Gauge/Ramp.lean`, `Gauge/Widen.lean`) -/

namespace Ramp

variable {D : Script} {g : ShaAvArenaV2.Gauge D} (r : GaugeRamp D g)

/-- Verbatim `Ramp.order := Slot.m (std r.slot) D.n`. -/
def order : Hy ℕ := hyMap (fun n : ℕ => r.slot.m n) D.n

/-- Column threshold at a standard bucket index. -/
def thinOrder (b n : ℕ) : ℕ :=
  if hb : b < r.N then (r.thinner ⟨b, hb⟩).elim 0 (fun s => s.m n) else 0

/-- Verbatim `Ramp.l` (thinner order by column, through `bucket r.N g.J`). -/
def l (j : HFin g.J) : Hy ℕ :=
  hyMap₂ (thinOrder r) (hval (@Buckets.bucket r.N r.pos g.J j)) D.n

/-- Verbatim `Ramp.Eligible`. -/
structure Eligible : Prop where
  core : CoreStamp r.slot
  padding : 2 * order r ≤ g.J
  dvd : std r.N ∣ g.J
  mono {j j' : HFin g.J} : hval j ≤ hval j' → l r j ≤ l r j'
  edge {j : HFin g.J} : g.J ≤ 2 * hval j → l r j = order r
  ramp {j j' : HFin g.J} : hval j ≤ hval j' →
    hnatToReal (l r j') - hnatToReal (l r j) ≤
      hnatToReal (hval j') - hnatToReal (hval j) + std (slack D) * hnatToReal (order r)

/-- Verbatim `Ramp.bands := icomp (bucket r.N g.J) (hpGet g.port)`. -/
def bands : Arr D.S (HFin (std r.N)) :=
  Buckets.arrComp (@Buckets.bucket r.N r.pos g.J) (Pas.hpGet g.port)

open Classical in
/-- Verbatim `Ramp.probe`. -/
def probe {B : D.Bop} (h : ShaInitialV2.W5.GaugeExt.OK g B) : FeeProbe D where
  N := r.N
  block := bands r
  thinner := r.thinner
  A := g.G 0
  B := B
  extra := Finset.image (fun i => g.G i * B) (Finset.range (Module.finrank ℚ D.K + 1))
  okA σ := ⟨h.Ggood 0 σ, h.Gpure 0 σ⟩
  okB σ := ⟨h.Bgood σ, h.Bpure σ⟩
  okExtra x hx := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact fun σ => ⟨h.extraGood i σ, h.extraPure i σ⟩
  inv₁ br := congrFun h.BG br
  inv₂ br := congrFun h.GB br

/-- Verbatim `Ramp.fee`. -/
def fee {B : D.Bop} (h : ShaInitialV2.W5.GaugeExt.OK g B) : Fee D := ⟨r.slot, some (probe r h)⟩

theorem mem_top (s : Stamp) : s ∈ (⊤ : Menu) := trivial

/-- Verbatim `Ramp.valid_top`. -/
theorem valid_top {B : D.Bop} (h : ShaInitialV2.W5.GaugeExt.OK g B) : (fee r h).Valid ⊤ where
  mem := mem_top _
  thinner hp := by
    cases hp
    exact fun i s he => ⟨mem_top _, r.thin i s he⟩

/-- Verbatim `Ramp.delta`. -/
def delta : ℝ := 2 * slack D * r.slot.t

/-- Verbatim `Ramp.wider := Fee.shorten r.delta ∘ r.thinner`. -/
def wider : Fin r.N → Option Stamp := shorten (delta r) ∘ r.thinner

theorem delta_pos : 0 < delta r :=
  mul_pos (mul_pos (by norm_num) (slack_pos D)) r.slot.t_pos

end Ramp

/-! ## 5. `fits_slot` from `padding` (verbatim `Ramp.fits_slot`, proved over pure germs) -/

section FitsSlot

theorem hnatToReal_nonneg (x : Hy ℕ) : (0 : Hy ℝ) ≤ hnatToReal x := by
  obtain ⟨j, x', rfl⟩ := hy_single_germ x
  change hyPred₂ (· ≤ ·) (std (0 : ℝ)) (hyMap (fun k : ℕ => (k : ℝ)) (germ j x'))
  rw [← germ_const j (0 : ℝ), hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)

theorem one_lt_n (D : Script) : (1 : Hy ℝ) < hnatToReal D.n := by
  have hl := D.fits.large
  unfold Growth.Much Growth.Grow at hl
  simp only [not_exists, not_le] at hl
  have h0 := hl 0
  rw [pow_zero, abs_one, mul_one] at h0
  rwa [abs_of_nonneg (hnatToReal_nonneg D.n)] at h0

theorem std_two : std (2 : ℝ) = (2 : Hy ℝ) := by
  have e : (2 : Hy ℝ) = std ((2 : ℕ) : ℝ) := rfl
  rw [e, Nat.cast_ofNat]

theorem std_two_pow (k : ℕ) : std ((2 : ℝ) ^ k) = (2 : Hy ℝ) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, std_mul, ih, std_two]

theorem std_mul_le_of_padding {D : Script} {g : ShaAvArenaV2.Gauge D} (r : GaugeRamp D g)
    (h : 2 * Ramp.order r ≤ g.J) :
    std r.slot.t * hnatToReal D.n ≤ hnatToReal g.J := by
  obtain ⟨j, x, y, hx, hy⟩ := hy_pair_germ D.n g.J
  have h' : hyPred₂ (· ≤ ·) (hyMap₂ (· * ·) (std (2 : ℕ))
      (hyMap (fun n : ℕ => r.slot.m n) D.n)) g.J := h
  rw [← hx, ← hy, ← germ_const j (2 : ℕ), hyMap_germ, hyMap₂_germ] at h'
  have h'' := (hyPred₂_iff (· ≤ ·)).mp h'
  rw [← hx, ← hy]
  change hyPred₂ (· ≤ ·) (hyMap₂ (· * ·) (std r.slot.t)
      (hyMap (fun k : ℕ => (k : ℝ)) (germ j x))) (hyMap (fun k : ℕ => (k : ℝ)) (germ j y))
  rw [← germ_const j r.slot.t, hyMap_germ, hyMap_germ, hyMap₂_germ]
  refine (hyPred₂_iff (· ≤ ·)).mpr (h''.mono fun i hi => ?_)
  have h1 : ((x i : ℕ) : ℝ) * r.slot.t ≤ (r.slot.m (x i) : ℝ) := Nat.le_ceil _
  have h3 : 2 * (r.slot.m (x i) : ℝ) ≤ (y i : ℝ) := by exact_mod_cast hi
  have h4 : (0 : ℝ) ≤ (r.slot.m (x i) : ℝ) := Nat.cast_nonneg _
  linarith

/-- Verbatim `Gauge.Ramp.fits_slot`: eligible ramps fit inside the gauge window. -/
theorem Ramp.fits_slot {D : Script} {g : ShaAvArenaV2.Gauge D} (r : GaugeRamp D g)
    (h : Ramp.Eligible r) : r.slot.t ≤ sts (hnatToReal g.J / hnatToReal D.n) := by
  have hn : (0 : Hy ℝ) < hnatToReal D.n := lt_trans zero_lt_one (one_lt_n D)
  have hl : std r.slot.t ≤ hnatToReal g.J / hnatToReal D.n := by
    rw [le_div_iff₀ hn]
    exact std_mul_le_of_padding r h.padding
  obtain ⟨k, hk⟩ := g.fits
  have e1 : max 2 |(2 : Hy ℝ)| = 2 := by
    rw [abs_of_pos two_pos, max_self]
  rw [e1, abs_of_nonneg (hnatToReal_nonneg _), abs_of_nonneg (hnatToReal_nonneg _)] at hk
  have hJ : hnatToReal g.J / hnatToReal D.n ≤ std ((2 : ℝ) ^ k) := by
    rw [div_le_iff₀ hn, std_two_pow]
    exact hk
  have hbdd : BddAbove {a : ℝ | EmbedStd.up a ≤ hnatToReal g.J / hnatToReal D.n} := by
    refine ⟨(2 : ℝ) ^ k, fun a ha => ?_⟩
    have ha' : std a ≤ std ((2 : ℝ) ^ k) := le_trans ha hJ
    exact std_strictMono.le_iff_le.mp ha'
  unfold sts
  exact le_csSup hbdd hl

end FitsSlot

/-! ## 6. Cabinet fee evaluation (verbatim `Fee/Value.lean`) -/

namespace CabinetFacts

variable {D : Script} (C : Cabinet D)

theorem fee_ordinary (s : C.menu) : C.fee (Fee.ordinary s.val) = C.ordinary s := by
  have hv : (Fee.ordinary s.val : Fee D).Valid C.menu :=
    ShaInitialV2.W5.FeeExt.valid_ordinary s.prop
  rw [Cabinet.fee, dite_eq_left hv]
  rfl

theorem fee_extra {s : C.menu} {p : FeeProbe D} (hv : (⟨s.val, some p⟩ : Fee D).Valid C.menu) :
    C.fee ⟨s.val, some p⟩ = C.extra s p := by
  rw [Cabinet.fee, dite_eq_left hv]
  rfl

end CabinetFacts

/-! ## 7. Verbatim upstream `Opening` (specific ramp fee, eligible ramps only) -/

/-- Verbatim `OAI.NumberTheory.ShaFiniteness.Opening`. -/
structure GaugeOpening (C : ℝ) (D : Script) (fee : Fee D → ℝ) : Prop where
  ordinary {s : Stamp} : CoreStamp s → fee (Fee.ordinary s) ≤ C * s.t
  ramp (g : ShaAvArenaV2.Gauge D) {B : D.Bop} (h : ShaInitialV2.W5.GaugeExt.OK g B)
    (r : GaugeRamp D g) : Ramp.Eligible r → fee (Ramp.fee r h) ≤ C * sts (hnatToReal g.J / hnatToReal D.n)

end Conjectures.Bsd.ShaWearFixed
