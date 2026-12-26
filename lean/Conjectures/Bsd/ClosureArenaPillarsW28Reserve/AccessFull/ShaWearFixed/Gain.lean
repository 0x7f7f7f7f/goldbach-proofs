import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Ramp
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse01
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.CabinetFull

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Ported for Goldbach-Proofs by BSD-upstreamport.
Source: openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
  `OAI/NumberTheory/ShaFiniteness/Gauge/Gain.lean`, the upstream plate width file
  (`Plate.capacity`, `Plate.Good`, `Plate.good_can`), the upstream full-plate file
  (`Plate.enf_eq`, `Stamp.ram_eq_zero`), and `OAI/NumberTheory/RankCircuits/Place/API.lean`
  (`cp_norm_int_unit`, `Unram.diffLog_eq`, `cofinite_unram`; inline copy of the merged
  `ClosurePlaceCpNorm`/`ClosurePlaceCpNormUnit` proofs).

# Gain comparing lattices

Faithful `bad`, `bleed`, `gain` (no free `gain` parameter, unlike the prior
`ShaInitialWear.GaugeOpeningFacts.gain`), with the upstream price/gain identities
`Plate.price_gain`, `Plate.price_gain_can`, `CabinetFull.price_gain` *proved* over the merged
`ClosureShaAvImpossibleV1` plates via `ClosureShaOpsSweetspotV2.FR02WcExtra.deg_modify_sum`.
-/

noncomputable section

namespace Conjectures.Bsd.ShaWearFixed

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace CabinetFactsFull

variable {D : Script} (C : CabinetFull D)

theorem fee_ordinary (s : C.menu) : C.fee (Fee.ordinary s.val) = C.ordinary s := by
  have hv : (Fee.ordinary s.val : Fee D).Valid C.menu :=
    ShaInitialV2.W5.FeeExt.valid_ordinary s.prop
  rw [CabinetFull.fee, dite_eq_left hv]
  rfl

theorem fee_extra {s : C.menu} {p : FeeProbe D} (hv : (⟨s.val, some p⟩ : Fee D).Valid C.menu) :
    C.fee ⟨s.val, some p⟩ = C.extra s p := by
  rw [CabinetFull.fee, dite_eq_left hv]
  rfl

end CabinetFactsFull

/-! ## 1. Unramified primes (verbatim `Place/API.lean`) -/

section Unram

local instance primeFactW (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Integer form of upstream `norm_rat_aux`, stated over a generic prime instance. -/
theorem norm_int_aux_w (q : ℕ) [Fact q.Prime] (x : ℤ) :
    ‖(x : PadicComplex q)‖ = ‖(x : Padic q)‖ := by
  have h := norm_algebraMap (PadicComplex q) (x : Padic q)
  rw [map_intCast, norm_one, mul_one] at h
  exact h

theorem cp_norm_int_w (p : Nat.Primes) (x : ℤ) :
    ‖(x : ShaAvCoarseV1.Cp p)‖ = ‖(x : Padic p.val)‖ :=
  norm_int_aux_w p.val x

theorem cp_norm_int_unit_w {p : Nat.Primes} {x : ℤ} :
    ‖(x : ShaAvCoarseV1.Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x := by
  rw [cp_norm_int_w, Padic.norm_intCast_eq_one_iff,
    isCoprime_comm, (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]

/-- Verbatim `Unram.diffLog_eq`. -/
theorem diffLog_eq_zero {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (h : ShaAvCoarseV1.Unram K p) : ShaAvCoarseV1.diffLog K p = 0 := by
  have hn : ‖((NumberField.discr K : ℤ) : ShaAvCoarseV1.Cp p)‖ = 1 := cp_norm_int_unit_w.mpr h
  unfold ShaAvCoarseV1.diffLog
  simp [hn]

/-- Verbatim `Stamp.ram_eq_zero`. -/
theorem ram_eq_zero (s : Stamp) {D : Script} {q : Nat.Primes}
    (h : ShaAvCoarseV1.Unram D.K q) : s.ram D q = 0 := by
  unfold Stamp.ram
  rw [diffLog_eq_zero h, mul_zero, zero_div]

/-- Verbatim `cofinite_unram` (finite form). -/
theorem finite_ramified (K : Type) [Field K] [NumberField K] :
    {p : Nat.Primes | ¬ ShaAvCoarseV1.Unram K p}.Finite := by
  have hd : (NumberField.discr K).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)
  refine Set.Finite.subset ((Finset.finite_toSet (Nat.divisors (NumberField.discr K).natAbs)).preimage
    (fun a _ b _ hab => Subtype.ext hab)) ?_
  intro p hp
  have hp' : (p.val : ℤ) ∣ NumberField.discr K := by
    by_contra hc
    exact (hp : ¬ ShaAvCoarseV1.Unram K p) hc
  simp only [Set.mem_preimage, Finset.mem_coe, Nat.mem_divisors]
  exact ⟨Int.ofNat_dvd_left.mp hp', hd⟩

end Unram

/-- Verbatim `bad`: the ramified primes. -/
def bad (D : Script) : Finset Nat.Primes := (finite_ramified D.K).toFinset

theorem mem_bad {D : Script} (p : Nat.Primes) : p ∈ bad D ↔ ¬ ShaAvCoarseV1.Unram D.K p :=
  Set.Finite.mem_toFinset _

/-! ## 2. Plate width, goodness, and gain (verbatim) -/

namespace PlateFacts

variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp} (P : Plate D W s)

/-- Verbatim `Plate.capacity`. -/
def capacity : ℝ := s.rate * P.obj.vol

/-- Verbatim `Plate.Good`: finite degree in the slot, independent of width. -/
def Good (X : P.obj.Cut) : Prop := (P.can 0).Good X

theorem rational_id (w w' : ℝ) : (P.can w).Rational (P.can w') P.obj.id :=
  ⟨_, P.fee_id w w'⟩

/-- Verbatim `Plate.good_can`. -/
theorem good_can (w : ℝ) {X : P.obj.Cut} : (P.can w).Good X ↔ Good P X := by
  constructor <;> intro h
  · rw [← Stage.Obj.Hom.id_map X]
    exact WC.Bundle.Rational.map' (rational_id P w 0) h
  · rw [← Stage.Obj.Hom.id_map X]
    exact WC.Bundle.Rational.map' (rational_id P 0 w) h

/-- Verbatim `Plate.enf_eq`. -/
theorem enf_eq {u : FinPlace D.K} (hu : ShaAvCoarseV1.Unram D.K u.1) : P.enf u = P.base u :=
  le_antisymm (by simpa [ram_eq_zero s hu, Tower.Lat.down_zero] using P.ram u) (P.le_enf u)

/-- Verbatim `Plate.bleed`. -/
def bleed (L : ∀ u : FinPlace D.K, (P.loc u).Lat) (X : P.obj.Cut) (p : Nat.Primes) : ℝ :=
  ∑ v : VPlace D.K p, scriptWt D ⟨p, v⟩ * (P.red ⟨p, v⟩ X).idx (P.enf ⟨p, v⟩) (L ⟨p, v⟩)

/-- Verbatim `Plate.gain`. -/
def gain (L : ∀ u : FinPlace D.K, (P.loc u).Lat) (X : P.obj.Cut) : ℝ :=
  ∑ p ∈ bad D, bleed P L X p

/-- Verbatim `Plate.price_gain`. -/
theorem price_gain {X : P.obj.Cut} (h : Good P X) (w : ℝ) (L : ∀ u : FinPlace D.K, (P.loc u).Lat)
    (i : ∀ᶠ u in cofinite, L u = P.base u)
    (e : ∀ u : FinPlace D.K, ShaAvCoarseV1.Unram D.K u.1 → L u = P.enf u) :
    (P.sep w).price X = ((P.can w).modify L i).price X + gain P L X := by
  classical
  have ht : ∀ u : FinPlace D.K,
      u ∉ (bad D).sigma (fun p => (Finset.univ : Finset (VPlace D.K p))) →
      ShaAvCoarseV1.Unram D.K u.1 := by
    intro u hu
    have hb : u.1 ∉ bad D := fun hb => hu (Finset.mem_sigma.mpr ⟨hb, Finset.mem_univ _⟩)
    simpa [mem_bad] using hb
  have gc : (P.can w).Good X := (good_can P w).mpr h
  have h1 := WC.Bundle.deg_modify_sum (P.can w) P.enf P.enf_fin
    ((bad D).sigma (fun p => (Finset.univ : Finset (VPlace D.K p))))
    (fun u hu => enf_eq P (ht u hu)) X
  have h2 := WC.Bundle.deg_modify_sum (P.can w) L i
    ((bad D).sigma (fun p => (Finset.univ : Finset (VPlace D.K p))))
    (fun u hu => (e u (ht u hu)).trans (enf_eq P (ht u hu))) X
  rw [gc.price, ← WithBot.coe_add] at h1 h2
  have p1 := WC.Bundle.price_eq _ h1
  have p2 := WC.Bundle.price_eq _ h2
  have hg : gain P L X = ∑ v ∈ (bad D).sigma (fun p => (Finset.univ : Finset (VPlace D.K p))),
      scriptWt D v * ((P.can w).red v X).idx (P.enf v) (L v) :=
    (Finset.sum_sigma (bad D) (fun p => (Finset.univ : Finset (VPlace D.K p)))
      (fun v => scriptWt D v * ((P.can w).red v X).idx (P.enf v) (L v))).symm
  have hsum : ∑ v ∈ (bad D).sigma (fun p => (Finset.univ : Finset (VPlace D.K p))),
        scriptWt D v * ((P.can w).red v X).idx (P.enf v) ((P.can w).base v) =
      ∑ v ∈ (bad D).sigma (fun p => (Finset.univ : Finset (VPlace D.K p))),
          scriptWt D v * ((P.can w).red v X).idx (L v) ((P.can w).base v) +
        ∑ v ∈ (bad D).sigma (fun p => (Finset.univ : Finset (VPlace D.K p))),
          scriptWt D v * ((P.can w).red v X).idx (P.enf v) (L v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e1 := Tower.Sub.idx_add ((P.can w).red v X) (P.enf v) (L v) ((P.can w).base v)
    rw [← e1]
    ring
  show ((P.can w).modify P.enf P.enf_fin).price X = ((P.can w).modify L i).price X + gain P L X
  rw [p1, p2, hg, hsum]
  ring

/-- Verbatim `Plate.price_gain_can`. -/
theorem price_gain_can {X : P.obj.Cut} (h : Good P X) (w : ℝ) :
    (P.sep w).price X = (P.can w).price X + gain P P.base X :=
  price_gain P h w P.base (Eventually.of_forall fun _ => rfl) (fun _ k => (enf_eq P k).symm)

end PlateFacts

/-- Verbatim `CabinetFull.price_gain`. -/
theorem cabinet_price_gain {D : Script} (C : CabinetFull D) (s : C.menu) (p : FeeProbe D)
    {X : (C.slot s).obj.Cut} (h : PlateFacts.Good (C.slot s) X) (w : ℝ) :
    ((C.slot s).sep w).price X =
      (C.shrunk s p w).price X + PlateFacts.gain (C.slot s) (C.shrink s p) X := by
  apply PlateFacts.price_gain (C.slot s) h w
  intro u k
  rw [PlateFacts.enf_eq (C.slot s) k]
  exact C.shrink_eq s p (PlateFacts.enf_eq (C.slot s) k)

end Conjectures.Bsd.ShaWearFixed
