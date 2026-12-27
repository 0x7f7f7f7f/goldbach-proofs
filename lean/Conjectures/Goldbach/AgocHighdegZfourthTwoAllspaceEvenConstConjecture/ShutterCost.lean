import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.BandLabels
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Restore

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from WindowStatistics in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
The scalar charged estimate for the smoothed indicator and its line masks.
-/

open Finset Filter
open Seven (sieveB sieveW charge sieveSaving sievePenalty chargedMask maskRamp
  charged_covers charged_fixed ramp_bound ramp_support ramp_lip charged_form_lower chance)
open Real (log exp exp_pos)
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Mid
open Qrt2.Field Supply Edge

variable {T N : ℕ} [NeZero N] {L v S D E θ : ℝ} {z : Triple} {U : Finset Triple}
    {W : Finset (Freq N)}

section Scalar

variable {P : Type} {F : P → Type} [∀ p, AddCommGroup (F p)] (q : ∀ p, Grid N →+ F p)
    [Fintype P] [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]

omit [NeZero N] in
set_option maxHeartbeats 600000 in
lemma scalar_lower (h : Rates L v S (sieveB F)) (hD : 0 < D)
    (hprice : 4 * (∑ p, sieveW F p * charge F p) ≤ D*S)
    (hc : ∀ p, start L ≤ charge F p) {f : Freq N → ℝ}
    (hline : LineSparse F q (fun ξ => 1 ≤ f ξ) (lineCost L v)) :
    Fock.ScalarLocal F q (allowance L) (sieveSaving (sieveB F))
      (sievePenalty (sieveB F) (degree v)) (fun ξ => maskRamp (f ξ)) (chargedMask F q (D*S) f) := by
  intro β u hu
  have hp := h.spos
  have hε : smallError L v ≤ 1 := h.small
  have hδ : 0 ≤ lineCost L v := (exp_pos _).le
  have hs := hline.sector hδ h.pos (H:=particles L) (k:=degree v)
    (ε:=smallError L v) (fun j _ hj => h.reduction j hj) β
  refine charged_form_lower F q (by positivity) hprice u β (fun ξ => 1 ≤ f ξ)
    (fun ξ => maskRamp (f ξ)) (chargedMask F q (D*S) f) h.pos
    (show 0 ≤ tiny L from (exp_pos _).le) (fun p => small_weight h.toRegime p (hc p))
    ?_ (fun _ => ramp_bound _) (fun _ hx => (ramp_support hx).le) (charged_covers F q _ f)
    hs h.degree_pos (exp_pos _).le hε h.err_small h.rank h.err_rare
  intro y hy
  have hlo : 1 ≤ start L := by linarith only [h.time,h.start_lower]
  exact Seven.charge_limit F h.particle_allowance (fun p => hlo.trans (hc p)) _
    ((Seven.mem_chargeSet F _ _).mpr (hu y hy))

lemma scalar_data (h : Rates L v S (sieveB F)) (hD : 0 < D)
    (hprice : 4 * (∑ p, sieveW F p * charge F p) ≤ D*S)
    (hc : ∀ p, start L ≤ charge F p ∧ charge F p ≤ S)
    (hline : LineSparse F q (fun ξ => 1 ≤ peak L v z U W ξ) (lineCost L v))
    (hW : (W.card:ℝ) ≤ exp (widthBound L v))
    (hhaar : chance (fun ξ : Freq N => v/(16*L) ≤ |symbol z U ξ|) ≤ exp (-(2*D+60)*S))
    (hstep : ∀ i ξ, |peak L v z U W ξ - peak L v z U W (ξ + Fock.step N i)| ≤
      exp (allowance L/2000)/N/2) :
    Fock.ScalarSymbols F q (allowance L) S (sieveSaving (sieveB F))
      (sievePenalty (sieveB F) (degree v)) (ramp L v z U W)
      (chargedMask F q (D*S) (peak L v z U W)) := by
  refine ⟨fun _ => ramp_bound _,fun _ _ => ramp_bound _,charged_fixed F q _ _,
    charged_expect F q (fun p => (hc p).2) (by positivity)
      (peak_chance h.positive h.vpos hhaar) (h.screen hW),
    scalar_lower q h hD hprice (fun p => (hc p).1) hline,?_,charged_lattice F q _ _ hstep⟩
  intro ξ i
  rw [abs_sub_comm]
  exact (ramp_lip _ _).trans ((hstep i ξ).trans (div_le_self (by positivity) (by norm_num)))

end Scalar

lemma selected_sparse (h : Probe T L z U) (g : Regime L v S)
    (hn : T.factorial ∣ N) (hl : L = log T) (ht : 0 < (T:ℝ))
    (hW : (W.card:ℝ) ≤ exp (widthBound L v)) :
    LineSparse (family (select L S z U)) (residues N (select L S z U))
      (fun ξ => 1 ≤ peak L v z U W ξ) (lineCost L v) := by
  intro p ξ
  have hx := select_grid g.sle hl ht p.val p.property
  exact peak_line h g.positive g.log_one (by linarith only [g.first]) g.floor hn
    hW hx.1 hx.2 (select_bounds p.property).2.1 ξ

structure Height (L v S E : ℝ) : Prop extends Regime L v S where
  lower : 6 + E ≤ log (S/start L)
  upper : log (S/start L) + E ≤ 2*log v

lemma Height.rates {J : Finset Label} (h : Height L v S E) (hj : Tariff L S D E J) :
    Rates L v S (sieveB (family J)) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hj.mass
  exact ⟨h.toRegime,by linarith only [h₁,h.lower],by linarith only [h₂,h.upper]⟩

def Haar (N : ℕ) [NeZero N] (L v S D : ℝ) (z : Triple) (U : Finset Triple) : Prop :=
  chance (fun ξ : Freq N => v/(16*L) ≤ |symbol z U ξ|) ≤ exp (-(2*D+60)*S)

theorem selected_data (h : Height L v S E) (hD : 0 < D)
    (hprobe : Probe T L z U) (hj : Tariff L S D E (select L S z U))
    (hn : T.factorial ∣ N) (hl : L = log T) (ht : 0 < (T:ℝ))
    (hW : (W.card:ℝ) ≤ exp (widthBound L v))
    (hu : U.Nonempty) (hs : ∀ u ∈ U, ‖prod u z‖ ≤ (T:ℝ)^θ)
    (hcost : 2 * (4 * L * (2 * Real.pi * (T:ℝ)^θ)) ≤ exp (allowance L/2000))
    (hhaar : Haar N L v S D z U) :
    let F := family (select L S z U)
    let q := residues N (select L S z U)
    let r := sieveSaving (sieveB F)
    let c := sievePenalty (sieveB F) (degree v)
    Fock.Scale F (3*L) (allowance L) S r c ∧
      Fock.ScalarSymbols F q (allowance L) S r c (ramp L v z U W)
        (chargedMask F q (D*S) (peak L v z U W)) := by
  have hnt : ∀ p, Nontrivial (family (select L S z U) p) := family_nontrivial select_prime
  have g := h.rates hj
  refine ⟨charged_scale g select_charge,?_⟩
  exact scalar_data (residues N _) g hD hj.total select_charge
    (selected_sparse hprobe h.toRegime hn hl ht hW) hW hhaar
    (peak_lattice h.positive (by linarith only [h.first]) hu hs hcost W)

end Qrt2.Mid

end
end

section

/-!
Apply the finite row inverse on the small unit block and undo the central
translation on the test frequencies.
-/

open Finset Filter
open Seven (sieveB sieveSaving)
open Real (log exp sqrt)
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Mid
open Qrt2.Field Supply Edge

variable {T N M : ℕ} [NeZero N] {L v S D E θ : ℝ} {z γ : Triple} {U : Finset Triple}
    {W : Finset (Freq N)}

def lost (T M : ℕ) (L θ : ℝ) :=
  8*L * sqrt (16*(T:ℝ)^θ/(2*M+1)) * (primeBox T).card +
    (box3 M).card * ((box3 (2*T)).card:ℝ) * exp (-0.018*allowance L)

lemma recover (h : Height L v S E) (hD : 0 < D)
    (hprobe : Probe T L z U) (hj : Tariff L S D E (select L S z U))
    (hn : T.factorial ∣ N) (hl : L = log T) (ht : 0 < (T:ℝ))
    (hγ : (normForm γ).natAbs = 1) (hN : 4*T<N)
    (hM : M ≤ T) (hw : ∀ w ∈ box3 M, ‖prod γ w‖ ≤ T)
    (hW : (W.card:ℝ) ≤ exp (widthBound L v))
    (hu : U.Nonempty) (hs : ∀ u ∈ U, ‖prod u z‖ ≤ (T:ℝ)^θ)
    (hcost : 2 * (4 * L * (2 * Real.pi * (T:ℝ)^θ)) ≤ exp (allowance L/2000))
    (hhaar : Haar N L v S D z U)
    (hq : Fock.Residues (family (select L S z U)) (residues N (select L S z U)) T (3*L)) :
    region (primeBox T) (fun ξ => ∃ χ ∈ W, v/L/2 ≤ |symbol z (Piece.shift γ U) (ξ-χ)|) ≤
      (64*exp E * start L / S)*(primeBox T).card + lost T M L θ := by
  let ρ := GridResidue.unitAction N hγ
  let W' := W.image (pull ρ)
  let J := select L S z U
  have hnt : ∀ p, Nontrivial (family J p) := family_nontrivial select_prime
  have hw' : (W'.card:ℝ) ≤ exp (widthBound L v) :=
    (Nat.cast_le.mpr card_image_le).trans hW
  obtain ⟨hscale,hdata⟩ := selected_data h hD hprobe hj hn hl ht hw' hu hs hcost hhaar
  have hav : ∀ (p : J) (x : Triple), x ∈ primeBox T →
      residues N J p (ρ.symm (reduce N x)) ≠ 0 := by
    intro p
    obtain ⟨hp,hp'⟩ := select_grid h.sle hl ht _ p.property
    exact shift_avoid hn hγ hp hp'
  have hlip := ramp_lipschitz h.positive (by linarith only [h.first] : 1 ≤ v) z U W'
  have hout := Fock.restore_scalar (ρ:=ρ) hscale (by rw [hl]) hq hdata hγ
    (GridResidue.unitAction_reduce N hγ) (prime_sub T) hN hM hw hav hlip hs
    (by positivity) (by have := h.positive; positivity)
  refine le_trans (b:=𝔼 ξ : Freq N,
    ramp L v z U W' (pull ρ ξ)^2 * ‖wave (primeBox T) ξ‖^2) ?_ (hout.trans ?_)
  · refine expect_le_expect fun ξ _ => ?_
    have he := mul_le_mul_of_nonneg_right
      (ramp_shift (z:=z) (U:=U) (W:=W) h.positive h.vpos hγ ξ)
      (sq_nonneg ‖wave (primeBox T) ξ‖)
    simp only [ite_mul,one_mul,zero_mul] at he
    split_ifs at he ⊢ <;> exact he
  rw [add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (hj.saving h.start_pos h.spos)
    (by positivity)) le_rfl

end Qrt2.Mid

end
end
