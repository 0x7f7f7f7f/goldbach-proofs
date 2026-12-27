import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.SectorCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.RestoreCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from WindowStatistics in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
Uniform inequalities for the charged scalar test. The length of the
creation polynomial depends on the height v tested on the line.
-/

open Finset Real Filter
open Seven (sieveB sieveW charge sieveSaving sievePenalty)
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Mid

def particles (L : ℝ) := ⌈3*L⌉₊
def degree (v : ℝ) := ⌈20*log v⌉₊
def smallError (L v : ℝ) := exp (-100*log L*log v)
def tiny (L : ℝ) := exp (-10 * log L)

structure Regime (L v S : ℝ) : Prop where
  time : 100 ≤ log L
  spare : 1000000000*log L ≤ L
  floor : (log L)^3 ≤ v
  ceiling : v ≤ L
  early : start L ≤ S
  late : S ≤ allowance L/1000

structure Rates (L v S B : ℝ) : Prop extends Regime L v S where
  saving : 6 ≤ B
  cost : B ≤ 2*log v

variable {L v S B : ℝ}

namespace Regime
variable (h : Regime L v S)
include h

lemma log_one : 1 ≤ log L := by linarith only [h.time]
lemma large : 1000000 ≤ L := by linarith only [h.time,h.spare]
lemma positive : 0 < L := by linarith only [h.large]
lemma first : 3 ≤ v := by
  linarith only [h.time,h.floor,le_self_pow₀ h.log_one (by decide : 3 ≠ 0)]
lemma vpos : 0 < v := by linarith only [h.first]
lemma vlog : 1 ≤ log v := (le_log_iff_exp_le h.vpos).mpr (exp_one_lt_three.le.trans h.first)
lemma vlog_le : log v ≤ log L := log_le_log h.vpos h.ceiling
lemma allowance_pos : 0 < allowance L := by unfold allowance; linarith only [h.large]
lemma start_big : 1000 * log (3*L) ≤ start L := by
  rw [log_mul (by norm_num) h.positive.ne',start]
  nlinarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),h.time]

lemma start_lower : 1000 * log L ≤ start L := by
  unfold start
  nlinarith only [h.time]
lemma start_pos : 0 < start L := by linarith only [h.time,h.start_lower]
lemma spos : 0 < S := h.start_pos.trans_le h.early
lemma sle : S ≤ L := by
  have h₁ := h.late
  unfold allowance at h₁
  linarith only [h₁,h.large]
lemma band : widthBound L v ≤ S := by
  unfold widthBound
  apply le_trans _ h.early
  unfold start
  nlinarith only [mul_le_mul_of_nonneg_left h.vlog_le (zero_le_one.trans h.log_one),
    sq_nonneg (log L)]
lemma particle_bound : (particles L:ℝ) ≤ 4*L := by
  unfold particles
  linarith only [Nat.ceil_lt_add_one (by linarith only [h.large] : 0 ≤ 3*L),h.large]
lemma particle_allowance : allowance L ≤ (particles L:ℝ) :=
  le_trans (by unfold allowance;linarith only [h.large] : allowance L ≤ 3*L) (Nat.le_ceil _)

omit h in
lemma degree_low (v : ℝ) : 20*log v ≤ degree v := Nat.le_ceil _
lemma degree_pos : 0 < degree v := (Nat.cast_pos (α:=ℝ)).mp (by
  linarith only [Regime.degree_low v,h.vlog])
lemma degree_bound : (degree v:ℝ) ≤ 21*log v := by
  unfold degree
  linarith only [Nat.ceil_lt_add_one (by linarith only [h.vlog] : 0 ≤ 20*log v),h.vlog]
lemma degree_small : (degree v:ℝ)+1 ≤ L := by
  linarith only [h.degree_bound,h.vlog_le,h.time,h.spare]
lemma small : smallError L v ≤ 1 := by
  rw [smallError,exp_le_one_iff]
  nlinarith only [h.time,h.vlog]
lemma scaled_line : 4 * log L ≤ S := by linarith only [h.early,h.start_lower,h.time]

end Regime

namespace Rates
variable (h : Rates L v S B)
include h

lemma pos : 0 < B := by linarith only [h.saving]
lemma cap : B+1 ≤ L := by linarith only [h.cost,h.vlog_le,h.time,h.spare]
lemma capS : B ≤ S := by linarith only [h.cost,h.vlog_le,h.scaled_line,h.time]
lemma rank : 4*B ≤ (degree v:ℝ)+1 := by
  linarith only [h.cost,Regime.degree_low v,h.vlog]

lemma gain : 1 ≤ sieveSaving B := by
  rw [sieveSaving,one_le_div (by norm_num)]
  have he : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  calc
    (64:ℝ) = 2^6 := by norm_num
    _ ≤ exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he _
    _ ≤ exp B := by rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat,mul_one]; exact h.saving

lemma gain_limit : sieveSaving B ≤ exp (allowance L/1000) :=
  (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 64)).trans
    (exp_le_exp.mpr (h.capS.trans h.late))

lemma penalty_limit : sievePenalty B (degree v) ≤ (3*L)^32 := by
  have he : exp (2*B) ≤ L^4 := by
    nth_rw 1 [← exp_log h.positive]
    rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    linarith only [h.cost,h.vlog_le]
  have hL : 1 ≤ L := by linarith only [h.large]
  have hb := h.pos
  unfold sievePenalty
  calc
    _ ≤ L*L^2*L^4*L := by
      gcongr
      · linarith only [h.large]
      · exact h.degree_small
      · linarith only [h.cap]
    _ = L^8 := by ring
    _ ≤ L^32 := pow_le_pow_right₀ hL (by decide)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _

lemma err_small :
    (degree v+1:ℝ)^2 * (B+1)^(degree v) * smallError L v ≤ 1 := by
  have hb := h.pos
  have hl := h.positive
  have he : (degree v+1:ℝ)^2 * (B+1)^(degree v) ≤ L^2 * L^(degree v) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) h.degree_small _)
      (pow_le_pow_left₀ (by positivity) h.cap _) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_log hl]
  simp only [log_exp,← exp_nat_mul,← exp_add,exp_le_one_iff,Nat.cast_ofNat]
  have h₁ := mul_le_mul_of_nonneg_right h.degree_bound (zero_le_one.trans h.log_one)
  have h₂ := mul_le_mul_of_nonneg_left h.vlog (zero_le_one.trans h.log_one)
  nlinarith only [h₁,h₂,h.time]

lemma err_rare :
    6 * (degree v+1:ℝ) * (((particles L:ℝ)+degree v) * tiny L) * exp B ≤ 1 := by
  have hl := h.positive
  have ht : exp B ≤ L^2 := by
    rw [← exp_log hl,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    exact h.cost.trans (by linarith only [h.vlog_le])
  have he : (particles L:ℝ)+degree v ≤ 5*L := by
    linarith only [h.particle_bound,h.degree_small]
  have hw : 0 < tiny L := exp_pos _
  calc
    _ ≤ 6*L*(5*L*tiny L)*L^2 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h.degree_small (by norm_num))
        (mul_le_mul_of_nonneg_right he hw.le) (by positivity) (by positivity))
        ht (by positivity) (by positivity)
    _ = 30*L^4 * exp (-10*log L) := by rw [tiny];ring
    _ ≤ L*L^4 * exp (-10*log L) := by gcongr; linarith only [h.large]
    _ ≤ 1 := by
      rw [← exp_log hl]
      simp only [log_exp,← exp_nat_mul,← exp_add,exp_le_one_iff,Nat.cast_ofNat]
      linarith only [h.time]

lemma reduction (i : ℕ) (hi : i ≤ degree v) :
    (B*particles L)^i * (2*lineCost L v) ≤ smallError L v ^ 2 := by
  have hl := h.positive
  have hb := h.pos
  have h₀ : B * particles L ≤ exp (3*log L) := by
    rw [show 3*log L = (↑(3:ℕ):ℝ)*log L by norm_num,exp_nat_mul,exp_log hl]
    calc
      _ ≤ L*(4*L) := mul_le_mul (by linarith only [h.cap]) h.particle_bound
        (by positivity) hl.le
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_right (by linarith only [h.large] : 4 ≤ L) (sq_nonneg L)
        linarith only [h₁]
  have h₁ : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  unfold lineCost smallError
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₀ i)
    (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  have h₂ := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hi).trans h.degree_bound)
    (zero_le_one.trans h.log_one)
  have h₃ := mul_le_mul_of_nonneg_left h.vlog (zero_le_one.trans h.log_one)
  linarith only [h₂,h₃,h.time]

lemma screen {D : ℝ} {m : ℝ} (hm : m ≤ exp (widthBound L v)) :
    exp (2*(D*S+S) + B) * (m * exp (-(2*D+60)*S)) ≤ exp (-50*S) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [h.spos,h.band,h.capS]

end Rates

variable {P : Type} {F : P → Type} [∀ p, AddCommGroup (F p)]
    [Fintype P] [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]

omit [Fintype P] in
lemma small_weight (h : Regime L v S) (p : P) (hl : start L ≤ charge F p) :
    sieveW F p ≤ tiny L := by
  have hp : 2 ≤ (Fintype.card (F p):ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=F p)
  have h₁ : 2 ≤ exp (start L - 10*log L) := by
    exact (by linarith only [h.start_lower,h.time] : (2:ℝ) ≤ start L - 10*log L + 1).trans
      (add_one_le_exp _)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h₁
  have h₂ := (exp_le_exp.mpr hl).trans_eq (Seven.charge_eq F p)
  rw [sieveW,tiny,neg_mul,exp_neg]
  exact inv_anti₀ (exp_pos _) (by linarith only [h₁,h₂,hp])

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
lemma charged_scale (h : Rates L v S (sieveB F))
    (hc : ∀ p, start L ≤ charge F p ∧ charge F p ≤ S) :
    Fock.Scale F (3*L) (allowance L) S (sieveSaving (sieveB F))
      (sievePenalty (sieveB F) (degree v)) := by
  have hp := h.pos
  refine ⟨by linarith only [h.large],le_rfl,?_,h.start_big.trans h.early,h.late,
    fun p => ⟨h.start_big.trans (hc p).1,(hc p).2⟩,?_,h.gain,h.gain_limit,?_,h.penalty_limit⟩
  · unfold allowance
    linarith only [h.large]
  · linarith only [h.capS,h.late,h.spos]
  unfold sievePenalty
  positivity

end NineCM.Mid

end
end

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
namespace NineCM.Mid
open NineCM.Field Supply Edge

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

end NineCM.Mid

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
namespace NineCM.Mid
open NineCM.Field Supply Edge

variable {T N M : ℕ} [NeZero N] {L v S D E θ : ℝ} {z γ : Triple} {U : Finset Triple}
    {W : Finset (Freq N)}

variable (Ω : Set Triple)

def lost (T M : ℕ) (L θ : ℝ) :=
  8*L * sqrt (24*(T:ℝ)^θ/(2*M+1)) * (pruned Ω T).card +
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
    region (pruned Ω T) (fun ξ => ∃ χ ∈ W, v/L/2 ≤ |symbol z (Piece.shift γ U) (ξ-χ)|) ≤
      (64*exp E * start L / S)*(pruned Ω T).card + lost Ω T M L θ := by
  let ρ := Residue.unitAction N hγ
  let W' := W.image (pull ρ)
  let J := select L S z U
  have hnt : ∀ p, Nontrivial (family J p) := family_nontrivial select_prime
  have hw' : (W'.card:ℝ) ≤ exp (widthBound L v) :=
    (Nat.cast_le.mpr card_image_le).trans hW
  obtain ⟨hscale,hdata⟩ := selected_data h hD hprobe hj hn hl ht hw' hu hs hcost hhaar
  have hav : ∀ (p : J) (x : Triple), x ∈ pruned Ω T →
      residues N J p (ρ.symm (reduce N x)) ≠ 0 := by
    intro p
    obtain ⟨hp,hp'⟩ := select_grid h.sle hl ht _ p.property
    exact shift_avoid Ω hn hγ hp hp'
  have hlip := ramp_lipschitz h.positive (by linarith only [h.first] : 1 ≤ v) z U W'
  have hout := Fock.restore_scalar (ρ:=ρ) hscale (by rw [hl]) hq hdata hγ
    (Residue.unitAction_reduce N hγ) (prime_sub Ω T) hN hM hw hav hlip hs
    (by positivity) (by have := h.positive; positivity)
  refine le_trans (b:=𝔼 ξ : Freq N,
    ramp L v z U W' (pull ρ ξ)^2 * ‖wave (pruned Ω T) ξ‖^2) ?_ (hout.trans ?_)
  · refine expect_le_expect fun ξ _ => ?_
    have he := mul_le_mul_of_nonneg_right
      (ramp_shift (z:=z) (U:=U) (W:=W) h.positive h.vpos hγ ξ)
      (sq_nonneg ‖wave (pruned Ω T) ξ‖)
    simp only [ite_mul,one_mul,zero_mul] at he
    split_ifs at he ⊢ <;> exact he
  rw [add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (hj.saving h.start_pos h.spos)
    (by positivity)) le_rfl

end NineCM.Mid

end
end
