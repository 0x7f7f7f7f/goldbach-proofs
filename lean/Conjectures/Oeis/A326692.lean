import Mathlib
import Conjectures.Erdos.P1057

/-!
For each large bound we construct a family of squarefree products with
disjoint prime factors. Every pair gives a Carmichael number. Counting
collisions of residue classes finds a pair that avoids cancellation.

The sampling and growth estimates adapt Conjectures.Erdos.P1057, parts
001, 002 and 011 (Apache-2.0). The proof of P1057 is by Jensen Kohlmeyer,
Liam Kruer, Will Howe and Grant Huffman, formalized by Jensen Kohlmeyer
and Liam Kruer. See Part000 for the full credits.
-/

namespace Sondow
open Finset

theorem denominator {k : ℕ} (hk : 1 < k)
    (avoid : ∀ p ∈ k.primeFactors, ¬ k / p ≡ 1 [MOD p]) :
    (k.primeFactors.sum (fun p => (1 : ℚ) / p) - 1 / k).den = k := by
  let s := k.primeFactors
  let u := ∑ p ∈ s, k / p
  have hpos : 0 < k := by omega
  have hterm (p : ℕ) (hp : p ∈ s) : 1 ≤ k / p := by
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.div_pos (Nat.le_of_dvd hpos hd) h.pos
  have hu : 1 ≤ u := by
    obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hk
    exact (hterm p hp).trans (single_le_sum (f := fun q => k / q) (fun _ _ => Nat.zero_le _) hp)
  have hc : Nat.Coprime (u - 1) k := by
    apply Nat.coprime_of_dvd
    intro p hp hpu hpk
    have hps : p ∈ s := Nat.mem_primeFactors.mpr ⟨hp,hpk,hpos.ne'⟩
    have hd : p ∣ ∑ q ∈ s.erase p, k / q := by
      apply dvd_sum
      intro q hq
      obtain ⟨hne,hq'⟩ := mem_erase.mp hq
      obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hq'
      exact (hp.dvd_mul.mp (show p ∣ q * (k / q) by rwa [Nat.mul_div_cancel' hdiv])).resolve_left
        (fun e => hne ((Nat.prime_dvd_prime_iff_eq hp hprime).mp e).symm)
    have he : u ≡ k / p [MOD p] := by
      unfold u
      rw [← sum_erase_add _ _ hps]
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right (k / p)
    exact avoid p hps (he.symm.trans ((Nat.modEq_iff_dvd' hu).mpr hpu).symm)
  have heq : k.primeFactors.sum (fun p => (1 : ℚ) / p) - 1 / k =
      ((u - 1 : ℕ) : ℚ) / k := by
    rw [Nat.cast_sub hu, Nat.cast_one, sub_div]
    congr 1
    unfold u
    rw [Nat.cast_sum, sum_div]
    apply sum_congr rfl
    intro p hp
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.cast_div hd (by exact_mod_cast h.ne_zero)]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast h.ne_zero
    field_simp
  rw [heq]
  have h := Rat.den_div_eq_of_coprime (a := ((u - 1 : ℕ) : ℤ)) (b := (k : ℤ))
    (by omega) (by simpa using hc)
  apply Int.ofNat_inj.mp
  simpa only [Int.cast_natCast] using h

private theorem few {a h : ℕ} (ha : 0 < a) (hb : a < 2 ^ h) :
    a.primeFactors.card ≤ h := by
  have hi : 2 ^ a.primeFactors.card ≤ a := by
    calc
      _ = ∏ _p ∈ a.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ a.primeFactors, p :=
        prod_le_prod (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ a := Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)
  by_contra! hl
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hl.le).trans hi)) hb

def hit (a p b : ℕ) : Prop := a / p * b ≡ 1 [MOD p]
local instance (a p b : ℕ) : Decidable (hit a p b) := by unfold hit; infer_instance

private theorem collide {a p b c : ℕ} (h : hit a p b) (g : hit a p c) :
    b ≡ c [MOD p] := by
  unfold hit at h g
  have e := (g.mul_right b).symm
  rw [mul_assoc, mul_comm c b, ← mul_assoc, one_mul] at e
  exact e.trans (by simpa only [one_mul] using h.mul_right c)

/-- Two distinct partners that both give cancellation fix a prime divisor
of their difference. Disjointness ensures that each such prime occurs once. -/
private theorem collision_bound {B : Finset ℕ} {h b c : ℕ}
    (hdis : (B : Set ℕ).PairwiseDisjoint Nat.primeFactors)
    (hb : b < 2 ^ h) (hc : c < 2 ^ h) (hne : b ≠ c) :
    (∑ a ∈ B, ∑ p ∈ a.primeFactors, if hit a p b ∧ hit a p c then 1 else 0 : ℕ) ≤ h := by
  classical
  let d := max b c - min b c
  have hpos : 0 < d := by unfold d; omega
  have hlt : d < 2 ^ h := by unfold d; omega
  have sub (a : ℕ) (p : ℕ) (hp : p ∈ a.primeFactors) (hh : hit a p b ∧ hit a p c) :
      p ∈ d.primeFactors := by
    have he := collide hh.1 hh.2
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_, hpos.ne'⟩
    rcases le_total b c with hbc | hcb
    · simpa [d, max_eq_right hbc, min_eq_left hbc] using he.dvd'
    · simpa [d, max_eq_left hcb, min_eq_right hcb] using he.symm.dvd'
  calc
    _ ≤ ∑ a ∈ B, ∑ p ∈ a.primeFactors, if p ∈ d.primeFactors then 1 else 0 := by
      refine sum_le_sum fun a _ => sum_le_sum fun p hp => ?_
      split_ifs with hh hm
      · exact le_rfl
      · exact (hm (sub a p hp hh)).elim
      all_goals omega
    _ ≤ h := by
      rw [← sum_biUnion hdis, ← card_filter]
      exact (card_le_card (fun _ hi => (mem_filter.mp hi).2)).trans (few hpos hlt)

private def count (B : Finset ℕ) (a p : ℕ) : ℕ :=
  ∑ b ∈ B, if hit a p b then 1 else 0

private theorem moment {B : Finset ℕ} {h : ℕ}
    (hdis : (B : Set ℕ).PairwiseDisjoint Nat.primeFactors)
    (hb : ∀ a ∈ B, 0 < a ∧ a < 2 ^ h) :
    (∑ a ∈ B, ∑ p ∈ a.primeFactors, count B a p ^ 2) ≤ 2 * B.card ^ 2 * h := by
  have he (a p : ℕ) : count B a p ^ 2 =
      ∑ b ∈ B, ∑ c ∈ B, if hit a p b ∧ hit a p c then 1 else 0 := by
    unfold count
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro b _
    rw [mul_sum]
    apply sum_congr rfl
    intro c _
    by_cases hb : hit a p b <;> simp [hb]
  have per (b : ℕ) (bb : b ∈ B) (c : ℕ) (cc : c ∈ B) :
      (∑ a ∈ B, ∑ p ∈ a.primeFactors, if hit a p b ∧ hit a p c then 1 else 0 : ℕ) ≤
        (if b = c then B.card * h else 0) + h := by
    by_cases e : b = c
    · rw [ite_eq_left e]
      apply le_trans _ (Nat.le_add_right _ _)
      calc
        _ ≤ ∑ a ∈ B, ∑ _p ∈ a.primeFactors, 1 := by
          refine sum_le_sum fun a _ => sum_le_sum fun p _ => ?_
          split <;> omega
        _ ≤ ∑ _a ∈ B, h := by
          apply sum_le_sum
          intro a ha
          simpa using few (hb a ha).1 (hb a ha).2
        _ = _ := by simp
    · rw [ite_eq_right e, zero_add]
      exact collision_bound hdis (hb b bb).2 (hb c cc).2 e
  simp_rw [he]
  let f := fun a p b c : ℕ => if hit a p b ∧ hit a p c then 1 else 0
  have swap (s : Finset ℕ) (g : ℕ → ℕ → ℕ → ℕ) :
      (∑ x ∈ s, ∑ b ∈ B, ∑ c ∈ B, g x b c) =
      ∑ b ∈ B, ∑ c ∈ B, ∑ x ∈ s, g x b c := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have e (a : ℕ) := swap a.primeFactors (f a)
  change (∑ a ∈ B, ∑ p ∈ a.primeFactors, ∑ b ∈ B, ∑ c ∈ B, f a p b c) ≤ _
  simp_rw [e]
  rw [swap B (fun a b c => ∑ p ∈ a.primeFactors, f a p b c)]
  refine (sum_le_sum fun b bb => sum_le_sum fun c cc => per b bb c cc).trans ?_
  simp [sum_add_distrib, Finset.inter_self]
  exact le_of_eq (by ring)

/-- Cauchy-Schwarz bounds the number of ordered pairs witnessing cancellation.
If all distinct pairs failed, at least one of the two orders would witness it. -/
theorem select {B : Finset ℕ} {h : ℕ}
    (hdis : (B : Set ℕ).PairwiseDisjoint Nat.primeFactors)
    (hb : ∀ a ∈ B, 0 < a ∧ a < 2 ^ h)
    (hsize : 32 * h ^ 2 + 1 < B.card) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ∀ p ∈ (a * b).primeFactors, ¬ a * b / p ≡ 1 [MOD p] := by
  let events := fun a b : ℕ => ∑ p ∈ a.primeFactors, if hit a p b then 1 else 0
  let M := ∑ a ∈ B, ∑ p ∈ a.primeFactors, count B a p
  have hi : M ^ 2 ≤ B.card * h * (2 * B.card ^ 2 * h) := by
    let S := B.sigma (fun a => a.primeFactors)
    have hc : S.card ≤ B.card * h := by
      unfold S
      rw [card_sigma]
      exact (sum_le_sum fun a ha => few (hb a ha).1 (hb a ha).2).trans (by simp)
    have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) (fun i => count B i.1 i.2)
    simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at hcs
    have hu := Nat.mul_le_mul hc (moment hdis hb)
    unfold S at hcs
    rw [sum_sigma, sum_sigma] at hcs
    exact hcs.trans hu
  have eq : (∑ a ∈ B, ∑ b ∈ B, events a b) = M := by
    unfold M events count
    exact sum_congr rfl fun _ _ => sum_comm
  by_contra! bad
  have pos (a b p : ℕ) (hp : p ∈ a.primeFactors)
      (he : a * b / p ≡ 1 [MOD p]) : 1 ≤ events a b := by
    have hh : hit a p b := by
      unfold hit
      rwa [mul_comm (a / p), ← Nat.mul_div_assoc b (Nat.mem_primeFactors.mp hp).2.1, mul_comm b a]
    have hs := single_le_sum (f := fun q => if hit a q b then 1 else (0 : ℕ))
      (fun _ _ => Nat.zero_le _) hp
    simpa only [ite_eq_left hh] using hs
  have per (a : ℕ) (ha : a ∈ B) (b : ℕ) (bb : b ∈ B) :
      1 ≤ (if a = b then 1 else 0) + events a b + events b a := by
    by_cases he : a = b
    · rw [ite_eq_left he]; omega
    obtain ⟨p,hp,hbad⟩ := bad a ha b bb he
    rw [Nat.primeFactors_mul (hb a ha).1.ne' (hb b bb).1.ne'] at hp
    rcases mem_union.mp hp with hpa | hpb
    · have := pos a b p hpa hbad
      omega
    · rw [mul_comm a b] at hbad
      have := pos b a p hpb hbad
      omega
  have lo : B.card ^ 2 ≤ B.card + M + M := by
    have e' : (∑ a ∈ B, ∑ b ∈ B, events b a) = M := sum_comm.trans eq
    have he := sum_le_sum fun a ha => sum_le_sum fun b bb => per a ha b bb
    simpa [sum_add_distrib, Finset.inter_self, eq, e', sq] using he
  have htwo : 2 ≤ B.card := by omega
  have lb : B.card ^ 2 ≤ 4 * M := by nlinarith
  have up : B.card ^ 3 * B.card ≤ B.card ^ 3 * (32 * h ^ 2) := by
    calc
      _ = (B.card ^ 2) ^ 2 := by ring
      _ ≤ (4 * M) ^ 2 := Nat.pow_le_pow_left lb _
      _ ≤ 16 * (B.card * h * (2 * B.card ^ 2 * h)) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hi
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_left up (by positivity)
  omega

theorem of_blocks
    (blocks : ∀ N : ℕ, ∃ (B : Finset ℕ) (h : ℕ),
      (B : Set ℕ).PairwiseDisjoint Nat.primeFactors ∧
      (∀ a ∈ B, N < a ∧ a < 2 ^ h) ∧ 32 * h ^ 2 + 1 < B.card ∧
      ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a * b).IsCarmichael) :
    Set.Infinite {k : ℕ | 1 < k ∧ ¬ Nat.Prime k ∧
      (∀ a : ℕ, Nat.Coprime a k → a ^ (k - 1) ≡ 1 [MOD k]) ∧
      (k.primeFactors.sum (fun p : ℕ => (1 : ℚ) / (p : ℚ)) - (1 : ℚ) / (k : ℚ)).den = k} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨B,h,hdis,hb,hs,hc⟩ := blocks N
  obtain ⟨a,ha,b,bb,ne,avoid⟩ := select hdis
    (fun a ha => ⟨lt_of_le_of_lt (Nat.zero_le _) (hb a ha).1,(hb a ha).2⟩) hs
  have hcar := hc a ha b bb ne
  have hgt : 1 < a*b := lt_trans (by decide) hcar.two_lt
  refine ⟨a * b, ⟨hgt,hcar.not_prime,?_,denominator hgt avoid⟩, ?_⟩
  · intro x hx
    have hpos : 1 ≤ x := by
      by_contra! he
      have : x = 0 := by omega
      rw [this, Nat.coprime_zero_left] at hx
      omega
    exact (Nat.probablePrime_iff_modEq _ hpos).mp (hcar.2.2 x hx)
  exact lt_of_lt_of_le (hb a ha).1 (Nat.le_mul_of_pos_right _ (by have := (hb b bb).1; omega))

open Filter

set_option maxHeartbeats 1800000 in
private theorem prime_supply :
    ∀ᶠ y : ℝ in atTop, Bounty.PowerPrimeReservoirAt (95/96) (1/1000) (1/1000) y := by
  have hb := Bounty.WeakZeroFree.actual_candidate_half_active_blocks_of_selected_central_moments
    (fun _ r hc _ _ _ hw => Bounty.candidate_selected_central_moments_of_residue_bounds
      hc hw r (Bounty.candidate_selected_residue_bounds hc))
  have hz := Bounty.WeakZeroFree.actual_zero_free
  have hm := Bounty.WeakZeroFree.candidate_shifted_prime_mass_supply_of_half_fixed_slot_replacement hz
    (Bounty.candidate_half_fixed_slot_replacement_of_component_bounds
      (Bounty.candidate_half_components_of_active_blocks hb))
  exact Bounty.powerPrimeReservoir_of_wide_analytic_inputs_at
    (Bounty.wide_smooth_supply_of_candidate_prime_mass hm)
    (Bounty.WeakZeroFree.wideAmbientPrimeCancellation_of_zero_free hz)
    (δ := 1/1000) (σ := 1/1000) (by norm_num) (by norm_num) (by norm_num)

private theorem balanced_mem {ι G : Type} [AddCommGroup G] {S s : Finset ι}
    {g : ι → G} {ρ ν : ℝ} (hs : s ∈ Bounty.balancedZeroSumSubsets S g ρ ν) :
    s ⊆ S ∧ (∑ i ∈ s, g i) = 0 ∧ |(s.card : ℝ) - ρ * S.card| ≤ ν * (ρ * S.card) := by
  classical
  simpa only [Bounty.balancedZeroSumSubsets, mem_filter, mem_powerset, and_assoc] using hs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2200000 in
/-- Retain the actual zero-sum subset in the counting bound so that
its primes can be excluded from later samples. -/
theorem sample {L : ℕ} [NeZero L]
    (S P : Finset ℕ) (hPS : P ⊆ S) (g : ℕ → (ZMod L)ˣ)
    {D U A : ℝ} (hD : 1 ≤ D) (hlogD : (Nat.log 2 (Nat.card ((ZMod L)ˣ)) : ℝ) ≤ D)
    (hU : Real.log (Nat.card ((ZMod L)ˣ) : ℝ) ≤ U)
    {R : ℕ} (hR : 0 < R)
    (hRlarge : 64 * (S.card : ℝ) ≤ (P.card : ℝ) * R)
    (hsmall : (R - 1 : ℝ) * A ≤ S.card)
    (hamb : ∀ ξ : (ZMod L)ˣ →* ℂ, ξ ≠ 1 → ‖∑ p ∈ S, ξ (g p)‖ ≤ A)
    {t ν : ℝ} (ht : 0 < t) (htP : 4 * t ≤ (P.card : ℝ))
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hfourier : U + Real.log 4 ≤ t / (200 * D * (R : ℝ) ^ 2))
    (htail : U + Real.log 8 ≤ ν ^ 2 * t / 4) :
    ∃ s ⊆ P, (∑ p ∈ s, Additive.ofMul (g p)) = 0 ∧ |(s.card : ℝ) - t| ≤ ν * t := by
  classical
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hM : 0 ≤ (P.card : ℝ) / (2 * D) := by positivity
  have hbudget : (P.card : ℝ) / (2 * D) *
      Nat.log 2 (Nat.card ((ZMod L)ˣ)) ≤ (P.card : ℝ) / 2 := by
    calc
      _ ≤ (P.card : ℝ) / (2 * D) * D := mul_le_mul_of_nonneg_left hlogD hM
      _ = (P.card : ℝ) / 2 := by field_simp
  obtain ⟨H, T, h, _, hTP, hhalf, hagree, henergy⟩ :=
    Bounty.exists_pruned_energy_reservoir S P hPS g hM hbudget hR hRlarge hsmall hamb
  have hcard : T.card ≤ P.card := Finset.card_le_card hTP
  have hn : 0 < (T.card : ℝ) := by linarith
  have hρ0 : 0 < t / T.card := div_pos ht hn
  have hρhalf : t / T.card ≤ 1 / 2 := (div_le_iff₀ hn).mpr (by linarith)
  have hρ1 : t / T.card ≤ 1 := hρhalf.trans (by norm_num)
  have heq : t / (T.card : ℝ) * T.card = t := div_mul_cancel₀ _ hn.ne'
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hE := Bounty.pruning_energy_lower_bound (N := (P.card : ℝ))
    (Nat.cast_nonneg _) hD hr
  have hsample := Bounty.sampling_energy_lower_bound (Nat.cast_nonneg P.card) hn
    (by exact_mod_cast hcard) hD hr ht hρhalf hE
  have herr1 : Real.exp (-(t / T.card) * (1 - t / T.card) *
      min (2 * ((P.card : ℝ) / (2 * D)) / (R : ℝ) ^ 2)
        (3 * (P.card : ℝ) / (4 * Real.pi ^ 2 * (R : ℝ) ^ 2))) ≤
      Real.exp (-U) / 4 := by
    refine (Real.exp_le_exp.mpr ?_).trans (Bounty.exp_error_le_inv_group (by norm_num) hfourier)
    linarith
  have herr2 : 2 * Real.exp (-ν ^ 2 * t / 4) ≤ Real.exp (-U) / 4 := by
    have h := Bounty.exp_error_le_inv_group (by norm_num : (0 : ℝ) < 8) htail
    have he : -ν ^ 2 * t / 4 = -(ν ^ 2 * t / 4) := by ring
    rw [he]
    linarith
  have hHpos : 0 < (Nat.card H : ℝ) := by exact_mod_cast (Nat.card_pos (α := H))
  have hHlog : Real.log (Nat.card H : ℝ) ≤ U :=
    (Real.log_le_log hHpos (by exact_mod_cast H.card_le_card_group)).trans hU
  have hinv : Real.exp (-U) ≤ 1 / (Nat.card H : ℝ) := by
    calc
      _ ≤ Real.exp (-Real.log (Nat.card H : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (Nat.card H : ℝ) := by rw [Real.exp_neg, Real.exp_log hHpos, one_div]
  have hnum : Real.exp (-U) / 2 ≤ 1 / (Nat.card H : ℝ) -
      Real.exp (-(t / T.card) * (1 - t / T.card) *
        min (2 * ((P.card : ℝ) / (2 * D)) / (R : ℝ) ^ 2)
          (3 * (P.card : ℝ) / (4 * Real.pi ^ 2 * (R : ℝ) ^ 2))) -
      2 * Real.exp (-ν ^ 2 * t / 4) := by linarith
  let : Fintype H := Fintype.ofFinite H
  have henergy' : ∀ χ : AddChar (Additive H) ℂ, χ ≠ 0 →
      min (2 * ((P.card : ℝ) / (2 * D)) / (R : ℝ) ^ 2)
        (3 * (P.card : ℝ) / (4 * Real.pi ^ 2 * (R : ℝ) ^ 2)) ≤
        ∑ p ∈ T, (1 - (χ (Additive.ofMul (h p))).re) := by
    intro χ hχ
    exact henergy (Bounty.addCharOfMulToMonoidHom χ) (Bounty.addCharOfMulToMonoidHom_ne_one hχ)
  have hk : ((0 : ℕ) : ℝ) ≤ (1 - ν) * (t / T.card * T.card) := by
    rw [heq, Nat.cast_zero]
    exact mul_nonneg (by linarith) ht.le
  have hlo := Bounty.balanced_zero_sum_card_lower_bound T (fun p => Additive.ofMul (h p))
    hρ0 hρ1 hν0 hν1 henergy' hk
  have hsize : Fintype.card (Additive H) = Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr Additive.ofMul.symm
  rw [hsize, heq, pow_zero, div_one] at hlo
  have hpos := lt_of_lt_of_le (by positivity : 0 < Real.exp (-U) / 2) (hnum.trans hlo)
  obtain ⟨s,hs⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨hst,hsum,hts⟩ := balanced_mem hs
  refine ⟨s, hst.trans hTP, ?_, ?_⟩
  · have hu : (∏ p ∈ s, h p) = 1 := by
      simpa only [toMul_sum, toMul_ofMul, toMul_zero] using congrArg Additive.toMul hsum
    apply Additive.toMul.injective
    rw [toMul_sum, toMul_zero]
    calc
      _ = ∏ p ∈ s, H.subtype (h p) :=
        prod_congr rfl fun p hp => (hagree p (hst hp)).symm
      _ = 1 := by rw [← map_prod, hu, map_one]
  · simpa only [heq] using hts

def Good {L : ℕ} (P : Finset ℕ) (g : ℕ → (ZMod L)ˣ) (N h a : ℕ) : Prop :=
  N < a ∧ a < 2 ^ h ∧ a.primeFactors ⊆ P ∧ 2 ≤ a.primeFactors.card ∧
    (∑ p ∈ a.primeFactors, Additive.ofMul (g p)) = 0 ∧ (∏ p ∈ a.primeFactors, p) = a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2200000 in
private theorem pack {L : ℕ} (P : Finset ℕ) (g : ℕ → (ZMod L)ˣ) (N h m : ℕ)
    (nextBlock : ∀ T : Finset ℕ, T.card ≤ m * h →
      ∃ a, Good P g N h a ∧ Disjoint a.primeFactors T) :
    ∃ B : Finset ℕ, B.card = m ∧ (B : Set ℕ).PairwiseDisjoint Nat.primeFactors ∧
      ∀ a ∈ B, Good P g N h a := by
  suffices ∀ i : ℕ, i ≤ m → ∃ B : Finset ℕ, B.card = i ∧
      (B : Set ℕ).PairwiseDisjoint Nat.primeFactors ∧ ∀ a ∈ B, Good P g N h a from
    this m le_rfl
  intro i hi
  induction i with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨B,hB,hdis,hgood⟩ := ih (by omega)
    let T := B.biUnion Nat.primeFactors
    have hT : T.card ≤ m * h := by
      calc
        _ ≤ ∑ a ∈ B, a.primeFactors.card := card_biUnion_le
        _ ≤ ∑ _a ∈ B, h := sum_le_sum fun a ha =>
          few (lt_of_le_of_lt (Nat.zero_le N) (hgood a ha).1) (hgood a ha).2.1
        _ = i * h := by simp [hB]
        _ ≤ _ := Nat.mul_le_mul_right h (by omega)
    obtain ⟨a,ga,da⟩ := nextBlock T hT
    have hd (b : ℕ) (hb : b ∈ B) : Disjoint a.primeFactors b.primeFactors :=
      da.mono_right (fun _ hp => mem_biUnion.mpr ⟨b,hb,hp⟩)
    have hne : a ∉ B := by
      intro ha
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < a.primeFactors.card by
        have hs := ga.2.2.2.1
        omega)
      exact disjoint_left.mp (hd a ha) hp hp
    refine ⟨insert a B, by rw [card_insert_of_notMem hne, hB], ?_, ?_⟩
    · rw [coe_insert]
      exact hdis.insert (fun b hb _ => hd b hb)
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact ga
      · exact hgood b hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2200000 in
private theorem product_bound {y : ℝ} (hy : 1 ≤ y) (N h : ℕ)
    (ht : (N : ℝ) + 2 ≤ y ^ (1/16 : ℝ) / 2)
    (hh : 2 * y ^ (1/16 : ℝ) * Real.log (5 * y) < h * Real.log 2)
    (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (hb : ∀ p ∈ s, (p : ℝ) ≤ 5 * y)
    (hc : |(s.card : ℝ) - y ^ (1/16 : ℝ)| ≤ 1 / 2 * y ^ (1/16 : ℝ)) :
    N < (∏ p ∈ s, p) ∧ (∏ p ∈ s, p) < 2 ^ h ∧ 2 ≤ s.card := by
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  have hl' : N + 2 ≤ s.card := by exact_mod_cast (show (N : ℝ) + 2 ≤ s.card by linarith)
  have hu' : (s.card : ℝ) ≤ 2 * y ^ (1/16 : ℝ) := by linarith
  refine ⟨?_, ?_, by omega⟩
  · calc
      N ≤ s.card := by omega
      _ < 2 ^ s.card := Nat.lt_two_pow_self
      _ = ∏ _p ∈ s, 2 := by simp
      _ ≤ _ := prod_le_prod (fun p h => (hp p h).two_le)
  · have hy' : 1 < 5 * y := by linarith
    have hh' : (5 * y) ^ s.card < (2 : ℝ) ^ h := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu' (Real.log_pos hy').le) hh
    have hprod : (∏ p ∈ s, (p : ℝ)) ≤ (5 * y) ^ s.card := by
      simpa using prod_le_prod₀ (fun p (_ : p ∈ s) => Nat.cast_nonneg (α := ℝ) p) hb
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat]
    exact hprod.trans_lt hh'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2200000 in
private theorem deletion_bound {y : ℝ} (hy : 1 ≤ y) :
    (((32 * (⌈y ^ (1/8 : ℝ)⌉₊) ^ 2 + 2) * ⌈y ^ (1/8 : ℝ)⌉₊ : ℕ) : ℝ) ≤
      260 * y ^ (3/8 : ℝ) := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  let x := y ^ (1/8 : ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow hy (by norm_num)
  have hc : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  have hcube : y ^ (3/8 : ℝ) = x ^ 3 := by
    unfold x
    rw [← Real.rpow_mul_natCast hy0.le]
    norm_num
  push_cast
  rw [hcube]
  calc
    _ ≤ (32 * (2 * x) ^ 2 + 2) * (2 * x) := by gcongr
    _ ≤ (32 * (2 * x) ^ 2 + 2 * x ^ 2) * (2 * x) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith
    _ = 260 * x ^ 3 := by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2200000 in
private theorem large_family (N : ℕ) :
    ∃ (B : Finset ℕ) (h : ℕ), (B : Set ℕ).PairwiseDisjoint Nat.primeFactors ∧
      (∀ a ∈ B, N < a ∧ a < 2 ^ h) ∧ 32 * h ^ 2 + 1 < B.card ∧
      ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a * b).IsCarmichael := by
  let β : ℝ := 95 / 96
  let δ : ℝ := 1 / 1000
  let σ : ℝ := 2 / 1000
  let η : ℝ := 1 / 16
  have hsmall := Bounty.eventually_mul_rpow_add_le_mul_rpow
    (a := β + 2 * δ + δ) (b := 1 - σ) (by norm_num [σ])
    (by norm_num [β, δ, σ]) (by norm_num : (0 : ℝ) < 1) 64 0
  have hfeasible := Bounty.eventually_finite_sampling_feasible
    (d := δ + δ) (r := σ) (η := η) (σ := σ) (ν := 1 / 2) (K := 325)
    (by norm_num [δ]) (by norm_num [σ]) (by norm_num [δ,σ,η])
    (by norm_num [η,σ]) (by norm_num) (by norm_num)
  have hdel := Bounty.eventually_mul_rpow_add_le_mul_rpow
    (a := 3 / 8) (b := 1 - δ) (by norm_num [δ]) (by norm_num [δ])
    (by norm_num : (0 : ℝ) < 1 / 2) 260 0
  have hkeep := Bounty.eventually_mul_rpow_add_le_mul_rpow
    (a := 1 - σ) (b := 1 - δ) (by norm_num [δ]) (by norm_num [δ,σ])
    (by norm_num : (0 : ℝ) < 1 / 2) 1 0
  have hN := Bounty.eventually_mul_rpow_add_le_mul_rpow
    (a := 0) (b := η) (by norm_num [η]) (by norm_num [η])
    (by norm_num : (0 : ℝ) < 1 / 2) 0 (N + 2)
  have hh := Bounty.eventually_mul_rpow_log_five_mul_le_rpow η (σ := η)
    (by norm_num [η]) (4 / Real.log 2)
  obtain ⟨y,hs,hyA,hyF,hd,hk,htN,hylog,hy1⟩ := (prime_supply.and (hsmall.and
    (hfeasible.and (hdel.and (hkeep.and (hN.and (hh.and (eventually_ge_atTop (1 : ℝ))))))))).exists
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  let h := ⌈y ^ (1/8 : ℝ)⌉₊
  let m := 32 * h ^ 2 + 2
  have hhlog : 2 * y ^ η * Real.log (5 * y) < h * Real.log 2 := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hle : y ^ (1/8 : ℝ) ≤ (h : ℝ) := Nat.le_ceil _
    have hpos := mul_pos (Real.rpow_pos_of_pos hy0 (1/8 : ℝ)) hlog
    rw [show η + η = (1/8 : ℝ) by norm_num [η]] at hylog
    have hmul := mul_le_mul_of_nonneg_right hylog hlog.le
    field_simp at hmul
    linarith [mul_le_mul_of_nonneg_right hle hlog.le]
  obtain ⟨L, S, P₀, g, hLpos, hPS₀, hprime, hbound, hL, hcompat,
    hN₀, hlogU, hlogD, hamb⟩ := hs
  let : NeZero L := ⟨hLpos.ne'⟩
  have hp (p : ℕ) (h : p ∈ P₀) := hprime p (hPS₀ h)
  -- Only the candidate set is thinned. The character bound still uses all of S.
  have capacity (T : Finset ℕ) (hT : T.card ≤ m * h) :
      y ^ (1 - σ) ≤ ((P₀ \ T).card : ℝ) := by
    have hu : (T.card : ℝ) ≤ 260 * y ^ (3/8 : ℝ) :=
      (Nat.cast_le.mpr hT).trans (deletion_bound hy1)
    have hl : (P₀.card : ℝ) ≤ ((P₀ \ T).card : ℝ) + T.card := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := P₀) (t := T))
    have hd' : (T.card : ℝ) ≤ 1 / 2 * y ^ (1 - δ) :=
      hu.trans (by simpa only [add_zero] using hd)
    have hk' : y ^ (1 - σ) ≤ 1 / 2 * y ^ (1 - δ) := by simpa only [one_mul, add_zero] using hk
    suffices y ^ (1 - σ) + T.card ≤ ((P₀ \ T).card : ℝ) + T.card from le_of_add_le_add_right this
    calc
      _ ≤ 1 / 2 * y ^ (1 - δ) + 1 / 2 * y ^ (1 - δ) := add_le_add hk' hd'
      _ = y ^ (1 - δ) := by ring
      _ ≤ _ := hN₀.trans hl
  have nextBlock (T : Finset ℕ) (hT : T.card ≤ m * h) :
      ∃ a, Good P₀ g N h a ∧ Disjoint a.primeFactors T := by
    let P := P₀ \ T
    have hsub : P ⊆ P₀ := sdiff_subset
    have hPS := hsub.trans hPS₀
    have hn : y ^ (1 - σ) ≤ (P.card : ℝ) := capacity T hT
    have hNpos : 0 < (P.card : ℝ) := (Real.rpow_pos_of_pos hy0 _).trans_le hn
    have hNQ : (P.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hPS
    have hQbound : (S.card : ℝ) ≤ 5 * y := Bounty.prime_interval_card_le hy0.le hprime hbound
    have hA : 0 ≤ y ^ (β + 2 * δ + δ) := Real.rpow_nonneg hy0.le _
    have hAN : 64 * y ^ (β + 2 * δ + δ) ≤ P.card := by
      exact le_trans (by simpa only [add_zero, one_mul] using hyA) hn
    obtain ⟨R,hR,hRlarge,hRsmall,hRbound⟩ := Bounty.fejer_length_parameters hNpos hNQ hA hAN
    have hRpow : (R : ℝ) ≤ 325 * y ^ σ := by
      calc
        (R : ℝ) ≤ 65 * (S.card : ℝ) / P.card := hRbound
        _ ≤ 65 * (5 * y) / P.card := by gcongr
        _ ≤ 65 * (5 * y) / y ^ (1 - σ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hy0 _) hn
        _ = 325 * (y / y ^ (1 - σ)) := by ring
        _ = 325 * y ^ σ := by
          congr 1
          calc
            y / y ^ (1 - σ) = y ^ (1 : ℝ) / y ^ (1 - σ) := by rw [Real.rpow_one]
            _ = y ^ ((1 : ℝ) - (1 - σ)) := (Real.rpow_sub hy0 1 (1 - σ)).symm
            _ = y ^ σ := by congr 1; ring
    have hD : 1 ≤ y ^ (δ + δ) := Real.one_le_rpow hy1 (by norm_num [δ])
    obtain ⟨hfourier, htail, hsampling, _⟩ := hyF
    obtain ⟨s,hsp,hsum,hsize⟩ := sample S P hPS g hD hlogD hlogU
      hR hRlarge hRsmall hamb (Real.rpow_pos_of_pos hy0 η) (hsampling.trans hn)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (hfourier R (by positivity) hRpow) htail
    have hps (p : ℕ) (hp' : p ∈ s) := hp p (hsub (hsp hp'))
    have hmin : (N : ℝ) + 2 ≤ y ^ η / 2 := by linarith only [htN]
    obtain ⟨hlo,hhi,hcard⟩ := product_bound hy1 N h hmin hhlog s hps
      (fun p hp => hbound p (hPS (hsp hp))) hsize
    refine ⟨∏ p ∈ s, p, ?_, ?_⟩
    · unfold Good
      rw [Nat.primeFactors_prod hps]
      exact ⟨hlo,hhi,hsp.trans hsub,hcard,hsum,rfl⟩
    · rw [Nat.primeFactors_prod hps]
      exact disjoint_left.mpr fun _ hs' ht' => (mem_sdiff.mp (hsp hs')).2 ht'
  obtain ⟨B,hB,hdis,hgood⟩ := pack P₀ g N h m nextBlock
  refine ⟨B,h,hdis,fun a ha => ⟨(hgood a ha).1,(hgood a ha).2.1⟩,by rw [hB]; unfold m; omega,?_⟩
  intro a ha b hb hab
  have hd := hdis ha hb hab
  obtain ⟨_,_,hsa,hca,hza,hpa⟩ := hgood a ha
  obtain ⟨_,_,hsb,_,hzb,hpb⟩ := hgood b hb
  have hz : (∑ p ∈ a.primeFactors ∪ b.primeFactors, Additive.ofMul (g p)) = 0 := by
    rw [sum_union hd, hza, hzb, zero_add]
  have hc := Bounty.isCarmichael_prod_of_unit_zero_sum (union_subset hsa hsb) hp
    (hca.trans (card_le_card subset_union_left)) hL g hcompat hz
  rw [prod_union hd, hpa, hpb] at hc
  exact (Erdos1057Adapter.historical_iff_nat _).mp hc

end Sondow

theorem Conjectures.Oeis.A326692 : (Set.Infinite {k : ℕ | 1 < k ∧ ¬ Nat.Prime k ∧ (∀ a : ℕ, Nat.Coprime a k → a ^ (k - 1) ≡ 1 [MOD k]) ∧ (k.primeFactors.sum (fun p : ℕ => (1 : ℚ) / (p : ℚ)) - (1 : ℚ) / (k : ℚ)).den = k}) := by
  exact Sondow.of_blocks Sondow.large_family
