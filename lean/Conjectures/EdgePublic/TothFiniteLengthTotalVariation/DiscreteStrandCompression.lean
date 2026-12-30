import Mathlib
import Conjectures.EdgePublic.TothFiniteLengthTotalVariation.OrdinaryWalk

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical Real
open Finset Matrix

section DiscreteFixedLengthLower

variable (d L K : ℕ) [NeZero L]

/-! ## Section 1: Multi-Lap Edge-Bit Walk `ordPos`, `kMass`, and Exact Markov Factorization -/

/-- Single-lap periodic hit predicate at length `k` from `0` to `0` on `Tor d L`. -/
def torHitZero (hd : 0 < d) (ωE : Fin (nS d L K) → Bool) (k : ℕ) : Prop :=
  0 < k ∧ (torusPerm d L K hd ωE)^[k] 0 = 0 ∧
    ∀ j : ℕ, 0 < j → j < k → (torusPerm d L K hd ωE)^[j] 0 ≠ 0

/-- Position after `t` steps (`0 ≤ t ≤ k * nS`) driven by `k` independent lap bit-vectors `ξ`. -/
def ordPos {k : ℕ} (hd : 0 < d) (ξ : Fin k → Fin (nS d L K) → Bool) : ℕ → Tor d L
  | 0 => 0
  | t + 1 =>
    let x := ordPos hd ξ t
    let e := ordEdgeAt d L hd t
    if h : t < k * nS d L K then
      let lap : Fin k := ⟨t / nS d L K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let step : Fin (nS d L K) := ⟨t % nS d L K, Nat.mod_lt t (by
        have : 0 < K := by
          by_contra h0; push Not at h0
          have hk0 : K = 0 := Nat.eq_zero_of_le_zero h0
          simp [nS, hk0] at h
        unfold nS; exact Nat.mul_pos this (nE_pos d L hd))⟩
      if ξ lap step then Equiv.swap e.1 (torTip e) x else x
    else x

/-- Starting from an arbitrary vertex `x₀`, position after stepping from `a` to `b` under `ξ`. -/
def ordPosFrom {k : ℕ} (hd : 0 < d) (ξ : Fin k → Fin (nS d L K) → Bool) (a : ℕ) (x₀ : Tor d L) :
    ℕ → Tor d L
  | 0 => x₀
  | m + 1 =>
    let t := a + m
    let x := ordPosFrom hd ξ a x₀ m
    let e := ordEdgeAt d L hd t
    if h : t < k * nS d L K then
      let lap : Fin k := ⟨t / nS d L K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let step : Fin (nS d L K) := ⟨t % nS d L K, Nat.mod_lt t (by
        have : 0 < K := by
          by_contra h0; push Not at h0
          have hk0 : K = 0 := Nat.eq_zero_of_le_zero h0
          simp [nS, hk0] at h
        unfold nS; exact Nat.mul_pos this (nE_pos d L hd))⟩
      if ξ lap step then Equiv.swap e.1 (torTip e) x else x
    else x

lemma ordPosFrom_zero_eq {k : ℕ} (hd : 0 < d) (ξ : Fin k → Fin (nS d L K) → Bool) (t : ℕ) :
    ordPosFrom d L K hd ξ 0 0 t = ordPos d L K hd ξ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [ordPosFrom, ordPos, zero_add, ih]

lemma ordPosFrom_add {k : ℕ} (hd : 0 < d) (ξ : Fin k → Fin (nS d L K) → Bool)
    (a m₁ m₂ : ℕ) (x₀ : Tor d L) :
    ordPosFrom d L K hd ξ (a + m₁) (ordPosFrom d L K hd ξ a x₀ m₁) m₂ =
      ordPosFrom d L K hd ξ a x₀ (m₁ + m₂) := by
  induction m₂ with
  | zero => rfl
  | succ m₂ ih =>
    have hadd : a + (m₁ + m₂) = a + m₁ + m₂ := by omega
    rw [show m₁ + (m₂ + 1) = (m₁ + m₂) + 1 by omega]
    dsimp only [ordPosFrom]
    rw [ih]
    simp only [hadd]

lemma ordPos_add {k : ℕ} (hd : 0 < d) (ξ : Fin k → Fin (nS d L K) → Bool) (a m : ℕ) :
    ordPosFrom d L K hd ξ a (ordPos d L K hd ξ a) m = ordPos d L K hd ξ (a + m) := by
  have h1 := ordPosFrom_add d L K hd ξ 0 a m 0
  simp only [zero_add, ordPosFrom_zero_eq] at h1
  exact h1

/-- Product Bernoulli measure on `k` independent laps `Fin k → Fin (nS d L K) → Bool`. -/
def kMass {k : ℕ} (pE : ℝ) (ξ : Fin k → Fin (nS d L K) → Bool) : ℝ :=
  ∏ a : Fin k, edgeMass d L K pE (ξ a)

lemma kMass_nonneg {k : ℕ} {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (ξ : Fin k → Fin (nS d L K) → Bool) : 0 ≤ kMass d L K pE ξ :=
  Finset.prod_nonneg fun a _ => edgeMass_nonneg d L K hp0 hp1 (ξ a)

lemma sum_kMass {k : ℕ} (pE : ℝ) :
    (∑ ξ : Fin k → Fin (nS d L K) → Bool, kMass d L K pE ξ) = 1 := by
  unfold kMass
  rw [← Fintype.prod_sum (fun (_ : Fin k) (ωE : Fin (nS d L K) → Bool) => edgeMass d L K pE ωE)]
  simp [sum_edgeMass]

lemma ordEdgeAt_eq_edgeAt (hd : 0 < d) (_hK : 0 < K) (a : ℕ) (ℓ : Fin (nS d L K)) :
    ordEdgeAt d L hd (a * nS d L K + ℓ.val) = edgeAt d L K hd ℓ := by
  unfold ordEdgeAt edgeAt
  have hmod : (a * nS d L K + ℓ.val) % nE d L = ℓ.val % nE d L := by
    unfold nS; rw [← Nat.mul_assoc, mul_comm (a * K), Nat.mul_add_mod]
  exact congr_arg (torEdgeEquiv d L) (Fin.ext hmod)

lemma ordPos_lap_step {k : ℕ} (hd : 0 < d) (hK : 0 < K)
    (ξ : Fin k → Fin (nS d L K) → Bool) (a : Fin k) (ℓ : Fin (nS d L K)) :
    ordPos d L K hd ξ (a.val * nS d L K + ℓ.val + 1) =
      if ξ a ℓ then Equiv.swap (edgeAt d L K hd ℓ).1 (torTip (edgeAt d L K hd ℓ))
        (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val))
      else ordPos d L K hd ξ (a.val * nS d L K + ℓ.val) := by
  have hnS : 0 < nS d L K := Nat.mul_pos hK (nE_pos d L hd)
  have hlt : a.val * nS d L K + ℓ.val < k * nS d L K := by
    have ha : a.val + 1 ≤ k := a.isLt
    have h1 := Nat.mul_le_mul_right (nS d L K) ha
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hdiv : (a.val * nS d L K + ℓ.val) / nS d L K = a.val := by
    rw [mul_comm a.val, Nat.mul_add_div hnS, Nat.div_eq_of_lt ℓ.isLt, add_zero]
  have hmod : (a.val * nS d L K + ℓ.val) % nS d L K = ℓ.val := by
    rw [mul_comm a.val, Nat.mul_add_mod, Nat.mod_eq_of_lt ℓ.isLt]
  simp only [ordPos, hlt, dite_true, ordEdgeAt_eq_edgeAt d L K hd hK a.val ℓ]
  have hξ : ∀ (h1 : (a.val * nS d L K + ℓ.val) / nS d L K < k)
      (h2 : (a.val * nS d L K + ℓ.val) % nS d L K < nS d L K),
      ξ ⟨(a.val * nS d L K + ℓ.val) / nS d L K, h1⟩ ⟨(a.val * nS d L K + ℓ.val) % nS d L K, h2⟩ = ξ a ℓ := by
    intro h1 h2
    have ha_eq : (⟨(a.val * nS d L K + ℓ.val) / nS d L K, h1⟩ : Fin k) = a := Fin.ext hdiv
    have hℓ_eq : (⟨(a.val * nS d L K + ℓ.val) % nS d L K, h2⟩ : Fin (nS d L K)) = ℓ := Fin.ext hmod
    rw [ha_eq, hℓ_eq]
  rw [hξ]

lemma ordPos_repBits_lap {k : ℕ} (hd : 0 < d) (hK : 0 < K)
    (ωE : Fin (nS d L K) → Bool) (a : ℕ) (ha : a ≤ k) :
    ordPos d L K hd (fun _ : Fin k => ωE) (a * nS d L K) = (torusPerm d L K hd ωE)^[a] 0 := by
  induction a with
  | zero => simp [ordPos]
  | succ a ih =>
    have ha' : a < k := Nat.lt_of_succ_le ha
    have hlap : ∀ m ≤ nS d L K,
        ordPos d L K hd (fun _ : Fin k => ωE) (a * nS d L K + m) =
          torusPermRange d L K hd ωE 0 m ((torusPerm d L K hd ωE)^[a] 0) := by
      intro m hm
      induction m with
      | zero => simp [ih (Nat.le_of_succ_le ha), torusPermRange]
      | succ m ihm =>
        have hmlt : m < nS d L K := Nat.lt_of_succ_le hm
        rw [← Nat.add_assoc, ordPos_lap_step d L K hd hK (fun _ => ωE) ⟨a, ha'⟩ ⟨m, hmlt⟩,
          ihm (Nat.le_of_succ_le hm), torusPermRange_succ d L K hd ωE (Nat.zero_le m) hmlt]
        simp only [layerSwap]; split_ifs <;> rfl
    have heq : (a + 1) * nS d L K = a * nS d L K + nS d L K := by rw [Nat.add_mul, one_mul]
    rw [heq, hlap (nS d L K) le_rfl, Function.iterate_succ_apply']
    rfl

/-- Expectation over `k` independent laps of any function depending only on steps `[0, t)` times
an indicator of the endpoint `ordPosFrom t x (b - t) = y` factors out `ordWalkMat t b y x`. -/
lemma kMass_expect_tail {k : ℕ} (hd : 0 < d) (hK : 0 < K) (pE : ℝ)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k * nS d L K)
    (F : (Fin k → Fin (nS d L K) → Bool) → ℝ)
    (hF_indep : ∀ ξ₁ ξ₂ : Fin k → Fin (nS d L K) → Bool,
      (∀ (i : Fin k) (ℓ : Fin (nS d L K)), i.val * nS d L K + ℓ.val < a → ξ₁ i ℓ = ξ₂ i ℓ) →
      F ξ₁ = F ξ₂)
    (x₀ : (Fin k → Fin (nS d L K) → Bool) → Tor d L)
    (hx₀_indep : ∀ ξ₁ ξ₂ : Fin k → Fin (nS d L K) → Bool,
      (∀ (i : Fin k) (ℓ : Fin (nS d L K)), i.val * nS d L K + ℓ.val < a → ξ₁ i ℓ = ξ₂ i ℓ) →
      x₀ ξ₁ = x₀ ξ₂)
    (y : Tor d L) :
    (∑ ξ : Fin k → Fin (nS d L K) → Bool,
      kMass d L K pE ξ * F ξ * (if ordPosFrom d L K hd ξ a (x₀ ξ) (b - a) = y then (1 : ℝ) else 0)) =
    ∑ ξ : Fin k → Fin (nS d L K) → Bool,
      kMass d L K pE ξ * F ξ * ordWalkMat d L hd pE a b y (x₀ ξ) := by
  have hnS : 0 < nS d L K := Nat.mul_pos hK (nE_pos d L hd)
  -- Induction on `m = b - a` backwards from `b`:
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
  rw [Nat.add_sub_cancel_left]
  induction m generalizing y with
  | zero =>
    simp only [add_zero, ordPosFrom, ordWalkMat_self, Matrix.one_apply]
    refine Finset.sum_congr rfl fun ξ _ => by
      by_cases h : x₀ ξ = y
      · subst h; simp
      · have h' : y ≠ x₀ ξ := Ne.symm h; simp [h, h']
  | succ m ih =>
    set t := a + m
    have htlt : t < k * nS d L K := by omega
    let lap : Fin k := ⟨t / nS d L K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let step : Fin (nS d L K) := ⟨t % nS d L K, Nat.mod_lt t hnS⟩
    let e := ordEdgeAt d L hd t
    have hidx_eq : lap.val * nS d L K + step.val = t := by
      dsimp only [lap, step]; rw [mul_comm]; exact Nat.div_add_mod t (nS d L K)
    -- Split the sum over the single bit `ξ lap step ∈ {false, true}`:
    let setBit : (Fin k → Fin (nS d L K) → Bool) → Bool → (Fin k → Fin (nS d L K) → Bool) :=
      fun ξ bit i ℓ => if i = lap ∧ ℓ = step then bit else ξ i ℓ
    have hF_set : ∀ ξ bit, F (setBit ξ bit) = F ξ := fun ξ bit =>
      hF_indep _ _ fun i ℓ hilt => by
        dsimp only [setBit]
        have hne : ¬ (i = lap ∧ ℓ = step) := by
          rintro ⟨rfl, rfl⟩; omega
        simp [hne]
    have hx₀_set : ∀ ξ bit, x₀ (setBit ξ bit) = x₀ ξ := fun ξ bit =>
      hx₀_indep _ _ fun i ℓ hilt => by
        dsimp only [setBit]
        have hne : ¬ (i = lap ∧ ℓ = step) := by
          rintro ⟨rfl, rfl⟩; omega
        simp [hne]
    have hpos_set : ∀ ξ bit, ordPosFrom d L K hd (setBit ξ bit) a (x₀ ξ) m =
        ordPosFrom d L K hd ξ a (x₀ ξ) m := fun ξ bit => by
      have hgen : ∀ r ≤ m, ordPosFrom d L K hd (setBit ξ bit) a (x₀ ξ) r =
          ordPosFrom d L K hd ξ a (x₀ ξ) r := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r ihr =>
          dsimp only [ordPosFrom]
          rw [ihr (Nat.le_of_succ_le hr)]
          by_cases hlt : a + r < k * nS d L K
          · simp only [hlt, dite_true]
            have hne : ∀ (h1 : (a + r) / nS d L K < k) (h2 : (a + r) % nS d L K < nS d L K),
                setBit ξ bit ⟨(a + r) / nS d L K, h1⟩ ⟨(a + r) % nS d L K, h2⟩ =
                ξ ⟨(a + r) / nS d L K, h1⟩ ⟨(a + r) % nS d L K, h2⟩ := by
              intro h1 h2
              have hne' : ¬ ((⟨(a + r) / nS d L K, h1⟩ : Fin k) = lap ∧
                  (⟨(a + r) % nS d L K, h2⟩ : Fin (nS d L K)) = step) := by
                rintro ⟨ha1, ha2⟩
                have h1' : (a + r) / nS d L K = t / nS d L K := congr_arg Fin.val ha1
                have h2' : (a + r) % nS d L K = t % nS d L K := congr_arg Fin.val ha2
                have hd1 := Nat.div_add_mod (a + r) (nS d L K)
                have hd2 := Nat.div_add_mod t (nS d L K)
                rw [h1', h2'] at hd1; omega
              simp only [setBit, hne', ↓reduceIte]
            rw [hne]
          · simp only [hlt, dite_false]
      exact hgen m le_rfl
    have hstep_pos : ∀ ξ : Fin k → Fin (nS d L K) → Bool,
        ordPosFrom d L K hd ξ a (x₀ ξ) (m + 1) =
          if ξ lap step then Equiv.swap e.1 (torTip e) (ordPosFrom d L K hd ξ a (x₀ ξ) m)
          else ordPosFrom d L K hd ξ a (x₀ ξ) m := fun ξ => by
      simp only [ordPosFrom, htlt, dite_true, t, e, lap, step]
    have hbit_avg : ∀ (G : (Fin k → Fin (nS d L K) → Bool) → Bool → ℝ),
        (∀ ξ bit, G (setBit ξ bit) bit = G ξ bit) →
        (∀ ξ bit₁ bit₂, G (setBit ξ bit₁) bit₂ = G ξ bit₂) →
        (∑ ξ : Fin k → Fin (nS d L K) → Bool, kMass d L K pE ξ * G ξ (ξ lap step)) =
        ∑ ξ : Fin k → Fin (nS d L K) → Bool,
          kMass d L K pE ξ * ((1 - pE) * G ξ false + pE * G ξ true) := by
      intro G _ hG_ind
      -- Factor `kMass` at `(lap, step)`:
      let restMass : (Fin k → Fin (nS d L K) → Bool) → ℝ := fun ξ =>
        ∏ p ∈ Finset.univ.erase (lap, step), if ξ p.1 p.2 then pE else 1 - pE
      have hkMass_eq : ∀ ξ : Fin k → Fin (nS d L K) → Bool,
          kMass d L K pE ξ = (if ξ lap step then pE else 1 - pE) * restMass ξ := fun ξ => by
        unfold kMass edgeMass
        rw [← Fintype.prod_prod_type', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (lap, step))]
      have hrest_set : ∀ ξ bit, restMass (setBit ξ bit) = restMass ξ := fun ξ bit => by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hne : ¬ (p.1 = lap ∧ p.2 = step) := by
          intro ⟨h1, h2⟩; exact (Finset.mem_erase.mp hp).1 (Prod.ext h1 h2)
        simp [setBit, hne]
      have hinv : Function.Involutive (fun ξ => setBit ξ (!ξ lap step)) := fun ξ => by
        funext i ℓ; dsimp only [setBit]
        by_cases h : i = lap ∧ ℓ = step
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp [h]
      let flip : (Fin k → Fin (nS d L K) → Bool) ≃ (Fin k → Fin (nS d L K) → Bool) := hinv.toPerm
      have hsum_split : ∀ (H : (Fin k → Fin (nS d L K) → Bool) → ℝ),
          (∑ ξ, H ξ) =
          (∑ ξ ∈ Finset.univ.filter (fun ξ => ξ lap step = false), H ξ) +
          (∑ ξ ∈ Finset.univ.filter (fun ξ => ξ lap step = true), H ξ) := fun H => by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2)]
        congr 1; ext ξ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases ξ lap step <;> simp
      have hbij : ∀ (H : (Fin k → Fin (nS d L K) → Bool) → ℝ),
          (∑ ξ ∈ Finset.univ.filter (fun ξ => ξ lap step = true), H ξ) =
          ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ lap step = false), H (setBit ξ true) := fun H => by
        refine Finset.sum_bij (fun ξ _ => setBit ξ false) ?_ ?_ ?_ ?_
        · intro ξ _; simp [setBit]
        · intro ξ₁ h₁ ξ₂ h₂ hEq
          have ht1 : ξ₁ lap step = true := (Finset.mem_filter.mp h₁).2
          have ht2 : ξ₂ lap step = true := (Finset.mem_filter.mp h₂).2
          funext i ℓ
          by_cases h : i = lap ∧ ℓ = step
          · rcases h with ⟨rfl, rfl⟩; rw [ht1, ht2]
          · have := congr_fun (congr_fun hEq i) ℓ; simpa [setBit, h] using this
        · intro ξ hξ
          refine ⟨setBit ξ true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [setBit]⟩, ?_⟩
          funext i ℓ; dsimp only [setBit]
          by_cases h : i = lap ∧ ℓ = step
          · rcases h with ⟨rfl, rfl⟩; simp [(Finset.mem_filter.mp hξ).2]
          · simp [h]
        · intro ξ hξ
          congr 1; funext i ℓ; dsimp only [setBit]
          by_cases h : i = lap ∧ ℓ = step
          · rcases h with ⟨rfl, rfl⟩; simp [(Finset.mem_filter.mp hξ).2]
          · simp [h]
      rw [hsum_split, hbij, ← Finset.sum_add_distrib]
      conv_rhs => rw [hsum_split, hbij, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ξ hξ => ?_
      have hf : ξ lap step = false := (Finset.mem_filter.mp hξ).2
      have hsf : setBit ξ true lap step = true := by simp [setBit]
      rw [hkMass_eq ξ, hkMass_eq (setBit ξ true), hf, hsf, hrest_set,
        hG_ind ξ true true, hG_ind ξ true false]
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have hL : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
          kMass d L K pE ξ * F ξ *
            (if ordPosFrom d L K hd ξ a (x₀ ξ) (m + 1) = y then (1 : ℝ) else 0)) =
        (1 - pE) * (∑ ξ : Fin k → Fin (nS d L K) → Bool,
          kMass d L K pE ξ * F ξ * (if ordPosFrom d L K hd ξ a (x₀ ξ) m = y then (1 : ℝ) else 0)) +
        pE * (∑ ξ : Fin k → Fin (nS d L K) → Bool,
          kMass d L K pE ξ * F ξ *
            (if ordPosFrom d L K hd ξ a (x₀ ξ) m = Equiv.swap e.1 (torTip e) y then (1 : ℝ) else 0)) := by
      let G : (Fin k → Fin (nS d L K) → Bool) → Bool → ℝ := fun ξ bit =>
        F ξ * (if (if bit then Equiv.swap e.1 (torTip e) (ordPosFrom d L K hd ξ a (x₀ ξ) m)
          else ordPosFrom d L K hd ξ a (x₀ ξ) m) = y then (1 : ℝ) else 0)
      have hG_ind : ∀ ξ bit₁ bit₂, G (setBit ξ bit₁) bit₂ = G ξ bit₂ := fun ξ bit₁ bit₂ => by
        dsimp only [G]; rw [hF_set, hx₀_set, hpos_set]
      have hrew : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
            kMass d L K pE ξ * F ξ *
              (if ordPosFrom d L K hd ξ a (x₀ ξ) (m + 1) = y then (1 : ℝ) else 0)) =
          ∑ ξ, kMass d L K pE ξ * G ξ (ξ lap step) := by
        refine Finset.sum_congr rfl fun ξ _ => by
          rw [mul_assoc, hstep_pos ξ]
      rw [hrew, hbit_avg G (fun ξ bit => hG_ind ξ bit bit) hG_ind]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      apply congrArg₂ (· + ·)
      · refine Finset.sum_congr rfl fun ξ _ => by
          dsimp only [G]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · refine Finset.sum_congr rfl fun ξ _ => ?_
        dsimp only [G]; simp only [↓reduceIte]
        have hsw : Equiv.swap e.1 (torTip e) (ordPosFrom d L K hd ξ a (x₀ ξ) m) = y ↔
            ordPosFrom d L K hd ξ a (x₀ ξ) m = Equiv.swap e.1 (torTip e) y := by
          constructor
          · intro h; rw [← h, Equiv.swap_apply_self]
          · intro h; rw [h, Equiv.swap_apply_self]
        rw [if_congr hsw rfl rfl]; ring
    rw [hL, ih y (by omega) (by omega), ih (Equiv.swap e.1 (torTip e) y) (by omega) (by omega)]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hsucc : ordWalkMat d L hd pE a (a + (m + 1)) y (x₀ ξ) =
        (1 - pE) * ordWalkMat d L hd pE a (a + m) y (x₀ ξ) +
        pE * ordWalkMat d L hd pE a (a + m) (Equiv.swap e.1 (torTip e) y) (x₀ ξ) := by
      rw [show a + (m + 1) = (a + m) + 1 by omega, ordWalkMat_succ d L hd pE (Nat.le_add_right a m)]
      unfold ordSwapMat
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, swapMat, e, t, add_mul, Finset.sum_add_distrib]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ y) h
      · rw [Finset.sum_eq_single (Equiv.swap (ordEdgeAt d L hd (a + m)).1 (torTip (ordEdgeAt d L hd (a + m))) y)]
        · simp [Equiv.swap_apply_self]
        · intro z _ hne
          have hne' : Equiv.swap (ordEdgeAt d L hd (a + m)).1 (torTip (ordEdgeAt d L hd (a + m))) z ≠ y :=
            fun h => hne (by rw [← h, Equiv.swap_apply_self])
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsucc]; ring

lemma ordPos_depends_lt {k : ℕ} (hd : 0 < d) (hK : 0 < K) (t : ℕ) :
    ∀ ξ₁ ξ₂ : Fin k → Fin (nS d L K) → Bool,
      (∀ (i : Fin k) (ℓ : Fin (nS d L K)), i.val * nS d L K + ℓ.val < t → ξ₁ i ℓ = ξ₂ i ℓ) →
      ordPos d L K hd ξ₁ t = ordPos d L K hd ξ₂ t := by
  have hnS : 0 < nS d L K := Nat.mul_pos hK (nE_pos d L hd)
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro ξ₁ ξ₂ hEq
    have hprev := ih ξ₁ ξ₂ fun i ℓ hilt => hEq i ℓ (Nat.lt_succ_of_lt hilt)
    dsimp only [ordPos]
    rw [hprev]
    by_cases hlt : t < k * nS d L K
    · simp only [hlt, dite_true]
      have heq_t : ∀ (h1 : t / nS d L K < k) (h2 : t % nS d L K < nS d L K),
          ξ₁ ⟨t / nS d L K, h1⟩ ⟨t % nS d L K, h2⟩ = ξ₂ ⟨t / nS d L K, h1⟩ ⟨t % nS d L K, h2⟩ := by
        intro h1 h2
        apply hEq
        have hd1 := Nat.div_add_mod t (nS d L K)
        dsimp only; rw [mul_comm]; omega
      rw [heq_t]
    · simp only [hlt, dite_false]

/-- Single-bit jump factorization at time `t < k * nS`: forces `ξ` at step `t` to be `true` (cost `pE`). -/
lemma kMass_expect_bit_true {k : ℕ} (hd : 0 < d) (hK : 0 < K) (pE : ℝ)
    {t : ℕ} (ht : t < k * nS d L K)
    (F : (Fin k → Fin (nS d L K) → Bool) → ℝ)
    (hF_indep : ∀ ξ₁ ξ₂ : Fin k → Fin (nS d L K) → Bool,
      (∀ (i : Fin k) (ℓ : Fin (nS d L K)), i.val * nS d L K + ℓ.val < t → ξ₁ i ℓ = ξ₂ i ℓ) →
      F ξ₁ = F ξ₂) :
    let hnS : 0 < nS d L K := Nat.mul_pos hK (nE_pos d L hd)
    let lap : Fin k := ⟨t / nS d L K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let step : Fin (nS d L K) := ⟨t % nS d L K, Nat.mod_lt t hnS⟩
    (∑ ξ : Fin k → Fin (nS d L K) → Bool,
      kMass d L K pE ξ * F ξ * (if ξ lap step = true then (1 : ℝ) else 0)) =
    pE * ∑ ξ : Fin k → Fin (nS d L K) → Bool, kMass d L K pE ξ * F ξ := by
  intro hnS lap step
  let setBit : (Fin k → Fin (nS d L K) → Bool) → Bool → (Fin k → Fin (nS d L K) → Bool) :=
    fun ξ bit i ℓ => if i = lap ∧ ℓ = step then bit else ξ i ℓ
  have hF_set : ∀ ξ bit, F (setBit ξ bit) = F ξ := fun ξ bit =>
    hF_indep _ _ fun i ℓ hilt => by
      dsimp only [setBit]
      have hne : ¬ (i = lap ∧ ℓ = step) := by
        rintro ⟨rfl, rfl⟩
        have hd1 := Nat.div_add_mod t (nS d L K)
        dsimp only [lap, step] at hilt; rw [mul_comm] at hd1; omega
      simp [hne]
  let restMass : (Fin k → Fin (nS d L K) → Bool) → ℝ := fun ξ =>
    ∏ p ∈ Finset.univ.erase (lap, step), if ξ p.1 p.2 then pE else 1 - pE
  have hkMass_eq : ∀ ξ, kMass d L K pE ξ = (if ξ lap step then pE else 1 - pE) * restMass ξ := fun ξ => by
    unfold kMass edgeMass
    rw [← Fintype.prod_prod_type', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (lap, step))]
  have hrest_set : ∀ ξ bit, restMass (setBit ξ bit) = restMass ξ := fun ξ bit =>
    Finset.prod_congr rfl fun p hp => by
      have hne : ¬ (p.1 = lap ∧ p.2 = step) := fun ⟨h1, h2⟩ => (Finset.mem_erase.mp hp).1 (Prod.ext h1 h2)
      simp [setBit, hne]
  have hsum_split : ∀ (H : (Fin k → Fin (nS d L K) → Bool) → ℝ),
      (∑ ξ, H ξ) =
      (∑ ξ ∈ Finset.univ.filter (fun ξ => ξ lap step = false), H ξ) +
      (∑ ξ ∈ Finset.univ.filter (fun ξ => ξ lap step = true), H ξ) := fun H => by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2)]
    congr 1; ext ξ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases ξ lap step <;> simp
  have hbij : ∀ (H : (Fin k → Fin (nS d L K) → Bool) → ℝ),
      (∑ ξ ∈ Finset.univ.filter (fun ξ => ξ lap step = true), H ξ) =
      ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ lap step = false), H (setBit ξ true) := fun H => by
    refine Finset.sum_bij (fun ξ _ => setBit ξ false) ?_ ?_ ?_ ?_
    · intro ξ _; simp [setBit]
    · intro ξ₁ h₁ ξ₂ h₂ hEq
      have ht1 : ξ₁ lap step = true := (Finset.mem_filter.mp h₁).2
      have ht2 : ξ₂ lap step = true := (Finset.mem_filter.mp h₂).2
      funext i ℓ
      by_cases h : i = lap ∧ ℓ = step
      · rcases h with ⟨rfl, rfl⟩; rw [ht1, ht2]
      · have := congr_fun (congr_fun hEq i) ℓ; simpa [setBit, h] using this
    · intro ξ hξ
      refine ⟨setBit ξ true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [setBit]⟩, ?_⟩
      funext i ℓ; dsimp only [setBit]
      by_cases h : i = lap ∧ ℓ = step
      · rcases h with ⟨rfl, rfl⟩; simp [(Finset.mem_filter.mp hξ).2]
      · simp [h]
    · intro ξ hξ
      congr 1; funext i ℓ; dsimp only [setBit]
      by_cases h : i = lap ∧ ℓ = step
      · rcases h with ⟨rfl, rfl⟩; simp [(Finset.mem_filter.mp hξ).2]
      · simp [h]
  rw [hsum_split, hbij, ← Finset.sum_add_distrib]
  conv_rhs => rw [hsum_split, hbij, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  have hf : ξ lap step = false := (Finset.mem_filter.mp hξ).2
  have hsf : setBit ξ true lap step = true := by simp [setBit]
  rw [hkMass_eq ξ, hkMass_eq (setBit ξ true), hf, hsf, hrest_set, hF_set]
  simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-! ## Section 2: Strand-Disjoint Compression Injection `(Φ, Ψ)` (§8) -/

/-- Strand-disjoint closed `k`-lap bridge: returns to `0` at `k * nS` and all `k` strands remain
at `ℓ_∞`-distance `≥ 2` at every step `ℓ : Fin (nS d L K)`. -/
def isStrandDisj {k : ℕ} (hd : 0 < d) (ξ : Fin k → Fin (nS d L K) → Bool) : Prop :=
  ordPos d L K hd ξ (k * nS d L K) = 0 ∧
  ∀ (ℓ : Fin (nS d L K)) (a b : Fin k), a ≠ b →
    2 ≤ rhoT (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val))
             (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val))

lemma rhoT_edge_endpoints_le_one (_hL : 2 ≤ L) (e : TorEdge d L) :
    rhoT e.1 (torTip e) ≤ 1 := by
  unfold rhoT
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have hlt := deltaZ_lt (e.1 j) (torTip e j)
  have hnn : 0 ≤ min (deltaZ (e.1 j) (torTip e j) : ℝ) ((L : ℝ) - (deltaZ (e.1 j) (torTip e j) : ℝ)) :=
    le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))
  rw [Real.norm_of_nonneg hnn]
  unfold torTip
  by_cases hj : j = e.2
  · subst hj
    simp only [Function.update_self]
    have hlt' : deltaZ (e.1 e.2) (e.1 e.2 + 1) < L := deltaZ_lt _ _
    have hmin := min_deltaZ_intCast_le (L := L) ((e.1 e.2).val : ℤ) (((e.1 e.2).val : ℤ) + 1)
    have h1 : (((e.1 e.2).val : ℤ) : ZMod L) = e.1 e.2 := by simp
    have h2 : ((((e.1 e.2).val : ℤ) + 1 : ℤ) : ZMod L) = e.1 e.2 + 1 := by push_cast; simp
    rw [h1, h2] at hmin
    have hnat : min (deltaZ (e.1 e.2) (e.1 e.2 + 1)) (L - deltaZ (e.1 e.2) (e.1 e.2 + 1)) ≤ 1 := by
      simpa using hmin
    have hcast : min (deltaZ (e.1 e.2) (e.1 e.2 + 1) : ℝ) ((L : ℝ) - (deltaZ (e.1 e.2) (e.1 e.2 + 1) : ℝ)) =
        ((min (deltaZ (e.1 e.2) (e.1 e.2 + 1)) (L - deltaZ (e.1 e.2) (e.1 e.2 + 1)) : ℕ) : ℝ) := by
      rw [Nat.cast_min, Nat.cast_sub hlt'.le]
    rw [hcast]; exact_mod_cast hnat
  · simp only [Function.update_of_ne hj, deltaZ_self, Nat.cast_zero, sub_zero]
    exact (min_le_left _ _).trans zero_le_one

lemma strandDisj_at_most_one_touch {k : ℕ} (hd : 0 < d) (hL : 2 ≤ L)
    {ξ : Fin k → Fin (nS d L K) → Bool} (hSD : isStrandDisj d L K hd ξ)
    (ℓ : Fin (nS d L K)) (a b : Fin k)
    (ha : ordPos d L K hd ξ (a.val * nS d L K + ℓ.val) = (edgeAt d L K hd ℓ).1 ∨
          ordPos d L K hd ξ (a.val * nS d L K + ℓ.val) = torTip (edgeAt d L K hd ℓ))
    (hb : ordPos d L K hd ξ (b.val * nS d L K + ℓ.val) = (edgeAt d L K hd ℓ).1 ∨
          ordPos d L K hd ξ (b.val * nS d L K + ℓ.val) = torTip (edgeAt d L K hd ℓ)) :
    a = b := by
  by_contra hne
  have h2 := hSD.2 ℓ a b hne
  have h1 : rhoT (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val))
                 (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val)) ≤ 1 := by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · rw [rhoT_self]; exact zero_le_one
    · exact rhoT_edge_endpoints_le_one d L hL (edgeAt d L K hd ℓ)
    · rw [rhoT_symm]; exact rhoT_edge_endpoints_le_one d L hL (edgeAt d L K hd ℓ)
    · rw [rhoT_self]; exact zero_le_one
  linarith

private def strandActLap {k : ℕ} (hd : 0 < d) (hk_pos : 0 < k)
    (pos : ℕ → Tor d L) (ℓ : Fin (nS d L K)) : Fin k :=
  if h : ∃ a : Fin k, pos (a.val * nS d L K + ℓ.val) = (edgeAt d L K hd ℓ).1 ∨
      pos (a.val * nS d L K + ℓ.val) = torTip (edgeAt d L K hd ℓ)
  then Classical.choose h
  else ⟨0, hk_pos⟩

private def strandPhi {k : ℕ} (hd : 0 < d) (hk_pos : 0 < k)
    (ξ : Fin k → Fin (nS d L K) → Bool) (ℓ : Fin (nS d L K)) : Bool :=
  ξ (strandActLap d L K hd hk_pos (ordPos d L K hd ξ) ℓ) ℓ

private def strandPsi {k : ℕ} (hd : 0 < d) (hk_pos : 0 < k)
    (ξ : Fin k → Fin (nS d L K) → Bool) (b : Fin (k - 1)) (ℓ : Fin (nS d L K)) : Bool :=
  ξ (Equiv.swap ⟨0, hk_pos⟩ (strandActLap d L K hd hk_pos (ordPos d L K hd ξ) ℓ) ⟨b.val + 1, by omega⟩) ℓ

private lemma strandPhi_pos_eq {k : ℕ} (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) (hk_pos : 0 < k)
    (ξ : Fin k → Fin (nS d L K) → Bool) (hSD : isStrandDisj d L K hd ξ) :
    ∀ t ≤ k * nS d L K, ordPos d L K hd (fun _ : Fin k => strandPhi d L K hd hk_pos ξ) t =
      ordPos d L K hd ξ t := by
  have hnS : 0 < nS d L K := Nat.mul_pos hK (nE_pos d L hd)
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have htlt : t < k * nS d L K := Nat.lt_of_succ_le ht
    let a : Fin k := ⟨t / nS d L K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let ℓ : Fin (nS d L K) := ⟨t % nS d L K, Nat.mod_lt t hnS⟩
    have hteq : a.val * nS d L K + ℓ.val = t := by
      dsimp only [a, ℓ]; rw [mul_comm]; exact Nat.div_add_mod t (nS d L K)
    rw [← hteq, ordPos_lap_step d L K hd hK _ a ℓ, ordPos_lap_step d L K hd hK ξ a ℓ,
      hteq, ih (Nat.le_of_succ_le ht), ← hteq]
    by_cases htouch : ordPos d L K hd ξ (a.val * nS d L K + ℓ.val) = (edgeAt d L K hd ℓ).1 ∨
        ordPos d L K hd ξ (a.val * nS d L K + ℓ.val) = torTip (edgeAt d L K hd ℓ)
    · have hex : ∃ a' : Fin k,
          ordPos d L K hd ξ (a'.val * nS d L K + ℓ.val) = (edgeAt d L K hd ℓ).1 ∨
          ordPos d L K hd ξ (a'.val * nS d L K + ℓ.val) = torTip (edgeAt d L K hd ℓ) := ⟨a, htouch⟩
      have ha_eq : strandActLap d L K hd hk_pos (ordPos d L K hd ξ) ℓ = a := by
        unfold strandActLap; simp only [hex, dite_true]
        exact strandDisj_at_most_one_touch d L K hd hL hSD ℓ _ a (Classical.choose_spec hex) htouch
      simp only [strandPhi, ha_eq]
    · push Not at htouch
      rw [Equiv.swap_apply_of_ne_of_ne htouch.1 htouch.2]
      simp

private lemma strandComp_injOn {k : ℕ} (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) (hk_pos : 0 < k) :
    Set.InjOn (fun ξ => (strandPhi d L K hd hk_pos ξ, strandPsi d L K hd hk_pos ξ))
      {ξ | isStrandDisj d L K hd ξ} := by
  intro ξ₁ hSD₁ ξ₂ hSD₂ hEq
  have hΦ : strandPhi d L K hd hk_pos ξ₁ = strandPhi d L K hd hk_pos ξ₂ := congr_arg Prod.fst hEq
  have hΨ : strandPsi d L K hd hk_pos ξ₁ = strandPsi d L K hd hk_pos ξ₂ := congr_arg Prod.snd hEq
  have hpos12 : ∀ t ≤ k * nS d L K, ordPos d L K hd ξ₁ t = ordPos d L K hd ξ₂ t := fun t ht => by
    rw [← strandPhi_pos_eq d L K hd hL hK hk_pos ξ₁ hSD₁ t ht, hΦ,
      strandPhi_pos_eq d L K hd hL hK hk_pos ξ₂ hSD₂ t ht]
  have hact_eq : ∀ ℓ : Fin (nS d L K),
      strandActLap d L K hd hk_pos (ordPos d L K hd ξ₁) ℓ =
      strandActLap d L K hd hk_pos (ordPos d L K hd ξ₂) ℓ := fun ℓ => by
    have hpt : ∀ a : Fin k, ordPos d L K hd ξ₁ (a.val * nS d L K + ℓ.val) =
        ordPos d L K hd ξ₂ (a.val * nS d L K + ℓ.val) := fun a => by
      apply hpos12
      have ha : a.val + 1 ≤ k := a.isLt
      have h1 := Nat.mul_le_mul_right (nS d L K) ha
      rw [Nat.add_mul, one_mul] at h1; omega
    unfold strandActLap
    have hiff : (∃ a : Fin k, ordPos d L K hd ξ₁ (a.val * nS d L K + ℓ.val) = (edgeAt d L K hd ℓ).1 ∨
          ordPos d L K hd ξ₁ (a.val * nS d L K + ℓ.val) = torTip (edgeAt d L K hd ℓ)) ↔
        (∃ a : Fin k, ordPos d L K hd ξ₂ (a.val * nS d L K + ℓ.val) = (edgeAt d L K hd ℓ).1 ∨
          ordPos d L K hd ξ₂ (a.val * nS d L K + ℓ.val) = torTip (edgeAt d L K hd ℓ)) := by
      constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨a, by simpa [hpt a] using ha⟩
    by_cases hex1 : ∃ a : Fin k, ordPos d L K hd ξ₁ (a.val * nS d L K + ℓ.val) = (edgeAt d L K hd ℓ).1 ∨
        ordPos d L K hd ξ₁ (a.val * nS d L K + ℓ.val) = torTip (edgeAt d L K hd ℓ)
    · have hex2 := hiff.mp hex1
      simp only [hex1, hex2, dite_true]
      exact strandDisj_at_most_one_touch d L K hd hL hSD₁ ℓ _ _
        (Classical.choose_spec hex1) (by simpa [hpt] using Classical.choose_spec hex2)
    · have hex2 : ¬ _ := fun h => hex1 (hiff.mpr h)
      simp only [hex1, hex2, dite_false]
  funext a ℓ
  set a₀ := strandActLap d L K hd hk_pos (ordPos d L K hd ξ₁) ℓ
  by_cases ha : a = a₀
  · subst ha
    have h1 := congr_fun hΦ ℓ
    unfold strandPhi at h1
    rwa [← hact_eq ℓ] at h1
  · set idx : Fin k := Equiv.swap ⟨0, hk_pos⟩ a₀ a
    have hidx_ne0 : idx.val ≠ 0 := by
      intro h0
      have hidx0 : idx = ⟨0, hk_pos⟩ := Fin.ext h0
      have : a = a₀ := by
        have := congr_arg (Equiv.swap ⟨0, hk_pos⟩ a₀) hidx0
        dsimp only [idx] at this
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact this
      exact ha this
    let b : Fin (k - 1) := ⟨idx.val - 1, by have := idx.isLt; omega⟩
    have hb_eq : (⟨b.val + 1, by omega⟩ : Fin k) = idx := Fin.ext (by dsimp only [b]; omega)
    have h1 := congr_fun (congr_fun hΨ b) ℓ
    unfold strandPsi at h1
    rw [← hact_eq ℓ, hb_eq] at h1
    have hsw_inv : Equiv.swap ⟨0, hk_pos⟩ a₀ idx = a := Equiv.swap_apply_self ⟨0, hk_pos⟩ a₀ a
    rwa [hsw_inv] at h1

private lemma strandComp_mass_eq {k : ℕ} (hd : 0 < d) (hk_pos : 0 < k) (pE : ℝ)
    (ξ : Fin k → Fin (nS d L K) → Bool) :
    kMass d L K pE ξ =
      edgeMass d L K pE (strandPhi d L K hd hk_pos ξ) *
      kMass d L K pE (strandPsi d L K hd hk_pos ξ) := by
  unfold kMass edgeMass
  rw [Finset.prod_comm (f := fun a ℓ => if ξ a ℓ = true then pE else 1 - pE)]
  rw [Finset.prod_comm (f := fun a ℓ => if strandPsi d L K hd hk_pos ξ a ℓ = true then pE else 1 - pE)]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  set a₀ := strandActLap d L K hd hk_pos (ordPos d L K hd ξ) ℓ
  rw [← Equiv.prod_comp (Equiv.swap ⟨0, hk_pos⟩ a₀) (fun a : Fin k => if ξ a ℓ then pE else 1 - pE)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hk_pos⟩ : Fin k))]
  apply congrArg₂ (· * ·)
  · unfold strandPhi; rw [Equiv.swap_apply_left]
  · refine Finset.prod_bij (fun (a : Fin k) (ha : a ∈ Finset.univ.erase ⟨0, hk_pos⟩) =>
        (⟨a.val - 1, by
          have hne : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          have := a.isLt; omega⟩ : Fin (k - 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ hEq
      have hne1 : a₁.val ≠ 0 := fun h => (Finset.mem_erase.mp ha₁).1 (Fin.ext h)
      have hne2 : a₂.val ≠ 0 := fun h => (Finset.mem_erase.mp ha₂).1 (Fin.ext h)
      have hv := congr_arg Fin.val hEq; dsimp only at hv
      exact Fin.ext (by omega)
    · intro b _
      refine ⟨⟨b.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
        have := congr_arg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩,
        Fin.ext (by dsimp only; omega)⟩
    · intro a ha
      have hne : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      have heq : (⟨a.val - 1 + 1, by omega⟩ : Fin k) = a := Fin.ext (by dsimp only; omega)
      simp only [strandPsi, heq]; rfl

private lemma sum_le_sum_of_injOn_prod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α → Prop) [DecidablePred P] (Q : β → Prop) [DecidablePred Q]
    (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ)
    (φ : α → β) (ψ : α → γ)
    (hmap : ∀ a, P a → Q (φ a))
    (hinj : ∀ a₁ a₂, P a₁ → P a₂ → φ a₁ = φ a₂ → ψ a₁ = ψ a₂ → a₁ = a₂)
    (hmass : ∀ a, f a = g (φ a) * h (ψ a))
    (hg : ∀ b, 0 ≤ g b) (hh : ∀ c, 0 ≤ h c) (hhsum : ∑ c : γ, h c = 1) :
    (∑ a : α, if P a then f a else 0) ≤ ∑ b : β, if Q b then g b else 0 := by
  classical
  let SD : Finset α := Finset.univ.filter P
  let HIT : Finset β := Finset.univ.filter Q
  let comp : α → β × γ := fun a => (φ a, ψ a)
  have hsub : SD.image comp ⊆ HIT ×ˢ (Finset.univ : Finset γ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hmap a (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _⟩
  calc (∑ a : α, if P a then f a else 0)
      = ∑ a ∈ SD, f a := by rw [Finset.sum_filter]
    _ = ∑ a ∈ SD, g (comp a).1 * h (comp a).2 :=
        Finset.sum_congr rfl fun a _ => hmass a
    _ = ∑ p ∈ SD.image comp, g p.1 * h p.2 :=
        (Finset.sum_image (f := fun p : β × γ => g p.1 * h p.2) fun a₁ h₁ a₂ h₂ hEq =>
          hinj a₁ a₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
            (congr_arg Prod.fst hEq) (congr_arg Prod.snd hEq)).symm
    _ ≤ ∑ p ∈ HIT ×ˢ (Finset.univ : Finset γ), g p.1 * h p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hg p.1) (hh p.2)
    _ = ∑ b ∈ HIT, g b := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun b _ => by dsimp only; rw [← Finset.mul_sum, hhsum, mul_one]
    _ = ∑ b : β, if Q b then g b else 0 := by rw [Finset.sum_filter]

/-- **Exact Strand-Disjoint Compression Lower Bound**:
`P_{edgeMass}(torHitZero ωE k) ≥ P_{kMass}(isStrandDisj ξ)` for every `k ≥ 1`! -/
theorem prob_torHitZero_ge_strandDisj {k : ℕ} (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    (hk : 1 ≤ k) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) :
    (∑ ξ : Fin k → Fin (nS d L K) → Bool, if isStrandDisj d L K hd ξ then kMass d L K pE ξ else 0) ≤
    ∑ ωE : Fin (nS d L K) → Bool, if torHitZero d L K hd ωE k then edgeMass d L K pE ωE else 0 := by
  have hk_pos : 0 < k := by omega
  have hnS : 0 < nS d L K := Nat.mul_pos hK (nE_pos d L hd)
  refine sum_le_sum_of_injOn_prod
    (fun ξ => isStrandDisj d L K hd ξ) (fun ωE => torHitZero d L K hd ωE k)
    (kMass d L K pE) (edgeMass d L K pE) (kMass d L K pE)
    (strandPhi d L K hd hk_pos) (strandPsi d L K hd hk_pos)
    ?_ ?_ (strandComp_mass_eq d L K hd hk_pos pE)
    (edgeMass_nonneg d L K hp0 hp1) (kMass_nonneg d L K hp0 hp1) (sum_kMass d L K pE)
  · intro ξ hSD
    refine ⟨hk_pos, ?_, fun j hj0 hjk => ?_⟩
    · rw [← ordPos_repBits_lap d L K hd hK (strandPhi d L K hd hk_pos ξ) k le_rfl,
        strandPhi_pos_eq d L K hd hL hK hk_pos ξ hSD _ le_rfl]
      exact hSD.1
    · rw [← ordPos_repBits_lap d L K hd hK (strandPhi d L K hd hk_pos ξ) j (le_of_lt hjk),
        strandPhi_pos_eq d L K hd hL hK hk_pos ξ hSD _ (Nat.mul_le_mul_right _ (le_of_lt hjk))]
      intro h0
      have h2 := hSD.2 ⟨0, hnS⟩ ⟨j, hjk⟩ ⟨0, hk_pos⟩ (fun h => by
        have hv := congr_arg Fin.val h; dsimp only at hv; omega)
      simp only [Nat.add_zero, Nat.zero_mul, ordPos] at h2
      rw [h0, rhoT_self] at h2; linarith
  · intro ξ₁ ξ₂ h₁ h₂ hΦ hΨ
    exact strandComp_injOn d L K hd hL hK hk_pos h₁ h₂ (Prod.ext hΦ hΨ)

/-! ## Section 3: Bad-Bridge Collision Union Bound (§8) -/

lemma card_rhoT_ball_one_le (x : Tor d L) :
    ((Finset.univ : Finset (Tor d L)).filter (fun y => rhoT y x ≤ 1)).card ≤ 3 ^ d := by
  let S : Finset (Tor d L) := Finset.univ.filter (fun y => rhoT y x ≤ 1)
  let box : Finset (Fin d → Fin 3) := Finset.univ
  have hcard_box : box.card = 3 ^ d := by simp [box]
  rw [← hcard_box]
  -- Each coordinate `y i - x i` is in `{0, 1, -1}` (at most 3 choices)!
  let emb3 : (Fin d → Fin 3) → Tor d L := fun f i =>
    x i + if (f i).val = 0 then 0 else if (f i).val = 1 then 1 else -1
  have hsub : S ⊆ box.image emb3 := by
    intro y hy
    have h1 : rhoT y x ≤ 1 := (Finset.mem_filter.mp hy).2
    have hcoord : ∀ i : Fin d, y i - x i = 0 ∨ y i - x i = 1 ∨ y i - x i = -1 := by
      intro i
      have hi : ‖(min (deltaZ (y i) (x i) : ℝ) ((L : ℝ) - (deltaZ (y i) (x i) : ℝ)))‖ ≤ 1 :=
        (norm_le_pi_norm _ i).trans h1
      have hlt := deltaZ_lt (y i) (x i)
      have hnn : 0 ≤ min (deltaZ (y i) (x i) : ℝ) ((L : ℝ) - (deltaZ (y i) (x i) : ℝ)) :=
        le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))
      rw [Real.norm_of_nonneg hnn] at hi
      have hcast : min (deltaZ (y i) (x i) : ℝ) ((L : ℝ) - (deltaZ (y i) (x i) : ℝ)) =
          ((min (deltaZ (y i) (x i)) (L - deltaZ (y i) (x i)) : ℕ) : ℝ) := by
        rw [Nat.cast_min, Nat.cast_sub hlt.le]
      rw [hcast] at hi
      have hnat : min (deltaZ (y i) (x i)) (L - deltaZ (y i) (x i)) ≤ 1 := by exact_mod_cast hi
      have hcases : deltaZ (y i) (x i) = 0 ∨ deltaZ (y i) (x i) = 1 ∨ deltaZ (y i) (x i) = L - 1 := by
        rcases min_le_iff.mp hnat with h | h <;> omega
      have hLpos : 0 < L := NeZero.pos L
      rcases hcases with h0 | h1' | hm1
      · left
        unfold deltaZ at h0
        have hveq : (y i).val = (x i).val := by omega
        have heq : y i = x i := by rw [← ZMod.natCast_zmod_val (y i), ← ZMod.natCast_zmod_val (x i), hveq]
        rw [heq, sub_self]
      · unfold deltaZ at h1'
        have hpm : ((y i).val : ℤ) - ((x i).val : ℤ) = 1 ∨ ((y i).val : ℤ) - ((x i).val : ℤ) = -1 := by omega
        rcases hpm with hp | hm
        · right; left
          have hc := congr_arg (Int.cast (R := ZMod L)) hp
          push_cast at hc; simpa [ZMod.natCast_zmod_val] using hc
        · right; right
          have hc := congr_arg (Int.cast (R := ZMod L)) hm
          push_cast at hc; simpa [ZMod.natCast_zmod_val] using hc
      · unfold deltaZ at hm1
        have hpm : ((y i).val : ℤ) - ((x i).val : ℤ) = (L : ℤ) - 1 ∨
            ((y i).val : ℤ) - ((x i).val : ℤ) = -((L : ℤ) - 1) := by omega
        rcases hpm with hp | hm
        · right; right
          have hc := congr_arg (Int.cast (R := ZMod L)) hp
          push_cast at hc; simpa [ZMod.natCast_zmod_val, ZMod.natCast_self] using hc
        · right; left
          have hc := congr_arg (Int.cast (R := ZMod L)) hm
          push_cast at hc; simpa [ZMod.natCast_zmod_val, ZMod.natCast_self] using hc
    refine Finset.mem_image.mpr ⟨fun i =>
      if y i - x i = 0 then ⟨0, by omega⟩
      else if y i - x i = 1 then ⟨1, by omega⟩
      else ⟨2, by omega⟩, Finset.mem_univ _, ?_⟩
    funext i; dsimp only [emb3]
    by_cases h0 : y i - x i = 0
    · simp only [h0, ↓reduceIte, add_zero]; exact (sub_eq_zero.mp h0).symm
    · by_cases h1'' : y i - x i = 1
      · simp only [h0, ↓reduceIte]
        simp only [h1'', ↓reduceIte]
        change x i + (if (1 : ℕ) = 0 then (0 : ZMod L) else if (1 : ℕ) = 1 then 1 else -1) = y i
        simp only [Nat.one_ne_zero, ↓reduceIte]
        rw [← h1'']; ring
      · have hm : y i - x i = -1 := by
          rcases hcoord i with h | h | h
          · exact absurd h h0
          · exact absurd h h1''
          · exact h
        simp only [h0, h1'', ↓reduceIte]
        change x i + (if (2 : ℕ) = 0 then (0 : ZMod L) else if (2 : ℕ) = 1 then 1 else -1) = y i
        simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rw [← hm]; ring
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma ordWalkMat_step_l1_le (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (z : Tor d L) :
    (∑ x : Tor d L, |ordWalkMat d L hd pE a c x z - ordWalkMat d L hd pE a b x z|) ≤
      2 * ((c - b : ℕ) : ℝ) * pE := by
  induction c with
  | zero =>
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero hbc
    subst hb0; simp
  | succ c ih =>
    by_cases hEq : b = c + 1
    · subst hEq; simp
    · have hbc' : b ≤ c := by omega
      have h1 : ∀ x : Tor d L,
          |ordWalkMat d L hd pE a (c + 1) x z - ordWalkMat d L hd pE a b x z| ≤
          |ordWalkMat d L hd pE a (c + 1) x z - ordWalkMat d L hd pE a c x z| +
          |ordWalkMat d L hd pE a c x z - ordWalkMat d L hd pE a b x z| :=
        fun x => abs_sub_le _ _ _
      have hstep : (∑ x : Tor d L,
            |ordWalkMat d L hd pE a (c + 1) x z - ordWalkMat d L hd pE a c x z|) ≤ 2 * pE := by
        set e := ordEdgeAt d L hd c
        have hdiff : ∀ x : Tor d L,
            ordWalkMat d L hd pE a (c + 1) x z - ordWalkMat d L hd pE a c x z =
              pE * (ordWalkMat d L hd pE a c (Equiv.swap e.1 (torTip e) x) z -
                ordWalkMat d L hd pE a c x z) := fun x => by
          rw [ordWalkMat_succ d L hd pE (hab.trans hbc')]
          unfold ordSwapMat
          simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.one_apply, swapMat, e, add_mul, Finset.sum_add_distrib]
          simp_rw [mul_assoc, ← Finset.mul_sum]
          have hs1 : (∑ w : Tor d L, (if x = w then (1 : ℝ) else 0) * ordWalkMat d L hd pE a c w z) =
              ordWalkMat d L hd pE a c x z := by
            rw [Finset.sum_eq_single x]; · simp
            · intro w _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ x) h
          have hs2 : (∑ w : Tor d L, (if Equiv.swap e.1 (torTip e) w = x then (1 : ℝ) else 0) *
                ordWalkMat d L hd pE a c w z) =
              ordWalkMat d L hd pE a c (Equiv.swap e.1 (torTip e) x) z := by
            rw [Finset.sum_eq_single (Equiv.swap e.1 (torTip e) x)]
            · simp [Equiv.swap_apply_self]
            · intro w _ hne
              have hne' : Equiv.swap e.1 (torTip e) w ≠ x := fun h => hne (by rw [← h, Equiv.swap_apply_self])
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hs1, hs2]; ring
        simp_rw [hdiff, abs_mul, abs_of_nonneg hp0, ← Finset.mul_sum]
        calc pE * ∑ x : Tor d L, |ordWalkMat d L hd pE a c (Equiv.swap e.1 (torTip e) x) z -
                ordWalkMat d L hd pE a c x z|
            ≤ pE * 2 := mul_le_mul_of_nonneg_left (by
              calc (∑ x : Tor d L, |ordWalkMat d L hd pE a c (Equiv.swap e.1 (torTip e) x) z -
                      ordWalkMat d L hd pE a c x z|)
                  ≤ ∑ x : Tor d L, (ordWalkMat d L hd pE a c (Equiv.swap e.1 (torTip e) x) z +
                      ordWalkMat d L hd pE a c x z) := Finset.sum_le_sum fun x _ => by
                    have h1 := ordWalkMat_nonneg d L hd hp0 hp1 (hab.trans hbc') (Equiv.swap e.1 (torTip e) x) z
                    have h2 := ordWalkMat_nonneg d L hd hp0 hp1 (hab.trans hbc') x z
                    rw [abs_le]; constructor <;> linarith
                _ = 2 := by
                    rw [Finset.sum_add_distrib,
                      Equiv.sum_comp (Equiv.swap e.1 (torTip e)) (fun x => ordWalkMat d L hd pE a c x z),
                      ordWalkMat_col_sum d L hd pE (hab.trans hbc') z]; norm_num) hp0
          _ = 2 * pE := mul_comm pE 2
      have hsub : ((c + 1 - b : ℕ) : ℝ) = ((c - b : ℕ) : ℝ) + 1 := by
        have : c + 1 - b = (c - b) + 1 := by omega
        rw [this]; push_cast; ring
      calc (∑ x : Tor d L, |ordWalkMat d L hd pE a (c + 1) x z - ordWalkMat d L hd pE a b x z|)
          ≤ (∑ x : Tor d L, |ordWalkMat d L hd pE a (c + 1) x z - ordWalkMat d L hd pE a c x z|) +
            (∑ x : Tor d L, |ordWalkMat d L hd pE a c x z - ordWalkMat d L hd pE a b x z|) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun x _ => h1 x
        _ ≤ 2 * pE + 2 * ((c - b : ℕ) : ℝ) * pE := add_le_add hstep (ih hbc')
        _ = 2 * ((c + 1 - b : ℕ) : ℝ) * pE := by rw [hsub]; ring

lemma ordWalkMat_back_step_l1_le (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (z : Tor d L) :
    (∑ x : Tor d L, |ordWalkMat d L hd pE a c z x - ordWalkMat d L hd pE b c z x|) ≤
      2 * ((b - a : ℕ) : ℝ) * pE := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
  rw [Nat.add_sub_cancel_left]
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have ha1 : a + 1 ≤ a + (m + 1) := by omega
    have h1 : ∀ x : Tor d L,
        |ordWalkMat d L hd pE a c z x - ordWalkMat d L hd pE (a + (m + 1)) c z x| ≤
        |ordWalkMat d L hd pE a c z x - ordWalkMat d L hd pE (a + 1) c z x| +
        |ordWalkMat d L hd pE (a + 1) c z x - ordWalkMat d L hd pE (a + (m + 1)) c z x| :=
      fun x => abs_sub_le _ _ _
    have hstep : (∑ x : Tor d L,
          |ordWalkMat d L hd pE a c z x - ordWalkMat d L hd pE (a + 1) c z x|) ≤ 2 * pE := by
      set e := ordEdgeAt d L hd a
      have hdiff : ∀ x : Tor d L,
          ordWalkMat d L hd pE a c z x - ordWalkMat d L hd pE (a + 1) c z x =
            pE * (ordWalkMat d L hd pE (a + 1) c z (Equiv.swap e.1 (torTip e) x) -
              ordWalkMat d L hd pE (a + 1) c z x) := fun x => by
        rw [← ordWalkMat_add d L hd pE (Nat.le_succ a) (ha1.trans hbc),
          ordWalkMat_succ d L hd pE le_rfl, ordWalkMat_self, Matrix.mul_one]
        unfold ordSwapMat
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, swapMat, e, mul_add, Finset.sum_add_distrib]
        have hs1 : (∑ w : Tor d L, ordWalkMat d L hd pE (a + 1) c z w *
              ((1 - pE) * if w = x then (1 : ℝ) else 0)) =
            (1 - pE) * ordWalkMat d L hd pE (a + 1) c z x := by
          rw [Finset.sum_eq_single x]; · simp; ring
          · intro w _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ x) h
        have hs2 : (∑ w : Tor d L, ordWalkMat d L hd pE (a + 1) c z w *
              (pE * if Equiv.swap e.1 (torTip e) x = w then (1 : ℝ) else 0)) =
            pE * ordWalkMat d L hd pE (a + 1) c z (Equiv.swap e.1 (torTip e) x) := by
          rw [Finset.sum_eq_single (Equiv.swap e.1 (torTip e) x)]
          · simp; ring
          · intro w _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs1, hs2]; ring
      simp_rw [hdiff, abs_mul, abs_of_nonneg hp0, ← Finset.mul_sum]
      calc pE * ∑ x : Tor d L, |ordWalkMat d L hd pE (a + 1) c z (Equiv.swap e.1 (torTip e) x) -
              ordWalkMat d L hd pE (a + 1) c z x|
          ≤ pE * 2 := mul_le_mul_of_nonneg_left (by
            calc (∑ x : Tor d L, |ordWalkMat d L hd pE (a + 1) c z (Equiv.swap e.1 (torTip e) x) -
                    ordWalkMat d L hd pE (a + 1) c z x|)
                ≤ ∑ x : Tor d L, (ordWalkMat d L hd pE (a + 1) c z (Equiv.swap e.1 (torTip e) x) +
                    ordWalkMat d L hd pE (a + 1) c z x) := Finset.sum_le_sum fun x _ => by
                  have h1 := ordWalkMat_nonneg d L hd hp0 hp1 (ha1.trans hbc) z (Equiv.swap e.1 (torTip e) x)
                  have h2 := ordWalkMat_nonneg d L hd hp0 hp1 (ha1.trans hbc) z x
                  rw [abs_le]; constructor <;> linarith
              _ = 2 := by
                  rw [Finset.sum_add_distrib, Equiv.sum_comp (Equiv.swap e.1 (torTip e)),
                    ordWalkMat_row_sum d L hd pE (ha1.trans hbc) z]; norm_num) hp0
        _ = 2 * pE := mul_comm pE 2
    have hih := ih (a := a + 1) (by omega)
    rw [show a + 1 + m = a + (m + 1) by omega] at hih
    calc (∑ x : Tor d L, |ordWalkMat d L hd pE a c z x - ordWalkMat d L hd pE (a + (m + 1)) c z x|)
        ≤ (∑ x : Tor d L, |ordWalkMat d L hd pE a c z x - ordWalkMat d L hd pE (a + 1) c z x|) +
          (∑ x : Tor d L, |ordWalkMat d L hd pE (a + 1) c z x - ordWalkMat d L hd pE (a + (m + 1)) c z x|) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun x _ => h1 x
      _ ≤ 2 * pE + 2 * (m : ℝ) * pE := add_le_add hstep (hih hbc)
      _ = 2 * ((m + 1 : ℕ) : ℝ) * pE := by push_cast; ring

/-- Slice-sum bound for any `f : Tor d L → ℝ` with `∑ x, f x = 1` and `f ≥ 0`:
`∑ e : TorEdge d L, (f e.1 + f (torTip e)) = 2 * d`. -/
lemma sum_edges_endpoints (f : Tor d L → ℝ) :
    (∑ e : TorEdge d L, (f e.1 + f (torTip e))) = 2 * (d : ℝ) * ∑ x : Tor d L, f x := by
  rw [Fintype.sum_prod_type_right]
  have hdir : ∀ i : Fin d, (∑ u : Tor d L, (f u + f (torTip (u, i)))) = 2 * ∑ x : Tor d L, f x := fun i => by
    rw [Finset.sum_add_distrib]
    let sh : Tor d L ≃ Tor d L := Equiv.addRight (fun j => if j = i then (1 : ZMod L) else 0)
    have hsh : (∑ u : Tor d L, f (torTip (u, i))) = ∑ x : Tor d L, f x := by
      have h1 : ∀ u : Tor d L, torTip (u, i) = sh u := fun u => by
        funext j; by_cases hji : j = i <;> simp [torTip, sh, hji]
      simp_rw [h1]; exact Equiv.sum_comp sh f
    rw [hsh]; ring
  simp_rw [hdir, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Single-slice jump-collision sum bound (used for both first-half and second-half bad-bridge bounds). -/
lemma slice_endpoints_pert_le (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (a_base s : ℕ) (h_le : a_base ≤ s * nE d L) :
    (∑ r : Fin (nE d L),
      (ordWalkMat d L hd pE a_base (s * nE d L + r.val) (torEdgeEquiv d L r).1 0 +
       ordWalkMat d L hd pE a_base (s * nE d L + r.val) (torTip (torEdgeEquiv d L r)) 0)) ≤
    2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE := by
  have hbase : (∑ r : Fin (nE d L),
        (ordWalkMat d L hd pE a_base (s * nE d L) (torEdgeEquiv d L r).1 0 +
         ordWalkMat d L hd pE a_base (s * nE d L) (torTip (torEdgeEquiv d L r)) 0)) = 2 * (d : ℝ) := by
    rw [(torEdgeEquiv d L).sum_comp (fun e =>
      ordWalkMat d L hd pE a_base (s * nE d L) e.1 0 +
      ordWalkMat d L hd pE a_base (s * nE d L) (torTip e) 0),
      sum_edges_endpoints d L (fun x => ordWalkMat d L hd pE a_base (s * nE d L) x 0),
      ordWalkMat_col_sum d L hd pE h_le 0, mul_one]
  rw [← hbase]
  have hdiff : ∀ r : Fin (nE d L),
      (ordWalkMat d L hd pE a_base (s * nE d L + r.val) (torEdgeEquiv d L r).1 0 +
       ordWalkMat d L hd pE a_base (s * nE d L + r.val) (torTip (torEdgeEquiv d L r)) 0) -
      (ordWalkMat d L hd pE a_base (s * nE d L) (torEdgeEquiv d L r).1 0 +
       ordWalkMat d L hd pE a_base (s * nE d L) (torTip (torEdgeEquiv d L r)) 0) ≤
      4 * (nE d L : ℝ) * pE := fun r => by
    have hl1 := ordWalkMat_step_l1_le d L hd hp0 hp1 h_le (Nat.le_add_right _ r.val) 0
    have hsub : s * nE d L + r.val - s * nE d L = r.val := Nat.add_sub_cancel_left _ _
    rw [hsub] at hl1
    have hr_le : (r.val : ℝ) ≤ (nE d L : ℝ) := by exact_mod_cast le_of_lt r.isLt
    let diffF : Tor d L → ℝ := fun x =>
      |ordWalkMat d L hd pE a_base (s * nE d L + r.val) x 0 - ordWalkMat d L hd pE a_base (s * nE d L) x 0|
    have h1 : ordWalkMat d L hd pE a_base (s * nE d L + r.val) (torEdgeEquiv d L r).1 0 -
        ordWalkMat d L hd pE a_base (s * nE d L) (torEdgeEquiv d L r).1 0 ≤ 2 * (r.val : ℝ) * pE :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := diffF) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (torEdgeEquiv d L r).1)).trans hl1)
    have h2 : ordWalkMat d L hd pE a_base (s * nE d L + r.val) (torTip (torEdgeEquiv d L r)) 0 -
        ordWalkMat d L hd pE a_base (s * nE d L) (torTip (torEdgeEquiv d L r)) 0 ≤ 2 * (r.val : ℝ) * pE :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := diffF) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (torTip (torEdgeEquiv d L r)))).trans hl1)
    have hrp : 2 * (r.val : ℝ) * pE ≤ 2 * (nE d L : ℝ) * pE := by nlinarith
    linarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hdiff r
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

lemma slice_back_endpoints_pert_le (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (c_top s : ℕ) (h_le : (s + 1) * nE d L ≤ c_top) :
    (∑ r : Fin (nE d L),
      (ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top 0 (torEdgeEquiv d L r).1 +
       ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top 0 (torTip (torEdgeEquiv d L r)))) ≤
    2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE := by
  have hbase : (∑ r : Fin (nE d L),
        (ordWalkMat d L hd pE ((s + 1) * nE d L) c_top 0 (torEdgeEquiv d L r).1 +
         ordWalkMat d L hd pE ((s + 1) * nE d L) c_top 0 (torTip (torEdgeEquiv d L r)))) = 2 * (d : ℝ) := by
    rw [(torEdgeEquiv d L).sum_comp (fun e =>
      ordWalkMat d L hd pE ((s + 1) * nE d L) c_top 0 e.1 +
      ordWalkMat d L hd pE ((s + 1) * nE d L) c_top 0 (torTip e)),
      sum_edges_endpoints d L (fun x => ordWalkMat d L hd pE ((s + 1) * nE d L) c_top 0 x),
      ordWalkMat_row_sum d L hd pE h_le 0, mul_one]
  rw [← hbase]
  have hdiff : ∀ r : Fin (nE d L),
      (ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top 0 (torEdgeEquiv d L r).1 +
       ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top 0 (torTip (torEdgeEquiv d L r))) -
      (ordWalkMat d L hd pE ((s + 1) * nE d L) c_top 0 (torEdgeEquiv d L r).1 +
       ordWalkMat d L hd pE ((s + 1) * nE d L) c_top 0 (torTip (torEdgeEquiv d L r))) ≤
      4 * (nE d L : ℝ) * pE := fun r => by
    have hle1 : s * nE d L + r.val + 1 ≤ (s + 1) * nE d L := by
      rw [Nat.add_mul, one_mul]; have := r.isLt; omega
    have hl1 := ordWalkMat_back_step_l1_le d L hd hp0 hp1 hle1 h_le 0
    have hsub : (s + 1) * nE d L - (s * nE d L + r.val + 1) ≤ nE d L := by
      rw [Nat.add_mul, one_mul]; omega
    have hr_le : (((s + 1) * nE d L - (s * nE d L + r.val + 1) : ℕ) : ℝ) ≤ (nE d L : ℝ) := by
      exact_mod_cast hsub
    let diffF : Tor d L → ℝ := fun x =>
      |ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top 0 x -
        ordWalkMat d L hd pE ((s + 1) * nE d L) c_top 0 x|
    have h1 : ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top 0 (torEdgeEquiv d L r).1 -
        ordWalkMat d L hd pE ((s + 1) * nE d L) c_top 0 (torEdgeEquiv d L r).1 ≤
        2 * (((s + 1) * nE d L - (s * nE d L + r.val + 1) : ℕ) : ℝ) * pE :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := diffF) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (torEdgeEquiv d L r).1)).trans hl1)
    have h2 : ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top 0 (torTip (torEdgeEquiv d L r)) -
        ordWalkMat d L hd pE ((s + 1) * nE d L) c_top 0 (torTip (torEdgeEquiv d L r)) ≤
        2 * (((s + 1) * nE d L - (s * nE d L + r.val + 1) : ℕ) : ℝ) * pE :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := diffF) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (torTip (torEdgeEquiv d L r)))).trans hl1)
    have hrp : 2 * (((s + 1) * nE d L - (s * nE d L + r.val + 1) : ℕ) : ℝ) * pE ≤
        2 * (nE d L : ℝ) * pE := by nlinarith
    linarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hdiff r
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- Pairwise fixed-time collision probability at time `t0 ∈ {0, (K/2)*nE}` for `a < b < k`. -/
lemma prob_pair_close_at_time_le {k : ℕ} (hd : 0 < d) (hK : 10 ≤ K)
    {pE M_pt : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hM0 : 0 ≤ M_pt)
    (a b : Fin k) (hab : a.val < b.val) (t0 : ℕ) (ht0 : t0 < nS d L K)
    (hgap_mid : ∀ x y : Tor d L,
      ordWalkMat d L hd pE (a.val * nS d L K + t0) (b.val * nS d L K + t0) y x ≤ M_pt)
    (hgap_outer : (∀ x y : Tor d L, ordWalkMat d L hd pE 0 (a.val * nS d L K + t0) x y ≤ M_pt) ∨
      (∀ x y : Tor d L, ordWalkMat d L hd pE (b.val * nS d L K + t0) (k * nS d L K) y x ≤ M_pt)) :
    (∑ ξ : Fin k → Fin (nS d L K) → Bool,
      if ordPos d L K hd ξ (k * nS d L K) = 0 ∧
          rhoT (ordPos d L K hd ξ (a.val * nS d L K + t0))
               (ordPos d L K hd ξ (b.val * nS d L K + t0)) ≤ 1
      then kMass d L K pE ξ else 0) ≤
    (3 : ℝ) ^ d * M_pt ^ 2 := by
  have hKpos : 0 < K := by omega
  set t1 := a.val * nS d L K + t0
  set t2 := b.val * nS d L K + t0
  set t3 := k * nS d L K
  have h12 : t1 ≤ t2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_of_lt hab)) t0
  have h23 : t2 ≤ t3 := by
    have hb1 : b.val + 1 ≤ k := b.isLt
    have h1 := Nat.mul_le_mul_right (nS d L K) hb1
    rw [Nat.add_mul, one_mul] at h1; omega
  -- Decompose over `(x, y)` with `rhoT x y ≤ 1`:
  have hdecomp : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        if ordPos d L K hd ξ t3 = 0 ∧ rhoT (ordPos d L K hd ξ t1) (ordPos d L K hd ξ t2) ≤ 1
        then kMass d L K pE ξ else 0) =
      ∑ x : Tor d L, ∑ y ∈ Finset.univ.filter (fun y => rhoT x y ≤ 1),
        ordWalkMat d L hd pE 0 t1 x 0 * ordWalkMat d L hd pE t1 t2 y x * ordWalkMat d L hd pE t2 t3 0 y := by
    have hpt : ∀ ξ : Fin k → Fin (nS d L K) → Bool,
        (if ordPos d L K hd ξ t3 = 0 ∧ rhoT (ordPos d L K hd ξ t1) (ordPos d L K hd ξ t2) ≤ 1
         then kMass d L K pE ξ else 0) =
        ∑ x : Tor d L, ∑ y ∈ Finset.univ.filter (fun y => rhoT x y ≤ 1),
          kMass d L K pE ξ *
            (if ordPos d L K hd ξ t1 = x then (1 : ℝ) else 0) *
            (if ordPos d L K hd ξ t2 = y then (1 : ℝ) else 0) *
            (if ordPos d L K hd ξ t3 = 0 then (1 : ℝ) else 0) := fun ξ => by
      rw [Finset.sum_eq_single (ordPos d L K hd ξ t1)]
      · by_cases hcl : rhoT (ordPos d L K hd ξ t1) (ordPos d L K hd ξ t2) ≤ 1
        · rw [Finset.sum_eq_single (ordPos d L K hd ξ t2)]
          · simp [hcl]
          · intro y _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (ordPos d L K hd ξ t2), hcl⟩) h
        · simp only [hcl, and_false, ↓reduceIte]
          symm; refine Finset.sum_eq_zero fun y hy => ?_
          have hne : ordPos d L K hd ξ t2 ≠ y := fun h => hcl (h ▸ (Finset.mem_filter.mp hy).2)
          simp [hne]
      · intro x _ hne; exact Finset.sum_eq_zero fun y _ => by simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    -- Peel off `t3`, then `t2`, then `t1` using `kMass_expect_tail`:
    have hstep3 := kMass_expect_tail d L K hd hKpos pE h23 le_rfl
      (fun ξ => (if ordPos d L K hd ξ t1 = x then (1 : ℝ) else 0) *
        (if ordPos d L K hd ξ t2 = y then (1 : ℝ) else 0))
      (fun ξ₁ ξ₂ hEq => by
        rw [ordPos_depends_lt d L K hd hKpos t1 ξ₁ ξ₂ (fun i ℓ h => hEq i ℓ (lt_of_lt_of_le h h12)),
          ordPos_depends_lt d L K hd hKpos t2 ξ₁ ξ₂ hEq])
      (fun ξ => ordPos d L K hd ξ t2)
      (fun ξ₁ ξ₂ hEq => ordPos_depends_lt d L K hd hKpos t2 ξ₁ ξ₂ hEq) 0
    have hlhs3 : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
          kMass d L K pE ξ * (if ordPos d L K hd ξ t1 = x then (1 : ℝ) else 0) *
            (if ordPos d L K hd ξ t2 = y then (1 : ℝ) else 0) *
            (if ordPos d L K hd ξ t3 = 0 then (1 : ℝ) else 0)) =
        ∑ ξ : Fin k → Fin (nS d L K) → Bool,
          kMass d L K pE ξ *
            ((if ordPos d L K hd ξ t1 = x then (1 : ℝ) else 0) *
             (if ordPos d L K hd ξ t2 = y then (1 : ℝ) else 0)) *
            (if ordPosFrom d L K hd ξ t2 (ordPos d L K hd ξ t2) (t3 - t2) = 0 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [ordPos_add, Nat.add_sub_cancel' h23]; ring
    rw [hlhs3, hstep3]
    have hpull3 : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
          kMass d L K pE ξ *
            ((if ordPos d L K hd ξ t1 = x then (1 : ℝ) else 0) *
             (if ordPos d L K hd ξ t2 = y then (1 : ℝ) else 0)) *
            ordWalkMat d L hd pE t2 t3 0 (ordPos d L K hd ξ t2)) =
        (∑ ξ : Fin k → Fin (nS d L K) → Bool,
          kMass d L K pE ξ * (if ordPos d L K hd ξ t1 = x then (1 : ℝ) else 0) *
            (if ordPosFrom d L K hd ξ t1 (ordPos d L K hd ξ t1) (t2 - t1) = y then (1 : ℝ) else 0)) *
        ordWalkMat d L hd pE t2 t3 0 y := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [ordPos_add, Nat.add_sub_cancel' h12]
      by_cases h2 : ordPos d L K hd ξ t2 = y <;> simp [h2]
    rw [hpull3]
    have hstep2 := kMass_expect_tail d L K hd hKpos pE h12 h23
      (fun ξ => if ordPos d L K hd ξ t1 = x then (1 : ℝ) else 0)
      (fun ξ₁ ξ₂ hEq => by rw [ordPos_depends_lt d L K hd hKpos t1 ξ₁ ξ₂ hEq])
      (fun ξ => ordPos d L K hd ξ t1)
      (fun ξ₁ ξ₂ hEq => ordPos_depends_lt d L K hd hKpos t1 ξ₁ ξ₂ hEq) y
    rw [hstep2]
    have hpull2 : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
          kMass d L K pE ξ * (if ordPos d L K hd ξ t1 = x then (1 : ℝ) else 0) *
            ordWalkMat d L hd pE t1 t2 y (ordPos d L K hd ξ t1)) =
        (∑ ξ : Fin k → Fin (nS d L K) → Bool,
          kMass d L K pE ξ * (1 : ℝ) *
            (if ordPosFrom d L K hd ξ 0 0 (t1 - 0) = x then (1 : ℝ) else 0)) *
        ordWalkMat d L hd pE t1 t2 y x := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Nat.sub_zero, ordPosFrom_zero_eq]
      by_cases h1 : ordPos d L K hd ξ t1 = x <;> simp [h1]
    rw [hpull2]
    have hstep1 := kMass_expect_tail d L K hd hKpos pE (Nat.zero_le t1) (h12.trans h23)
      (fun _ => (1 : ℝ)) (fun _ _ _ => rfl) (fun _ => 0) (fun _ _ _ => rfl) x
    rw [hstep1]
    simp only [mul_one, ← Finset.sum_mul, sum_kMass, one_mul]
  rw [hdecomp]
  rcases hgap_outer with hleft | hright
  · calc (∑ x : Tor d L, ∑ y ∈ Finset.univ.filter (fun y => rhoT x y ≤ 1),
            ordWalkMat d L hd pE 0 t1 x 0 * ordWalkMat d L hd pE t1 t2 y x * ordWalkMat d L hd pE t2 t3 0 y)
        ≤ ∑ x : Tor d L, ∑ y ∈ Finset.univ.filter (fun y => rhoT x y ≤ 1),
            (M_pt * M_pt) * ordWalkMat d L hd pE t2 t3 0 y :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hleft x 0) (hgap_mid x y)
                (ordWalkMat_nonneg d L hd hp0 hp1 h12 y x) hM0)
              (ordWalkMat_nonneg d L hd hp0 hp1 h23 0 y)
      _ = (M_pt * M_pt) * ∑ y : Tor d L,
            ((Finset.univ.filter (fun x => rhoT x y ≤ 1)).card : ℝ) * ordWalkMat d L hd pE t2 t3 0 y := by
          have hswap : (∑ x : Tor d L, ∑ y ∈ Finset.univ.filter (fun y => rhoT x y ≤ 1),
                (M_pt * M_pt) * ordWalkMat d L hd pE t2 t3 0 y) =
              (M_pt * M_pt) * ∑ x : Tor d L, ∑ y : Tor d L,
                if rhoT x y ≤ 1 then ordWalkMat d L hd pE t2 t3 0 y else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
          rw [hswap, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun y _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M_pt * M_pt) * ∑ y : Tor d L, (3 : ℝ) ^ d * ordWalkMat d L hd pE t2 t3 0 y := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (mul_nonneg hM0 hM0)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_rhoT_ball_one_le d L y)
            (ordWalkMat_nonneg d L hd hp0 hp1 h23 0 y)
      _ = (3 : ℝ) ^ d * M_pt ^ 2 := by
          rw [← Finset.mul_sum, ordWalkMat_row_sum d L hd pE h23 0]; ring
  · calc (∑ x : Tor d L, ∑ y ∈ Finset.univ.filter (fun y => rhoT x y ≤ 1),
            ordWalkMat d L hd pE 0 t1 x 0 * ordWalkMat d L hd pE t1 t2 y x * ordWalkMat d L hd pE t2 t3 0 y)
        ≤ ∑ x : Tor d L, ∑ _y ∈ Finset.univ.filter (fun y => rhoT x y ≤ 1),
            ordWalkMat d L hd pE 0 t1 x 0 * (M_pt * M_pt) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hgap_mid x y) (hright y 0)
                (ordWalkMat_nonneg d L hd hp0 hp1 h23 0 y) hM0)
              (ordWalkMat_nonneg d L hd hp0 hp1 (Nat.zero_le t1) x 0)
      _ ≤ ∑ x : Tor d L, (3 : ℝ) ^ d * (ordWalkMat d L hd pE 0 t1 x 0 * (M_pt * M_pt)) :=
          Finset.sum_le_sum fun x _ => by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.univ.filter (fun y => rhoT x y ≤ 1)).card : ℝ) ≤ (3 : ℝ) ^ d := by
              have hsym : Finset.univ.filter (fun y => rhoT x y ≤ 1) =
                  Finset.univ.filter (fun y => rhoT y x ≤ 1) := by
                ext y; simp [rhoT_symm]
              rw [hsym]; exact_mod_cast card_rhoT_ball_one_le d L x
            exact mul_le_mul_of_nonneg_right hcard
              (mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 (Nat.zero_le t1) x 0) (mul_nonneg hM0 hM0))
      _ = (3 : ℝ) ^ d * M_pt ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ordWalkMat_col_sum d L hd pE (Nat.zero_le t1) 0]; ring

/-- Exact factorization when strand `a` jumps at step `ℓ` from `u` to `v = swap e u` and lands
within distance `≤ 1` of strand `b` at `ℓ + 1`. -/
lemma prob_pair_jumpA_exact {k : ℕ} (hd : 0 < d) (hK : 0 < K) (pE : ℝ)
    (a b : Fin k) (hab : a.val < b.val) (ℓ : Fin (nS d L K)) (u : Tor d L) :
    let e := edgeAt d L K hd ℓ
    let v := Equiv.swap e.1 (torTip e) u
    let t1 := a.val * nS d L K + ℓ.val
    let t2 := b.val * nS d L K + ℓ.val + 1
    let t3 := k * nS d L K
    (∑ ξ : Fin k → Fin (nS d L K) → Bool,
      if ordPos d L K hd ξ t3 = 0 ∧ ξ a ℓ = true ∧ ordPos d L K hd ξ t1 = u ∧
          rhoT v (ordPos d L K hd ξ t2) ≤ 1
      then kMass d L K pE ξ else 0) =
    ordWalkMat d L hd pE 0 t1 u 0 * pE *
      ∑ y' ∈ Finset.univ.filter (fun y' => rhoT v y' ≤ 1),
        ordWalkMat d L hd pE (t1 + 1) t2 y' v * ordWalkMat d L hd pE t2 t3 0 y' := by
  intro e v t1 t2 t3
  have hnS : 0 < nS d L K := Nat.mul_pos hK (nE_pos d L hd)
  have ht1_lt : t1 < k * nS d L K := by
    have ha : a.val + 1 ≤ k := a.isLt
    have h1 := Nat.mul_le_mul_right (nS d L K) ha
    rw [Nat.add_mul, one_mul] at h1; dsimp only [t1]; omega
  have h12 : t1 + 1 ≤ t2 := by
    have h1 := Nat.mul_le_mul_right (nS d L K) (le_of_lt hab)
    dsimp only [t1, t2]; omega
  have h23 : t2 ≤ t3 := by
    have hb : b.val + 1 ≤ k := b.isLt
    have h1 := Nat.mul_le_mul_right (nS d L K) hb
    rw [Nat.add_mul, one_mul] at h1; dsimp only [t2, t3]; omega
  have hdiv : t1 / nS d L K = a.val := by
    dsimp only [t1]; rw [mul_comm a.val, Nat.mul_add_div hnS, Nat.div_eq_of_lt ℓ.isLt, add_zero]
  have hmod : t1 % nS d L K = ℓ.val := by
    dsimp only [t1]; rw [mul_comm a.val, Nat.mul_add_mod, Nat.mod_eq_of_lt ℓ.isLt]
  have hpt : ∀ ξ : Fin k → Fin (nS d L K) → Bool,
      (if ordPos d L K hd ξ t3 = 0 ∧ ξ a ℓ = true ∧ ordPos d L K hd ξ t1 = u ∧
          rhoT v (ordPos d L K hd ξ t2) ≤ 1
       then kMass d L K pE ξ else 0) =
      ∑ y' ∈ Finset.univ.filter (fun y' => rhoT v y' ≤ 1),
        kMass d L K pE ξ *
          ((if ξ a ℓ = true then (1 : ℝ) else 0) * (if ordPos d L K hd ξ t1 = u then (1 : ℝ) else 0) *
           (if ordPos d L K hd ξ t2 = y' then (1 : ℝ) else 0)) *
          (if ordPos d L K hd ξ t3 = 0 then (1 : ℝ) else 0) := fun ξ => by
    by_cases hcl : rhoT v (ordPos d L K hd ξ t2) ≤ 1
    · rw [Finset.sum_eq_single (ordPos d L K hd ξ t2)]
      · by_cases h0 : ordPos d L K hd ξ t3 = 0 <;> by_cases hb' : ξ a ℓ = true <;>
          by_cases hu : ordPos d L K hd ξ t1 = u <;> simp [hcl, h0, hb', hu]
      · intro y' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (ordPos d L K hd ξ t2), hcl⟩) h
    · simp only [hcl, and_false, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun y' hy' => ?_
      have hne : ordPos d L K hd ξ t2 ≠ y' := fun h => hcl (h ▸ (Finset.mem_filter.mp hy').2)
      simp [hne]
  simp_rw [hpt]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  -- Step 1: peel `t2 → t3`:
  have hstep3 := kMass_expect_tail d L K hd hK pE h23 le_rfl
    (fun ξ => (if ξ a ℓ = true then (1 : ℝ) else 0) * (if ordPos d L K hd ξ t1 = u then (1 : ℝ) else 0) *
      (if ordPos d L K hd ξ t2 = y' then (1 : ℝ) else 0))
    (fun ξ₁ ξ₂ hEq => by
      have haℓ : ξ₁ a ℓ = ξ₂ a ℓ := hEq a ℓ (by dsimp only [t1, t2] at h12 ⊢; omega)
      rw [haℓ, ordPos_depends_lt d L K hd hK t1 ξ₁ ξ₂ (fun i m h => hEq i m (by omega)),
        ordPos_depends_lt d L K hd hK t2 ξ₁ ξ₂ hEq])
    (fun ξ => ordPos d L K hd ξ t2)
    (fun ξ₁ ξ₂ hEq => ordPos_depends_lt d L K hd hK t2 ξ₁ ξ₂ hEq) 0
  have hlhs3 : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ *
          ((if ξ a ℓ = true then (1 : ℝ) else 0) * (if ordPos d L K hd ξ t1 = u then (1 : ℝ) else 0) *
           (if ordPos d L K hd ξ t2 = y' then (1 : ℝ) else 0)) *
          (if ordPos d L K hd ξ t3 = 0 then (1 : ℝ) else 0)) =
      ∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ *
          ((if ξ a ℓ = true then (1 : ℝ) else 0) * (if ordPos d L K hd ξ t1 = u then (1 : ℝ) else 0) *
           (if ordPos d L K hd ξ t2 = y' then (1 : ℝ) else 0)) *
          (if ordPosFrom d L K hd ξ t2 (ordPos d L K hd ξ t2) (t3 - t2) = 0 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun ξ _ => by rw [ordPos_add, Nat.add_sub_cancel' h23]
  rw [hlhs3, hstep3]
  -- Step 2: peel `(t1 + 1) → t2`, noting when `ξ a ℓ = true ∧ ordPos t1 = u`, `ordPos (t1 + 1) = v`:
  have hpull3 : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ *
          ((if ξ a ℓ = true then (1 : ℝ) else 0) * (if ordPos d L K hd ξ t1 = u then (1 : ℝ) else 0) *
           (if ordPos d L K hd ξ t2 = y' then (1 : ℝ) else 0)) *
          ordWalkMat d L hd pE t2 t3 0 (ordPos d L K hd ξ t2)) =
      (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ *
          ((if ξ a ℓ = true then (1 : ℝ) else 0) * (if ordPos d L K hd ξ t1 = u then (1 : ℝ) else 0)) *
          (if ordPosFrom d L K hd ξ (t1 + 1) (ordPos d L K hd ξ (t1 + 1)) (t2 - (t1 + 1)) = y' then (1 : ℝ) else 0)) *
      ordWalkMat d L hd pE t2 t3 0 y' := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [ordPos_add, Nat.add_sub_cancel' h12]
    by_cases h2 : ordPos d L K hd ξ t2 = y' <;> simp [h2]
  rw [hpull3]
  have hstep2 := kMass_expect_tail d L K hd hK pE h12 h23
    (fun ξ => (if ξ a ℓ = true then (1 : ℝ) else 0) * (if ordPos d L K hd ξ t1 = u then (1 : ℝ) else 0))
    (fun ξ₁ ξ₂ hEq => by
      have haℓ : ξ₁ a ℓ = ξ₂ a ℓ := hEq a ℓ (by dsimp only [t1]; omega)
      rw [haℓ, ordPos_depends_lt d L K hd hK t1 ξ₁ ξ₂ (fun i m h => hEq i m (by omega))])
    (fun ξ => ordPos d L K hd ξ (t1 + 1))
    (fun ξ₁ ξ₂ hEq => ordPos_depends_lt d L K hd hK (t1 + 1) ξ₁ ξ₂ hEq) y'
  rw [hstep2]
  -- Step 3: replace `ordPos (t1 + 1)` by `v` and peel bit `ξ a ℓ = true`:
  have hpull2 : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ *
          ((if ξ a ℓ = true then (1 : ℝ) else 0) * (if ordPos d L K hd ξ t1 = u then (1 : ℝ) else 0)) *
          ordWalkMat d L hd pE (t1 + 1) t2 y' (ordPos d L K hd ξ (t1 + 1))) =
      (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ * (if ordPos d L K hd ξ t1 = u then (1 : ℝ) else 0) *
          (if ξ ⟨t1 / nS d L K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                ⟨t1 % nS d L K, Nat.mod_lt t1 hnS⟩ = true then (1 : ℝ) else 0)) *
      ordWalkMat d L hd pE (t1 + 1) t2 y' v := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ξ _ => ?_
    have hlap : (⟨t1 / nS d L K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin k) = a := Fin.ext hdiv
    have hst : (⟨t1 % nS d L K, Nat.mod_lt t1 hnS⟩ : Fin (nS d L K)) = ℓ := Fin.ext hmod
    rw [hlap, hst]
    by_cases hb' : ξ a ℓ = true
    · by_cases hu : ordPos d L K hd ξ t1 = u
      · have hv : ordPos d L K hd ξ (t1 + 1) = v := by
          dsimp only [t1, v, e]; rw [ordPos_lap_step d L K hd hK ξ a ℓ, hb', hu]; simp
        rw [hb', hu, hv]; simp
      · simp [hb', hu]
    · simp [hb']
  rw [hpull2]
  have hbit := kMass_expect_bit_true d L K hd hK pE ht1_lt
    (fun ξ => if ordPos d L K hd ξ t1 = u then (1 : ℝ) else 0)
    (fun ξ₁ ξ₂ hEq => by rw [ordPos_depends_lt d L K hd hK t1 ξ₁ ξ₂ hEq])
  rw [hbit]
  -- Step 4: peel `0 → t1`:
  have hstep1 := kMass_expect_tail d L K hd hK pE (Nat.zero_le t1) ht1_lt.le
    (fun _ => (1 : ℝ)) (fun _ _ _ => rfl) (fun _ => 0) (fun _ _ _ => rfl) u
  have hlhs1 : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ * (if ordPos d L K hd ξ t1 = u then (1 : ℝ) else 0)) =
      ∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ * (1 : ℝ) * (if ordPosFrom d L K hd ξ 0 0 (t1 - 0) = u then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun ξ _ => by rw [Nat.sub_zero, ordPosFrom_zero_eq, mul_one]
  rw [hlhs1, hstep1]
  simp only [mul_one, ← Finset.sum_mul, sum_kMass, one_mul]; ring

/-- Exact factorization when strand `b` jumps at step `ℓ` from `u` to `v = swap e u` and lands
within distance `≤ 1` of strand `a` at `ℓ + 1`. -/
lemma prob_pair_jumpB_exact {k : ℕ} (hd : 0 < d) (hK : 0 < K) (pE : ℝ)
    (a b : Fin k) (hab : a.val < b.val) (ℓ : Fin (nS d L K)) (u : Tor d L) :
    let e := edgeAt d L K hd ℓ
    let v := Equiv.swap e.1 (torTip e) u
    let t1 := a.val * nS d L K + ℓ.val + 1
    let t2 := b.val * nS d L K + ℓ.val
    let t3 := k * nS d L K
    (∑ ξ : Fin k → Fin (nS d L K) → Bool,
      if ordPos d L K hd ξ t3 = 0 ∧ ξ b ℓ = true ∧ ordPos d L K hd ξ t2 = u ∧
          rhoT (ordPos d L K hd ξ t1) v ≤ 1
      then kMass d L K pE ξ else 0) =
    (∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' v ≤ 1),
      ordWalkMat d L hd pE 0 t1 x' 0 * ordWalkMat d L hd pE t1 t2 u x') *
      pE * ordWalkMat d L hd pE (t2 + 1) t3 0 v := by
  intro e v t1 t2 t3
  have hnS : 0 < nS d L K := Nat.mul_pos hK (nE_pos d L hd)
  have ht2_lt : t2 < k * nS d L K := by
    have hb : b.val + 1 ≤ k := b.isLt
    have h1 := Nat.mul_le_mul_right (nS d L K) hb
    rw [Nat.add_mul, one_mul] at h1; dsimp only [t2]; omega
  have h12 : t1 ≤ t2 := by
    have hab1 : a.val + 1 ≤ b.val := hab
    have h1 := Nat.mul_le_mul_right (nS d L K) hab1
    rw [Nat.add_mul, one_mul] at h1; dsimp only [t1, t2]; omega
  have h23 : t2 + 1 ≤ t3 := ht2_lt
  have hdiv : t2 / nS d L K = b.val := by
    dsimp only [t2]; rw [mul_comm b.val, Nat.mul_add_div hnS, Nat.div_eq_of_lt ℓ.isLt, add_zero]
  have hmod : t2 % nS d L K = ℓ.val := by
    dsimp only [t2]; rw [mul_comm b.val, Nat.mul_add_mod, Nat.mod_eq_of_lt ℓ.isLt]
  have hpt : ∀ ξ : Fin k → Fin (nS d L K) → Bool,
      (if ordPos d L K hd ξ t3 = 0 ∧ ξ b ℓ = true ∧ ordPos d L K hd ξ t2 = u ∧
          rhoT (ordPos d L K hd ξ t1) v ≤ 1
       then kMass d L K pE ξ else 0) =
      ∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' v ≤ 1),
        kMass d L K pE ξ *
          ((if ordPos d L K hd ξ t1 = x' then (1 : ℝ) else 0) *
           (if ordPos d L K hd ξ t2 = u then (1 : ℝ) else 0) *
           (if ξ b ℓ = true then (1 : ℝ) else 0)) *
          (if ordPos d L K hd ξ t3 = 0 then (1 : ℝ) else 0) := fun ξ => by
    by_cases hcl : rhoT (ordPos d L K hd ξ t1) v ≤ 1
    · rw [Finset.sum_eq_single (ordPos d L K hd ξ t1)]
      · by_cases h0 : ordPos d L K hd ξ t3 = 0 <;> by_cases hb' : ξ b ℓ = true <;>
          by_cases hu : ordPos d L K hd ξ t2 = u <;> simp [hcl, h0, hb', hu]
      · intro x' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (ordPos d L K hd ξ t1), hcl⟩) h
    · simp only [hcl, and_false, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun x' hx' => ?_
      have hne : ordPos d L K hd ξ t1 ≠ x' := fun h => hcl (h ▸ (Finset.mem_filter.mp hx').2)
      simp [hne]
  simp_rw [hpt]
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  -- Step 1: peel `(t2 + 1) → t3`:
  have hstep3 := kMass_expect_tail d L K hd hK pE h23 le_rfl
    (fun ξ => (if ordPos d L K hd ξ t1 = x' then (1 : ℝ) else 0) *
      (if ordPos d L K hd ξ t2 = u then (1 : ℝ) else 0) * (if ξ b ℓ = true then (1 : ℝ) else 0))
    (fun ξ₁ ξ₂ hEq => by
      have hbℓ : ξ₁ b ℓ = ξ₂ b ℓ := hEq b ℓ (by dsimp only [t2]; omega)
      rw [hbℓ, ordPos_depends_lt d L K hd hK t1 ξ₁ ξ₂ (fun i m h => hEq i m (by omega)),
        ordPos_depends_lt d L K hd hK t2 ξ₁ ξ₂ (fun i m h => hEq i m (by omega))])
    (fun ξ => ordPos d L K hd ξ (t2 + 1))
    (fun ξ₁ ξ₂ hEq => ordPos_depends_lt d L K hd hK (t2 + 1) ξ₁ ξ₂ hEq) 0
  have hlhs3 : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ *
          ((if ordPos d L K hd ξ t1 = x' then (1 : ℝ) else 0) *
           (if ordPos d L K hd ξ t2 = u then (1 : ℝ) else 0) *
           (if ξ b ℓ = true then (1 : ℝ) else 0)) *
          (if ordPos d L K hd ξ t3 = 0 then (1 : ℝ) else 0)) =
      ∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ *
          ((if ordPos d L K hd ξ t1 = x' then (1 : ℝ) else 0) *
           (if ordPos d L K hd ξ t2 = u then (1 : ℝ) else 0) *
           (if ξ b ℓ = true then (1 : ℝ) else 0)) *
          (if ordPosFrom d L K hd ξ (t2 + 1) (ordPos d L K hd ξ (t2 + 1)) (t3 - (t2 + 1)) = 0 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun ξ _ => by rw [ordPos_add, Nat.add_sub_cancel' h23]
  rw [hlhs3, hstep3]
  -- Step 2: replace `ordPos (t2 + 1)` by `v` and peel bit `ξ b ℓ = true`:
  have hpull3 : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ *
          ((if ordPos d L K hd ξ t1 = x' then (1 : ℝ) else 0) *
           (if ordPos d L K hd ξ t2 = u then (1 : ℝ) else 0) *
           (if ξ b ℓ = true then (1 : ℝ) else 0)) *
          ordWalkMat d L hd pE (t2 + 1) t3 0 (ordPos d L K hd ξ (t2 + 1))) =
      (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ *
          ((if ordPos d L K hd ξ t1 = x' then (1 : ℝ) else 0) *
           (if ordPos d L K hd ξ t2 = u then (1 : ℝ) else 0)) *
          (if ξ ⟨t2 / nS d L K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                ⟨t2 % nS d L K, Nat.mod_lt t2 hnS⟩ = true then (1 : ℝ) else 0)) *
      ordWalkMat d L hd pE (t2 + 1) t3 0 v := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ξ _ => ?_
    have hlap : (⟨t2 / nS d L K, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin k) = b := Fin.ext hdiv
    have hst : (⟨t2 % nS d L K, Nat.mod_lt t2 hnS⟩ : Fin (nS d L K)) = ℓ := Fin.ext hmod
    rw [hlap, hst]
    by_cases hb' : ξ b ℓ = true
    · by_cases hu : ordPos d L K hd ξ t2 = u
      · have hv : ordPos d L K hd ξ (t2 + 1) = v := by
          dsimp only [t2, v, e]; rw [ordPos_lap_step d L K hd hK ξ b ℓ, hb', hu]; simp
        rw [hb', hu, hv]; simp
      · simp [hb', hu]
    · simp [hb']
  rw [hpull3]
  have hbit := kMass_expect_bit_true d L K hd hK pE ht2_lt
    (fun ξ => (if ordPos d L K hd ξ t1 = x' then (1 : ℝ) else 0) *
      (if ordPos d L K hd ξ t2 = u then (1 : ℝ) else 0))
    (fun ξ₁ ξ₂ hEq => by
      rw [ordPos_depends_lt d L K hd hK t1 ξ₁ ξ₂ (fun i m h => hEq i m (lt_of_lt_of_le h h12)),
        ordPos_depends_lt d L K hd hK t2 ξ₁ ξ₂ hEq])
  rw [hbit]
  -- Step 3: peel `t1 → t2`, then `0 → t1`:
  have hlhs2 : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ * ((if ordPos d L K hd ξ t1 = x' then (1 : ℝ) else 0) *
          (if ordPos d L K hd ξ t2 = u then (1 : ℝ) else 0))) =
      ∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ * (if ordPos d L K hd ξ t1 = x' then (1 : ℝ) else 0) *
          (if ordPosFrom d L K hd ξ t1 (ordPos d L K hd ξ t1) (t2 - t1) = u then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun ξ _ => by rw [ordPos_add, Nat.add_sub_cancel' h12]; ring
  rw [hlhs2, kMass_expect_tail d L K hd hK pE h12 ht2_lt.le
    (fun ξ => if ordPos d L K hd ξ t1 = x' then (1 : ℝ) else 0)
    (fun ξ₁ ξ₂ hEq => by rw [ordPos_depends_lt d L K hd hK t1 ξ₁ ξ₂ hEq])
    (fun ξ => ordPos d L K hd ξ t1)
    (fun ξ₁ ξ₂ hEq => ordPos_depends_lt d L K hd hK t1 ξ₁ ξ₂ hEq) u]
  have hpull1 : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ * (if ordPos d L K hd ξ t1 = x' then (1 : ℝ) else 0) *
          ordWalkMat d L hd pE t1 t2 u (ordPos d L K hd ξ t1)) =
      (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        kMass d L K pE ξ * (1 : ℝ) *
          (if ordPosFrom d L K hd ξ 0 0 (t1 - 0) = x' then (1 : ℝ) else 0)) *
      ordWalkMat d L hd pE t1 t2 u x' := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Nat.sub_zero, ordPosFrom_zero_eq]
    by_cases h1 : ordPos d L K hd ξ t1 = x' <;> simp [h1]
  rw [hpull1, kMass_expect_tail d L K hd hK pE (Nat.zero_le t1) (h12.trans ht2_lt.le)
    (fun _ => (1 : ℝ)) (fun _ _ _ => rfl) (fun _ => 0) (fun _ _ _ => rfl) x']
  simp only [mul_one, ← Finset.sum_mul, sum_kMass, one_mul]; ring

/-- Neighborhood-sum slice helper: summing `∑_{w : rhoT w v ≤ 1} f(w)` over both endpoints `v` of all
edges in a slice equals `2 * d * ∑_w #{v | rhoT w v ≤ 1} * f(w) ≤ 2 * d * 3^d * ∑ f`. -/
lemma sum_edges_ball_one_le (f : Tor d L → ℝ) (hf : ∀ w, 0 ≤ f w) :
    (∑ e : TorEdge d L,
      ((∑ w ∈ Finset.univ.filter (fun w => rhoT w e.1 ≤ 1), f w) +
       (∑ w ∈ Finset.univ.filter (fun w => rhoT w (torTip e) ≤ 1), f w))) ≤
    2 * (d : ℝ) * (3 : ℝ) ^ d * ∑ w : Tor d L, f w := by
  have h1 := sum_edges_endpoints d L (fun v => ∑ w ∈ Finset.univ.filter (fun w => rhoT w v ≤ 1), f w)
  rw [h1]
  have hswap : (∑ v : Tor d L, ∑ w ∈ Finset.univ.filter (fun w => rhoT w v ≤ 1), f w) =
      ∑ w : Tor d L, ((Finset.univ.filter (fun v => rhoT v w ≤ 1)).card : ℝ) * f w := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hsym : (∑ v : Tor d L, if rhoT w v ≤ 1 then f w else 0) =
        ∑ v : Tor d L, if rhoT v w ≤ 1 then f w else 0 :=
      Finset.sum_congr rfl fun v _ => by rw [rhoT_symm]
    rw [hsym, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hbd : (∑ w : Tor d L, ((Finset.univ.filter (fun v => rhoT v w ≤ 1)).card : ℝ) * f w) ≤
      (3 : ℝ) ^ d * ∑ w : Tor d L, f w := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_rhoT_ball_one_le d L w) (hf w)
  calc 2 * (d : ℝ) * ∑ w : Tor d L, ((Finset.univ.filter (fun v => rhoT v w ≤ 1)).card : ℝ) * f w
      ≤ 2 * (d : ℝ) * ((3 : ℝ) ^ d * ∑ w : Tor d L, f w) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 2 * (d : ℝ) * (3 : ℝ) ^ d * ∑ w : Tor d L, f w := by ring


end DiscreteFixedLengthLower

end TothCapstone

end
