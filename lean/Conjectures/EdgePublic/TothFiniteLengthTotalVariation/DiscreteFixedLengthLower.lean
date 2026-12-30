import Mathlib
import Conjectures.EdgePublic.TothFiniteLengthTotalVariation.DiscreteStrandCompression

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical Real
open Finset Matrix

section DiscreteFixedLengthLower

variable (d L K : ℕ) [NeZero L]

private def pairCollProb {k : ℕ} (hd : 0 < d) (pE : ℝ) (a b : Fin k) : ℝ :=
  ∑ ξ : Fin k → Fin (nS d L K) → Bool,
    if ordPos d L K hd ξ (k * nS d L K) = 0 ∧
        ∃ ℓ : Fin (nS d L K), rhoT (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val))
          (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val)) ≤ 1
    then kMass d L K pE ξ else 0

private def pairCollSum {k : ℕ} (hd : 0 < d) (pE : ℝ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1.val < p.2.val),
    pairCollProb d L K hd pE p.1 p.2

private def EvJA {k : ℕ} (hd : 0 < d) (a b : Fin k) (ℓ : Fin (nS d L K))
    (ξ : Fin k → Fin (nS d L K) → Bool) : Prop :=
  ordPos d L K hd ξ (k * nS d L K) = 0 ∧ ξ a ℓ = true ∧
  (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val) = (edgeAt d L K hd ℓ).1 ∨
   ordPos d L K hd ξ (a.val * nS d L K + ℓ.val) = torTip (edgeAt d L K hd ℓ)) ∧
  rhoT (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val + 1))
       (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val + 1)) ≤ 1

private def EvJB {k : ℕ} (hd : 0 < d) (a b : Fin k) (ℓ : Fin (nS d L K))
    (ξ : Fin k → Fin (nS d L K) → Bool) : Prop :=
  ordPos d L K hd ξ (k * nS d L K) = 0 ∧ ξ b ℓ = true ∧
  (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val) = (edgeAt d L K hd ℓ).1 ∨
   ordPos d L K hd ξ (b.val * nS d L K + ℓ.val) = torTip (edgeAt d L K hd ℓ)) ∧
  rhoT (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val + 1))
       (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val + 1)) ≤ 1

private lemma sum_fin_nS_split (hd : 0 < d) (hK : 0 < K) (f : Fin (nS d L K) → ℝ) :
    (∑ ℓ : Fin (nS d L K), f ℓ) =
    (∑ s ∈ Finset.range (K / 2), ∑ r : Fin (nE d L),
      if h : s * nE d L + r.val < nS d L K then f ⟨s * nE d L + r.val, h⟩ else 0) +
    (∑ s ∈ Finset.Ico (K / 2) K, ∑ r : Fin (nE d L),
      if h : s * nE d L + r.val < nS d L K then f ⟨s * nE d L + r.val, h⟩ else 0) := by
  have hnE : 0 < nE d L := nE_pos d L hd
  let g : ℕ → ℝ := fun s => ∑ r : Fin (nE d L),
    if h : s * nE d L + r.val < nS d L K then f ⟨s * nE d L + r.val, h⟩ else 0
  have h1 : (∑ ℓ : Fin (nS d L K), f ℓ) = ∑ s ∈ Finset.range K, g s := by
    have hbij : (∑ ℓ : Fin (nS d L K), f ℓ) =
        ∑ p : Fin K × Fin (nE d L), f ⟨p.1.val * nE d L + p.2.val, by
          unfold nS; have := p.1.isLt; have := p.2.isLt; nlinarith⟩ := by
      refine Finset.sum_bij (fun ℓ _ => (⟨ℓ.val / nE d L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ℓ.isLt)⟩,
          ⟨ℓ.val % nE d L, Nat.mod_lt ℓ.val hnE⟩)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ℓ₁ _ ℓ₂ _ hEq
        have h1 : ℓ₁.val / nE d L = ℓ₂.val / nE d L := congr_arg (fun p => p.1.val) hEq
        have h2 : ℓ₁.val % nE d L = ℓ₂.val % nE d L := congr_arg (fun p => p.2.val) hEq
        have hd1 := Nat.div_add_mod ℓ₁.val (nE d L)
        have hd2 := Nat.div_add_mod ℓ₂.val (nE d L)
        exact Fin.ext (by rw [← hd1, ← hd2, h1, h2])
      · intro p _
        refine ⟨⟨p.1.val * nE d L + p.2.val, by unfold nS; have := p.1.isLt; have := p.2.isLt; nlinarith⟩,
          Finset.mem_univ _, ?_⟩
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only; rw [mul_comm p.1.val, Nat.mul_add_div hnE, Nat.div_eq_of_lt p.2.isLt, add_zero]
        · dsimp only; rw [mul_comm p.1.val, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
      · intro ℓ _
        congr 1; apply Fin.ext; dsimp only; rw [mul_comm]; exact (Nat.div_add_mod ℓ.val (nE d L)).symm
    rw [hbij, Fintype.sum_prod_type]
    refine Finset.sum_bij (fun (s : Fin K) _ => s.val) ?_ ?_ ?_ ?_
    · intro s _; exact Finset.mem_range.mpr s.isLt
    · intro s₁ _ s₂ _ h; exact Fin.ext h
    · intro s hs; exact ⟨⟨s, Finset.mem_range.mp hs⟩, Finset.mem_univ _, rfl⟩
    · intro s _
      dsimp only [g]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hlt : s.val * nE d L + r.val < nS d L K := by
        unfold nS; have := s.isLt; have := r.isLt; nlinarith
      simp only [hlt, ↓reduceDIte]
  have hsplit : Finset.range K = Finset.range (K / 2) ∪ Finset.Ico (K / 2) K := by
    ext s; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (K / 2)) (Finset.Ico (K / 2) K) :=
    Finset.disjoint_left.mpr fun s h1 h2 => by
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
  rw [h1, hsplit, Finset.sum_union hdisj]

private lemma edgeAt_slice_offset (hd : 0 < d) (s : ℕ) (r : Fin (nE d L))
    (hlt : s * nE d L + r.val < nS d L K) :
    edgeAt d L K hd ⟨s * nE d L + r.val, hlt⟩ = torEdgeEquiv d L r := by
  unfold edgeAt
  have hmod : (s * nE d L + r.val) % nE d L = r.val := by
    rw [mul_comm s, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  exact congr_arg (torEdgeEquiv d L) (Fin.ext hmod)

private lemma prob_pair_jumpA_sum_le {k : ℕ} (hd : 0 < d) (hK : 10 ≤ K)
    {pE M_pt : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hM0 : 0 ≤ M_pt)
    (a b : Fin k) (hab : a.val < b.val)
    (hpt : ∀ {s t : ℕ}, s ≤ t → t ≤ k * nS d L K → K / 3 ≤ t / nE d L - s / nE d L →
      ∀ x y : Tor d L, ordWalkMat d L hd pE s t y x ≤ M_pt) :
    (∑ ℓ : Fin (nS d L K), ∑ ξ : Fin k → Fin (nS d L K) → Bool,
      if EvJA d L K hd a b ℓ ξ then kMass d L K pE ξ else 0) ≤
    2 * (3 : ℝ) ^ d * M_pt ^ 2 * ((K : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
  have hKpos : 0 < K := by omega
  have hnE : 0 < nE d L := nE_pos d L hd
  have hkm_nn : ∀ ξ : Fin k → Fin (nS d L K) → Bool, 0 ≤ kMass d L K pE ξ := kMass_nonneg d L K hp0 hp1
  have hJA_le : ∀ ℓ : Fin (nS d L K),
      (∑ ξ : Fin k → Fin (nS d L K) → Bool, if EvJA d L K hd a b ℓ ξ then kMass d L K pE ξ else 0) ≤
      ordWalkMat d L hd pE 0 (a.val * nS d L K + ℓ.val) (edgeAt d L K hd ℓ).1 0 * pE *
        (∑ y' ∈ Finset.univ.filter (fun y' => rhoT (torTip (edgeAt d L K hd ℓ)) y' ≤ 1),
          ordWalkMat d L hd pE (a.val * nS d L K + ℓ.val + 1) (b.val * nS d L K + ℓ.val + 1) y' (torTip (edgeAt d L K hd ℓ)) *
          ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 y') +
      ordWalkMat d L hd pE 0 (a.val * nS d L K + ℓ.val) (torTip (edgeAt d L K hd ℓ)) 0 * pE *
        (∑ y' ∈ Finset.univ.filter (fun y' => rhoT (edgeAt d L K hd ℓ).1 y' ≤ 1),
          ordWalkMat d L hd pE (a.val * nS d L K + ℓ.val + 1) (b.val * nS d L K + ℓ.val + 1) y' (edgeAt d L K hd ℓ).1 *
          ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 y') := fun ℓ => by
    have he1 := prob_pair_jumpA_exact d L K hd hKpos pE a b hab ℓ (edgeAt d L K hd ℓ).1
    have he2 := prob_pair_jumpA_exact d L K hd hKpos pE a b hab ℓ (torTip (edgeAt d L K hd ℓ))
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at he1 he2
    rw [← he1, ← he2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ξ _ => ?_
    by_cases hJA : EvJA d L K hd a b ℓ ξ
    · rw [ite_eq_left_iff.mpr (fun h => absurd hJA h)]
      rcases hJA.2.2.1 with hu | hu
      · have hpos : ordPos d L K hd ξ (a.val * nS d L K + ℓ.val + 1) = torTip (edgeAt d L K hd ℓ) := by
          rw [ordPos_lap_step d L K hd hKpos ξ a ℓ, hJA.2.1, hu]; simp
        have h1 : ordPos d L K hd ξ (k * nS d L K) = 0 ∧ ξ a ℓ = true ∧
            ordPos d L K hd ξ (a.val * nS d L K + ℓ.val) = (edgeAt d L K hd ℓ).1 ∧
            rhoT (torTip (edgeAt d L K hd ℓ)) (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val + 1)) ≤ 1 :=
          ⟨hJA.1, hJA.2.1, hu, hpos ▸ hJA.2.2.2⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h)]
        split_ifs <;> linarith [hkm_nn ξ]
      · have hpos : ordPos d L K hd ξ (a.val * nS d L K + ℓ.val + 1) = (edgeAt d L K hd ℓ).1 := by
          rw [ordPos_lap_step d L K hd hKpos ξ a ℓ, hJA.2.1, hu]; simp
        have h2 : ordPos d L K hd ξ (k * nS d L K) = 0 ∧ ξ a ℓ = true ∧
            ordPos d L K hd ξ (a.val * nS d L K + ℓ.val) = torTip (edgeAt d L K hd ℓ) ∧
            rhoT (edgeAt d L K hd ℓ).1 (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val + 1)) ≤ 1 :=
          ⟨hJA.1, hJA.2.1, hu, hpos ▸ hJA.2.2.2⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]
        split_ifs <;> linarith [hkm_nn ξ]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hJA)]; split_ifs <;> linarith [hkm_nn ξ]
  have hmidA_bd : ∀ (ℓ : Fin (nS d L K)) (x y : Tor d L),
      ordWalkMat d L hd pE (a.val * nS d L K + ℓ.val + 1) (b.val * nS d L K + ℓ.val + 1) y x ≤ M_pt := fun ℓ x y => by
    refine hpt (by have := Nat.mul_le_mul_right (nS d L K) (le_of_lt hab); omega)
      (by have hb : b.val + 1 ≤ k := b.isLt; have := Nat.mul_le_mul_right (nS d L K) hb
          rw [Nat.add_mul, one_mul] at this; omega) ?_ x y
    have hdiv1 : (a.val * nS d L K + ℓ.val + 1) / nE d L = a.val * K + (ℓ.val + 1) / nE d L := by
      unfold nS; rw [Nat.add_assoc, ← Nat.mul_assoc, mul_comm (a.val * K), Nat.mul_add_div hnE]
    have hdiv2 : (b.val * nS d L K + ℓ.val + 1) / nE d L = b.val * K + (ℓ.val + 1) / nE d L := by
      unfold nS; rw [Nat.add_assoc, ← Nat.mul_assoc, mul_comm (b.val * K), Nat.mul_add_div hnE]
    rw [hdiv1, hdiv2, Nat.add_sub_add_right, ← Nat.sub_mul]
    have h1 : 1 ≤ b.val - a.val := by omega
    have h2 : K ≤ (b.val - a.val) * K := le_mul_of_one_le_left (Nat.zero_le K) h1
    omega
  have hright_bd : ∀ (s : ℕ) (hs : s < K / 2) (r : Fin (nE d L)) (x y : Tor d L),
      ordWalkMat d L hd pE (b.val * nS d L K + (s * nE d L + r.val) + 1) (k * nS d L K) y x ≤ M_pt := fun s hs r x y => by
    have hlt_nS : s * nE d L + r.val < nS d L K := by
      unfold nS; have h1 : s + 1 ≤ K := by omega
      have h2 := Nat.mul_le_mul_right (nE d L) h1; rw [Nat.add_mul, one_mul] at h2; have := r.isLt; omega
    refine hpt
      (by have hb : b.val + 1 ≤ k := b.isLt; have := Nat.mul_le_mul_right (nS d L K) hb
          rw [Nat.add_mul, one_mul] at this; omega)
      le_rfl ?_ x y
    have hdiv_top : (k * nS d L K) / nE d L = k * K := by
      unfold nS; rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hnE]
    have hdiv_lo : (b.val * nS d L K + (s * nE d L + r.val) + 1) / nE d L ≤ b.val * K + s + 1 := by
      have h1 : b.val * nS d L K + (s * nE d L + r.val) + 1 ≤ (b.val * K + s + 1) * nE d L := by
        unfold nS; rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_assoc]; have := r.isLt; omega
      exact (Nat.div_le_div_right h1).trans_eq (Nat.mul_div_cancel _ hnE)
    rw [hdiv_top]
    have hb1 : (b.val + 1) * K ≤ k * K := Nat.mul_le_mul_right K (show b.val + 1 ≤ k from b.isLt)
    rw [Nat.add_mul, one_mul] at hb1; omega
  have hleft_bd : ∀ (s : ℕ) (hs1 : K / 2 ≤ s) (hs2 : s < K) (r : Fin (nE d L)) (x y : Tor d L),
      ordWalkMat d L hd pE 0 (a.val * nS d L K + (s * nE d L + r.val)) y x ≤ M_pt := fun s hs1 hs2 r x y => by
    have hlt_nS : s * nE d L + r.val < nS d L K := by unfold nS; have := r.isLt; nlinarith
    have hle_k : a.val * nS d L K + (s * nE d L + r.val) ≤ k * nS d L K := by
      have ha : a.val + 1 ≤ k := a.isLt; have := Nat.mul_le_mul_right (nS d L K) ha
      rw [Nat.add_mul, one_mul] at this; omega
    refine hpt (Nat.zero_le _) hle_k ?_ x y
    rw [Nat.zero_div, Nat.sub_zero]
    have h1 : (a.val * K + s) * nE d L ≤ a.val * nS d L K + (s * nE d L + r.val) := by
      unfold nS; rw [Nat.add_mul, Nat.mul_assoc]; omega
    have h2 := Nat.div_le_div_right (c := nE d L) h1
    rw [Nat.mul_div_cancel _ hnE] at h2; omega
  rw [sum_fin_nS_split d L K hd hKpos]
  -- First half `s < K / 2`:
  have h1 : (∑ s ∈ Finset.range (K / 2), ∑ r : Fin (nE d L),
        if h : s * nE d L + r.val < nS d L K then
          ∑ ξ : Fin k → Fin (nS d L K) → Bool,
            if EvJA d L K hd a b ⟨s * nE d L + r.val, h⟩ ξ then kMass d L K pE ξ else 0
        else 0) ≤
      (3 : ℝ) ^ d * M_pt ^ 2 * (((K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
    have hslice_bd : ∀ s ∈ Finset.range (K / 2),
        (∑ r : Fin (nE d L),
          if h : s * nE d L + r.val < nS d L K then
            ∑ ξ : Fin k → Fin (nS d L K) → Bool,
              if EvJA d L K hd a b ⟨s * nE d L + r.val, h⟩ ξ then kMass d L K pE ξ else 0
          else 0) ≤
        (3 : ℝ) ^ d * M_pt ^ 2 * pE * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := fun s hs => by
      have hs' : s < K / 2 := Finset.mem_range.mp hs
      have hstep_r : ∀ r : Fin (nE d L),
          (if h : s * nE d L + r.val < nS d L K then
            ∑ ξ : Fin k → Fin (nS d L K) → Bool,
              if EvJA d L K hd a b ⟨s * nE d L + r.val, h⟩ ξ then kMass d L K pE ξ else 0
          else 0) ≤
          (3 : ℝ) ^ d * M_pt ^ 2 * pE *
            (ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L + r.val) (torEdgeEquiv d L r).1 0 +
             ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L + r.val) (torTip (torEdgeEquiv d L r)) 0) := fun r => by
        have hlt : s * nE d L + r.val < nS d L K := by
          unfold nS; have h1 : s + 1 ≤ K := by omega
          have h2 := Nat.mul_le_mul_right (nE d L) h1; rw [Nat.add_mul, one_mul] at h2; have := r.isLt; omega
        simp only [hlt, ↓reduceDIte]
        let ℓ : Fin (nS d L K) := ⟨s * nE d L + r.val, hlt⟩
        have h1r := hJA_le ℓ
        have hsum_bd : ∀ v : Tor d L,
            (∑ y' ∈ Finset.univ.filter (fun y' => rhoT v y' ≤ 1),
              ordWalkMat d L hd pE (a.val * nS d L K + ℓ.val + 1) (b.val * nS d L K + ℓ.val + 1) y' v *
              ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 y') ≤
            (3 : ℝ) ^ d * M_pt ^ 2 := fun v => by
          have hle_bk : b.val * nS d L K + ℓ.val + 1 ≤ k * nS d L K := by
            have hb : b.val + 1 ≤ k := b.isLt; have := Nat.mul_le_mul_right (nS d L K) hb
            rw [Nat.add_mul, one_mul] at this; omega
          calc _ ≤ ∑ _y' ∈ Finset.univ.filter (fun y' => rhoT v y' ≤ 1), (M_pt * M_pt) :=
                Finset.sum_le_sum fun y' _ => mul_le_mul (hmidA_bd ℓ v y') (hright_bd s hs' r y' 0)
                  (ordWalkMat_nonneg d L hd hp0 hp1 hle_bk 0 y') hM0
            _ ≤ (3 : ℝ) ^ d * M_pt ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, sq]
                have hsym : Finset.univ.filter (fun y' => rhoT v y' ≤ 1) =
                    Finset.univ.filter (fun y' => rhoT y' v ≤ 1) := by ext y'; simp [rhoT_symm]
                rw [hsym]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_rhoT_ball_one_le d L v) (mul_nonneg hM0 hM0)
        have hnn1 : 0 ≤ ordWalkMat d L hd pE 0 (a.val * nS d L K + ℓ.val) (edgeAt d L K hd ℓ).1 0 * pE :=
          mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 (Nat.zero_le _) _ 0) hp0
        have hnn2 : 0 ≤ ordWalkMat d L hd pE 0 (a.val * nS d L K + ℓ.val) (torTip (edgeAt d L K hd ℓ)) 0 * pE :=
          mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 (Nat.zero_le _) _ 0) hp0
        have hcomb := h1r.trans (add_le_add (mul_le_mul_of_nonneg_left (hsum_bd _) hnn1)
          (mul_le_mul_of_nonneg_left (hsum_bd _) hnn2))
        have hteq : a.val * nS d L K + ℓ.val = (a.val * K + s) * nE d L + r.val := by
          dsimp only [ℓ]; unfold nS; rw [Nat.add_mul, Nat.mul_assoc]; omega
        rw [hteq, edgeAt_slice_offset d L K hd s r hlt] at hcomb
        exact hcomb.trans_eq (by ring)
      calc _ ≤ ∑ r : Fin (nE d L), (3 : ℝ) ^ d * M_pt ^ 2 * pE *
              (ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L + r.val) (torEdgeEquiv d L r).1 0 +
               ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L + r.val) (torTip (torEdgeEquiv d L r)) 0) :=
            Finset.sum_le_sum fun r _ => hstep_r r
        _ = (3 : ℝ) ^ d * M_pt ^ 2 * pE * ∑ r : Fin (nE d L),
              (ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L + r.val) (torEdgeEquiv d L r).1 0 +
               ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L + r.val) (torTip (torEdgeEquiv d L r)) 0) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (3 : ℝ) ^ d * M_pt ^ 2 * pE * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) :=
            mul_le_mul_of_nonneg_left
              (slice_endpoints_pert_le d L hd hp0 hp1 0 (a.val * K + s) (Nat.zero_le _)) (by positivity)
    calc _ ≤ ∑ _s ∈ Finset.range (K / 2), (3 : ℝ) ^ d * M_pt ^ 2 * pE * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) :=
          Finset.sum_le_sum hslice_bd
      _ = (3 : ℝ) ^ d * M_pt ^ 2 * (((K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Second half `K / 2 ≤ s < K`:
  have h2 : (∑ s ∈ Finset.Ico (K / 2) K, ∑ r : Fin (nE d L),
        if h : s * nE d L + r.val < nS d L K then
          ∑ ξ : Fin k → Fin (nS d L K) → Bool,
            if EvJA d L K hd a b ⟨s * nE d L + r.val, h⟩ ξ then kMass d L K pE ξ else 0
        else 0) ≤
      2 * (3 : ℝ) ^ d * M_pt ^ 2 * (((K - K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
    have hslice_bd : ∀ s ∈ Finset.Ico (K / 2) K,
        (∑ r : Fin (nE d L),
          if h : s * nE d L + r.val < nS d L K then
            ∑ ξ : Fin k → Fin (nS d L K) → Bool,
              if EvJA d L K hd a b ⟨s * nE d L + r.val, h⟩ ξ then kMass d L K pE ξ else 0
          else 0) ≤
        2 * (3 : ℝ) ^ d * M_pt ^ 2 * pE * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := fun s hs => by
      obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
      have hle_bk : (b.val * K + s + 1) * nE d L ≤ k * nS d L K := by
        unfold nS; rw [← Nat.mul_assoc]; apply Nat.mul_le_mul_right
        have hb1 : (b.val + 1) * K ≤ k * K := Nat.mul_le_mul_right K (show b.val + 1 ≤ k from b.isLt)
        rw [Nat.add_mul, one_mul] at hb1; omega
      have hstep_r : ∀ r : Fin (nE d L),
          (if h : s * nE d L + r.val < nS d L K then
            ∑ ξ : Fin k → Fin (nS d L K) → Bool,
              if EvJA d L K hd a b ⟨s * nE d L + r.val, h⟩ ξ then kMass d L K pE ξ else 0
          else 0) ≤
          M_pt ^ 2 * pE *
            ((∑ y' ∈ Finset.univ.filter (fun y' => rhoT y' (torTip (torEdgeEquiv d L r)) ≤ 1),
              ordWalkMat d L hd pE ((b.val * K + s + 1) * nE d L) (k * nS d L K) 0 y') +
             (∑ y' ∈ Finset.univ.filter (fun y' => rhoT y' (torEdgeEquiv d L r).1 ≤ 1),
              ordWalkMat d L hd pE ((b.val * K + s + 1) * nE d L) (k * nS d L K) 0 y') +
             4 * (nE d L : ℝ) * pE) := fun r => by
        have hlt : s * nE d L + r.val < nS d L K := by
          unfold nS; have h1 : s + 1 ≤ K := by omega
          have h2 := Nat.mul_le_mul_right (nE d L) h1; rw [Nat.add_mul, one_mul] at h2; have := r.isLt; omega
        simp only [hlt, ↓reduceDIte]
        let ℓ : Fin (nS d L K) := ⟨s * nE d L + r.val, hlt⟩
        have h1r := hJA_le ℓ
        have hle_b1 : b.val * nS d L K + ℓ.val + 1 ≤ (b.val * K + s + 1) * nE d L := by
          dsimp only [ℓ]; unfold nS; rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_assoc]; have := r.isLt; omega
        have hsub_le : (b.val * K + s + 1) * nE d L - (b.val * nS d L K + ℓ.val + 1) ≤ nE d L := by
          dsimp only [ℓ]; unfold nS; rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_assoc]; omega
        have hpert : ∀ v : Tor d L,
            (∑ y' ∈ Finset.univ.filter (fun y' => rhoT v y' ≤ 1),
              ordWalkMat d L hd pE (a.val * nS d L K + ℓ.val + 1) (b.val * nS d L K + ℓ.val + 1) y' v *
              ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 y') ≤
            M_pt * ((∑ y' ∈ Finset.univ.filter (fun y' => rhoT y' v ≤ 1),
              ordWalkMat d L hd pE ((b.val * K + s + 1) * nE d L) (k * nS d L K) 0 y') + 2 * (nE d L : ℝ) * pE) := fun v => by
          have h1 := Finset.sum_le_sum fun y' (_ : y' ∈ Finset.univ.filter (fun y' => rhoT v y' ≤ 1)) =>
            mul_le_mul_of_nonneg_right (hmidA_bd ℓ v y')
              (ordWalkMat_nonneg d L hd hp0 hp1 (hle_b1.trans hle_bk) 0 y')
          rw [← Finset.mul_sum] at h1
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM0)
          have hsym : Finset.univ.filter (fun y' => rhoT v y' ≤ 1) =
              Finset.univ.filter (fun y' => rhoT y' v ≤ 1) := by ext y'; simp [rhoT_symm]
          rw [hsym]
          have hl1 := ordWalkMat_back_step_l1_le d L hd hp0 hp1 hle_b1 hle_bk 0
          have hsub_r : (((b.val * K + s + 1) * nE d L - (b.val * nS d L K + ℓ.val + 1) : ℕ) : ℝ) ≤ (nE d L : ℝ) := by
            exact_mod_cast hsub_le
          have hdiff_sum : (∑ y' ∈ Finset.univ.filter (fun y' => rhoT y' v ≤ 1),
                ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 y') -
              (∑ y' ∈ Finset.univ.filter (fun y' => rhoT y' v ≤ 1),
                ordWalkMat d L hd pE ((b.val * K + s + 1) * nE d L) (k * nS d L K) 0 y') ≤
              2 * (nE d L : ℝ) * pE := by
            rw [← Finset.sum_sub_distrib]
            calc _ ≤ ∑ y' ∈ Finset.univ.filter (fun y' => rhoT y' v ≤ 1),
                    |ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 y' -
                     ordWalkMat d L hd pE ((b.val * K + s + 1) * nE d L) (k * nS d L K) 0 y'| :=
                  Finset.sum_le_sum fun y' _ => le_abs_self _
              _ ≤ ∑ y' : Tor d L,
                    |ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 y' -
                     ordWalkMat d L hd pE ((b.val * K + s + 1) * nE d L) (k * nS d L K) 0 y'| :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
              _ ≤ 2 * (nE d L : ℝ) * pE := hl1.trans (by nlinarith)
          linarith
        have hL1 := hleft_bd s hs1 hs2 r 0 (edgeAt d L K hd ℓ).1
        have hL2 := hleft_bd s hs1 hs2 r 0 (torTip (edgeAt d L K hd ℓ))
        have hcomb := h1r.trans (add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_right hL1 hp0) (hpert _)
            (Finset.sum_nonneg fun y' _ => mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 (by
              have := Nat.mul_le_mul_right (nS d L K) (le_of_lt hab); omega) _ _)
              (ordWalkMat_nonneg d L hd hp0 hp1 (hle_b1.trans hle_bk) _ _)) (mul_nonneg hM0 hp0))
          (mul_le_mul (mul_le_mul_of_nonneg_right hL2 hp0) (hpert _)
            (Finset.sum_nonneg fun y' _ => mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 (by
              have := Nat.mul_le_mul_right (nS d L K) (le_of_lt hab); omega) _ _)
              (ordWalkMat_nonneg d L hd hp0 hp1 (hle_b1.trans hle_bk) _ _)) (mul_nonneg hM0 hp0)))
        rw [edgeAt_slice_offset d L K hd s r hlt] at hcomb
        exact hcomb.trans_eq (by ring)
      have hball := sum_edges_ball_one_le d L
        (fun y' => ordWalkMat d L hd pE ((b.val * K + s + 1) * nE d L) (k * nS d L K) 0 y')
        (fun y' => ordWalkMat_nonneg d L hd hp0 hp1 hle_bk 0 y')
      rw [ordWalkMat_row_sum d L hd pE hle_bk 0, mul_one] at hball
      calc _ ≤ ∑ r : Fin (nE d L), M_pt ^ 2 * pE *
              ((∑ y' ∈ Finset.univ.filter (fun y' => rhoT y' (torTip (torEdgeEquiv d L r)) ≤ 1),
                ordWalkMat d L hd pE ((b.val * K + s + 1) * nE d L) (k * nS d L K) 0 y') +
               (∑ y' ∈ Finset.univ.filter (fun y' => rhoT y' (torEdgeEquiv d L r).1 ≤ 1),
                ordWalkMat d L hd pE ((b.val * K + s + 1) * nE d L) (k * nS d L K) 0 y') +
               4 * (nE d L : ℝ) * pE) := Finset.sum_le_sum fun r _ => hstep_r r
        _ = M_pt ^ 2 * pE *
              ((∑ e : TorEdge d L,
                ((∑ y' ∈ Finset.univ.filter (fun y' => rhoT y' e.1 ≤ 1),
                  ordWalkMat d L hd pE ((b.val * K + s + 1) * nE d L) (k * nS d L K) 0 y') +
                 (∑ y' ∈ Finset.univ.filter (fun y' => rhoT y' (torTip e) ≤ 1),
                  ordWalkMat d L hd pE ((b.val * K + s + 1) * nE d L) (k * nS d L K) 0 y'))) +
               4 * (nE d L : ℝ) ^ 2 * pE) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            congr 1
            refine congrArg₂ (· + ·) ?_ (by ring)
            rw [← (torEdgeEquiv d L).sum_comp]
            exact Finset.sum_congr rfl fun r _ => add_comm _ _
        _ ≤ M_pt ^ 2 * pE * (2 * (d : ℝ) * (3 : ℝ) ^ d + 4 * (nE d L : ℝ) ^ 2 * pE) :=
            mul_le_mul_of_nonneg_left (add_le_add hball le_rfl) (by positivity)
        _ ≤ 2 * (3 : ℝ) ^ d * M_pt ^ 2 * pE * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
            have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            have hnn1 : 0 ≤ M_pt ^ 2 * pE := by positivity
            have hnn2 : 0 ≤ 4 * (nE d L : ℝ) ^ 2 * pE := by positivity
            have hnn3 : 0 ≤ 2 * (d : ℝ) * (3 : ℝ) ^ d := by positivity
            have hfac : 2 * (d : ℝ) * (3 : ℝ) ^ d + 4 * (nE d L : ℝ) ^ 2 * pE ≤
                2 * (3 : ℝ) ^ d * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
              nlinarith only [h3ge1, hnn2, hnn3]
            exact (mul_le_mul_of_nonneg_left hfac hnn1).trans_eq (by ring)
    calc _ ≤ ∑ _s ∈ Finset.Ico (K / 2) K,
            2 * (3 : ℝ) ^ d * M_pt ^ 2 * pE * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) :=
          Finset.sum_le_sum hslice_bd
      _ = 2 * (3 : ℝ) ^ d * M_pt ^ 2 * (((K - K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
  have hKsplit : ((K / 2 : ℕ) : ℝ) + ((K - K / 2 : ℕ) : ℝ) = (K : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le (show K / 2 ≤ K by omega)
  have hnn_term : 0 ≤ (3 : ℝ) ^ d * M_pt ^ 2 * (((K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
    positivity
  have hsum_eq : 2 * (3 : ℝ) ^ d * M_pt ^ 2 * ((K : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) =
      2 * (3 : ℝ) ^ d * M_pt ^ 2 * (((K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) +
      2 * (3 : ℝ) ^ d * M_pt ^ 2 * (((K - K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
    rw [← hKsplit]; ring
  linarith [add_le_add h1 h2, hsum_eq, hnn_term]

private lemma prob_pair_jumpB_sum_le {k : ℕ} (hd : 0 < d) (hK : 10 ≤ K)
    {pE M_pt : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hM0 : 0 ≤ M_pt)
    (a b : Fin k) (hab : a.val < b.val)
    (hpt : ∀ {s t : ℕ}, s ≤ t → t ≤ k * nS d L K → K / 3 ≤ t / nE d L - s / nE d L →
      ∀ x y : Tor d L, ordWalkMat d L hd pE s t y x ≤ M_pt) :
    (∑ ℓ : Fin (nS d L K), ∑ ξ : Fin k → Fin (nS d L K) → Bool,
      if EvJB d L K hd a b ℓ ξ then kMass d L K pE ξ else 0) ≤
    2 * (3 : ℝ) ^ d * M_pt ^ 2 * ((K : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
  have hKpos : 0 < K := by omega
  have hnE : 0 < nE d L := nE_pos d L hd
  have hkm_nn : ∀ ξ : Fin k → Fin (nS d L K) → Bool, 0 ≤ kMass d L K pE ξ := kMass_nonneg d L K hp0 hp1
  have hJB_le : ∀ ℓ : Fin (nS d L K),
      (∑ ξ : Fin k → Fin (nS d L K) → Bool, if EvJB d L K hd a b ℓ ξ then kMass d L K pE ξ else 0) ≤
      (∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' (torTip (edgeAt d L K hd ℓ)) ≤ 1),
        ordWalkMat d L hd pE 0 (a.val * nS d L K + ℓ.val + 1) x' 0 *
        ordWalkMat d L hd pE (a.val * nS d L K + ℓ.val + 1) (b.val * nS d L K + ℓ.val) (edgeAt d L K hd ℓ).1 x') *
        pE * ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 (torTip (edgeAt d L K hd ℓ)) +
      (∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' (edgeAt d L K hd ℓ).1 ≤ 1),
        ordWalkMat d L hd pE 0 (a.val * nS d L K + ℓ.val + 1) x' 0 *
        ordWalkMat d L hd pE (a.val * nS d L K + ℓ.val + 1) (b.val * nS d L K + ℓ.val) (torTip (edgeAt d L K hd ℓ)) x') *
        pE * ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 (edgeAt d L K hd ℓ).1 := fun ℓ => by
    have he1 := prob_pair_jumpB_exact d L K hd hKpos pE a b hab ℓ (edgeAt d L K hd ℓ).1
    have he2 := prob_pair_jumpB_exact d L K hd hKpos pE a b hab ℓ (torTip (edgeAt d L K hd ℓ))
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at he1 he2
    rw [← he1, ← he2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ξ _ => ?_
    by_cases hJB : EvJB d L K hd a b ℓ ξ
    · rw [ite_eq_left_iff.mpr (fun h => absurd hJB h)]
      rcases hJB.2.2.1 with hu | hu
      · have hpos : ordPos d L K hd ξ (b.val * nS d L K + ℓ.val + 1) = torTip (edgeAt d L K hd ℓ) := by
          rw [ordPos_lap_step d L K hd hKpos ξ b ℓ, hJB.2.1, hu]; simp
        have h1 : ordPos d L K hd ξ (k * nS d L K) = 0 ∧ ξ b ℓ = true ∧
            ordPos d L K hd ξ (b.val * nS d L K + ℓ.val) = (edgeAt d L K hd ℓ).1 ∧
            rhoT (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val + 1)) (torTip (edgeAt d L K hd ℓ)) ≤ 1 :=
          ⟨hJB.1, hJB.2.1, hu, hpos ▸ hJB.2.2.2⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h)]
        split_ifs <;> linarith [hkm_nn ξ]
      · have hpos : ordPos d L K hd ξ (b.val * nS d L K + ℓ.val + 1) = (edgeAt d L K hd ℓ).1 := by
          rw [ordPos_lap_step d L K hd hKpos ξ b ℓ, hJB.2.1, hu]; simp
        have h2 : ordPos d L K hd ξ (k * nS d L K) = 0 ∧ ξ b ℓ = true ∧
            ordPos d L K hd ξ (b.val * nS d L K + ℓ.val) = torTip (edgeAt d L K hd ℓ) ∧
            rhoT (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val + 1)) (edgeAt d L K hd ℓ).1 ≤ 1 :=
          ⟨hJB.1, hJB.2.1, hu, hpos ▸ hJB.2.2.2⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]
        split_ifs <;> linarith [hkm_nn ξ]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hJB)]; split_ifs <;> linarith [hkm_nn ξ]
  have hmidB_bd : ∀ (ℓ : Fin (nS d L K)) (x y : Tor d L),
      ordWalkMat d L hd pE (a.val * nS d L K + ℓ.val + 1) (b.val * nS d L K + ℓ.val) y x ≤ M_pt := fun ℓ x y => by
    refine hpt
      (by have hab1 : a.val + 1 ≤ b.val := hab; have := Nat.mul_le_mul_right (nS d L K) hab1
          rw [Nat.add_mul, one_mul] at this; omega)
      (by have hb : b.val + 1 ≤ k := b.isLt; have := Nat.mul_le_mul_right (nS d L K) hb
          rw [Nat.add_mul, one_mul] at this; omega) ?_ x y
    have hdiv1 : (a.val * nS d L K + ℓ.val + 1) / nE d L = a.val * K + (ℓ.val + 1) / nE d L := by
      unfold nS; rw [Nat.add_assoc, ← Nat.mul_assoc, mul_comm (a.val * K), Nat.mul_add_div hnE]
    have hdiv2 : (b.val * nS d L K + ℓ.val) / nE d L = b.val * K + ℓ.val / nE d L := by
      unfold nS; rw [← Nat.mul_assoc, mul_comm (b.val * K), Nat.mul_add_div hnE]
    have hstep_div : (ℓ.val + 1) / nE d L ≤ ℓ.val / nE d L + 1 := by
      have h1 : ℓ.val + 1 ≤ (ℓ.val / nE d L + 1) * nE d L + (nE d L - 1) := by
        have hdm := Nat.div_add_mod ℓ.val (nE d L); rw [mul_comm] at hdm
        have := Nat.mod_lt ℓ.val hnE; rw [Nat.add_mul, one_mul]; omega
      have h2 := Nat.div_le_div_right (c := nE d L) h1
      rw [mul_comm (ℓ.val / nE d L + 1), Nat.mul_add_div hnE, Nat.div_eq_of_lt (by omega : nE d L - 1 < nE d L), add_zero] at h2
      exact h2
    rw [hdiv1, hdiv2]
    have : (a.val + 1) * K ≤ b.val * K := Nat.mul_le_mul_right K hab
    rw [Nat.add_mul, one_mul] at this; omega
  have hright_bd : ∀ (s : ℕ) (hs : s < K / 2) (r : Fin (nE d L)) (x y : Tor d L),
      ordWalkMat d L hd pE (b.val * nS d L K + (s * nE d L + r.val) + 1) (k * nS d L K) y x ≤ M_pt := fun s hs r x y => by
    have hlt_nS : s * nE d L + r.val < nS d L K := by
      unfold nS; have h1 : s + 1 ≤ K := by omega
      have h2 := Nat.mul_le_mul_right (nE d L) h1; rw [Nat.add_mul, one_mul] at h2; have := r.isLt; omega
    refine hpt
      (by have hb : b.val + 1 ≤ k := b.isLt; have := Nat.mul_le_mul_right (nS d L K) hb
          rw [Nat.add_mul, one_mul] at this; omega)
      le_rfl ?_ x y
    have hdiv_top : (k * nS d L K) / nE d L = k * K := by
      unfold nS; rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hnE]
    have hdiv_lo : (b.val * nS d L K + (s * nE d L + r.val) + 1) / nE d L ≤ b.val * K + s + 1 := by
      have h1 : b.val * nS d L K + (s * nE d L + r.val) + 1 ≤ (b.val * K + s + 1) * nE d L := by
        unfold nS; rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_assoc]; have := r.isLt; omega
      exact (Nat.div_le_div_right h1).trans_eq (Nat.mul_div_cancel _ hnE)
    rw [hdiv_top]
    have hb1 : (b.val + 1) * K ≤ k * K := Nat.mul_le_mul_right K (show b.val + 1 ≤ k from b.isLt)
    rw [Nat.add_mul, one_mul] at hb1; omega
  have hleft_bd : ∀ (s : ℕ) (hs1 : K / 2 ≤ s) (hs2 : s < K) (r : Fin (nE d L)) (x y : Tor d L),
      ordWalkMat d L hd pE 0 (a.val * nS d L K + (s * nE d L + r.val) + 1) y x ≤ M_pt := fun s hs1 hs2 r x y => by
    have hlt_nS : s * nE d L + r.val < nS d L K := by unfold nS; have := r.isLt; nlinarith
    have hle_k : a.val * nS d L K + (s * nE d L + r.val) + 1 ≤ k * nS d L K := by
      have ha : a.val + 1 ≤ k := a.isLt; have := Nat.mul_le_mul_right (nS d L K) ha
      rw [Nat.add_mul, one_mul] at this; omega
    refine hpt (Nat.zero_le _) hle_k ?_ x y
    rw [Nat.zero_div, Nat.sub_zero]
    have h1 : (a.val * K + s) * nE d L ≤ a.val * nS d L K + (s * nE d L + r.val) + 1 := by
      unfold nS; rw [Nat.add_mul, Nat.mul_assoc]; omega
    have h2 := Nat.div_le_div_right (c := nE d L) h1
    rw [Nat.mul_div_cancel _ hnE] at h2; omega
  rw [sum_fin_nS_split d L K hd hKpos]
  -- First half `s < K / 2`:
  have h1 : (∑ s ∈ Finset.range (K / 2), ∑ r : Fin (nE d L),
        if h : s * nE d L + r.val < nS d L K then
          ∑ ξ : Fin k → Fin (nS d L K) → Bool,
            if EvJB d L K hd a b ⟨s * nE d L + r.val, h⟩ ξ then kMass d L K pE ξ else 0
        else 0) ≤
      2 * (3 : ℝ) ^ d * M_pt ^ 2 * (((K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
    have hslice_bd : ∀ s ∈ Finset.range (K / 2),
        (∑ r : Fin (nE d L),
          if h : s * nE d L + r.val < nS d L K then
            ∑ ξ : Fin k → Fin (nS d L K) → Bool,
              if EvJB d L K hd a b ⟨s * nE d L + r.val, h⟩ ξ then kMass d L K pE ξ else 0
          else 0) ≤
        2 * (3 : ℝ) ^ d * M_pt ^ 2 * pE * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := fun s hs => by
      have hs' : s < K / 2 := Finset.mem_range.mp hs
      have hstep_r : ∀ r : Fin (nE d L),
          (if h : s * nE d L + r.val < nS d L K then
            ∑ ξ : Fin k → Fin (nS d L K) → Bool,
              if EvJB d L K hd a b ⟨s * nE d L + r.val, h⟩ ξ then kMass d L K pE ξ else 0
          else 0) ≤
          M_pt ^ 2 * pE *
            ((∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' (torTip (torEdgeEquiv d L r)) ≤ 1),
              ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L) x' 0) +
             (∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' (torEdgeEquiv d L r).1 ≤ 1),
              ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L) x' 0) +
             4 * (nE d L : ℝ) * pE) := fun r => by
        have hlt : s * nE d L + r.val < nS d L K := by
          unfold nS; have h1 : s + 1 ≤ K := by omega
          have h2 := Nat.mul_le_mul_right (nE d L) h1; rw [Nat.add_mul, one_mul] at h2; have := r.isLt; omega
        simp only [hlt, ↓reduceDIte]
        let ℓ : Fin (nS d L K) := ⟨s * nE d L + r.val, hlt⟩
        have h1r := hJB_le ℓ
        have hle_a : (a.val * K + s) * nE d L ≤ a.val * nS d L K + ℓ.val + 1 := by
          dsimp only [ℓ]; unfold nS; rw [Nat.add_mul, Nat.mul_assoc]; omega
        have hsub_le : a.val * nS d L K + ℓ.val + 1 - (a.val * K + s) * nE d L ≤ nE d L := by
          dsimp only [ℓ]; unfold nS; rw [Nat.add_mul, Nat.mul_assoc]; have := r.isLt; omega
        have hpert : ∀ u v : Tor d L,
            (∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' v ≤ 1),
              ordWalkMat d L hd pE 0 (a.val * nS d L K + ℓ.val + 1) x' 0 *
              ordWalkMat d L hd pE (a.val * nS d L K + ℓ.val + 1) (b.val * nS d L K + ℓ.val) u x') ≤
            M_pt * ((∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' v ≤ 1),
              ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L) x' 0) + 2 * (nE d L : ℝ) * pE) := fun u v => by
          have h1 := Finset.sum_le_sum fun x' (_ : x' ∈ Finset.univ.filter (fun x' => rhoT x' v ≤ 1)) =>
            mul_le_mul_of_nonneg_left (hmidB_bd ℓ x' u)
              (ordWalkMat_nonneg d L hd hp0 hp1 (Nat.zero_le (a.val * nS d L K + ℓ.val + 1)) x' 0)
          rw [← Finset.sum_mul] at h1
          refine (h1.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left ?_ hM0)
          have hl1 := ordWalkMat_step_l1_le d L hd hp0 hp1 (Nat.zero_le _) hle_a 0
          have hsub_r : ((a.val * nS d L K + ℓ.val + 1 - (a.val * K + s) * nE d L : ℕ) : ℝ) ≤ (nE d L : ℝ) := by
            exact_mod_cast hsub_le
          have hdiff_sum : (∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' v ≤ 1),
                ordWalkMat d L hd pE 0 (a.val * nS d L K + ℓ.val + 1) x' 0) -
              (∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' v ≤ 1),
                ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L) x' 0) ≤
              2 * (nE d L : ℝ) * pE := by
            rw [← Finset.sum_sub_distrib]
            calc _ ≤ ∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' v ≤ 1),
                    |ordWalkMat d L hd pE 0 (a.val * nS d L K + ℓ.val + 1) x' 0 -
                     ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L) x' 0| :=
                  Finset.sum_le_sum fun x' _ => le_abs_self _
              _ ≤ ∑ x' : Tor d L,
                    |ordWalkMat d L hd pE 0 (a.val * nS d L K + ℓ.val + 1) x' 0 -
                     ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L) x' 0| :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
              _ ≤ 2 * (nE d L : ℝ) * pE := hl1.trans (by nlinarith)
          linarith
        have hR1 := hright_bd s hs' r (torTip (edgeAt d L K hd ℓ)) 0
        have hR2 := hright_bd s hs' r (edgeAt d L K hd ℓ).1 0
        have hle_bk : b.val * nS d L K + ℓ.val + 1 ≤ k * nS d L K := by
          have hb : b.val + 1 ≤ k := b.isLt; have := Nat.mul_le_mul_right (nS d L K) hb
          rw [Nat.add_mul, one_mul] at this; omega
        have hcomb := h1r.trans (add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_right (hpert _ _) hp0) hR1
            (ordWalkMat_nonneg d L hd hp0 hp1 hle_bk _ _) (by
              refine mul_nonneg (mul_nonneg hM0 ?_) hp0
              exact add_nonneg (Finset.sum_nonneg fun _ _ => ordWalkMat_nonneg d L hd hp0 hp1 (Nat.zero_le _) _ _) (by positivity)))
          (mul_le_mul (mul_le_mul_of_nonneg_right (hpert _ _) hp0) hR2
            (ordWalkMat_nonneg d L hd hp0 hp1 hle_bk _ _) (by
              refine mul_nonneg (mul_nonneg hM0 ?_) hp0
              exact add_nonneg (Finset.sum_nonneg fun _ _ => ordWalkMat_nonneg d L hd hp0 hp1 (Nat.zero_le _) _ _) (by positivity))))
        rw [edgeAt_slice_offset d L K hd s r hlt] at hcomb
        exact hcomb.trans_eq (by ring)
      have hball := sum_edges_ball_one_le d L
        (fun x' => ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L) x' 0)
        (fun x' => ordWalkMat_nonneg d L hd hp0 hp1 (Nat.zero_le _) x' 0)
      rw [ordWalkMat_col_sum d L hd pE (Nat.zero_le _) 0, mul_one] at hball
      calc _ ≤ ∑ r : Fin (nE d L), M_pt ^ 2 * pE *
              ((∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' (torTip (torEdgeEquiv d L r)) ≤ 1),
                ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L) x' 0) +
               (∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' (torEdgeEquiv d L r).1 ≤ 1),
                ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L) x' 0) +
               4 * (nE d L : ℝ) * pE) := Finset.sum_le_sum fun r _ => hstep_r r
        _ = M_pt ^ 2 * pE *
              ((∑ e : TorEdge d L,
                ((∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' e.1 ≤ 1),
                  ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L) x' 0) +
                 (∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' (torTip e) ≤ 1),
                  ordWalkMat d L hd pE 0 ((a.val * K + s) * nE d L) x' 0))) +
               4 * (nE d L : ℝ) ^ 2 * pE) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            congr 1
            refine congrArg₂ (· + ·) ?_ (by ring)
            rw [← (torEdgeEquiv d L).sum_comp]
            exact Finset.sum_congr rfl fun r _ => add_comm _ _
        _ ≤ M_pt ^ 2 * pE * (2 * (d : ℝ) * (3 : ℝ) ^ d + 4 * (nE d L : ℝ) ^ 2 * pE) :=
            mul_le_mul_of_nonneg_left (add_le_add hball le_rfl) (by positivity)
        _ ≤ 2 * (3 : ℝ) ^ d * M_pt ^ 2 * pE * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
            have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            have hnn1 : 0 ≤ M_pt ^ 2 * pE := by positivity
            have hnn2 : 0 ≤ 4 * (nE d L : ℝ) ^ 2 * pE := by positivity
            have hnn3 : 0 ≤ 2 * (d : ℝ) * (3 : ℝ) ^ d := by positivity
            have hfac : 2 * (d : ℝ) * (3 : ℝ) ^ d + 4 * (nE d L : ℝ) ^ 2 * pE ≤
                2 * (3 : ℝ) ^ d * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
              nlinarith only [h3ge1, hnn2, hnn3]
            exact (mul_le_mul_of_nonneg_left hfac hnn1).trans_eq (by ring)
    calc _ ≤ ∑ _s ∈ Finset.range (K / 2),
            2 * (3 : ℝ) ^ d * M_pt ^ 2 * pE * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) :=
          Finset.sum_le_sum hslice_bd
      _ = 2 * (3 : ℝ) ^ d * M_pt ^ 2 * (((K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Second half `K / 2 ≤ s < K`:
  have h2 : (∑ s ∈ Finset.Ico (K / 2) K, ∑ r : Fin (nE d L),
        if h : s * nE d L + r.val < nS d L K then
          ∑ ξ : Fin k → Fin (nS d L K) → Bool,
            if EvJB d L K hd a b ⟨s * nE d L + r.val, h⟩ ξ then kMass d L K pE ξ else 0
        else 0) ≤
      (3 : ℝ) ^ d * M_pt ^ 2 * (((K - K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
    have hslice_bd : ∀ s ∈ Finset.Ico (K / 2) K,
        (∑ r : Fin (nE d L),
          if h : s * nE d L + r.val < nS d L K then
            ∑ ξ : Fin k → Fin (nS d L K) → Bool,
              if EvJB d L K hd a b ⟨s * nE d L + r.val, h⟩ ξ then kMass d L K pE ξ else 0
          else 0) ≤
        (3 : ℝ) ^ d * M_pt ^ 2 * pE * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := fun s hs => by
      obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
      have hstep_r : ∀ r : Fin (nE d L),
          (if h : s * nE d L + r.val < nS d L K then
            ∑ ξ : Fin k → Fin (nS d L K) → Bool,
              if EvJB d L K hd a b ⟨s * nE d L + r.val, h⟩ ξ then kMass d L K pE ξ else 0
          else 0) ≤
          (3 : ℝ) ^ d * M_pt ^ 2 * pE *
            (ordWalkMat d L hd pE ((b.val * K + s) * nE d L + r.val + 1) (k * nS d L K) 0 (torEdgeEquiv d L r).1 +
             ordWalkMat d L hd pE ((b.val * K + s) * nE d L + r.val + 1) (k * nS d L K) 0 (torTip (torEdgeEquiv d L r))) := fun r => by
        have hlt : s * nE d L + r.val < nS d L K := by
          unfold nS; have h1 : s + 1 ≤ K := by omega
          have h2 := Nat.mul_le_mul_right (nE d L) h1; rw [Nat.add_mul, one_mul] at h2; have := r.isLt; omega
        simp only [hlt, ↓reduceDIte]
        let ℓ : Fin (nS d L K) := ⟨s * nE d L + r.val, hlt⟩
        have h1r := hJB_le ℓ
        have hsum_bd : ∀ u v : Tor d L,
            (∑ x' ∈ Finset.univ.filter (fun x' => rhoT x' v ≤ 1),
              ordWalkMat d L hd pE 0 (a.val * nS d L K + ℓ.val + 1) x' 0 *
              ordWalkMat d L hd pE (a.val * nS d L K + ℓ.val + 1) (b.val * nS d L K + ℓ.val) u x') ≤
            (3 : ℝ) ^ d * M_pt ^ 2 := fun u v => by
          calc _ ≤ ∑ _x' ∈ Finset.univ.filter (fun x' => rhoT x' v ≤ 1), (M_pt * M_pt) :=
                Finset.sum_le_sum fun x' _ => mul_le_mul (hleft_bd s hs1 hs2 r 0 x') (hmidB_bd ℓ x' u)
                  (ordWalkMat_nonneg d L hd hp0 hp1 (by
                    have hab1 : a.val + 1 ≤ b.val := hab; have := Nat.mul_le_mul_right (nS d L K) hab1
                    rw [Nat.add_mul, one_mul] at this; omega) u x') hM0
            _ ≤ (3 : ℝ) ^ d * M_pt ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, sq]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_rhoT_ball_one_le d L v) (mul_nonneg hM0 hM0)
        have hle_bk : b.val * nS d L K + ℓ.val + 1 ≤ k * nS d L K := by
          have hb : b.val + 1 ≤ k := b.isLt; have := Nat.mul_le_mul_right (nS d L K) hb
          rw [Nat.add_mul, one_mul] at this; omega
        have hnn1 : 0 ≤ pE * ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 (torTip (edgeAt d L K hd ℓ)) :=
          mul_nonneg hp0 (ordWalkMat_nonneg d L hd hp0 hp1 hle_bk 0 _)
        have hnn2 : 0 ≤ pE * ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 (edgeAt d L K hd ℓ).1 :=
          mul_nonneg hp0 (ordWalkMat_nonneg d L hd hp0 hp1 hle_bk 0 _)
        have hcomb : (∑ ξ : Fin k → Fin (nS d L K) → Bool, if EvJB d L K hd a b ℓ ξ then kMass d L K pE ξ else 0) ≤
            ((3 : ℝ) ^ d * M_pt ^ 2) * (pE * ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 (torTip (edgeAt d L K hd ℓ))) +
            ((3 : ℝ) ^ d * M_pt ^ 2) * (pE * ordWalkMat d L hd pE (b.val * nS d L K + ℓ.val + 1) (k * nS d L K) 0 (edgeAt d L K hd ℓ).1) := by
          refine h1r.trans ?_
          rw [mul_assoc, mul_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_right (hsum_bd _ _) hnn1)
            (mul_le_mul_of_nonneg_right (hsum_bd _ _) hnn2)
        have hteq : b.val * nS d L K + ℓ.val + 1 = (b.val * K + s) * nE d L + r.val + 1 := by
          dsimp only [ℓ]; unfold nS; rw [Nat.add_mul, Nat.mul_assoc]; omega
        rw [hteq, edgeAt_slice_offset d L K hd s r hlt] at hcomb
        exact hcomb.trans_eq (by ring)
      have hle_bk : (b.val * K + s + 1) * nE d L ≤ k * nS d L K := by
        unfold nS; rw [← Nat.mul_assoc]; apply Nat.mul_le_mul_right
        have hb1 : (b.val + 1) * K ≤ k * K := Nat.mul_le_mul_right K (show b.val + 1 ≤ k from b.isLt)
        rw [Nat.add_mul, one_mul] at hb1; omega
      calc _ ≤ ∑ r : Fin (nE d L), (3 : ℝ) ^ d * M_pt ^ 2 * pE *
              (ordWalkMat d L hd pE ((b.val * K + s) * nE d L + r.val + 1) (k * nS d L K) 0 (torEdgeEquiv d L r).1 +
               ordWalkMat d L hd pE ((b.val * K + s) * nE d L + r.val + 1) (k * nS d L K) 0 (torTip (torEdgeEquiv d L r))) :=
            Finset.sum_le_sum fun r _ => hstep_r r
        _ = (3 : ℝ) ^ d * M_pt ^ 2 * pE * ∑ r : Fin (nE d L),
              (ordWalkMat d L hd pE ((b.val * K + s) * nE d L + r.val + 1) (k * nS d L K) 0 (torEdgeEquiv d L r).1 +
               ordWalkMat d L hd pE ((b.val * K + s) * nE d L + r.val + 1) (k * nS d L K) 0 (torTip (torEdgeEquiv d L r))) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (3 : ℝ) ^ d * M_pt ^ 2 * pE * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) :=
            mul_le_mul_of_nonneg_left
              (slice_back_endpoints_pert_le d L hd hp0 hp1 (k * nS d L K) (b.val * K + s) hle_bk) (by positivity)
    calc _ ≤ ∑ _s ∈ Finset.Ico (K / 2) K,
            (3 : ℝ) ^ d * M_pt ^ 2 * pE * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) :=
          Finset.sum_le_sum hslice_bd
      _ = (3 : ℝ) ^ d * M_pt ^ 2 * (((K - K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
  have hKsplit : ((K / 2 : ℕ) : ℝ) + ((K - K / 2 : ℕ) : ℝ) = (K : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le (show K / 2 ≤ K by omega)
  have hnn_term : 0 ≤ (3 : ℝ) ^ d * M_pt ^ 2 * (((K - K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
    positivity
  have hsum_eq : 2 * (3 : ℝ) ^ d * M_pt ^ 2 * ((K : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) =
      2 * (3 : ℝ) ^ d * M_pt ^ 2 * (((K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) +
      2 * (3 : ℝ) ^ d * M_pt ^ 2 * (((K - K / 2 : ℕ) : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
    rw [← hKsplit]; ring
  linarith [add_le_add h1 h2, hsum_eq, hnn_term]

/-- Complete pairwise collision probability bound for fixed `a < b < k`:
`pairCollProb a b ≤ C_pair * M_pt^2 * (1 + K * pE)`. -/
private lemma prob_pair_collision_le {k : ℕ} (hd : 0 < d) (hK : 10 ≤ K)
    {pE M_pt : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hM0 : 0 ≤ M_pt)
    (a b : Fin k) (hab : a.val < b.val)
    (hpt : ∀ {s t : ℕ}, s ≤ t → t ≤ k * nS d L K → K / 3 ≤ t / nE d L - s / nE d L →
      ∀ x y : Tor d L, ordWalkMat d L hd pE s t y x ≤ M_pt) :
    pairCollProb d L K hd pE a b ≤
    2 * (3 : ℝ) ^ d * M_pt ^ 2 +
    4 * (3 : ℝ) ^ d * M_pt ^ 2 * ((K : ℝ) * pE) * (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
  have hKpos : 0 < K := by omega
  have hnE : 0 < nE d L := nE_pos d L hd
  have hnS : 0 < nS d L K := Nat.mul_pos hKpos hnE
  set h_slice := K / 2
  set h_step := h_slice * nE d L
  have hh_lt : h_step < nS d L K := by
    unfold nS; exact Nat.mul_lt_mul_of_pos_right (by omega : K / 2 < K) hnE
  have hkm_nn : ∀ ξ : Fin k → Fin (nS d L K) → Bool, 0 ≤ kMass d L K pE ξ := kMass_nonneg d L K hp0 hp1
  let Ev0 : (Fin k → Fin (nS d L K) → Bool) → Prop := fun ξ =>
    ordPos d L K hd ξ (k * nS d L K) = 0 ∧
    rhoT (ordPos d L K hd ξ (a.val * nS d L K + 0)) (ordPos d L K hd ξ (b.val * nS d L K + 0)) ≤ 1
  let EvH : (Fin k → Fin (nS d L K) → Bool) → Prop := fun ξ =>
    ordPos d L K hd ξ (k * nS d L K) = 0 ∧
    rhoT (ordPos d L K hd ξ (a.val * nS d L K + h_step)) (ordPos d L K hd ξ (b.val * nS d L K + h_step)) ≤ 1
  have hcover : ∀ ξ : Fin k → Fin (nS d L K) → Bool,
      ordPos d L K hd ξ (k * nS d L K) = 0 →
      (∃ ℓ : Fin (nS d L K), rhoT (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val))
        (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val)) ≤ 1) →
      Ev0 ξ ∨ EvH ξ ∨ ∃ ℓ : Fin (nS d L K), EvJA d L K hd a b ℓ ξ ∨ EvJB d L K hd a b ℓ ξ := by
    intro ξ h0 ⟨ℓ₀, hℓ₀⟩
    have hstep_jump : ∀ (m : ℕ) (hm : m < nS d L K),
        ¬ (rhoT (ordPos d L K hd ξ (a.val * nS d L K + m))
                (ordPos d L K hd ξ (b.val * nS d L K + m)) ≤ 1) →
        rhoT (ordPos d L K hd ξ (a.val * nS d L K + m + 1))
             (ordPos d L K hd ξ (b.val * nS d L K + m + 1)) ≤ 1 →
        EvJA d L K hd a b ⟨m, hm⟩ ξ ∨ EvJB d L K hd a b ⟨m, hm⟩ ξ := by
      intro m hm hprev hcurr
      by_contra hneither
      push Not at hneither
      have hAeq : ordPos d L K hd ξ (a.val * nS d L K + m + 1) =
          ordPos d L K hd ξ (a.val * nS d L K + m) := by
        rw [ordPos_lap_step d L K hd hKpos ξ a ⟨m, hm⟩]
        split_ifs with hbit
        · by_cases ht : ordPos d L K hd ξ (a.val * nS d L K + m) = (edgeAt d L K hd ⟨m, hm⟩).1 ∨
              ordPos d L K hd ξ (a.val * nS d L K + m) = torTip (edgeAt d L K hd ⟨m, hm⟩)
          · exact absurd ⟨h0, hbit, ht, hcurr⟩ hneither.1
          · push Not at ht; exact Equiv.swap_apply_of_ne_of_ne ht.1 ht.2
        · rfl
      have hBeq : ordPos d L K hd ξ (b.val * nS d L K + m + 1) =
          ordPos d L K hd ξ (b.val * nS d L K + m) := by
        rw [ordPos_lap_step d L K hd hKpos ξ b ⟨m, hm⟩]
        split_ifs with hbit
        · by_cases ht : ordPos d L K hd ξ (b.val * nS d L K + m) = (edgeAt d L K hd ⟨m, hm⟩).1 ∨
              ordPos d L K hd ξ (b.val * nS d L K + m) = torTip (edgeAt d L K hd ⟨m, hm⟩)
          · exact absurd ⟨h0, hbit, ht, hcurr⟩ hneither.2
          · push Not at ht; exact Equiv.swap_apply_of_ne_of_ne ht.1 ht.2
        · rfl
      rw [hAeq, hBeq] at hcurr; exact hprev hcurr
    by_cases hfirst : ∃ m : ℕ, m < h_step ∧
        rhoT (ordPos d L K hd ξ (a.val * nS d L K + m))
             (ordPos d L K hd ξ (b.val * nS d L K + m)) ≤ 1
    · set τ := Nat.find hfirst
      have hτ : τ < h_step ∧
          rhoT (ordPos d L K hd ξ (a.val * nS d L K + τ))
               (ordPos d L K hd ξ (b.val * nS d L K + τ)) ≤ 1 := Nat.find_spec hfirst
      cases hτ0 : τ with
      | zero => exact Or.inl ⟨h0, hτ0 ▸ hτ.2⟩
      | succ m =>
        have hprev : ¬ (rhoT (ordPos d L K hd ξ (a.val * nS d L K + m))
            (ordPos d L K hd ξ (b.val * nS d L K + m)) ≤ 1) := fun h =>
          Nat.find_min hfirst (show m < τ by omega) ⟨by omega, h⟩
        have hcurr : rhoT (ordPos d L K hd ξ (a.val * nS d L K + m + 1))
            (ordPos d L K hd ξ (b.val * nS d L K + m + 1)) ≤ 1 := by
          rw [hτ0] at hτ; exact hτ.2
        exact Or.inr (Or.inr ⟨⟨m, by omega⟩, hstep_jump m (by omega) hprev hcurr⟩)
    · have hsec : ∃ m : ℕ, m < nS d L K - h_step ∧
          rhoT (ordPos d L K hd ξ (a.val * nS d L K + (h_step + m)))
               (ordPos d L K hd ξ (b.val * nS d L K + (h_step + m))) ≤ 1 := by
        have hge : h_step ≤ ℓ₀.val := by
          by_contra hlt; push Not at hlt; exact hfirst ⟨ℓ₀.val, hlt, hℓ₀⟩
        refine ⟨ℓ₀.val - h_step, by omega, ?_⟩
        simpa only [show h_step + (ℓ₀.val - h_step) = ℓ₀.val by omega] using hℓ₀
      set τ := Nat.find hsec
      have hτ : τ < nS d L K - h_step ∧
          rhoT (ordPos d L K hd ξ (a.val * nS d L K + (h_step + τ)))
               (ordPos d L K hd ξ (b.val * nS d L K + (h_step + τ))) ≤ 1 := Nat.find_spec hsec
      cases hτ0 : τ with
      | zero =>
        refine Or.inr (Or.inl ⟨h0, ?_⟩)
        rw [hτ0, Nat.add_zero] at hτ; exact hτ.2
      | succ m =>
        have hprev : ¬ (rhoT (ordPos d L K hd ξ (a.val * nS d L K + (h_step + m)))
            (ordPos d L K hd ξ (b.val * nS d L K + (h_step + m))) ≤ 1) := fun h =>
          Nat.find_min hsec (show m < τ by omega) ⟨by omega, h⟩
        have hcurr : rhoT (ordPos d L K hd ξ (a.val * nS d L K + (h_step + m) + 1))
            (ordPos d L K hd ξ (b.val * nS d L K + (h_step + m) + 1)) ≤ 1 := by
          rw [hτ0] at hτ
          simpa only [Nat.add_assoc] using hτ.2
        exact Or.inr (Or.inr ⟨⟨h_step + m, by omega⟩, hstep_jump (h_step + m) (by omega) hprev hcurr⟩)
  have hunion : pairCollProb d L K hd pE a b ≤
      (∑ ξ, if Ev0 ξ then kMass d L K pE ξ else 0) +
      (∑ ξ, if EvH ξ then kMass d L K pE ξ else 0) +
      (∑ ℓ : Fin (nS d L K), ∑ ξ, if EvJA d L K hd a b ℓ ξ then kMass d L K pE ξ else 0) +
      (∑ ℓ : Fin (nS d L K), ∑ ξ, if EvJB d L K hd a b ℓ ξ then kMass d L K pE ξ else 0) := by
    unfold pairCollProb
    rw [Finset.sum_comm (s := Finset.univ) (f := fun ℓ ξ => if EvJA d L K hd a b ℓ ξ then kMass d L K pE ξ else 0),
      Finset.sum_comm (s := Finset.univ) (f := fun ℓ ξ => if EvJB d L K hd a b ℓ ξ then kMass d L K pE ξ else 0),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ξ _ => ?_
    have hnn := hkm_nn ξ
    have hs1 : 0 ≤ ∑ ℓ : Fin (nS d L K), if EvJA d L K hd a b ℓ ξ then kMass d L K pE ξ else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs; exact hnn; exact le_rfl
    have hs2 : 0 ≤ ∑ ℓ : Fin (nS d L K), if EvJB d L K hd a b ℓ ξ then kMass d L K pE ξ else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs; exact hnn; exact le_rfl
    by_cases hcond : ordPos d L K hd ξ (k * nS d L K) = 0 ∧
        ∃ ℓ : Fin (nS d L K), rhoT (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val))
          (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val)) ≤ 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      rcases hcover ξ hcond.1 hcond.2 with h0 | hH | ⟨ℓ, hJA | hJB⟩
      · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]; split_ifs <;> linarith
      · rw [ite_eq_left_iff.mpr (fun h => absurd hH h)]; split_ifs <;> linarith
      · have hle := Finset.single_le_sum (f := fun ℓ => if EvJA d L K hd a b ℓ ξ then kMass d L K pE ξ else 0)
          (fun _ _ => by split_ifs; exact hnn; exact le_rfl) (Finset.mem_univ ℓ)
        rw [ite_eq_left_iff.mpr (fun h => absurd hJA h)] at hle
        split_ifs <;> linarith
      · have hle := Finset.single_le_sum (f := fun ℓ => if EvJB d L K hd a b ℓ ξ then kMass d L K pE ξ else 0)
          (fun _ _ => by split_ifs; exact hnn; exact le_rfl) (Finset.mem_univ ℓ)
        rw [ite_eq_left_iff.mpr (fun h => absurd hJB h)] at hle
        split_ifs <;> linarith
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]; split_ifs <;> linarith
  have hEv0 : (∑ ξ, if Ev0 ξ then kMass d L K pE ξ else 0) ≤ (3 : ℝ) ^ d * M_pt ^ 2 :=
    prob_pair_close_at_time_le d L K hd hK hp0 hp1 hM0 a b hab 0 hnS
      (fun x y => hpt (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_of_lt hab)) 0)
        (by have hb : b.val + 1 ≤ k := b.isLt; have := Nat.mul_le_mul_right (nS d L K) hb
            rw [Nat.add_mul, one_mul] at this; omega)
        (by have hd1 : (a.val * nS d L K + 0) / nE d L = a.val * K := by
              rw [Nat.add_zero]; unfold nS; rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hnE]
            have hd2 : (b.val * nS d L K + 0) / nE d L = b.val * K := by
              rw [Nat.add_zero]; unfold nS; rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hnE]
            rw [hd1, hd2, ← Nat.sub_mul]
            have h1 : 1 ≤ b.val - a.val := by omega
            have h2 : K ≤ (b.val - a.val) * K := le_mul_of_one_le_left (Nat.zero_le K) h1
            omega) x y)
      (Or.inr fun x y => hpt
        (by have hb : b.val + 1 ≤ k := b.isLt; have := Nat.mul_le_mul_right (nS d L K) hb
            rw [Nat.add_mul, one_mul] at this; omega)
        le_rfl
        (by have hd1 : (b.val * nS d L K + 0) / nE d L = b.val * K := by
              rw [Nat.add_zero]; unfold nS; rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hnE]
            have hd2 : (k * nS d L K) / nE d L = k * K := by
              unfold nS; rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hnE]
            rw [hd1, hd2, ← Nat.sub_mul]
            have h1 : 1 ≤ k - b.val := by have := b.isLt; omega
            have h2 : K ≤ (k - b.val) * K := le_mul_of_one_le_left (Nat.zero_le K) h1
            omega) x y)
  have hEvH : (∑ ξ, if EvH ξ then kMass d L K pE ξ else 0) ≤ (3 : ℝ) ^ d * M_pt ^ 2 :=
    prob_pair_close_at_time_le d L K hd hK hp0 hp1 hM0 a b hab h_step hh_lt
      (fun x y => hpt (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_of_lt hab)) h_step)
        (by have hb : b.val + 1 ≤ k := b.isLt; have := Nat.mul_le_mul_right (nS d L K) hb
            rw [Nat.add_mul, one_mul] at this; omega)
        (by have hd1 : (a.val * nS d L K + h_step) / nE d L = a.val * K + h_slice := by
              unfold nS; rw [← Nat.mul_assoc, show h_step = h_slice * nE d L from rfl,
                ← Nat.add_mul, Nat.mul_div_cancel _ hnE]
            have hd2 : (b.val * nS d L K + h_step) / nE d L = b.val * K + h_slice := by
              unfold nS; rw [← Nat.mul_assoc, show h_step = h_slice * nE d L from rfl,
                ← Nat.add_mul, Nat.mul_div_cancel _ hnE]
            rw [hd1, hd2, Nat.add_sub_add_right, ← Nat.sub_mul]
            have h1 : 1 ≤ b.val - a.val := by omega
            have h2 : K ≤ (b.val - a.val) * K := le_mul_of_one_le_left (Nat.zero_le K) h1
            omega) x y)
      (Or.inl fun x y => hpt (Nat.zero_le _)
        (by have ha : a.val + 1 ≤ k := a.isLt; have := Nat.mul_le_mul_right (nS d L K) ha
            rw [Nat.add_mul, one_mul] at this; omega)
        (by have hd1 : (a.val * nS d L K + h_step) / nE d L = a.val * K + h_slice := by
              unfold nS; rw [← Nat.mul_assoc, show h_step = h_slice * nE d L from rfl,
                ← Nat.add_mul, Nat.mul_div_cancel _ hnE]
            rw [Nat.zero_div, Nat.sub_zero, hd1]; omega) y x)
  have hJA := prob_pair_jumpA_sum_le d L K hd hK hp0 hp1 hM0 a b hab hpt
  have hJB := prob_pair_jumpB_sum_le d L K hd hK hp0 hp1 hM0 a b hab hpt
  linarith

/-! ## Section 4: Main Discrete Fixed-Length Lower Bound (§8) -/

private lemma strandDisj_lower_of_pair_union {k : ℕ} (hd : 0 < d) (hK : 0 < K)
    {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) :
    ordWalkMat d L hd pE 0 (k * nS d L K) 0 0 - pairCollSum d L K (k := k) hd pE ≤
      ∑ ξ : Fin k → Fin (nS d L K) → Bool,
        if isStrandDisj d L K hd ξ then kMass d L K pE ξ else 0 := by
  have hbridge_eq : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
        if ordPos d L K hd ξ (k * nS d L K) = 0 then kMass d L K pE ξ else 0) =
      ordWalkMat d L hd pE 0 (k * nS d L K) 0 0 := by
    have h1 := kMass_expect_tail d L K hd hK pE (Nat.zero_le (k * nS d L K)) le_rfl
      (fun _ => (1 : ℝ)) (fun _ _ _ => rfl) (fun _ => 0) (fun _ _ _ => rfl) 0
    have hlhs : (∑ ξ : Fin k → Fin (nS d L K) → Bool,
          if ordPos d L K hd ξ (k * nS d L K) = 0 then kMass d L K pE ξ else 0) =
        ∑ ξ : Fin k → Fin (nS d L K) → Bool,
          kMass d L K pE ξ * (1 : ℝ) *
            (if ordPosFrom d L K hd ξ 0 0 (k * nS d L K - 0) = 0 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun ξ _ => by
        rw [Nat.sub_zero, ordPosFrom_zero_eq, mul_one]; split_ifs <;> ring
    rw [hlhs, h1]
    simp only [mul_one, ← Finset.sum_mul, sum_kMass, one_mul]
  unfold pairCollSum pairCollProb
  rw [sub_le_iff_le_add, ← hbridge_eq, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ξ _ => ?_
  have hnn := kMass_nonneg d L K hp0 hp1 ξ
  by_cases h0 : ordPos d L K hd ξ (k * nS d L K) = 0
  · by_cases hSD : isStrandDisj d L K hd ξ
    · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h), ite_eq_left_iff.mpr (fun h => absurd hSD h)]
      have hs : 0 ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1.val < p.2.val),
          if ordPos d L K hd ξ (k * nS d L K) = 0 ∧
              ∃ ℓ : Fin (nS d L K), rhoT (ordPos d L K hd ξ (p.1.val * nS d L K + ℓ.val))
                (ordPos d L K hd ξ (p.2.val * nS d L K + ℓ.val)) ≤ 1
          then kMass d L K pE ξ else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs; exact hnn; exact le_rfl
      linarith
    · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h), ite_eq_right_iff.mpr (fun h => absurd h hSD), zero_add]
      unfold isStrandDisj at hSD; push Not at hSD
      obtain ⟨ℓ, a, b, hne, hlt2⟩ := hSD h0
      have hle1 : rhoT (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val))
          (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val)) ≤ 1 := by
        unfold rhoT at hlt2 ⊢
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        have hj := lt_of_le_of_lt (norm_le_pi_norm _ j) hlt2
        set dz := deltaZ (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val) j)
          (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val) j)
        have hlt : dz < L := deltaZ_lt _ _
        have hnn_j : 0 ≤ min (dz : ℝ) ((L : ℝ) - (dz : ℝ)) :=
          le_min (Nat.cast_nonneg dz) (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))
        rw [Real.norm_of_nonneg hnn_j] at hj ⊢
        have hcast : min (dz : ℝ) ((L : ℝ) - (dz : ℝ)) = ((min dz (L - dz) : ℕ) : ℝ) := by
          rw [Nat.cast_min, Nat.cast_sub hlt.le]
        rw [hcast] at hj ⊢
        have hnat : min dz (L - dz) < 2 := by exact_mod_cast hj
        exact_mod_cast (show min dz (L - dz) ≤ 1 by omega)
      have hord : a.val < b.val ∨ b.val < a.val := by
        have : a.val ≠ b.val := fun h => hne (Fin.ext h); omega
      rcases hord with hab | hba
      · have hmem : (a, b) ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1.val < p.2.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        have hle := Finset.single_le_sum (f := fun p : Fin k × Fin k =>
          if ordPos d L K hd ξ (k * nS d L K) = 0 ∧
              ∃ ℓ : Fin (nS d L K), rhoT (ordPos d L K hd ξ (p.1.val * nS d L K + ℓ.val))
                (ordPos d L K hd ξ (p.2.val * nS d L K + ℓ.val)) ≤ 1
          then kMass d L K pE ξ else 0) (fun _ _ => by split_ifs; exact hnn; exact le_rfl) hmem
        have hcond : ordPos d L K hd ξ (k * nS d L K) = 0 ∧
            ∃ ℓ : Fin (nS d L K), rhoT (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val))
              (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val)) ≤ 1 := ⟨h0, ℓ, hle1⟩
        rwa [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at hle
      · have hmem : (b, a) ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1.val < p.2.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩
        have hle := Finset.single_le_sum (f := fun p : Fin k × Fin k =>
          if ordPos d L K hd ξ (k * nS d L K) = 0 ∧
              ∃ ℓ : Fin (nS d L K), rhoT (ordPos d L K hd ξ (p.1.val * nS d L K + ℓ.val))
                (ordPos d L K hd ξ (p.2.val * nS d L K + ℓ.val)) ≤ 1
          then kMass d L K pE ξ else 0) (fun _ _ => by split_ifs; exact hnn; exact le_rfl) hmem
        have hcond : ordPos d L K hd ξ (k * nS d L K) = 0 ∧
            ∃ ℓ : Fin (nS d L K), rhoT (ordPos d L K hd ξ (b.val * nS d L K + ℓ.val))
              (ordPos d L K hd ξ (a.val * nS d L K + ℓ.val)) ≤ 1 := ⟨h0, ℓ, by rwa [rhoT_symm]⟩
        rwa [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at hle
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
    exact add_nonneg (by split_ifs; exact hnn; exact le_rfl)
      (Finset.sum_nonneg fun _ _ => by split_ifs; exact hnn; exact le_rfl)

/-- **Discrete Fixed-Length Lower Bound** (§8):
For every `d ≥ 3`, `k ≥ 1`, and `δ > 0`, there exists `b₀ > 1` such that for all `β ≥ b₀`,
for all sufficiently large `L` and all sufficiently large `K`,
`β ^ (d / 2) * P_{edgeMass}(torHitZero ωE k) ≥ (4 * π * k) ^ (-d / 2) - δ`. -/
theorem discrete_fixed_length_lower {d : ℕ} (hd3 : 3 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b₀ : ℝ, 4 ≤ b₀ ∧
      ∀ β : ℝ, b₀ ≤ β →
        ∃ L₀ : ℕ, 10 < L₀ ∧
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
            ∃ K₀ : ℕ, 100 ≤ K₀ ∧
              ∀ K : ℕ, K₀ ≤ K →
                let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
                (4 * Real.pi * (k : ℝ)) ^ (-(d : ℝ) / 2) - δ ≤
                  β ^ ((d : ℝ) / 2) *
                    (∑ ωE : Fin (nS d L K) → Bool,
                      if torHitZero d L K (by omega) ωE k then edgeMass d L K pE ωE else 0) := by
  have hd : 0 < d := by omega
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let C_ord : ℝ := ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2)
  let C_col : ℝ := (k : ℝ) ^ 2 * (2 * (3 : ℝ) ^ d * C_ord ^ 2 +
    4 * (3 : ℝ) ^ d * C_ord ^ 2 * (2 * (d : ℝ) + 1))
  let C_err : ℝ := 11 * (d : ℝ) + C_col
  have hCord_pos : 0 < C_ord := by positivity
  have hCerr_pos : 0 < C_err := by positivity
  let b₀ : ℝ := max 4 ((3 * C_err / δ) ^ 2 + 1)
  refine ⟨b₀, le_max_left _ _, fun β hβ => ?_⟩
  have hβ4 : 4 ≤ β := (le_max_left _ _).trans hβ
  have hβ_pos : 0 < β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  have hβ_err : C_err * β ^ (-(1 : ℝ) / 2) ≤ δ / 3 := by
    have h1 : (3 * C_err / δ) ^ 2 ≤ β := by linarith [(le_max_right 4 _).trans hβ]
    have h2 : 3 * C_err / δ ≤ Real.sqrt β := Real.le_sqrt_of_sq_le h1
    rw [Real.sqrt_eq_rpow] at h2
    have h3 : 3 * C_err ≤ δ * β ^ ((1 : ℝ) / 2) := by linarith [(div_le_iff₀ hδ).mp h2]
    rw [neg_div, Real.rpow_neg hβ_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hβ_pos _)]
    linarith
  set t := (k : ℝ) * β
  have ht1 : 1 ≤ t := by dsimp only [t]; nlinarith
  let L_heat : ℝ := 4 * Real.pi * t * t ^ ((1 : ℝ) / 2)
  let L_diag : ℝ := (d : ℝ) * (2 : ℝ) ^ d * (4 * Real.pi * t) * (3 * β ^ ((d : ℝ) / 2) / δ)
  let L₀ : ℕ := max 11 (max (Nat.ceil L_heat + 1) (max (Nat.ceil (4 * Real.pi * t) + 1) (Nat.ceil L_diag + 1)))
  refine ⟨L₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun L _ hL => ?_⟩
  have hL2 : 2 ≤ L := by have := (le_max_left 11 _).trans hL; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_heat_le : L_heat ≤ (L : ℝ) := by
    have hceil : Nat.ceil L_heat ≤ L := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hL; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hL_4pit : 4 * Real.pi * t ≤ (L : ℝ) := by
    have hceil : Nat.ceil (4 * Real.pi * t) ≤ L := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hL_diag_le : L_diag ≤ (L : ℝ) := by
    have hceil : Nat.ceil L_diag ≤ L := by
      have := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  let M_frob : ℝ := 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * β +
    (k : ℝ) * (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) * β ^ 2
  have hMfrob_nn : 0 ≤ M_frob := by positivity
  let target_K : ℝ := min ((β / 4) ^ (-(d : ℝ) / 2)) (δ / (3 * β ^ ((d : ℝ) / 2)))
  have htarget_pos : 0 < target_K := lt_min (by positivity) (by positivity)
  let K₀ : ℕ := max 100 (max (Nat.ceil β + 1)
    (max (Nat.ceil (4 * (nE d L : ℝ) ^ 2 * β) + 1) (Nat.ceil (M_frob / target_K) + 1)))
  refine ⟨K₀, le_max_left _ _, fun K hK => ?_⟩
  intro pE
  have hK100 : 100 ≤ K := (le_max_left _ _).trans hK
  have hK10 : 10 ≤ K := by omega
  have hKpos_nat : 0 < K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos_nat
  have hβK_le1 : β / (K : ℝ) ≤ 1 := by
    have hceil : Nat.ceil β ≤ K := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hK; omega
    have h1 : β ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    exact (div_le_one hKpos).mpr h1
  have hp0 : 0 ≤ pE := by
    dsimp only [pE]
    linarith [Real.exp_le_one_iff.mpr (show -β / (K : ℝ) ≤ 0 by rw [neg_div]; exact neg_nonpos.mpr (by positivity))]
  have hp_ub : pE ≤ β / (K : ℝ) := by
    dsimp only [pE]; rw [neg_div]; linarith [Real.add_one_le_exp (-(β / (K : ℝ)))]
  have hp1 : pE ≤ 1 := hp_ub.trans hβK_le1
  have hKpE : (K : ℝ) * pE ≤ β := by
    calc (K : ℝ) * pE ≤ (K : ℝ) * (β / (K : ℝ)) := mul_le_mul_of_nonneg_left hp_ub hKpos.le
      _ = β := by field_simp [hKpos.ne']
  have hnEpE : 4 * (nE d L : ℝ) ^ 2 * pE ≤ 1 := by
    have hceil : Nat.ceil (4 * (nE d L : ℝ) ^ 2 * β) ≤ K := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hK; omega
    have h1 : 4 * (nE d L : ℝ) ^ 2 * β ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    calc 4 * (nE d L : ℝ) ^ 2 * pE ≤ 4 * (nE d L : ℝ) ^ 2 * (β / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hp_ub (by positivity)
      _ = (4 * (nE d L : ℝ) ^ 2 * β) / (K : ℝ) := by ring
      _ ≤ 1 := (div_le_one hKpos).mpr h1
  have hMfrob_K : M_frob / (K : ℝ) ≤ target_K := by
    have hceil : Nat.ceil (M_frob / target_K) ≤ K := by
      have := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hK; omega
    have h1 : M_frob / target_K ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ hKpos]; rw [div_le_iff₀ htarget_pos] at h1; linarith
  have hFrob_eq : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
      ((k * K : ℕ) : ℝ) *
        (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
        (β / (K : ℝ)) ^ 2 = M_frob / (K : ℝ) := by
    push_cast; dsimp only [M_frob]; field_simp [hKpos.ne']
  have hC_ord_eq : ((2 : ℝ) ^ d + 1) * (β / 4) ^ (-(d : ℝ) / 2) = C_ord * β ^ (-(d : ℝ) / 2) := by
    have hdiv : β / 4 = β * (4 : ℝ)⁻¹ := div_eq_mul_inv β 4
    have h4 : ((4 : ℝ)⁻¹) ^ (-(d : ℝ) / 2) = (4 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_inv]
    rw [hdiv, Real.mul_rpow hβ_pos.le (by positivity), h4]
    dsimp only [C_ord]; ring
  have hpt_bd : ∀ {s_t t_e : ℕ}, s_t ≤ t_e → t_e ≤ k * nS d L K →
      K / 3 ≤ t_e / nE d L - s_t / nE d L →
      ∀ x y : Tor d L, ordWalkMat d L hd pE s_t t_e y x ≤ C_ord * β ^ (-(d : ℝ) / 2) := fun {s_t t_e} hst ht hgap x y => by
    have hnE : 0 < nE d L := nE_pos d L hd
    have hdiv_le : t_e / nE d L - s_t / nE d L ≤ k * K := by
      have h1 : t_e / nE d L ≤ (k * nS d L K) / nE d L := Nat.div_le_div_right ht
      have h2 : (k * nS d L K) / nE d L = k * K := by unfold nS; rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hnE]
      exact (Nat.sub_le _ _).trans (h1.trans_eq h2)
    have h := ordWalkMat_entry_le_of_gap d L K hd hβ4 hK10 hβK_le1 hk hL_heat_le
      (hFrob_eq ▸ hMfrob_K.trans (min_le_left _ _)) hst hdiv_le hgap y x
    rwa [hC_ord_eq] at h
  have hcomp := prob_torHitZero_ge_strandDisj d L K hd hL2 hKpos_nat hk hp0 hp1
  have hSD_lb := strandDisj_lower_of_pair_union d L K (k := k) hd hKpos_nat hp0 hp1
  have hcol_bd : pairCollSum d L K (k := k) hd pE ≤ C_col * β ^ ((1 : ℝ) - (d : ℝ)) := by
    unfold pairCollSum
    have hM_nn : 0 ≤ C_ord * β ^ (-(d : ℝ) / 2) := by positivity
    have hsq_pow : (C_ord * β ^ (-(d : ℝ) / 2)) ^ 2 = C_ord ^ 2 * β ^ (-(d : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (β ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hβ_pos.le]
      congr 1; push_cast; ring
    have hpow_le : β ^ (-(d : ℝ)) ≤ β ^ ((1 : ℝ) - (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    have hmul_pow : β ^ (-(d : ℝ)) * β = β ^ ((1 : ℝ) - (d : ℝ)) := by
      nth_rw 2 [← Real.rpow_one β]; rw [← Real.rpow_add hβ_pos]; congr 1; ring
    have hpair_each : ∀ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1.val < p.2.val),
        pairCollProb d L K hd pE p.1 p.2 ≤
        (2 * (3 : ℝ) ^ d * C_ord ^ 2 + 4 * (3 : ℝ) ^ d * C_ord ^ 2 * (2 * (d : ℝ) + 1)) *
          β ^ ((1 : ℝ) - (d : ℝ)) := fun p hp => by
      have hp12 : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
      have h := prob_pair_collision_le d L K hd hK10 hp0 hp1 hM_nn p.1 p.2 hp12 hpt_bd
      rw [hsq_pow] at h
      have ht1 : 2 * (3 : ℝ) ^ d * (C_ord ^ 2 * β ^ (-(d : ℝ))) ≤
          2 * (3 : ℝ) ^ d * C_ord ^ 2 * β ^ ((1 : ℝ) - (d : ℝ)) := by
        calc 2 * (3 : ℝ) ^ d * (C_ord ^ 2 * β ^ (-(d : ℝ)))
            = 2 * (3 : ℝ) ^ d * C_ord ^ 2 * β ^ (-(d : ℝ)) := by ring
          _ ≤ 2 * (3 : ℝ) ^ d * C_ord ^ 2 * β ^ ((1 : ℝ) - (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have ht2 : 4 * (3 : ℝ) ^ d * (C_ord ^ 2 * β ^ (-(d : ℝ))) * ((K : ℝ) * pE) *
            (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) ≤
          4 * (3 : ℝ) ^ d * C_ord ^ 2 * (2 * (d : ℝ) + 1) * β ^ ((1 : ℝ) - (d : ℝ)) := by
        calc 4 * (3 : ℝ) ^ d * (C_ord ^ 2 * β ^ (-(d : ℝ))) * ((K : ℝ) * pE) *
              (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE)
            ≤ 4 * (3 : ℝ) ^ d * (C_ord ^ 2 * β ^ (-(d : ℝ))) * β * (2 * (d : ℝ) + 1) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hKpE (by positivity))
                (by linarith) (by positivity) (by positivity)
          _ = 4 * (3 : ℝ) ^ d * C_ord ^ 2 * (2 * (d : ℝ) + 1) * (β ^ (-(d : ℝ)) * β) := by ring
          _ = 4 * (3 : ℝ) ^ d * C_ord ^ 2 * (2 * (d : ℝ) + 1) * β ^ ((1 : ℝ) - (d : ℝ)) := by rw [hmul_pow]
      linarith
    have hcard_le : (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1.val < p.2.val)).card : ℝ) ≤
        (k : ℝ) ^ 2 := by
      have h1 : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1.val < p.2.val)).card ≤ k * k := by
        calc _ ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_filter_le _ _
          _ = k * k := by simp
      have : (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1.val < p.2.val)).card : ℝ) ≤
          ((k * k : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [sq] using this
    calc _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1.val < p.2.val),
            (2 * (3 : ℝ) ^ d * C_ord ^ 2 + 4 * (3 : ℝ) ^ d * C_ord ^ 2 * (2 * (d : ℝ) + 1)) *
              β ^ ((1 : ℝ) - (d : ℝ)) := Finset.sum_le_sum hpair_each
      _ ≤ (k : ℝ) ^ 2 * ((2 * (3 : ℝ) ^ d * C_ord ^ 2 + 4 * (3 : ℝ) ^ d * C_ord ^ 2 * (2 * (d : ℝ) + 1)) *
            β ^ ((1 : ℝ) - (d : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C_col * β ^ ((1 : ℝ) - (d : ℝ)) := by dsimp only [C_col]; ring
  have hdiag_bd := ordWalkMat_diag_sub_kernel_le d L K hd hβ1 (by omega) hβK_le1 k hk
  rw [hFrob_eq] at hdiag_bd
  have hL_err : (d : ℝ) * (1 + 4 * Real.pi * t / (L : ℝ)) ^ d * (4 * Real.pi * t / (L : ℝ)) ≤
      δ / (3 * β ^ ((d : ℝ) / 2)) := by
    have h12 : 1 + 4 * Real.pi * t / (L : ℝ) ≤ 2 := by
      have : 4 * Real.pi * t / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hL_4pit
      linarith
    have hpow : (1 + 4 * Real.pi * t / (L : ℝ)) ^ d ≤ (2 : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) h12 d
    have hdiv : L_diag / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hL_diag_le
    have hrew : (d : ℝ) * (2 : ℝ) ^ d * (4 * Real.pi * t / (L : ℝ)) =
        (L_diag / (L : ℝ)) * (δ / (3 * β ^ ((d : ℝ) / 2))) := by
      dsimp only [L_diag]
      have hne1 : δ ≠ 0 := hδ.ne'
      have hne2 : β ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ_pos _).ne'
      field_simp [hL_pos.ne', hne1, hne2]
    calc (d : ℝ) * (1 + 4 * Real.pi * t / (L : ℝ)) ^ d * (4 * Real.pi * t / (L : ℝ))
        ≤ (d : ℝ) * (2 : ℝ) ^ d * (4 * Real.pi * t / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg d)) (by positivity)
      _ = (L_diag / (L : ℝ)) * (δ / (3 * β ^ ((d : ℝ) / 2))) := hrew
      _ ≤ 1 * (δ / (3 * β ^ ((d : ℝ) / 2))) := mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = δ / (3 * β ^ ((d : ℝ) / 2)) := one_mul _
  have hK_err : M_frob / (K : ℝ) ≤ δ / (3 * β ^ ((d : ℝ) / 2)) := hMfrob_K.trans (min_le_right _ _)
  have hkern_approx := TothGreen.approx ht1 (0 : Lat d)
  have hrad0 : TothGreen.radius (0 : Lat d) = 0 := by unfold TothGreen.radius; simp
  rw [hrad0, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at hkern_approx
  have hord_lb : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) - 11 * (d : ℝ) * t ^ (-(d : ℝ) / 2 - 1) -
      2 * (δ / (3 * β ^ ((d : ℝ) / 2))) ≤ ordWalkMat d L hd pE 0 (k * nS d L K) 0 0 := by
    have h1 := (abs_le.mp hdiag_bd).1
    have h2 := (abs_le.mp hkern_approx).1
    linarith
  have hβd2_pos : 0 < β ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hβ_pos _
  have hmain_eq : β ^ ((d : ℝ) / 2) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) =
      (4 * Real.pi * (k : ℝ)) ^ (-(d : ℝ) / 2) := by
    have hmul : 4 * Real.pi * t = (4 * Real.pi * (k : ℝ)) * β := by dsimp only [t]; ring
    rw [hmul, Real.mul_rpow (by positivity) hβ_pos.le, ← mul_assoc, mul_comm (β ^ ((d : ℝ) / 2)),
      mul_assoc, ← Real.rpow_add hβ_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
  have herr_k : β ^ ((d : ℝ) / 2) * (11 * (d : ℝ) * t ^ (-(d : ℝ) / 2 - 1)) ≤
      11 * (d : ℝ) * β ^ (-(1 : ℝ) / 2) := by
    have ht_ge_β : β ≤ t := by dsimp only [t]; exact le_mul_of_one_le_left hβ_pos.le hk1R
    have ht_pow : t ^ (-(d : ℝ) / 2 - 1) ≤ β ^ (-(d : ℝ) / 2 - 1) :=
      Real.rpow_le_rpow_of_nonpos hβ_pos ht_ge_β (by linarith)
    have hcomb : β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2 - 1) = β ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hβ_pos]; congr 1; ring
    have hinv_le : β ^ (-1 : ℝ) ≤ β ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
    calc β ^ ((d : ℝ) / 2) * (11 * (d : ℝ) * t ^ (-(d : ℝ) / 2 - 1))
        ≤ β ^ ((d : ℝ) / 2) * (11 * (d : ℝ) * β ^ (-(d : ℝ) / 2 - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_pow (by positivity)) hβd2_pos.le
      _ = 11 * (d : ℝ) * (β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2 - 1)) := by ring
      _ = 11 * (d : ℝ) * β ^ (-1 : ℝ) := by rw [hcomb]
      _ ≤ 11 * (d : ℝ) * β ^ (-(1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have herr_col : β ^ ((d : ℝ) / 2) * (C_col * β ^ ((1 : ℝ) - (d : ℝ))) ≤
      C_col * β ^ (-(1 : ℝ) / 2) := by
    have hcomb : β ^ ((d : ℝ) / 2) * β ^ ((1 : ℝ) - (d : ℝ)) = β ^ ((1 : ℝ) - (d : ℝ) / 2) := by
      rw [← Real.rpow_add hβ_pos]; congr 1; ring
    have hle : β ^ ((1 : ℝ) - (d : ℝ) / 2) ≤ β ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    calc β ^ ((d : ℝ) / 2) * (C_col * β ^ ((1 : ℝ) - (d : ℝ)))
        = C_col * (β ^ ((d : ℝ) / 2) * β ^ ((1 : ℝ) - (d : ℝ))) := by ring
      _ = C_col * β ^ ((1 : ℝ) - (d : ℝ) / 2) := by rw [hcomb]
      _ ≤ C_col * β ^ (-(1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hle (by positivity)
  have herr_23 : β ^ ((d : ℝ) / 2) * (2 * (δ / (3 * β ^ ((d : ℝ) / 2)))) = 2 * δ / 3 := by
    field_simp [hβd2_pos.ne']
  have hfinal_raw : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) - 11 * (d : ℝ) * t ^ (-(d : ℝ) / 2 - 1) -
      2 * (δ / (3 * β ^ ((d : ℝ) / 2))) - C_col * β ^ ((1 : ℝ) - (d : ℝ)) ≤
      ∑ ωE : Fin (nS d L K) → Bool, if torHitZero d L K hd ωE k then edgeMass d L K pE ωE else 0 := by
    have hstep1 : ordWalkMat d L hd pE 0 (k * nS d L K) 0 0 - C_col * β ^ ((1 : ℝ) - (d : ℝ)) ≤
        ∑ ξ : Fin k → Fin (nS d L K) → Bool, if isStrandDisj d L K hd ξ then kMass d L K pE ξ else 0 :=
      (sub_le_sub_left hcol_bd _).trans hSD_lb
    exact (sub_le_sub_right hord_lb _).trans (hstep1.trans hcomp)
  have hmul := mul_le_mul_of_nonneg_left hfinal_raw hβd2_pos.le
  rw [mul_sub, mul_sub, mul_sub, hmain_eq, herr_23] at hmul
  have htot_err : β ^ ((d : ℝ) / 2) * (11 * (d : ℝ) * t ^ (-(d : ℝ) / 2 - 1)) +
      β ^ ((d : ℝ) / 2) * (C_col * β ^ ((1 : ℝ) - (d : ℝ))) ≤ δ / 3 := by
    calc _ ≤ 11 * (d : ℝ) * β ^ (-(1 : ℝ) / 2) + C_col * β ^ (-(1 : ℝ) / 2) := add_le_add herr_k herr_col
      _ = C_err * β ^ (-(1 : ℝ) / 2) := by dsimp only [C_err]; ring
      _ ≤ δ / 3 := hβ_err
  linarith

end DiscreteFixedLengthLower

end TothCapstone

end
