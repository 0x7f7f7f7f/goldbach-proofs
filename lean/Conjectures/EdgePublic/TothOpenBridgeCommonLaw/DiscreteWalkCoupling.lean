import Mathlib
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteReturnBound
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.OrdinaryWalk

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical Real
open Finset Matrix

section DiscreteWalkCoupling

variable (d L K : ℕ) [NeZero L]

/-! ## Section 1: Exposure Probability Bounds (1-Point & 2-Point Eq. (18)) -/

private lemma blockedAt_eq_blockedSlice_of_bellFreeSlice (hd : 0 < d) (hL : 2 ≤ L)
    (T : Finset (Tor d L)) (ω : Cfg d L K) (k : Fin K)
    (hbf : isBellFreeSlice d L K hd ω k.val) :
    ∀ (r : ℕ) (hr : r ≤ nE d L),
      blockedAt d L K hd T ω ⟨k.val * nE d L + r, by
        unfold nS; have := k.isLt; nlinarith [nE_pos d L hd]⟩ =
      blockedSlice d L K hd T ω k := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hlt : k.val * nE d L + r < nS d L K := by
      unfold nS; have := k.isLt; nlinarith [nE_pos d L hd]
    have hbit : ω.1 ⟨k.val * nE d L + r, hlt⟩ = false := hbf ⟨r, by omega⟩ hlt
    ext v
    have hstep := blockedAt_succ_iff d L K hd hL T ω ⟨k.val * nE d L + r, hlt⟩ v
    have hls : layerSwap d L K hd ω.1 ⟨k.val * nE d L + r, hlt⟩ v = v := by
      unfold layerSwap; simp [hbit]
    rw [hls] at hstep
    have hidx : (⟨k.val * nE d L + (r + 1), by
          unfold nS; have := k.isLt; nlinarith [nE_pos d L hd]⟩ : Fin (nS d L K + 1)) =
        ⟨(⟨k.val * nE d L + r, hlt⟩ : Fin (nS d L K)).val + 1, Nat.succ_lt_succ hlt⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx, hstep, ih (Nat.le_of_succ_le hr)]

/-- Single-switch exposure probability bound using 1-point return rates:
`P(isExposedEdge T ω ℓ) ≤ nE * pE + returnRate {e.1} + returnRate {torTip e}`. -/
lemma prob_isExposedEdge_le (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (Tor d L)) (ℓ : Fin (nS d L K)) :
    let e := edgeAt d L K hd ℓ
    (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ then cfgMass d L K pE q ω else 0) ≤
      (nE d L : ℝ) * pE +
      returnRate d L K hd pE q {e.1} +
      returnRate d L K hd pE q {torTip e} := by
  intro e
  have hnE : 0 < nE d L := nE_pos d L hd
  set k : Fin K := ⟨ℓ.val / nE d L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ℓ.isLt)⟩
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  have hpt : ∀ ω : Cfg d L K,
      (if isExposedEdge d L K hd T ω ℓ then cfgMass d L K pE q ω else 0) ≤
      (if ¬ isBellFreeSlice d L K hd ω k.val then cfgMass d L K pE q ω else 0) +
      (if ({e.1} : Finset (Tor d L)) ⊆ avoidSetE d L K hd ω k then cfgMass d L K pE q ω else 0) +
      (if ({torTip e} : Finset (Tor d L)) ⊆ avoidSetE d L K hd ω k then cfgMass d L K pE q ω else 0) := fun ω => by
    by_cases hexp : isExposedEdge d L K hd T ω ℓ
    · by_cases hbf : isBellFreeSlice d L K hd ω k.val
      · have hba := blockedAt_eq_blockedSlice_of_bellFreeSlice d L K hd hL T ω k hbf
          (ℓ.val % nE d L) (le_of_lt (Nat.mod_lt ℓ.val hnE))
        have hidx : (⟨k.val * nE d L + ℓ.val % nE d L, by
            unfold nS; have := k.isLt; nlinarith [Nat.mod_lt ℓ.val hnE]⟩ : Fin (nS d L K + 1)) =
            ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ := by
          apply Fin.ext; dsimp only [k]; rw [mul_comm]; exact Nat.div_add_mod ℓ.val (nE d L)
        rw [hidx] at hba
        have hm := (isExposedEdge_iff d L K hd T ω ℓ).mp hexp
        rw [hba] at hm
        have hsub := blockedSlice_subset_avoidSetE d L K hd T ω k
        rcases hm with h1 | h2
        · have hs1 : ({e.1} : Finset (Tor d L)) ⊆ avoidSetE d L K hd ω k :=
            Finset.singleton_subset_iff.mpr (hsub h1)
          split_ifs <;> linarith [hcfg_nn ω]
        · have hs2 : ({torTip e} : Finset (Tor d L)) ⊆ avoidSetE d L K hd ω k :=
            Finset.singleton_subset_iff.mpr (hsub h2)
          split_ifs <;> linarith [hcfg_nn ω]
      · split_ifs <;> linarith [hcfg_nn ω]
    · split_ifs <;> linarith [hcfg_nn ω]
  have hsum_le : (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ then cfgMass d L K pE q ω else 0) ≤
      (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω k.val then cfgMass d L K pE q ω else 0) +
      (∑ ω : Cfg d L K, if ({e.1} : Finset (Tor d L)) ⊆ avoidSetE d L K hd ω k then cfgMass d L K pE q ω else 0) +
      (∑ ω : Cfg d L K, if ({torTip e} : Finset (Tor d L)) ⊆ avoidSetE d L K hd ω k then cfgMass d L K pE q ω else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ω _ => hpt ω
  have hbf_le := prob_not_bellFreeSlice_le d L K hd hp0 hp1 hq0 hq1 k
  have hav1 : (∑ ω : Cfg d L K, if ({e.1} : Finset (Tor d L)) ⊆ avoidSetE d L K hd ω k
        then cfgMass d L K pE q ω else 0) ≤ returnRate d L K hd pE q {e.1} := by
    rw [avoidSetE_slice_shift d L K hd hL hK pE q k {e.1}]
    simpa only [Finset.card_singleton, pow_one] using
      avoidSetE_prob_le d L K hd hL hK hp0 hp1 hq0 hq1 {e.1} (Finset.singleton_nonempty _)
  have hav2 : (∑ ω : Cfg d L K, if ({torTip e} : Finset (Tor d L)) ⊆ avoidSetE d L K hd ω k
        then cfgMass d L K pE q ω else 0) ≤ returnRate d L K hd pE q {torTip e} := by
    rw [avoidSetE_slice_shift d L K hd hL hK pE q k {torTip e}]
    simpa only [Finset.card_singleton, pow_one] using
      avoidSetE_prob_le d L K hd hL hK hp0 hp1 hq0 hq1 {torTip e} (Finset.singleton_nonempty _)
  linarith

private lemma netPerm_update_false_eq (hd : 0 < d) (hL : 2 ≤ L)
    (ω : Cfg d L K) (ℓ : Fin (nS d L K)) (hbit : ω.1 ℓ = true) :
    let ω_off : Cfg d L K := (Function.update ω.1 ℓ false, ω.2)
    let e := edgeAt d L K hd ℓ
    let vA := vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, e.1))
    let vB := vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, torTip e))
    (∀ z : Fin (nVert d L K), z ≠ vA → z ≠ vB →
      netPerm d L K hd (cfgEquiv d L K ω) z = netPerm d L K hd (cfgEquiv d L K ω_off) z) ∧
    netPerm d L K hd (cfgEquiv d L K ω) vA = netPerm d L K hd (cfgEquiv d L K ω_off) vB ∧
    netPerm d L K hd (cfgEquiv d L K ω) vB = netPerm d L K hd (cfgEquiv d L K ω_off) vA := by
  intro ω_off e vA vB
  refine ⟨fun z hzA hzB => ?_, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (vEquiv d L K).surjective z
    rcases y with ⟨⟨m, hm⟩, v⟩ | v
    · by_cases hm_eq : m = nS d L K
      · subst hm_eq
        have hlast : (⟨nS d L K, hm⟩ : Fin (nS d L K + 1)) = Fin.last (nS d L K) := rfl
        rw [hlast, netPerm_apply_seam d L K hd hL ω v, netPerm_apply_seam d L K hd hL ω_off v]
      · have hm_lt : m < nS d L K := by omega
        rw [netPerm_apply_layer d L K hd hL ω ⟨m, hm_lt⟩ v,
            netPerm_apply_layer d L K hd hL ω_off ⟨m, hm_lt⟩ v]
        congr 3
        unfold layerSwap
        by_cases hml : (⟨m, hm_lt⟩ : Fin (nS d L K)) = ℓ
        · subst hml
          have hv1 : v ≠ e.1 := fun h => hzA (by subst h; rfl)
          have hv2 : v ≠ torTip e := fun h => hzB (by subst h; rfl)
          simp only [ω_off, Function.update_self, hbit, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply]
          exact Equiv.swap_apply_of_ne_of_ne hv1 hv2
        · simp only [ω_off, Function.update_of_ne hml]
    · rw [netPerm_apply_aux d L K hd hL ω v, netPerm_apply_aux d L K hd hL ω_off v]
  · dsimp only [vA, vB]
    rw [netPerm_apply_layer d L K hd hL ω ℓ e.1, netPerm_apply_layer d L K hd hL ω_off ℓ (torTip e)]
    congr 3; unfold layerSwap
    simp only [ω_off, Function.update_self, hbit, Bool.false_eq_true, ↓reduceIte, e,
      Equiv.swap_apply_left, Equiv.Perm.one_apply]
  · dsimp only [vA, vB]
    rw [netPerm_apply_layer d L K hd hL ω ℓ (torTip e), netPerm_apply_layer d L K hd hL ω_off ℓ e.1]
    congr 3; unfold layerSwap
    simp only [ω_off, Function.update_self, hbit, Bool.false_eq_true, ↓reduceIte, e,
      Equiv.swap_apply_right, Equiv.Perm.one_apply]

private lemma torusPermRange_eq_one_of_false (hd : 0 < d) (ωE : Fin (nS d L K) → Bool)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    (hfalse : ∀ ℓ : Fin (nS d L K), a ≤ ℓ.val → ℓ.val < b → ωE ℓ = false) :
    torusPermRange d L K hd ωE a b = 1 := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact torusPermRange_self d L K hd ωE 0
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; exact torusPermRange_self d L K hd ωE _
    · have hab' : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      rw [torusPermRange_succ d L K hd ωE hab' hblt,
        ih hab' (le_of_lt hblt) (fun ℓ h1 h2 => hfalse ℓ h1 (by omega)), mul_one]
      ext x; unfold layerSwap
      simp [hfalse ⟨b, hblt⟩ hab' (Nat.lt_succ_self b)]

private lemma netPerm_part1 (hd : 0 < d) (hL : 2 ≤ L)
    (ω : Cfg d L K) (ℓ : Fin (nS d L K)) (x : Tor d L) :
    ∀ t : ℕ, (ht : t ≤ nS d L K - ℓ.val) →
      (netPerm d L K hd (cfgEquiv d L K ω))^[t]
        (vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x))) =
      vEquiv d L K (Sum.inl (⟨ℓ.val + t, by omega⟩, torusPermRange d L K hd ω.1 ℓ.val (ℓ.val + t) x)) := by
  intro t
  induction t with
  | zero => intro _; simp [torusPermRange_self]
  | succ t ih =>
    intro ht
    have hlt : ℓ.val + t < nS d L K := by omega
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht),
      netPerm_apply_layer d L K hd hL ω ⟨ℓ.val + t, hlt⟩]
    congr 2; apply Prod.ext
    · exact Fin.ext (by dsimp only; omega)
    · dsimp only
      rw [show ℓ.val + (t + 1) = (ℓ.val + t) + 1 by omega,
        torusPermRange_succ d L K hd ω.1 (Nat.le_add_right _ _) hlt]; rfl

private lemma netPerm_part2 (hd : 0 < d) (hL : 2 ≤ L)
    (ω : Cfg d L K) (ℓ : Fin (nS d L K)) (x : Tor d L)
    (hpin : ω.2 (torusPermRange d L K hd ω.1 ℓ.val (nS d L K) x) = false) :
    ∀ u : ℕ, (hu : u ≤ ℓ.val) →
      (netPerm d L K hd (cfgEquiv d L K ω))^[nS d L K - ℓ.val + 1 + u]
        (vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x))) =
      vEquiv d L K (Sum.inl (⟨u, by omega⟩,
        torusPermRange d L K hd ω.1 0 u (torusPermRange d L K hd ω.1 ℓ.val (nS d L K) x))) := by
  set y_end := torusPermRange d L K hd ω.1 ℓ.val (nS d L K) x
  have hseam : (netPerm d L K hd (cfgEquiv d L K ω))^[nS d L K - ℓ.val]
      (vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x))) =
      vEquiv d L K (Sum.inl (Fin.last (nS d L K), y_end)) := by
    have h := netPerm_part1 d L K hd hL ω ℓ x (nS d L K - ℓ.val) le_rfl
    have heq : ℓ.val + (nS d L K - ℓ.val) = nS d L K := Nat.add_sub_of_le (le_of_lt ℓ.isLt)
    simpa only [heq, Fin.last] using h
  have h0 : (netPerm d L K hd (cfgEquiv d L K ω))^[nS d L K - ℓ.val + 1]
      (vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x))) =
      vEquiv d L K (Sum.inl (0, y_end)) := by
    rw [Function.iterate_succ_apply', hseam, netPerm_apply_seam d L K hd hL ω y_end]
    simp [hpin]
  intro u
  induction u with
  | zero => intro _; simpa [torusPermRange_self] using h0
  | succ u ih =>
    intro hu
    have hult : u < nS d L K := by omega
    rw [show nS d L K - ℓ.val + 1 + (u + 1) = (nS d L K - ℓ.val + 1 + u) + 1 by omega,
      Function.iterate_succ_apply', ih (Nat.le_of_succ_le hu),
      netPerm_apply_layer d L K hd hL ω ⟨u, hult⟩,
      torusPermRange_succ d L K hd ω.1 (Nat.zero_le u) hult]; rfl

private lemma netPerm_seam_false_of_avoid (hd : 0 < d) (hL : 2 ≤ L)
    (ω : Cfg d L K) (ℓ : Fin (nS d L K)) (x : Tor d L)
    (havoid : (netPerm d L K hd (cfgEquiv d L K ω))^[nS d L K - ℓ.val + 1]
      (vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x))) ∉ auxPins d L K) :
    ω.2 (torusPermRange d L K hd ω.1 ℓ.val (nS d L K) x) = false := by
  set y_end := torusPermRange d L K hd ω.1 ℓ.val (nS d L K) x
  have hseam : (netPerm d L K hd (cfgEquiv d L K ω))^[nS d L K - ℓ.val]
      (vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x))) =
      vEquiv d L K (Sum.inl (Fin.last (nS d L K), y_end)) := by
    have h := netPerm_part1 d L K hd hL ω ℓ x (nS d L K - ℓ.val) le_rfl
    have heq : ℓ.val + (nS d L K - ℓ.val) = nS d L K := Nat.add_sub_of_le (le_of_lt ℓ.isLt)
    simpa only [heq, Fin.last] using h
  rw [Function.iterate_succ_apply', hseam, netPerm_apply_seam d L K hd hL ω y_end] at havoid
  cases hpin : ω.2 y_end
  · rfl
  · simp only [hpin, ↓reduceIte] at havoid
    exact absurd ((mem_auxPins_iff d L K _).mpr ⟨y_end, rfl⟩) havoid

private lemma netPerm_partial_ne_layer (hd : 0 < d) (hL : 2 ≤ L)
    (ω : Cfg d L K) (ℓ : Fin (nS d L K)) (x : Tor d L)
    {s : ℕ} (hs0 : 0 < s) (hslt : s < nS d L K + 1)
    (havoid : ∀ t : ℕ, 1 ≤ t → t ≤ s →
      (netPerm d L K hd (cfgEquiv d L K ω))^[t]
        (vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x))) ∉ auxPins d L K) :
    ∀ y : Tor d L,
      (netPerm d L K hd (cfgEquiv d L K ω))^[s]
        (vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x))) ≠
      vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, y)) := by
  intro y hEq
  by_cases hle : s ≤ nS d L K - ℓ.val
  · rw [netPerm_part1 d L K hd hL ω ℓ x s hle] at hEq
    have h1 := (vEquiv d L K).injective hEq
    injection h1 with h2
    have h3 := congr_arg (fun p => p.1.val) h2
    dsimp only at h3; omega
  · have hpin := netPerm_seam_false_of_avoid d L K hd hL ω ℓ x (havoid (nS d L K - ℓ.val + 1) (by omega) (by omega))
    set u := s - (nS d L K - ℓ.val + 1)
    have hu_lt : u < ℓ.val := by omega
    have hs_eq : s = nS d L K - ℓ.val + 1 + u := by omega
    rw [hs_eq, netPerm_part2 d L K hd hL ω ℓ x hpin u (le_of_lt hu_lt)] at hEq
    have h1 := (vEquiv d L K).injective hEq
    injection h1 with h2
    have h3 := congr_arg (fun p => p.1.val) h2
    dsimp only at h3; omega

private def shiftCfgEquiv (hd : 0 < d) (k : Fin K) : Cfg d L K ≃ Cfg d L K where
  toFun ω :=
    let ωE' : Fin (nS d L K) → Bool := fun ℓ => ω.1 (shiftEdgeIdx d L K hd k ℓ)
    let ψ : Equiv.Perm (Tor d L) :=
      torusPermRange d L K hd ω.1 (k.val * nE d L) (nS d L K) * (torusPermSlice d L K hd ω.1 k).symm
    (ωE', fun z => ω.2 (ψ z))
  invFun ω' :=
    let ωE : Fin (nS d L K) → Bool := fun ℓ => ω'.1 ((shiftEdgeIdx d L K hd k).symm ℓ)
    let ψ : Equiv.Perm (Tor d L) :=
      torusPermRange d L K hd ωE (k.val * nE d L) (nS d L K) * (torusPermSlice d L K hd ωE k).symm
    (ωE, fun z => ω'.2 (ψ.symm z))
  left_inv ω := by
    have hE : (fun ℓ => ω.1 (shiftEdgeIdx d L K hd k ((shiftEdgeIdx d L K hd k).symm ℓ))) = ω.1 := by
      funext ℓ; simp
    refine Prod.ext hE ?_
    funext z; dsimp only; rw [hE]
    set ψ := torusPermRange d L K hd ω.1 (k.val * nE d L) (nS d L K) * (torusPermSlice d L K hd ω.1 k).symm
    exact congr_arg ω.2 (ψ.apply_symm_apply z)
  right_inv ω' := by
    have hE : (fun ℓ => ω'.1 ((shiftEdgeIdx d L K hd k).symm (shiftEdgeIdx d L K hd k ℓ))) = ω'.1 := by
      funext ℓ; simp
    refine Prod.ext hE ?_
    funext z; dsimp only
    set ωE : Fin (nS d L K) → Bool := fun ℓ => ω'.1 ((shiftEdgeIdx d L K hd k).symm ℓ)
    set ψ := torusPermRange d L K hd ωE (k.val * nE d L) (nS d L K) * (torusPermSlice d L K hd ωE k).symm
    exact congr_arg ω'.2 (ψ.symm_apply_apply z)

private lemma cfgMass_shiftCfgEquiv (hd : 0 < d) (k : Fin K) (pE q : ℝ) (ω : Cfg d L K) :
    cfgMass d L K pE q (shiftCfgEquiv d L K hd k ω) = cfgMass d L K pE q ω := by
  unfold cfgMass edgeMass pinMass shiftCfgEquiv
  dsimp only
  congr 1
  · exact Equiv.prod_comp (shiftEdgeIdx d L K hd k) (fun ℓ => if ω.1 ℓ then pE else 1 - pE)
  · exact Equiv.prod_comp
      (torusPermRange d L K hd ω.1 (k.val * nE d L) (nS d L K) * (torusPermSlice d L K hd ω.1 k).symm)
      (fun z => if ω.2 z then q else 1 - q)

private lemma prob_two_edges_true (_hd : 0 < d) (pE q : ℝ) (ℓ₁ ℓ₂ : Fin (nS d L K)) (hne : ℓ₁ ≠ ℓ₂) :
    (∑ ω : Cfg d L K, if ω.1 ℓ₁ = true ∧ ω.1 ℓ₂ = true then cfgMass d L K pE q ω else 0) = pE ^ 2 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ ωE : Fin (nS d L K) → Bool,
      (∑ ωP : Tor d L → Bool, if ωE ℓ₁ = true ∧ ωE ℓ₂ = true then cfgMass d L K pE q (ωE, ωP) else 0) =
      if ωE ℓ₁ = true ∧ ωE ℓ₂ = true then edgeMass d L K pE ωE else 0 := fun ωE => by
    by_cases h : ωE ℓ₁ = true ∧ ωE ℓ₂ = true
    · simp only [ite_eq_left_iff.mpr (fun h' => absurd h h'), cfgMass, ← Finset.mul_sum, sum_pinMass, mul_one]
    · simp only [ite_eq_right_iff.mpr (fun h' => absurd h' h), Finset.sum_const_zero]
  simp_rw [hinner]
  have hterm : ∀ ωE : Fin (nS d L K) → Bool,
      (if ωE ℓ₁ = true ∧ ωE ℓ₂ = true then edgeMass d L K pE ωE else 0) =
      ∏ ℓ : Fin (nS d L K),
        if ℓ = ℓ₁ ∨ ℓ = ℓ₂ then (if ωE ℓ = true then pE else 0)
        else (if ωE ℓ = true then pE else 1 - pE) := fun ωE => by
    by_cases h : ωE ℓ₁ = true ∧ ωE ℓ₂ = true
    · rw [ite_eq_left_iff.mpr (fun h' => absurd h h')]
      unfold edgeMass
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      rcases eq_or_ne ℓ ℓ₁ with rfl | h1
      · simp [h.1]
      · rcases eq_or_ne ℓ ℓ₂ with rfl | h2
        · simp [h.2]
        · simp [h1, h2]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      symm
      by_cases h1 : ωE ℓ₁ = true
      · have h2 : ωE ℓ₂ = false := by cases hb : ωE ℓ₂; rfl; exact absurd ⟨h1, hb⟩ h
        exact Finset.prod_eq_zero (Finset.mem_univ ℓ₂) (by simp [h2])
      · have h1f : ωE ℓ₁ = false := by cases hb : ωE ℓ₁; rfl; exact absurd hb h1
        exact Finset.prod_eq_zero (Finset.mem_univ ℓ₁) (by simp [h1f])
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (ℓ : Fin (nS d L K)) (b : Bool) =>
    if ℓ = ℓ₁ ∨ ℓ = ℓ₂ then (if b = true then pE else 0) else (if b = true then pE else 1 - pE))]
  have hfac : ∀ ℓ : Fin (nS d L K),
      (∑ b : Bool, if ℓ = ℓ₁ ∨ ℓ = ℓ₂ then (if b = true then pE else 0)
        else (if b = true then pE else 1 - pE)) =
      if ℓ = ℓ₁ ∨ ℓ = ℓ₂ then pE else 1 := fun ℓ => by
    by_cases h : ℓ = ℓ₁ ∨ ℓ = ℓ₂ <;> simp [h]
  simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hset : (Finset.univ.filter (fun ℓ : Fin (nS d L K) => ℓ = ℓ₁ ∨ ℓ = ℓ₂)) = {ℓ₁, ℓ₂} := by
    ext ℓ; simp
  rw [hset, Finset.card_pair hne]

private lemma flip_exposed_true_gives_hit (hd : 0 < d) (hL : 2 ≤ L)
    (T : Finset (Tor d L)) (ℓ : Fin (nS d L K)) (ω : Cfg d L K)
    (hexp : isExposedEdge d L K hd T ω ℓ) (hbit : ω.1 ℓ = true)
    (hother : ∀ ℓ' : Fin (nS d L K),
      (ℓ.val / nE d L) * nE d L ≤ ℓ'.val → ℓ'.val < (ℓ.val / nE d L + 1) * nE d L → ℓ' ≠ ℓ →
      ω.1 ℓ' = false) :
    let k : Fin K := ⟨ℓ.val / nE d L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ℓ.isLt)⟩
    let e := edgeAt d L K hd ℓ
    let ω' := shiftCfgEquiv d L K hd k (Function.update ω.1 ℓ false, ω.2)
    e.1 ∈ torusHits d L K hd ω' {e.1, torTip e} ∨ torTip e ∈ torusHits d L K hd ω' {e.1, torTip e} := by
  have hnE : 0 < nE d L := nE_pos d L hd
  set k : Fin K := ⟨ℓ.val / nE d L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ℓ.isLt)⟩
  set e := edgeAt d L K hd ℓ
  set ω_off : Cfg d L K := (Function.update ω.1 ℓ false, ω.2)
  set ω' := shiftCfgEquiv d L K hd k ω_off
  have hℓ_lo : k.val * nE d L ≤ ℓ.val := by
    dsimp only [k]; rw [mul_comm]; exact Nat.mul_div_le ℓ.val (nE d L)
  have hℓ_hi : ℓ.val < (k.val + 1) * nE d L := by
    dsimp only [k]; rw [Nat.add_mul, one_mul, mul_comm (ℓ.val / nE d L)]
    have := Nat.div_add_mod ℓ.val (nE d L); have := Nat.mod_lt ℓ.val hnE; omega
  set vA := vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, e.1))
  set vB := vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, torTip e))
  have hnet := netPerm_update_false_eq d L K hd hL ω ℓ hbit
  have hex_xv : ∃ x_v : Tor d L, (x_v = e.1 ∨ x_v = torTip e) ∧
      vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x_v)) ∈
        blockedV d L K hd T (cfgEquiv d L K ω) := by
    rcases (isExposedEdge_iff d L K hd T ω ℓ).mp hexp with h1 | h2
    · exact ⟨e.1, Or.inl rfl, (Finset.mem_filter.mp h1).2⟩
    · exact ⟨torTip e, Or.inr rfl, (Finset.mem_filter.mp h2).2⟩
  rcases hex_xv with ⟨x_v, hxv_mem, hxv_blk⟩
  set v := vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x_v))
  set x_u := Equiv.swap e.1 (torTip e) x_v
  set u := vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x_u))
  have hxu_mem : x_u = e.1 ∨ x_u = torTip e := by
    rcases hxv_mem with rfl | rfl
    · right; exact Equiv.swap_apply_left _ _
    · left; exact Equiv.swap_apply_right _ _
  have hstep1 : netPerm d L K hd (cfgEquiv d L K ω_off) u = netPerm d L K hd (cfgEquiv d L K ω) v := by
    rcases hxv_mem with rfl | rfl
    · dsimp only [u, x_u, v]; rw [Equiv.swap_apply_left]; exact hnet.2.1.symm
    · dsimp only [u, x_u, v]; rw [Equiv.swap_apply_right]; exact hnet.2.2.symm
  have hv_avoid : ∀ r : ℕ, (netPerm d L K hd (cfgEquiv d L K ω))^[r] v ∉ auxPins d L K := fun r haux =>
    (mem_blockedV_iff d L K hd T (cfgEquiv d L K ω) v).mp hxv_blk r (Finset.subset_union_left haux)
  have hex_ret : ∃ r : ℕ, 0 < r ∧
      ((netPerm d L K hd (cfgEquiv d L K ω))^[r] v = vA ∨
       (netPerm d L K hd (cfgEquiv d L K ω))^[r] v = vB) := by
    obtain ⟨p, hp0, _, hpx⟩ := orbit_period_le (netPerm d L K hd (cfgEquiv d L K ω)) v
    exact ⟨p, hp0, by rw [hpx]; rcases hxv_mem with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl⟩
  set r₁ := Nat.find hex_ret
  have hr₁ : 0 < r₁ ∧
      ((netPerm d L K hd (cfgEquiv d L K ω))^[r₁] v = vA ∨
       (netPerm d L K hd (cfgEquiv d L K ω))^[r₁] v = vB) := Nat.find_spec hex_ret
  have hmatch : ∀ r : ℕ, 1 ≤ r → r ≤ r₁ →
      (netPerm d L K hd (cfgEquiv d L K ω_off))^[r] u =
      (netPerm d L K hd (cfgEquiv d L K ω))^[r] v := by
    intro r
    induction r with
    | zero => intro h0; omega
    | succ r ih =>
      intro _ hle
      cases r with
      | zero =>
        change netPerm d L K hd (cfgEquiv d L K ω_off) u = netPerm d L K hd (cfgEquiv d L K ω) v
        exact hstep1
      | succ r =>
        have hlt : r + 1 < r₁ := by omega
        have hneAB : ¬ ((netPerm d L K hd (cfgEquiv d L K ω))^[r + 1] v = vA ∨
            (netPerm d L K hd (cfgEquiv d L K ω))^[r + 1] v = vB) := fun h =>
          Nat.find_min hex_ret hlt ⟨by omega, h⟩
        push Not at hneAB
        rw [Function.iterate_succ_apply' (netPerm d L K hd (cfgEquiv d L K ω_off)) (r + 1),
            Function.iterate_succ_apply' (netPerm d L K hd (cfgEquiv d L K ω)) (r + 1),
            ih (by omega) (le_of_lt hlt)]
        exact (hnet.1 _ hneAB.1 hneAB.2).symm
  have hu_avoid : ∀ r : ℕ, 1 ≤ r → r ≤ r₁ →
      (netPerm d L K hd (cfgEquiv d L K ω_off))^[r] u ∉ auxPins d L K := fun r h1 h2 => by
    rw [hmatch r h1 h2]; exact hv_avoid r
  have hu_end : (netPerm d L K hd (cfgEquiv d L K ω_off))^[r₁] u = vA ∨
      (netPerm d L K hd (cfgEquiv d L K ω_off))^[r₁] u = vB := by
    rw [hmatch r₁ (by omega) le_rfl]; exact hr₁.2
  have hbf_off : ∀ ℓ' : Fin (nS d L K), k.val * nE d L ≤ ℓ'.val → ℓ'.val < (k.val + 1) * nE d L →
      ω_off.1 ℓ' = false := fun ℓ' h1 h2 => by
    by_cases hEq : ℓ' = ℓ
    · subst hEq; simp [ω_off]
    · simp only [ω_off, Function.update_of_ne hEq]; exact hother ℓ' h1 h2 hEq
  have htr_seg1 : torusPermRange d L K hd ω_off.1 (k.val * nE d L) ℓ.val = 1 :=
    torusPermRange_eq_one_of_false d L K hd ω_off.1 hℓ_lo (le_of_lt ℓ.isLt)
      (fun ℓ' h1 h2 => hbf_off ℓ' h1 (lt_trans h2 hℓ_hi))
  set φ_off := torusPermRange d L K hd ω_off.1 (k.val * nE d L) (nS d L K)
  set π_off := torusPermSlice d L K hd ω_off.1 k
  have hφ_eq : torusPermRange d L K hd ω_off.1 ℓ.val (nS d L K) = φ_off := by
    have h := torusPermRange_mul d L K hd ω_off.1 hℓ_lo (le_of_lt ℓ.isLt) le_rfl
    rw [htr_seg1, mul_one] at h; exact h
  have hπ_eq : torusPermRange d L K hd ω_off.1 0 ℓ.val * torusPermRange d L K hd ω_off.1 ℓ.val (nS d L K) = π_off := by
    have h := torusPermRange_mul d L K hd ω_off.1 (Nat.zero_le _) hℓ_lo (le_of_lt ℓ.isLt)
    rw [htr_seg1, one_mul] at h; rw [← h, hφ_eq]; rfl
  set step := nS d L K + 1
  have hstep_pos : 0 < step := Nat.succ_pos _
  have hmulti : ∀ q_laps : ℕ, q_laps * step ≤ r₁ →
      (netPerm d L K hd (cfgEquiv d L K ω_off))^[q_laps * step] u =
        vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, π_off^[q_laps] x_u)) ∧
      (∀ j : ℕ, j < q_laps → ω_off.2 (φ_off (π_off^[j] x_u)) = false) := by
    intro q_laps
    induction q_laps with
    | zero => intro _; exact ⟨by simp [u], fun j hj => by omega⟩
    | succ q_laps ih =>
      intro hqle
      have hq_prev := ih (le_trans (Nat.mul_le_mul_right step (Nat.le_succ q_laps)) hqle)
      have hna : (netPerm d L K hd (cfgEquiv d L K ω_off))^[nS d L K - ℓ.val + 1]
          (vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, π_off^[q_laps] x_u))) ∉
          auxPins d L K := by
        rw [← hq_prev.1, ← Function.iterate_add_apply, add_comm]
        have hle_step : q_laps * step + (nS d L K - ℓ.val + 1) ≤ r₁ := by
          rw [Nat.add_mul, one_mul] at hqle
          have hstep_eq : step = nS d L K + 1 := rfl
          omega
        exact hu_avoid (q_laps * step + (nS d L K - ℓ.val + 1)) (by omega) hle_step
      have hpin := netPerm_seam_false_of_avoid d L K hd hL ω_off ℓ (π_off^[q_laps] x_u) hna
      have hfull := netPerm_part2 d L K hd hL ω_off ℓ (π_off^[q_laps] x_u) hpin ℓ.val le_rfl
      have hsum : nS d L K - ℓ.val + 1 + ℓ.val = step := by have := ℓ.isLt; dsimp only [step]; omega
      rw [hsum] at hfull
      refine ⟨?_, fun j hj => ?_⟩
      · rw [Nat.add_mul, one_mul, add_comm, Function.iterate_add_apply, hq_prev.1, hfull]
        have hcomp : torusPermRange d L K hd ω_off.1 0 ℓ.val (torusPermRange d L K hd ω_off.1 ℓ.val (nS d L K) (π_off^[q_laps] x_u)) =
            π_off^[q_laps + 1] x_u := by
          rw [Function.iterate_succ_apply', ← hπ_eq]; rfl
        rw [hcomp]
      · by_cases hlt : j < q_laps
        · exact hq_prev.2 j hlt
        · have hEq : j = q_laps := by omega
          subst hEq; rwa [hφ_eq] at hpin
  set q_laps := r₁ / step
  set rem := r₁ % step
  have hdiv : q_laps * step + rem = r₁ := by rw [mul_comm]; exact Nat.div_add_mod r₁ step
  have hrem_lt : rem < step := Nat.mod_lt r₁ hstep_pos
  have hrem_zero : rem = 0 := by
    by_contra hrem_ne
    have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hrem_ne
    have hm := hmulti q_laps (by omega)
    have hne := netPerm_partial_ne_layer d L K hd hL ω_off ℓ (π_off^[q_laps] x_u) hrem_pos hrem_lt
      (fun t ht1 ht2 => by
        rw [← hm.1, ← Function.iterate_add_apply, add_comm]
        exact hu_avoid (q_laps * step + t) (by omega) (by omega))
    have hrew : (netPerm d L K hd (cfgEquiv d L K ω_off))^[r₁] u =
        (netPerm d L K hd (cfgEquiv d L K ω_off))^[rem]
          (vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, π_off^[q_laps] x_u))) := by
      rw [← hdiv, add_comm, Function.iterate_add_apply, hm.1]
    rw [hrew] at hu_end
    rcases hu_end with hA | hB
    · exact hne e.1 hA
    · exact hne (torTip e) hB
  have hq_pos : 0 < q_laps := by
    have hqmul : q_laps * step = r₁ := by omega
    by_contra h0
    have hq0 : q_laps = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    rw [hq0, zero_mul] at hqmul
    have hr1_pos := hr₁.1
    omega
  have hmq := hmulti q_laps (by omega)
  have hqeq : q_laps * step = r₁ := by omega
  rw [hqeq] at hmq
  have hmem_end : π_off^[q_laps] x_u ∈ ({e.1, torTip e} : Finset (Tor d L)) := by
    rcases hu_end with hA | hB
    · have h1 := (vEquiv d L K).injective (hmq.1.symm.trans hA)
      injection h1 with h2
      have h3 : π_off^[q_laps] x_u = e.1 := congr_arg Prod.snd h2
      rw [h3]; exact Finset.mem_insert_self _ _
    · have h1 := (vEquiv d L K).injective (hmq.1.symm.trans hB)
      injection h1 with h2
      have h3 : π_off^[q_laps] x_u = torTip e := congr_arg Prod.snd h2
      rw [h3]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hperm_eq : torusPerm d L K hd ω'.1 = π_off := torusPerm_comp_shiftEdgeIdx d L K hd k ω_off.1
  have hhit_xu : x_u ∈ torusHits d L K hd ω' {e.1, torTip e} := by
    refine Finset.mem_filter.mpr ⟨?_, q_laps - 1, ?_, fun j hj => ?_⟩
    · rcases hxu_mem with h1 | h2
      · rw [h1]; exact Finset.mem_insert_self _ _
      · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [hperm_eq, show q_laps - 1 + 1 = q_laps by omega]; exact hmem_end
    · rw [hperm_eq]
      dsimp only [ω', shiftCfgEquiv]
      change ω_off.2 (φ_off (π_off.symm (π_off^[j + 1] x_u))) = false
      rw [Function.iterate_succ_apply', π_off.symm_apply_apply]
      exact hmq.2 j (by omega)
  rcases hxu_mem with h1 | h2
  · left; exact h1 ▸ hhit_xu
  · right; exact h2 ▸ hhit_xu

/-- Exposed-ON switch probability bound via 1-bit flip + cyclic slice shift + 2-point return rate:
`P(isExposedEdge T ω ℓ ∧ ω.1 ℓ = true) ≤ nE * pE^2 + 4 * pE * returnRate {e.1, torTip e}`. -/
lemma prob_isExposedEdge_and_true_le (hd : 0 < d) (hL : 2 ≤ L) (_hK : 0 < K)
    {pE q : ℝ} (hp0 : 0 ≤ pE) (hp12 : pE ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (Tor d L)) (ℓ : Fin (nS d L K)) :
    let e := edgeAt d L K hd ℓ
    (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true
      then cfgMass d L K pE q ω else 0) ≤
      (nE d L : ℝ) * pE ^ 2 + 4 * pE * returnRate d L K hd pE q {e.1, torTip e} := by
  intro e
  have hp1 : pE ≤ 1 := by linarith
  have h1mp_pos : 0 < 1 - pE := by linarith
  have hnE : 0 < nE d L := nE_pos d L hd
  set k : Fin K := ⟨ℓ.val / nE d L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ℓ.isLt)⟩
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  let sliceOthers : Finset (Fin (nS d L K)) :=
    Finset.univ.filter (fun ℓ' => k.val * nE d L ≤ ℓ'.val ∧ ℓ'.val < (k.val + 1) * nE d L ∧ ℓ' ≠ ℓ)
  let bellFreeEx : Cfg d L K → Prop := fun ω => ∀ ℓ' ∈ sliceOthers, ω.1 ℓ' = false
  have hsplit : (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true
        then cfgMass d L K pE q ω else 0) ≤
      (∑ ω : Cfg d L K, if ω.1 ℓ = true ∧ ¬ bellFreeEx ω then cfgMass d L K pE q ω else 0) +
      (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true ∧ bellFreeEx ω
        then cfgMass d L K pE q ω else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => by split_ifs <;> first | linarith [hcfg_nn ω] | tauto
  have hpart1 : (∑ ω : Cfg d L K, if ω.1 ℓ = true ∧ ¬ bellFreeEx ω then cfgMass d L K pE q ω else 0) ≤
      (nE d L : ℝ) * pE ^ 2 := by
    have hu : (∑ ω : Cfg d L K, if ω.1 ℓ = true ∧ ¬ bellFreeEx ω then cfgMass d L K pE q ω else 0) ≤
        ∑ ℓ' ∈ sliceOthers, ∑ ω : Cfg d L K, if ω.1 ℓ = true ∧ ω.1 ℓ' = true then cfgMass d L K pE q ω else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hcond : ω.1 ℓ = true ∧ ¬ bellFreeEx ω
      · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        dsimp only [bellFreeEx] at hcond
        have hnot := hcond.2; push Not at hnot
        rcases hnot with ⟨ℓ', hℓ'm, hℓ'ne⟩
        have hℓ't : ω.1 ℓ' = true := by cases hb : ω.1 ℓ'; exact absurd hb hℓ'ne; rfl
        have hle := Finset.single_le_sum
          (f := fun ℓ' => if ω.1 ℓ = true ∧ ω.1 ℓ' = true then cfgMass d L K pE q ω else 0)
          (fun _ _ => by split_ifs; exact hcfg_nn ω; exact le_rfl) hℓ'm
        rwa [ite_eq_left_iff.mpr (fun h => absurd ⟨hcond.1, hℓ't⟩ h)] at hle
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
        exact Finset.sum_nonneg fun _ _ => by split_ifs; exact hcfg_nn ω; exact le_rfl
    have heach : ∀ ℓ' ∈ sliceOthers,
        (∑ ω : Cfg d L K, if ω.1 ℓ = true ∧ ω.1 ℓ' = true then cfgMass d L K pE q ω else 0) = pE ^ 2 :=
      fun ℓ' hℓ' => prob_two_edges_true d L K hd pE q ℓ ℓ' (Finset.mem_filter.mp hℓ').2.2.2.symm
    have hcard : sliceOthers.card ≤ nE d L := by
      have hsub : sliceOthers.image (fun ℓ' : Fin (nS d L K) => ℓ'.val - k.val * nE d L) ⊆
          Finset.range (nE d L) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨ℓ', hℓ', rfl⟩
        have hm := (Finset.mem_filter.mp hℓ').2
        rw [Finset.mem_range]; rw [Nat.add_mul, one_mul] at hm; omega
      have hinj : Set.InjOn (fun ℓ' : Fin (nS d L K) => ℓ'.val - k.val * nE d L) (sliceOthers : Set _) := by
        intro ℓ₁ h₁ ℓ₂ h₂ hEq
        dsimp only at hEq
        have hm1 := (Finset.mem_filter.mp h₁).2.1
        have hm2 := (Finset.mem_filter.mp h₂).2.1
        exact Fin.ext (by omega)
      calc sliceOthers.card = (sliceOthers.image _).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (nE d L)).card := Finset.card_le_card hsub
        _ = nE d L := Finset.card_range _
    calc _ ≤ ∑ _ℓ' ∈ sliceOthers, pE ^ 2 := hu.trans_eq (Finset.sum_congr rfl heach)
      _ = (sliceOthers.card : ℝ) * pE ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (nE d L : ℝ) * pE ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg pE)
  have hpart2 : (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true ∧ bellFreeEx ω
        then cfgMass d L K pE q ω else 0) ≤
      4 * pE * returnRate d L K hd pE q {e.1, torTip e} := by
    let flipOff : Cfg d L K → Cfg d L K := fun ω => (Function.update ω.1 ℓ false, ω.2)
    have hmass_ratio : ∀ ω : Cfg d L K, ω.1 ℓ = true →
        cfgMass d L K pE q ω = (pE / (1 - pE)) * cfgMass d L K pE q (flipOff ω) := fun ω hbit => by
      unfold cfgMass edgeMass flipOff
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ),
          ← Finset.mul_prod_erase Finset.univ (fun ℓ' => if Function.update ω.1 ℓ false ℓ' = true then pE else 1 - pE) (Finset.mem_univ ℓ)]
      have hprod_eq : (∏ ℓ' ∈ Finset.univ.erase ℓ, if ω.1 ℓ' = true then pE else 1 - pE) =
          ∏ ℓ' ∈ Finset.univ.erase ℓ, if Function.update ω.1 ℓ false ℓ' = true then pE else 1 - pE :=
        Finset.prod_congr rfl fun ℓ' hℓ' => by rw [Function.update_of_ne (Finset.mem_erase.mp hℓ').1]
      rw [hprod_eq, hbit, Function.update_self]
      simp only [↓reduceIte, Bool.false_eq_true]
      field_simp [h1mp_pos.ne']
    let GoodSet := Finset.univ.filter (fun ω : Cfg d L K =>
      isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true ∧ bellFreeEx ω)
    let HitSet := Finset.univ.filter (fun ω' : Cfg d L K =>
      e.1 ∈ torusHits d L K hd ω' {e.1, torTip e} ∨ torTip e ∈ torusHits d L K hd ω' {e.1, torTip e})
    let φMap : Cfg d L K → Cfg d L K := fun ω => shiftCfgEquiv d L K hd k (flipOff ω)
    have hinj : Set.InjOn φMap (GoodSet : Set (Cfg d L K)) := by
      intro ω₁ h₁ ω₂ h₂ hEq
      have hfl : flipOff ω₁ = flipOff ω₂ := (shiftCfgEquiv d L K hd k).injective hEq
      have h1t : ω₁.1 ℓ = true := (Finset.mem_filter.mp h₁).2.2.1
      have h2t : ω₂.1 ℓ = true := (Finset.mem_filter.mp h₂).2.2.1
      have hsnd : ω₁.2 = ω₂.2 := by simpa [flipOff] using congr_arg Prod.snd hfl
      refine Prod.ext (funext fun ℓ' => ?_) hsnd
      by_cases hℓ' : ℓ' = ℓ
      · subst hℓ'; rw [h1t, h2t]
      · have h := congr_fun (congr_arg Prod.fst hfl) ℓ'
        simpa [flipOff, Function.update_of_ne hℓ'] using h
    have hsub : GoodSet.image φMap ⊆ HitSet := by
      intro ω' hω'
      rcases Finset.mem_image.mp hω' with ⟨ω, hω, rfl⟩
      have hm := (Finset.mem_filter.mp hω).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact flip_exposed_true_gives_hit d L K hd hL T ℓ ω hm.1 hm.2.1
        (fun ℓ' h1 h2 hne => hm.2.2 ℓ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hne⟩))
    have hsum_good : (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true ∧ bellFreeEx ω
          then cfgMass d L K pE q ω else 0) ≤
        (pE / (1 - pE)) * ∑ ω' ∈ HitSet, cfgMass d L K pE q ω' := by
      rw [← Finset.sum_filter]
      calc (∑ ω ∈ GoodSet, cfgMass d L K pE q ω)
          = ∑ ω ∈ GoodSet, (pE / (1 - pE)) * cfgMass d L K pE q (φMap ω) :=
            Finset.sum_congr rfl fun ω hω => by
              rw [hmass_ratio ω (Finset.mem_filter.mp hω).2.2.1, cfgMass_shiftCfgEquiv]
        _ = (pE / (1 - pE)) * ∑ ω ∈ GoodSet, cfgMass d L K pE q (φMap ω) :=
            (Finset.mul_sum _ _ _).symm
        _ = (pE / (1 - pE)) * ∑ ω' ∈ GoodSet.image φMap, cfgMass d L K pE q ω' := by
            rw [Finset.sum_image hinj]
        _ ≤ (pE / (1 - pE)) * ∑ ω' ∈ HitSet, cfgMass d L K pE q ω' :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω' _ _ => hcfg_nn ω')
              (div_nonneg hp0 h1mp_pos.le)
    have hhit_le : (∑ ω' ∈ HitSet, cfgMass d L K pE q ω') ≤ 2 * returnRate d L K hd pE q {e.1, torTip e} := by
      have he_ne : e.1 ≠ torTip e := torTip_ne hL e
      have hcard2 : ({e.1, torTip e} : Finset (Tor d L)).card = 2 := Finset.card_pair he_ne
      have hrr : 2 * returnRate d L K hd pE q {e.1, torTip e} =
          (∑ ω' : Cfg d L K, if e.1 ∈ torusHits d L K hd ω' {e.1, torTip e} then cfgMass d L K pE q ω' else 0) +
          (∑ ω' : Cfg d L K, if torTip e ∈ torusHits d L K hd ω' {e.1, torTip e} then cfgMass d L K pE q ω' else 0) := by
        unfold returnRate
        rw [hcard2, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
          Finset.sum_pair he_ne]
      rw [hrr, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω' _ => by split_ifs <;> first | linarith [hcfg_nn ω'] | tauto
    have hratio_le : pE / (1 - pE) ≤ 2 * pE := by
      rw [div_le_iff₀ h1mp_pos]; nlinarith
    have hhit_nn : 0 ≤ ∑ ω' ∈ HitSet, cfgMass d L K pE q ω' :=
      Finset.sum_nonneg fun ω' _ => hcfg_nn ω'
    calc _ ≤ (pE / (1 - pE)) * ∑ ω' ∈ HitSet, cfgMass d L K pE q ω' := hsum_good
      _ ≤ (2 * pE) * (2 * returnRate d L K hd pE q {e.1, torTip e}) :=
          mul_le_mul hratio_le hhit_le hhit_nn (by positivity)
      _ = 4 * pE * returnRate d L K hd pE q {e.1, torTip e} := by ring
  linarith

/-! ## Section 2: L¹ Coupling between Exposed Kernel and Ordinary Random Walk -/

private lemma mat_mul_sub_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (A₁ A₂ B₁ B₂ : Matrix α α ℝ) (v : α → ℝ) :
    (A₂ * A₁ - B₂ * B₁).mulVec v =
    A₂.mulVec ((A₁ - B₁).mulVec v) + (A₂ - B₂).mulVec (B₁.mulVec v) := by
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

private lemma layerMat_l1_contraction (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω : Cfg d L K) (ℓ : Fin (nS d L K)) (v : Tor d L → ℝ) :
    (∑ x : Tor d L, |((layerMat d L K hd pE T ω ℓ).mulVec v) x|) ≤ ∑ x : Tor d L, |v x| := by
  calc (∑ x : Tor d L, |((layerMat d L K hd pE T ω ℓ).mulVec v) x|)
      ≤ ∑ x : Tor d L, ∑ y : Tor d L, layerMat d L K hd pE T ω ℓ x y * |v y| := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (layerMat_nonneg d L K hd hp0 hp1 T ω ℓ x y)]
    _ = ∑ y : Tor d L, (∑ x : Tor d L, layerMat d L K hd pE T ω ℓ x y) * |v y| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ y : Tor d L, |v y| := by simp [layerMat_col_sum]

private lemma layerMat_sub_ordSwapMat_l1_le (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (ℓ : Fin (nS d L K)) (ν : Tor d L → ℝ) (hν : ∀ x, 0 ≤ ν x) :
    let e := edgeAt d L K hd ℓ
    (∑ x : Tor d L, |((layerMat d L K hd pE T ω ℓ - ordSwapMat d L pE e).mulVec ν) x|) ≤
      2 * (ν e.1 + ν (torTip e)) *
        ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
         (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0)) := by
  intro e
  have he_ne : e.1 ≠ torTip e := torTip_ne hL e
  have hord_eq : ordSwapMat d L pE e =
      (1 - pE) • (1 : Matrix (Tor d L) (Tor d L) ℝ) + pE • swapMat d L e := rfl
  have hswap_sub : ∀ x : Tor d L,
      (((swapMat d L e - (1 : Matrix (Tor d L) (Tor d L) ℝ)).mulVec ν) x) =
      if x = e.1 then ν (torTip e) - ν e.1
      else if x = torTip e then ν e.1 - ν (torTip e) else 0 := fun x => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hsw : ((swapMat d L e).mulVec ν) x =
        if x = e.1 then ν (torTip e) else if x = torTip e then ν e.1 else ν x := by
      simp only [Matrix.mulVec, dotProduct, swapMat]
      by_cases hx1 : x = e.1
      · subst hx1
        rw [Finset.sum_eq_single (torTip e)]
        · simp [Equiv.swap_apply_right]
        · intro y _ hy
          have hne : Equiv.swap e.1 (torTip e) y ≠ e.1 := fun h =>
            hy ((Equiv.swap e.1 (torTip e)).injective (h.trans (Equiv.swap_apply_right _ _).symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hx2 : x = torTip e
        · subst hx2
          rw [Finset.sum_eq_single e.1]
          · simp [he_ne.symm, Equiv.swap_apply_left]
          · intro y _ hy
            have hne : Equiv.swap e.1 (torTip e) y ≠ torTip e := fun h =>
              hy ((Equiv.swap e.1 (torTip e)).injective (h.trans (Equiv.swap_apply_left _ _).symm))
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single x]
          · simp [hx1, hx2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
          · intro y _ hy
            have hne : Equiv.swap e.1 (torTip e) y ≠ x := fun h =>
              hy ((Equiv.swap e.1 (torTip e)).injective (h.trans (Equiv.swap_apply_of_ne_of_ne hx1 hx2).symm))
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Pi.sub_apply, hsw]
    by_cases hx1 : x = e.1
    · subst hx1; simp
    · by_cases hx2 : x = torTip e
      · subst hx2; simp [hx1]
      · simp [hx1, hx2]
  have hsw_l1 : (∑ x : Tor d L, |((swapMat d L e - 1).mulVec ν) x|) ≤ 2 * (ν e.1 + ν (torTip e)) := by
    simp_rw [hswap_sub]
    have hsupp : ∀ x : Tor d L,
        |(if x = e.1 then ν (torTip e) - ν e.1 else if x = torTip e then ν e.1 - ν (torTip e) else 0)| =
        if x ∈ ({e.1, torTip e} : Finset (Tor d L)) then |ν e.1 - ν (torTip e)| else 0 := fun x => by
      by_cases hx1 : x = e.1
      · subst hx1; simp [abs_sub_comm]
      · by_cases hx2 : x = torTip e
        · subst hx2; simp [hx1]
        · simp [hx1, hx2]
    simp_rw [hsupp, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, Finset.card_pair he_ne, nsmul_eq_mul, Nat.cast_ofNat]
    have habs : |ν e.1 - ν (torTip e)| ≤ ν e.1 + ν (torTip e) := by
      have := hν e.1; have := hν (torTip e); rw [abs_le]; constructor <;> linarith
    linarith
  unfold layerMat
  by_cases hexp : isExposedEdge d L K hd T ω ℓ
  · simp only [hexp, ↓reduceIte, true_and]
    cases hbit : ω.1 ℓ
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hdiff : (1 : Matrix (Tor d L) (Tor d L) ℝ) - ordSwapMat d L pE e =
          (-pE) • (swapMat d L e - 1) := by
        rw [hord_eq]; ext x y; simp; ring
      rw [hdiff, Matrix.smul_mulVec]
      have hl : (∑ x : Tor d L, |((-pE) • ((swapMat d L e - 1).mulVec ν)) x|) =
          pE * ∑ x : Tor d L, |((swapMat d L e - 1).mulVec ν) x| := by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_nonneg hp0, ← Finset.mul_sum]
      rw [hl]
      exact (mul_le_mul_of_nonneg_left hsw_l1 hp0).trans_eq (by ring)
    · simp only [↓reduceIte]
      have hdiff : swapMat d L e - ordSwapMat d L pE e =
          (1 - pE) • (swapMat d L e - 1) := by
        rw [hord_eq]; ext x y; simp; ring
      rw [hdiff, Matrix.smul_mulVec]
      have hl : (∑ x : Tor d L, |((1 - pE) • ((swapMat d L e - 1).mulVec ν)) x|) =
          (1 - pE) * ∑ x : Tor d L, |((swapMat d L e - 1).mulVec ν) x| := by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1), ← Finset.mul_sum]
      rw [hl]
      have hnn : 0 ≤ ν e.1 + ν (torTip e) := add_nonneg (hν _) (hν _)
      calc (1 - pE) * ∑ x : Tor d L, |((swapMat d L e - 1).mulVec ν) x|
          ≤ (1 - pE) * (2 * (ν e.1 + ν (torTip e))) := mul_le_mul_of_nonneg_left hsw_l1 (by linarith)
        _ ≤ (pE + 1) * (2 * (ν e.1 + ν (torTip e))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (ν e.1 + ν (torTip e)) * (pE + 1) := by ring
  · simp only [hexp, ↓reduceIte, false_and, add_zero, mul_zero]
    rw [← hord_eq, sub_self, Matrix.zero_mulVec]
    simp

private lemma matRange_sub_ordWalkMat_l1_le (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) (v : Tor d L → ℝ) (hv : ∀ x, 0 ≤ v x) :
    (∑ x : Tor d L, |((matRange d L K hd pE T ω a b - ordWalkMat d L hd pE a b).mulVec v) x|) ≤
      ∑ t ∈ Finset.Ico a b,
        if ht : t < nS d L K then
          let ℓ : Fin (nS d L K) := ⟨t, ht⟩
          let e := edgeAt d L K hd ℓ
          let ν := (ordWalkMat d L hd pE a t).mulVec v
          2 * (ν e.1 + ν (torTip e)) *
            ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
             (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0))
        else 0 := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp [matRange_self, ordWalkMat_self]
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; simp [matRange_self, ordWalkMat_self]
    · have hab' : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      let ℓb : Fin (nS d L K) := ⟨b, hblt⟩
      have hedge_eq : ordEdgeAt d L hd b = edgeAt d L K hd ℓb := rfl
      rw [matRange_succ d L K hd pE T ω hab' hblt, ordWalkMat_succ d L hd pE hab',
        hedge_eq, mat_mul_sub_mulVec]
      have htri : (∑ x : Tor d L,
            |((layerMat d L K hd pE T ω ℓb).mulVec ((matRange d L K hd pE T ω a b - ordWalkMat d L hd pE a b).mulVec v) +
              (layerMat d L K hd pE T ω ℓb - ordSwapMat d L pE (edgeAt d L K hd ℓb)).mulVec ((ordWalkMat d L hd pE a b).mulVec v)) x|) ≤
          (∑ x : Tor d L, |((layerMat d L K hd pE T ω ℓb).mulVec ((matRange d L K hd pE T ω a b - ordWalkMat d L hd pE a b).mulVec v)) x|) +
          (∑ x : Tor d L, |((layerMat d L K hd pE T ω ℓb - ordSwapMat d L pE (edgeAt d L K hd ℓb)).mulVec ((ordWalkMat d L hd pE a b).mulVec v)) x|) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun x _ => abs_add_le _ _
      have h1 := (layerMat_l1_contraction d L K hd hp0 hp1 T ω ℓb _).trans (ih hab' (le_of_lt hblt))
      have hν_nn : ∀ x : Tor d L, 0 ≤ ((ordWalkMat d L hd pE a b).mulVec v) x := fun x =>
        Finset.sum_nonneg fun y _ => mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 hab' x y) (hv y)
      have h2 := layerMat_sub_ordSwapMat_l1_le d L K hd hL hp0 hp1 T ω ℓb _ hν_nn
      have hico : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      simp only [hblt, ↓reduceDIte]
      linarith

private lemma matRange_transpose_sub_ordWalkMat_l1_le (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (T : Finset (Tor d L)) (ω : Cfg d L K)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) (v : Tor d L → ℝ) (hv : ∀ x, 0 ≤ v x) :
    (∑ x : Tor d L, |(((matRange d L K hd pE T ω a b).transpose - (ordWalkMat d L hd pE a b).transpose).mulVec v) x|) ≤
      ∑ t ∈ Finset.Ico a b,
        if ht : t < nS d L K then
          let ℓ : Fin (nS d L K) := ⟨t, ht⟩
          let e := edgeAt d L K hd ℓ
          let ν := ((ordWalkMat d L hd pE (t + 1) b).transpose).mulVec v
          2 * (ν e.1 + ν (torTip e)) *
            ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
             (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0))
        else 0 := by
  suffices hgen : ∀ m : ℕ, ∀ a : ℕ, a + m ≤ nS d L K →
      (∑ x : Tor d L, |(((matRange d L K hd pE T ω a (a + m)).transpose -
          (ordWalkMat d L hd pE a (a + m)).transpose).mulVec v) x|) ≤
        ∑ t ∈ Finset.Ico a (a + m),
          if ht : t < nS d L K then
            let ℓ : Fin (nS d L K) := ⟨t, ht⟩
            let e := edgeAt d L K hd ℓ
            let ν := ((ordWalkMat d L hd pE (t + 1) (a + m)).transpose).mulVec v
            2 * (ν e.1 + ν (torTip e)) *
              ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
               (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0))
          else 0 by
    have h := hgen (b - a) a (by omega)
    rwa [show a + (b - a) = b by omega] at h
  intro m
  induction m with
  | zero => intro a _; simp [matRange_self, ordWalkMat_self]
  | succ m ih =>
    intro a ham
    have halt : a < nS d L K := by omega
    let ℓa : Fin (nS d L K) := ⟨a, halt⟩
    have hedge_eq : ordEdgeAt d L hd a = edgeAt d L K hd ℓa := rfl
    have hmat_split : (matRange d L K hd pE T ω a (a + (m + 1))).transpose =
        layerMat d L K hd pE T ω ℓa * (matRange d L K hd pE T ω (a + 1) (a + (m + 1))).transpose := by
      have hm1 := (matRange_mul d L K hd pE T ω (Nat.le_succ a) (by omega : a + 1 ≤ a + (m + 1)) ham).symm
      rw [hm1, Matrix.transpose_mul, matRange_succ d L K hd pE T ω le_rfl halt,
        matRange_self, Matrix.mul_one, layerMat_symm]
    have hord_split : (ordWalkMat d L hd pE a (a + (m + 1))).transpose =
        ordSwapMat d L pE (edgeAt d L K hd ℓa) * (ordWalkMat d L hd pE (a + 1) (a + (m + 1))).transpose := by
      have hm1 := (ordWalkMat_add d L hd pE (Nat.le_succ a) (by omega : a + 1 ≤ a + (m + 1))).symm
      rw [hm1, Matrix.transpose_mul, ordWalkMat_succ d L hd pE le_rfl,
        ordWalkMat_self, Matrix.mul_one, hedge_eq, ordSwapMat_symm]
    rw [hmat_split, hord_split, mat_mul_sub_mulVec]
    have htri : (∑ x : Tor d L,
          |((layerMat d L K hd pE T ω ℓa).mulVec (((matRange d L K hd pE T ω (a + 1) (a + (m + 1))).transpose -
              (ordWalkMat d L hd pE (a + 1) (a + (m + 1))).transpose).mulVec v) +
            (layerMat d L K hd pE T ω ℓa - ordSwapMat d L pE (edgeAt d L K hd ℓa)).mulVec
              (((ordWalkMat d L hd pE (a + 1) (a + (m + 1))).transpose).mulVec v)) x|) ≤
        (∑ x : Tor d L, |((layerMat d L K hd pE T ω ℓa).mulVec (((matRange d L K hd pE T ω (a + 1) (a + (m + 1))).transpose -
            (ordWalkMat d L hd pE (a + 1) (a + (m + 1))).transpose).mulVec v)) x|) +
        (∑ x : Tor d L, |((layerMat d L K hd pE T ω ℓa - ordSwapMat d L pE (edgeAt d L K hd ℓa)).mulVec
            (((ordWalkMat d L hd pE (a + 1) (a + (m + 1))).transpose).mulVec v)) x|) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => abs_add_le _ _
    let w : Tor d L → ℝ :=
      ((matRange d L K hd pE T ω (a + 1) (a + (m + 1))).transpose -
        (ordWalkMat d L hd pE (a + 1) (a + (m + 1))).transpose).mulVec v
    have hih_a1 : (∑ x : Tor d L, |w x|) ≤
        ∑ t ∈ Finset.Ico (a + 1) (a + (m + 1)),
          if ht : t < nS d L K then
            let ℓ : Fin (nS d L K) := ⟨t, ht⟩
            let e := edgeAt d L K hd ℓ
            let ν := ((ordWalkMat d L hd pE (t + 1) (a + (m + 1))).transpose).mulVec v
            2 * (ν e.1 + ν (torTip e)) *
              ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
               (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0))
          else 0 := by
      have h := ih (a + 1) (by omega)
      rw [show a + 1 + m = a + (m + 1) by omega] at h
      exact h
    have h1 := (layerMat_l1_contraction d L K hd hp0 hp1 T ω ℓa w).trans hih_a1
    have hν_nn : ∀ x : Tor d L, 0 ≤ (((ordWalkMat d L hd pE (a + 1) (a + (m + 1))).transpose).mulVec v) x := fun x =>
      Finset.sum_nonneg fun y _ => mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 (by omega) y x) (hv y)
    have h2 := layerMat_sub_ordSwapMat_l1_le d L K hd hL hp0 hp1 T ω ℓa _ hν_nn
    have hico : Finset.Ico a (a + (m + 1)) = insert a (Finset.Ico (a + 1) (a + (m + 1))) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    simp only [halt, ↓reduceDIte]
    linarith

private lemma cycleMat_l1_contraction (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω : Cfg d L K) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    (v : Tor d L → ℝ) :
    (∑ x : Tor d L, |((matRange d L K hd pE T ω a b).mulVec v) x|) ≤ ∑ x : Tor d L, |v x| := by
  calc (∑ x : Tor d L, |((matRange d L K hd pE T ω a b).mulVec v) x|)
      ≤ ∑ x : Tor d L, ∑ y : Tor d L, matRange d L K hd pE T ω a b x y * |v y| := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (matRange_nonneg d L K hd hp0 hp1 T ω hab hb x y)]
    _ = ∑ y : Tor d L, (∑ x : Tor d L, matRange d L K hd pE T ω a b x y) * |v y| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ y : Tor d L, |v y| := by simp [matRange_col_sum d L K hd pE T ω hab hb]

private lemma cycleMat_transpose_l1_contraction (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω : Cfg d L K) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    (v : Tor d L → ℝ) :
    (∑ x : Tor d L, |(((matRange d L K hd pE T ω a b).transpose).mulVec v) x|) ≤ ∑ x : Tor d L, |v x| := by
  calc (∑ x : Tor d L, |(((matRange d L K hd pE T ω a b).transpose).mulVec v) x|)
      ≤ ∑ x : Tor d L, ∑ y : Tor d L, matRange d L K hd pE T ω a b y x * |v y| := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (matRange_nonneg d L K hd hp0 hp1 T ω hab hb y x)]
    _ = ∑ y : Tor d L, (∑ x : Tor d L, matRange d L K hd pE T ω a b y x) * |v y| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ y : Tor d L, |v y| := by simp [matRange_row_sum d L K hd pE T ω hab hb]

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
        _ ≤ 2 * pE + 2 * ((c - b : ℕ) : ℝ) * pE := by exact add_le_add hstep (ih hbc')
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
      _ ≤ 2 * pE + 2 * (m : ℝ) * pE := by exact add_le_add hstep (hih hbc)
      _ = 2 * ((m + 1 : ℕ) : ℝ) * pE := by push_cast; ring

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

lemma slice_endpoints_pert_le (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (a_base s : ℕ) (h_le : a_base ≤ s * nE d L) (z : Tor d L) :
    (∑ r : Fin (nE d L),
      (ordWalkMat d L hd pE a_base (s * nE d L + r.val) (torEdgeEquiv d L r).1 z +
       ordWalkMat d L hd pE a_base (s * nE d L + r.val) (torTip (torEdgeEquiv d L r)) z)) ≤
    2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE := by
  have hbase : (∑ r : Fin (nE d L),
        (ordWalkMat d L hd pE a_base (s * nE d L) (torEdgeEquiv d L r).1 z +
         ordWalkMat d L hd pE a_base (s * nE d L) (torTip (torEdgeEquiv d L r)) z)) = 2 * (d : ℝ) := by
    rw [(torEdgeEquiv d L).sum_comp (fun e =>
      ordWalkMat d L hd pE a_base (s * nE d L) e.1 z +
      ordWalkMat d L hd pE a_base (s * nE d L) (torTip e) z),
      sum_edges_endpoints d L (fun x => ordWalkMat d L hd pE a_base (s * nE d L) x z),
      ordWalkMat_col_sum d L hd pE h_le z, mul_one]
  rw [← hbase]
  have hdiff : ∀ r : Fin (nE d L),
      (ordWalkMat d L hd pE a_base (s * nE d L + r.val) (torEdgeEquiv d L r).1 z +
       ordWalkMat d L hd pE a_base (s * nE d L + r.val) (torTip (torEdgeEquiv d L r)) z) -
      (ordWalkMat d L hd pE a_base (s * nE d L) (torEdgeEquiv d L r).1 z +
       ordWalkMat d L hd pE a_base (s * nE d L) (torTip (torEdgeEquiv d L r)) z) ≤
      4 * (nE d L : ℝ) * pE := fun r => by
    have hl1 := ordWalkMat_step_l1_le d L hd hp0 hp1 h_le (Nat.le_add_right _ r.val) z
    have hsub : s * nE d L + r.val - s * nE d L = r.val := Nat.add_sub_cancel_left _ _
    rw [hsub] at hl1
    have hr_le : (r.val : ℝ) ≤ (nE d L : ℝ) := by exact_mod_cast le_of_lt r.isLt
    let diffF : Tor d L → ℝ := fun x =>
      |ordWalkMat d L hd pE a_base (s * nE d L + r.val) x z - ordWalkMat d L hd pE a_base (s * nE d L) x z|
    have h1 : ordWalkMat d L hd pE a_base (s * nE d L + r.val) (torEdgeEquiv d L r).1 z -
        ordWalkMat d L hd pE a_base (s * nE d L) (torEdgeEquiv d L r).1 z ≤ 2 * (r.val : ℝ) * pE :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := diffF) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (torEdgeEquiv d L r).1)).trans hl1)
    have h2 : ordWalkMat d L hd pE a_base (s * nE d L + r.val) (torTip (torEdgeEquiv d L r)) z -
        ordWalkMat d L hd pE a_base (s * nE d L) (torTip (torEdgeEquiv d L r)) z ≤ 2 * (r.val : ℝ) * pE :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := diffF) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (torTip (torEdgeEquiv d L r)))).trans hl1)
    have hrp : 2 * (r.val : ℝ) * pE ≤ 2 * (nE d L : ℝ) * pE := by nlinarith
    linarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hdiff r
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

lemma slice_back_endpoints_pert_le (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (c_top s : ℕ) (h_le : (s + 1) * nE d L ≤ c_top) (z : Tor d L) :
    (∑ r : Fin (nE d L),
      (ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top z (torEdgeEquiv d L r).1 +
       ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top z (torTip (torEdgeEquiv d L r)))) ≤
    2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE := by
  have hbase : (∑ r : Fin (nE d L),
        (ordWalkMat d L hd pE ((s + 1) * nE d L) c_top z (torEdgeEquiv d L r).1 +
         ordWalkMat d L hd pE ((s + 1) * nE d L) c_top z (torTip (torEdgeEquiv d L r)))) = 2 * (d : ℝ) := by
    rw [(torEdgeEquiv d L).sum_comp (fun e =>
      ordWalkMat d L hd pE ((s + 1) * nE d L) c_top z e.1 +
      ordWalkMat d L hd pE ((s + 1) * nE d L) c_top z (torTip e)),
      sum_edges_endpoints d L (fun x => ordWalkMat d L hd pE ((s + 1) * nE d L) c_top z x),
      ordWalkMat_row_sum d L hd pE h_le z, mul_one]
  rw [← hbase]
  have hdiff : ∀ r : Fin (nE d L),
      (ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top z (torEdgeEquiv d L r).1 +
       ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top z (torTip (torEdgeEquiv d L r))) -
      (ordWalkMat d L hd pE ((s + 1) * nE d L) c_top z (torEdgeEquiv d L r).1 +
       ordWalkMat d L hd pE ((s + 1) * nE d L) c_top z (torTip (torEdgeEquiv d L r))) ≤
      4 * (nE d L : ℝ) * pE := fun r => by
    have hle1 : s * nE d L + r.val + 1 ≤ (s + 1) * nE d L := by
      rw [Nat.add_mul, one_mul]; have := r.isLt; omega
    have hl1 := ordWalkMat_back_step_l1_le d L hd hp0 hp1 hle1 h_le z
    have hsub : (s + 1) * nE d L - (s * nE d L + r.val + 1) ≤ nE d L := by
      rw [Nat.add_mul, one_mul]; omega
    have hr_le : (((s + 1) * nE d L - (s * nE d L + r.val + 1) : ℕ) : ℝ) ≤ (nE d L : ℝ) := by
      exact_mod_cast hsub
    let diffF : Tor d L → ℝ := fun x =>
      |ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top z x -
        ordWalkMat d L hd pE ((s + 1) * nE d L) c_top z x|
    have h1 : ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top z (torEdgeEquiv d L r).1 -
        ordWalkMat d L hd pE ((s + 1) * nE d L) c_top z (torEdgeEquiv d L r).1 ≤
        2 * (((s + 1) * nE d L - (s * nE d L + r.val + 1) : ℕ) : ℝ) * pE :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := diffF) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (torEdgeEquiv d L r).1)).trans hl1)
    have h2 : ordWalkMat d L hd pE (s * nE d L + r.val + 1) c_top z (torTip (torEdgeEquiv d L r)) -
        ordWalkMat d L hd pE ((s + 1) * nE d L) c_top z (torTip (torEdgeEquiv d L r)) ≤
        2 * (((s + 1) * nE d L - (s * nE d L + r.val + 1) : ℕ) : ℝ) * pE :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := diffF) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (torTip (torEdgeEquiv d L r)))).trans hl1)
    have hrp : 2 * (((s + 1) * nE d L - (s * nE d L + r.val + 1) : ℕ) : ℝ) * pE ≤
        2 * (nE d L : ℝ) * pE := by nlinarith
    linarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hdiff r
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

private lemma expected_matRange_slices_l1_le (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    {pE q R : ℝ} (hp0 : 0 ≤ pE) (hp12 : pE ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (Tor d L))
    (hR1 : ∀ x : Tor d L, returnRate d L K hd pE q {x} ≤ R)
    (hR2 : ∀ e : TorEdge d L, returnRate d L K hd pE q {e.1, torTip e} ≤ R)
    (x₀ : Tor d L) (c_prev s_end : ℕ) (hs_le : s_end ≤ K) :
    let v0 := (ordWalkMat d L hd pE 0 (c_prev * nS d L K)).mulVec (deltaT d L x₀)
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      ∑ x : Tor d L, |((matRange d L K hd pE T ω 0 (s_end * nE d L) -
        ordWalkMat d L hd pE 0 (s_end * nE d L)).mulVec v0) x|) ≤
      4 * ((s_end : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
        (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
  intro v0
  have hp1 : pE ≤ 1 := by linarith
  have hnE : 0 < nE d L := nE_pos d L hd
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  have hv0_nn : ∀ x : Tor d L, 0 ≤ v0 x := fun x =>
    Finset.sum_nonneg fun y _ => mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 (Nat.zero_le _) x y)
      (by unfold deltaT; split_ifs <;> norm_num)
  have hsb : s_end * nE d L ≤ nS d L K := Nat.mul_le_mul_right _ hs_le
  have hstep_exp : ∀ ℓ : Fin (nS d L K),
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
         (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0))) ≤
      2 * pE * ((nE d L : ℝ) * pE + 3 * R) := fun ℓ => by
    have hsplit : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
           (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0))) =
        pE * (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ then cfgMass d L K pE q ω else 0) +
        (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then cfgMass d L K pE q ω else 0) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hsplit]
    have h1 := prob_isExposedEdge_le d L K hd hL hK hp0 hp1 hq0 hq1 T ℓ
    have h2 := prob_isExposedEdge_and_true_le d L K hd hL hK hp0 hp12 hq0 hq1 T ℓ
    have h1' : (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ then cfgMass d L K pE q ω else 0) ≤
        (nE d L : ℝ) * pE + 2 * R := by
      linarith [hR1 (edgeAt d L K hd ℓ).1, hR1 (torTip (edgeAt d L K hd ℓ))]
    have h2' : (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then cfgMass d L K pE q ω else 0) ≤
        (nE d L : ℝ) * pE ^ 2 + 4 * pE * R := by
      have := mul_le_mul_of_nonneg_left (hR2 (edgeAt d L K hd ℓ)) (by positivity : (0 : ℝ) ≤ 4 * pE)
      linarith
    have hm1 := mul_le_mul_of_nonneg_left h1' hp0
    linarith
  have hbound1 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ∑ x : Tor d L, |((matRange d L K hd pE T ω 0 (s_end * nE d L) -
          ordWalkMat d L hd pE 0 (s_end * nE d L)).mulVec v0) x|) ≤
      ∑ t ∈ Finset.Ico 0 (s_end * nE d L),
        if ht : t < nS d L K then
          let ℓ : Fin (nS d L K) := ⟨t, ht⟩
          let e := edgeAt d L K hd ℓ
          let ν := (ordWalkMat d L hd pE 0 t).mulVec v0
          2 * (ν e.1 + ν (torTip e)) * (2 * pE * ((nE d L : ℝ) * pE + 3 * R))
        else 0 := by
    calc _ ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ∑ t ∈ Finset.Ico 0 (s_end * nE d L),
              if ht : t < nS d L K then
                let ℓ : Fin (nS d L K) := ⟨t, ht⟩
                let e := edgeAt d L K hd ℓ
                let ν := (ordWalkMat d L hd pE 0 t).mulVec v0
                2 * (ν e.1 + ν (torTip e)) *
                  ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
                   (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0))
              else 0 :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (matRange_sub_ordWalkMat_l1_le d L K hd hL hp0 hp1 T ω (Nat.zero_le _) hsb v0 hv0_nn) (hcfg_nn ω)
      _ = ∑ t ∈ Finset.Ico 0 (s_end * nE d L), ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            (if ht : t < nS d L K then
              let ℓ : Fin (nS d L K) := ⟨t, ht⟩
              let e := edgeAt d L K hd ℓ
              let ν := (ordWalkMat d L hd pE 0 t).mulVec v0
              2 * (ν e.1 + ν (torTip e)) *
                ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
                 (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0))
            else 0) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases ht : t < nS d L K
          · simp only [ht, ↓reduceDIte]
            let ℓ : Fin (nS d L K) := ⟨t, ht⟩
            let e := edgeAt d L K hd ℓ
            let ν := (ordWalkMat d L hd pE 0 t).mulVec v0
            have hν_nn : 0 ≤ 2 * (ν e.1 + ν (torTip e)) := by
              have h1 : 0 ≤ ν e.1 := Finset.sum_nonneg fun y _ =>
                mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 (Nat.zero_le _) _ y) (hv0_nn y)
              have h2 : 0 ≤ ν (torTip e) := Finset.sum_nonneg fun y _ =>
                mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 (Nat.zero_le _) _ y) (hv0_nn y)
              linarith
            have hrew : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                  (2 * (ν e.1 + ν (torTip e)) *
                    ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
                     (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0)))) =
                2 * (ν e.1 + ν (torTip e)) *
                  ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                    ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
                     (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_left (hstep_exp ℓ) hν_nn
          · simp [ht]
  have hν_eq : ∀ t : ℕ, (ordWalkMat d L hd pE 0 t).mulVec v0 =
      fun x => ordWalkMat d L hd pE 0 (c_prev * nS d L K + t) x x₀ := fun t => by
    have hshift : ordWalkMat d L hd pE 0 t =
        ordWalkMat d L hd pE (c_prev * nS d L K) (c_prev * nS d L K + t) := by
      have hgen : ∀ m : ℕ, ordWalkMat d L hd pE 0 m =
          ordWalkMat d L hd pE (c_prev * nS d L K) (c_prev * nS d L K + m) := by
        intro m
        induction m with
        | zero => simp [ordWalkMat_self]
        | succ m ih =>
          rw [ordWalkMat_succ d L hd pE (Nat.zero_le m),
            show c_prev * nS d L K + (m + 1) = (c_prev * nS d L K + m) + 1 by omega,
            ordWalkMat_succ d L hd pE (Nat.le_add_right _ _), ih]
          congr 2; unfold ordEdgeAt; congr 1; apply Fin.ext; dsimp only
          unfold nS; rw [← Nat.mul_assoc, mul_comm (c_prev * K), Nat.mul_add_mod]
      exact hgen t
    rw [hshift]
    dsimp only [v0]
    rw [Matrix.mulVec_mulVec, ordWalkMat_add d L hd pE (Nat.zero_le _) (Nat.le_add_right _ _)]
    funext x; simp [Matrix.mulVec, dotProduct, deltaT]
  have hR_nn : 0 ≤ R := (returnRate_nonneg d L K hd hp0 hp1 hq0 hq1 {0}).trans (hR1 0)
  have hsum_t : (∑ t ∈ Finset.Ico 0 (s_end * nE d L),
        if ht : t < nS d L K then
          let ℓ : Fin (nS d L K) := ⟨t, ht⟩
          let e := edgeAt d L K hd ℓ
          let ν := (ordWalkMat d L hd pE 0 t).mulVec v0
          2 * (ν e.1 + ν (torTip e)) * (2 * pE * ((nE d L : ℝ) * pE + 3 * R))
        else 0) ≤
      4 * ((s_end : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
        (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
    have hbij : (∑ t ∈ Finset.Ico 0 (s_end * nE d L),
          if ht : t < nS d L K then
            let ℓ : Fin (nS d L K) := ⟨t, ht⟩
            let e := edgeAt d L K hd ℓ
            let ν := (ordWalkMat d L hd pE 0 t).mulVec v0
            2 * (ν e.1 + ν (torTip e)) * (2 * pE * ((nE d L : ℝ) * pE + 3 * R))
          else 0) =
        ∑ s ∈ Finset.range s_end, ∑ r : Fin (nE d L),
          (4 * pE * ((nE d L : ℝ) * pE + 3 * R)) *
            (ordWalkMat d L hd pE 0 ((c_prev * K + s) * nE d L + r.val) (torEdgeEquiv d L r).1 x₀ +
             ordWalkMat d L hd pE 0 ((c_prev * K + s) * nE d L + r.val) (torTip (torEdgeEquiv d L r)) x₀) := by
      have hprod : (∑ t ∈ Finset.Ico 0 (s_end * nE d L),
            if ht : t < nS d L K then
              let ℓ : Fin (nS d L K) := ⟨t, ht⟩
              let e := edgeAt d L K hd ℓ
              let ν := (ordWalkMat d L hd pE 0 t).mulVec v0
              2 * (ν e.1 + ν (torTip e)) * (2 * pE * ((nE d L : ℝ) * pE + 3 * R))
            else 0) =
          ∑ p ∈ Finset.range s_end ×ˢ (Finset.univ : Finset (Fin (nE d L))),
            (4 * pE * ((nE d L : ℝ) * pE + 3 * R)) *
              (ordWalkMat d L hd pE 0 ((c_prev * K + p.1) * nE d L + p.2.val) (torEdgeEquiv d L p.2).1 x₀ +
               ordWalkMat d L hd pE 0 ((c_prev * K + p.1) * nE d L + p.2.val) (torTip (torEdgeEquiv d L p.2)) x₀) := by
        refine Finset.sum_bij (fun t _ => (t / nE d L, ⟨t % nE d L, Nat.mod_lt t hnE⟩)) ?_ ?_ ?_ ?_
        · intro t ht
          have ht2 := (Finset.mem_Ico.mp ht).2
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht2)),
            Finset.mem_univ _⟩
        · intro t₁ _ t₂ _ hEq
          have h1 : t₁ / nE d L = t₂ / nE d L := congr_arg Prod.fst hEq
          have h2 : t₁ % nE d L = t₂ % nE d L := congr_arg (fun p => p.2.val) hEq
          have hd1 := Nat.div_add_mod t₁ (nE d L)
          have hd2 := Nat.div_add_mod t₂ (nE d L)
          rw [← hd1, ← hd2, h1, h2]
        · intro p hp
          have hp1 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
          refine ⟨p.1 * nE d L + p.2.val, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by
            have := p.2.isLt; nlinarith⟩, Prod.ext ?_ (Fin.ext ?_)⟩
          · dsimp only; rw [mul_comm p.1, Nat.mul_add_div hnE, Nat.div_eq_of_lt p.2.isLt, add_zero]
          · dsimp only; rw [mul_comm p.1, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
        · intro t ht
          have hlt : t < nS d L K := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hsb
          simp only [hlt, ↓reduceDIte, hν_eq]
          have hteq : c_prev * nS d L K + t = (c_prev * K + t / nE d L) * nE d L + t % nE d L := by
            unfold nS; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, mul_comm (t / nE d L), Nat.div_add_mod]
          have hedge : edgeAt d L K hd ⟨t, hlt⟩ = torEdgeEquiv d L ⟨t % nE d L, Nat.mod_lt t hnE⟩ := rfl
          rw [hteq, hedge]; ring
      rw [hprod, Finset.sum_product]
    rw [hbij]
    calc _ = ∑ s ∈ Finset.range s_end, (4 * pE * ((nE d L : ℝ) * pE + 3 * R)) *
              ∑ r : Fin (nE d L),
                (ordWalkMat d L hd pE 0 ((c_prev * K + s) * nE d L + r.val) (torEdgeEquiv d L r).1 x₀ +
                 ordWalkMat d L hd pE 0 ((c_prev * K + s) * nE d L + r.val) (torTip (torEdgeEquiv d L r)) x₀) :=
            Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ _s ∈ Finset.range s_end, (4 * pE * ((nE d L : ℝ) * pE + 3 * R)) *
              (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (slice_endpoints_pert_le d L hd hp0 hp1 0 (c_prev * K + s) (Nat.zero_le _) x₀) (by positivity)
      _ = 4 * ((s_end : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
            (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  exact hbound1.trans hsum_t

/-- Backward slice-range L¹ coupling from `s_start * nE` to `nS` starting from `v0 = (ordWalkMat 0 (c_after * nS))ᵀ δ_{y₀}`. -/
private lemma expected_matRange_bwd_slices_l1_le (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    {pE q R : ℝ} (hp0 : 0 ≤ pE) (hp12 : pE ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (Tor d L))
    (hR1 : ∀ x : Tor d L, returnRate d L K hd pE q {x} ≤ R)
    (hR2 : ∀ e : TorEdge d L, returnRate d L K hd pE q {e.1, torTip e} ≤ R)
    (y₀ : Tor d L) (c_after s_start : ℕ) (hs_le : s_start ≤ K) :
    let a_s := s_start * nE d L
    let v0 := ((ordWalkMat d L hd pE 0 (c_after * nS d L K)).transpose).mulVec (deltaT d L y₀)
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      ∑ x : Tor d L, |(((matRange d L K hd pE T ω a_s (nS d L K)).transpose -
        (ordWalkMat d L hd pE a_s (nS d L K)).transpose).mulVec v0) x|) ≤
      4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
        (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
  intro a_s v0
  have hp1 : pE ≤ 1 := by linarith
  have hnE : 0 < nE d L := nE_pos d L hd
  have ha_le : a_s ≤ nS d L K := Nat.mul_le_mul_right _ hs_le
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  have hv0_nn : ∀ x : Tor d L, 0 ≤ v0 x := fun x =>
    Finset.sum_nonneg fun y _ => mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 (Nat.zero_le _) y x)
      (by unfold deltaT; split_ifs <;> norm_num)
  have hR_nn : 0 ≤ R := (returnRate_nonneg d L K hd hp0 hp1 hq0 hq1 {0}).trans (hR1 0)
  have hstep_exp : ∀ ℓ : Fin (nS d L K),
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
         (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0))) ≤
      2 * pE * ((nE d L : ℝ) * pE + 3 * R) := fun ℓ => by
    have hsplit : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
           (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0))) =
        pE * (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ then cfgMass d L K pE q ω else 0) +
        (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then cfgMass d L K pE q ω else 0) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hsplit]
    have h1 := prob_isExposedEdge_le d L K hd hL hK hp0 hp1 hq0 hq1 T ℓ
    have h2 := prob_isExposedEdge_and_true_le d L K hd hL hK hp0 hp12 hq0 hq1 T ℓ
    have h1' : (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ then cfgMass d L K pE q ω else 0) ≤
        (nE d L : ℝ) * pE + 2 * R := by
      linarith [hR1 (edgeAt d L K hd ℓ).1, hR1 (torTip (edgeAt d L K hd ℓ))]
    have h2' : (∑ ω : Cfg d L K, if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then cfgMass d L K pE q ω else 0) ≤
        (nE d L : ℝ) * pE ^ 2 + 4 * pE * R := by
      have := mul_le_mul_of_nonneg_left (hR2 (edgeAt d L K hd ℓ)) (by positivity : (0 : ℝ) ≤ 4 * pE)
      linarith
    have hm1 := mul_le_mul_of_nonneg_left h1' hp0
    linarith
  have hbound1 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ∑ x : Tor d L, |(((matRange d L K hd pE T ω a_s (nS d L K)).transpose -
          (ordWalkMat d L hd pE a_s (nS d L K)).transpose).mulVec v0) x|) ≤
      ∑ t ∈ Finset.Ico a_s (nS d L K),
        if ht : t < nS d L K then
          let ℓ : Fin (nS d L K) := ⟨t, ht⟩
          let e := edgeAt d L K hd ℓ
          let ν := ((ordWalkMat d L hd pE (t + 1) (nS d L K)).transpose).mulVec v0
          2 * (ν e.1 + ν (torTip e)) * (2 * pE * ((nE d L : ℝ) * pE + 3 * R))
        else 0 := by
    calc _ ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            ∑ t ∈ Finset.Ico a_s (nS d L K),
              if ht : t < nS d L K then
                let ℓ : Fin (nS d L K) := ⟨t, ht⟩
                let e := edgeAt d L K hd ℓ
                let ν := ((ordWalkMat d L hd pE (t + 1) (nS d L K)).transpose).mulVec v0
                2 * (ν e.1 + ν (torTip e)) *
                  ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
                   (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0))
              else 0 :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (matRange_transpose_sub_ordWalkMat_l1_le d L K hd hL hp0 hp1 T ω ha_le le_rfl v0 hv0_nn) (hcfg_nn ω)
      _ = ∑ t ∈ Finset.Ico a_s (nS d L K), ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            (if ht : t < nS d L K then
              let ℓ : Fin (nS d L K) := ⟨t, ht⟩
              let e := edgeAt d L K hd ℓ
              let ν := ((ordWalkMat d L hd pE (t + 1) (nS d L K)).transpose).mulVec v0
              2 * (ν e.1 + ν (torTip e)) *
                ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
                 (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0))
            else 0) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases ht : t < nS d L K
          · simp only [ht, ↓reduceDIte]
            let ℓ : Fin (nS d L K) := ⟨t, ht⟩
            let e := edgeAt d L K hd ℓ
            let ν := ((ordWalkMat d L hd pE (t + 1) (nS d L K)).transpose).mulVec v0
            have hν_nn : 0 ≤ 2 * (ν e.1 + ν (torTip e)) := by
              have h1 : 0 ≤ ν e.1 := Finset.sum_nonneg fun y _ =>
                mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 (by omega) y _) (hv0_nn y)
              have h2 : 0 ≤ ν (torTip e) := Finset.sum_nonneg fun y _ =>
                mul_nonneg (ordWalkMat_nonneg d L hd hp0 hp1 (by omega) y _) (hv0_nn y)
              linarith
            have hrew : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                  (2 * (ν e.1 + ν (torTip e)) *
                    ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
                     (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0)))) =
                2 * (ν e.1 + ν (torTip e)) *
                  ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                    ((if isExposedEdge d L K hd T ω ℓ then pE else 0) +
                     (if isExposedEdge d L K hd T ω ℓ ∧ ω.1 ℓ = true then (1 : ℝ) else 0)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_left (hstep_exp ℓ) hν_nn
          · simp [ht]
  have hν_eq : ∀ t : ℕ, t < nS d L K →
      ((ordWalkMat d L hd pE (t + 1) (nS d L K)).transpose).mulVec v0 =
      fun x => ordWalkMat d L hd pE (t + 1) ((c_after + 1) * nS d L K) y₀ x := fun t ht => by
    have hshift : ordWalkMat d L hd pE 0 (c_after * nS d L K) =
        ordWalkMat d L hd pE (nS d L K) ((c_after + 1) * nS d L K) := by
      have hgen : ∀ m : ℕ, ordWalkMat d L hd pE 0 m =
          ordWalkMat d L hd pE (nS d L K) (nS d L K + m) := by
        intro m
        induction m with
        | zero => simp [ordWalkMat_self]
        | succ m ih =>
          rw [ordWalkMat_succ d L hd pE (Nat.zero_le m),
            show nS d L K + (m + 1) = (nS d L K + m) + 1 by omega,
            ordWalkMat_succ d L hd pE (Nat.le_add_right _ _), ih]
          congr 2; unfold ordEdgeAt; congr 1; apply Fin.ext; dsimp only
          unfold nS; rw [mul_comm K, Nat.mul_add_mod]
      rw [show (c_after + 1) * nS d L K = nS d L K + c_after * nS d L K by ring]
      exact hgen (c_after * nS d L K)
    dsimp only [v0]
    rw [hshift, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      ordWalkMat_add d L hd pE (by omega : t + 1 ≤ nS d L K) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))]
    funext x; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, deltaT]
  have hbij : (∑ t ∈ Finset.Ico a_s (nS d L K),
        if ht : t < nS d L K then
          let ℓ : Fin (nS d L K) := ⟨t, ht⟩
          let e := edgeAt d L K hd ℓ
          let ν := ((ordWalkMat d L hd pE (t + 1) (nS d L K)).transpose).mulVec v0
          2 * (ν e.1 + ν (torTip e)) * (2 * pE * ((nE d L : ℝ) * pE + 3 * R))
        else 0) =
      ∑ s ∈ Finset.Ico s_start K, ∑ r : Fin (nE d L),
        (4 * pE * ((nE d L : ℝ) * pE + 3 * R)) *
          (ordWalkMat d L hd pE (s * nE d L + r.val + 1) ((c_after + 1) * nS d L K) y₀ (torEdgeEquiv d L r).1 +
           ordWalkMat d L hd pE (s * nE d L + r.val + 1) ((c_after + 1) * nS d L K) y₀ (torTip (torEdgeEquiv d L r))) := by
    have hprod : (∑ t ∈ Finset.Ico a_s (nS d L K),
          if ht : t < nS d L K then
            let ℓ : Fin (nS d L K) := ⟨t, ht⟩
            let e := edgeAt d L K hd ℓ
            let ν := ((ordWalkMat d L hd pE (t + 1) (nS d L K)).transpose).mulVec v0
            2 * (ν e.1 + ν (torTip e)) * (2 * pE * ((nE d L : ℝ) * pE + 3 * R))
          else 0) =
        ∑ p ∈ Finset.Ico s_start K ×ˢ (Finset.univ : Finset (Fin (nE d L))),
          (4 * pE * ((nE d L : ℝ) * pE + 3 * R)) *
            (ordWalkMat d L hd pE (p.1 * nE d L + p.2.val + 1) ((c_after + 1) * nS d L K) y₀ (torEdgeEquiv d L p.2).1 +
             ordWalkMat d L hd pE (p.1 * nE d L + p.2.val + 1) ((c_after + 1) * nS d L K) y₀ (torTip (torEdgeEquiv d L p.2))) := by
      refine Finset.sum_bij (fun t _ => (t / nE d L, ⟨t % nE d L, Nat.mod_lt t hnE⟩)) ?_ ?_ ?_ ?_
      · intro t ht
        obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
        refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
        · have := Nat.div_le_div_right (c := nE d L) ht1
          dsimp only [a_s] at this; rwa [Nat.mul_div_cancel _ hnE] at this
        · exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht2)
      · intro t₁ _ t₂ _ hEq
        have h1 : t₁ / nE d L = t₂ / nE d L := congr_arg Prod.fst hEq
        have h2 : t₁ % nE d L = t₂ % nE d L := congr_arg (fun p => p.2.val) hEq
        have hd1 := Nat.div_add_mod t₁ (nE d L)
        have hd2 := Nat.div_add_mod t₂ (nE d L)
        rw [← hd1, ← hd2, h1, h2]
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_Ico.mp (Finset.mem_product.mp hp).1
        refine ⟨p.1 * nE d L + p.2.val, Finset.mem_Ico.mpr ⟨?_, ?_⟩, Prod.ext ?_ (Fin.ext ?_)⟩
        · exact le_trans (Nat.mul_le_mul_right _ hp1) (Nat.le_add_right _ _)
        · unfold nS; have := p.2.isLt; nlinarith
        · dsimp only; rw [mul_comm p.1, Nat.mul_add_div hnE, Nat.div_eq_of_lt p.2.isLt, add_zero]
        · dsimp only; rw [mul_comm p.1, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
      · intro t ht
        have hlt : t < nS d L K := (Finset.mem_Ico.mp ht).2
        simp only [hlt, ↓reduceDIte, hν_eq t hlt]
        have hteq : t + 1 = (t / nE d L) * nE d L + t % nE d L + 1 := by
          rw [mul_comm (t / nE d L), Nat.div_add_mod]
        have hedge : edgeAt d L K hd ⟨t, hlt⟩ = torEdgeEquiv d L ⟨t % nE d L, Nat.mod_lt t hnE⟩ := rfl
        rw [hteq, hedge]; ring
    rw [hprod, Finset.sum_product]
  have hsum_t : (∑ t ∈ Finset.Ico a_s (nS d L K),
        if ht : t < nS d L K then
          let ℓ : Fin (nS d L K) := ⟨t, ht⟩
          let e := edgeAt d L K hd ℓ
          let ν := ((ordWalkMat d L hd pE (t + 1) (nS d L K)).transpose).mulVec v0
          2 * (ν e.1 + ν (torTip e)) * (2 * pE * ((nE d L : ℝ) * pE + 3 * R))
        else 0) ≤
      4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
        (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
    rw [hbij]
    calc _ = ∑ s ∈ Finset.Ico s_start K, (4 * pE * ((nE d L : ℝ) * pE + 3 * R)) *
              ∑ r : Fin (nE d L),
                (ordWalkMat d L hd pE (s * nE d L + r.val + 1) ((c_after + 1) * nS d L K) y₀ (torEdgeEquiv d L r).1 +
                 ordWalkMat d L hd pE (s * nE d L + r.val + 1) ((c_after + 1) * nS d L K) y₀ (torTip (torEdgeEquiv d L r))) :=
            Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ _s ∈ Finset.Ico s_start K, (4 * pE * ((nE d L : ℝ) * pE + 3 * R)) *
              (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) :=
            Finset.sum_le_sum fun s hs => by
              have hs2 : s + 1 ≤ K := (Finset.mem_Ico.mp hs).2
              have htop : (s + 1) * nE d L ≤ (c_after + 1) * nS d L K :=
                (Nat.mul_le_mul_right _ hs2).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
              exact mul_le_mul_of_nonneg_left
                (slice_back_endpoints_pert_le d L hd hp0 hp1 ((c_after + 1) * nS d L K) s htop y₀) (by positivity)
      _ = 4 * (((K - s_start : ℕ) : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
            (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ 4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
            (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
            have hle : ((K - s_start : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K s_start
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hle hp0) (by norm_num)) (by positivity)) (by positivity)
  exact hbound1.trans hsum_t

/-- Backward half-lap L¹ coupling from `mk = (K / 2) * nE` to `nS` starting at any `y₀ : Tor d L`. -/
lemma expected_matRange_bwd_half_l1_le (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    {pE q R : ℝ} (hp0 : 0 ≤ pE) (hp12 : pE ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (Tor d L))
    (hR1 : ∀ x : Tor d L, returnRate d L K hd pE q {x} ≤ R)
    (hR2 : ∀ e : TorEdge d L, returnRate d L K hd pE q {e.1, torTip e} ≤ R)
    (y₀ : Tor d L) :
    let mk := (K / 2) * nE d L
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      ∑ x : Tor d L, |(((matRange d L K hd pE T ω mk (nS d L K)).transpose -
        (ordWalkMat d L hd pE mk (nS d L K)).transpose).mulVec (deltaT d L y₀)) x|) ≤
      4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
        (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
  have h := expected_matRange_bwd_slices_l1_le d L K hd hL hK hp0 hp12 hq0 hq1 T hR1 hR2 y₀ 0 (K / 2) (Nat.div_le_self K 2)
  simpa [ordWalkMat_self] using h

/-- Multi-lap forward L¹ coupling for any `m : ℕ` and any starting vertex `x₀ : Tor d L`. -/
lemma expected_multilap_fwd_l1_le (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    {pE q R : ℝ} (hp0 : 0 ≤ pE) (hp12 : pE ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (Tor d L))
    (hR1 : ∀ x : Tor d L, returnRate d L K hd pE q {x} ≤ R)
    (hR2 : ∀ e : TorEdge d L, returnRate d L K hd pE q {e.1, torTip e} ≤ R)
    (x₀ : Tor d L) (m : ℕ) :
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      ∑ x : Tor d L, |((cycleMat d L K hd pE T ω ^ m -
        ordWalkMat d L hd pE 0 (m * nS d L K)).mulVec (deltaT d L x₀)) x|) ≤
      4 * ((m : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
        (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
  have hp1 : pE ≤ 1 := by linarith
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  induction m with
  | zero => simp [ordWalkMat_self]
  | succ m ih =>
    have hord_succ : ordWalkMat d L hd pE 0 ((m + 1) * nS d L K) =
        ordWalkMat d L hd pE 0 (nS d L K) * ordWalkMat d L hd pE 0 (m * nS d L K) := by
      have h1 : (m + 1) * nS d L K = ((m + 1) * K) * nE d L := by unfold nS; ring
      have h2 : m * nS d L K = (m * K) * nE d L := by unfold nS; ring
      have h3 : nS d L K = K * nE d L := rfl
      rw [h1, h2, h3]
      have heq1 := ordWalkMat_mul_nE d L hd pE 0 ((m + 1) * K)
      have heq2 := ordWalkMat_mul_nE d L hd pE 0 K
      have heq3 := ordWalkMat_mul_nE d L hd pE 0 (m * K)
      simp only [Nat.zero_mul, Nat.zero_add] at heq1 heq2 heq3
      rw [heq1, heq2, heq3, show (m + 1) * K = K + m * K by ring, pow_add]
    have hpt : ∀ ω : Cfg d L K,
        (∑ x : Tor d L, |((cycleMat d L K hd pE T ω ^ (m + 1) -
          ordWalkMat d L hd pE 0 ((m + 1) * nS d L K)).mulVec (deltaT d L x₀)) x|) ≤
        (∑ x : Tor d L, |((cycleMat d L K hd pE T ω ^ m -
          ordWalkMat d L hd pE 0 (m * nS d L K)).mulVec (deltaT d L x₀)) x|) +
        (∑ x : Tor d L, |((matRange d L K hd pE T ω 0 (nS d L K) -
          ordWalkMat d L hd pE 0 (nS d L K)).mulVec
            ((ordWalkMat d L hd pE 0 (m * nS d L K)).mulVec (deltaT d L x₀))) x|) := fun ω => by
      rw [pow_succ', hord_succ, mat_mul_sub_mulVec]
      have htri : (∑ x : Tor d L, |((cycleMat d L K hd pE T ω).mulVec ((cycleMat d L K hd pE T ω ^ m -
            ordWalkMat d L hd pE 0 (m * nS d L K)).mulVec (deltaT d L x₀)) +
          (cycleMat d L K hd pE T ω - ordWalkMat d L hd pE 0 (nS d L K)).mulVec
            ((ordWalkMat d L hd pE 0 (m * nS d L K)).mulVec (deltaT d L x₀))) x|) ≤
          (∑ x : Tor d L, |((cycleMat d L K hd pE T ω).mulVec ((cycleMat d L K hd pE T ω ^ m -
            ordWalkMat d L hd pE 0 (m * nS d L K)).mulVec (deltaT d L x₀))) x|) +
          (∑ x : Tor d L, |((matRange d L K hd pE T ω 0 (nS d L K) - ordWalkMat d L hd pE 0 (nS d L K)).mulVec
            ((ordWalkMat d L hd pE 0 (m * nS d L K)).mulVec (deltaT d L x₀))) x|) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun x _ => abs_add_le _ _
      exact htri.trans (add_le_add (cycleMat_l1_contraction d L K hd hp0 hp1 T ω (Nat.zero_le _) le_rfl _) le_rfl)
    have hsum_step : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ x : Tor d L, |((cycleMat d L K hd pE T ω ^ (m + 1) -
            ordWalkMat d L hd pE 0 ((m + 1) * nS d L K)).mulVec (deltaT d L x₀)) x|) ≤
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ x : Tor d L, |((cycleMat d L K hd pE T ω ^ m -
            ordWalkMat d L hd pE 0 (m * nS d L K)).mulVec (deltaT d L x₀)) x|) +
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ x : Tor d L, |((matRange d L K hd pE T ω 0 (nS d L K) -
            ordWalkMat d L hd pE 0 (nS d L K)).mulVec
              ((ordWalkMat d L hd pE 0 (m * nS d L K)).mulVec (deltaT d L x₀))) x|) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ω _ => by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpt ω) (hcfg_nn ω)
    have hlast := expected_matRange_slices_l1_le d L K hd hL hK hp0 hp12 hq0 hq1 T hR1 hR2 x₀ m K le_rfl
    calc _ ≤ 4 * ((m : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
              (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) +
            4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
              (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := hsum_step.trans (add_le_add ih hlast)
      _ = 4 * (((m + 1 : ℕ) : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
            (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by push_cast; ring

/-- Multi-lap backward L¹ coupling for any `m : ℕ` and any target vertex `y₀ : Tor d L`. -/
lemma expected_multilap_bwd_l1_le (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    {pE q R : ℝ} (hp0 : 0 ≤ pE) (hp12 : pE ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (Tor d L))
    (hR1 : ∀ x : Tor d L, returnRate d L K hd pE q {x} ≤ R)
    (hR2 : ∀ e : TorEdge d L, returnRate d L K hd pE q {e.1, torTip e} ≤ R)
    (y₀ : Tor d L) (m : ℕ) :
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      ∑ x : Tor d L, |(((cycleMat d L K hd pE T ω ^ m).transpose -
        (ordWalkMat d L hd pE 0 (m * nS d L K)).transpose).mulVec (deltaT d L y₀)) x|) ≤
      4 * ((m : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
        (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
  have hp1 : pE ≤ 1 := by linarith
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  induction m with
  | zero => simp [ordWalkMat_self]
  | succ m ih =>
    have hord_succ : (ordWalkMat d L hd pE 0 ((m + 1) * nS d L K)).transpose =
        (ordWalkMat d L hd pE 0 (nS d L K)).transpose *
          (ordWalkMat d L hd pE 0 (m * nS d L K)).transpose := by
      have h1 : (m + 1) * nS d L K = ((m + 1) * K) * nE d L := by unfold nS; ring
      have h2 : m * nS d L K = (m * K) * nE d L := by unfold nS; ring
      have h3 : nS d L K = K * nE d L := rfl
      rw [h1, h2, h3]
      have heq1 := ordWalkMat_mul_nE d L hd pE 0 ((m + 1) * K)
      have heq2 := ordWalkMat_mul_nE d L hd pE 0 K
      have heq3 := ordWalkMat_mul_nE d L hd pE 0 (m * K)
      simp only [Nat.zero_mul, Nat.zero_add] at heq1 heq2 heq3
      rw [heq1, heq2, heq3, show (m + 1) * K = m * K + K by ring, pow_add, Matrix.transpose_mul]
    have hpt : ∀ ω : Cfg d L K,
        (∑ x : Tor d L, |(((cycleMat d L K hd pE T ω ^ (m + 1)).transpose -
          (ordWalkMat d L hd pE 0 ((m + 1) * nS d L K)).transpose).mulVec (deltaT d L y₀)) x|) ≤
        (∑ x : Tor d L, |(((cycleMat d L K hd pE T ω ^ m).transpose -
          (ordWalkMat d L hd pE 0 (m * nS d L K)).transpose).mulVec (deltaT d L y₀)) x|) +
        (∑ x : Tor d L, |(((matRange d L K hd pE T ω 0 (nS d L K)).transpose -
          (ordWalkMat d L hd pE 0 (nS d L K)).transpose).mulVec
            (((ordWalkMat d L hd pE 0 (m * nS d L K)).transpose).mulVec (deltaT d L y₀))) x|) := fun ω => by
      rw [pow_succ, Matrix.transpose_mul, hord_succ, mat_mul_sub_mulVec]
      have htri : (∑ x : Tor d L, |((cycleMat d L K hd pE T ω).transpose.mulVec
            (((cycleMat d L K hd pE T ω ^ m).transpose -
              (ordWalkMat d L hd pE 0 (m * nS d L K)).transpose).mulVec (deltaT d L y₀)) +
          ((cycleMat d L K hd pE T ω).transpose - (ordWalkMat d L hd pE 0 (nS d L K)).transpose).mulVec
            (((ordWalkMat d L hd pE 0 (m * nS d L K)).transpose).mulVec (deltaT d L y₀))) x|) ≤
          (∑ x : Tor d L, |((cycleMat d L K hd pE T ω).transpose.mulVec
            (((cycleMat d L K hd pE T ω ^ m).transpose -
              (ordWalkMat d L hd pE 0 (m * nS d L K)).transpose).mulVec (deltaT d L y₀))) x|) +
          (∑ x : Tor d L, |(((matRange d L K hd pE T ω 0 (nS d L K)).transpose -
            (ordWalkMat d L hd pE 0 (nS d L K)).transpose).mulVec
            (((ordWalkMat d L hd pE 0 (m * nS d L K)).transpose).mulVec (deltaT d L y₀))) x|) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun x _ => abs_add_le _ _
      exact htri.trans (add_le_add (cycleMat_transpose_l1_contraction d L K hd hp0 hp1 T ω (Nat.zero_le _) le_rfl _) le_rfl)
    have hsum_step : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ x : Tor d L, |(((cycleMat d L K hd pE T ω ^ (m + 1)).transpose -
            (ordWalkMat d L hd pE 0 ((m + 1) * nS d L K)).transpose).mulVec (deltaT d L y₀)) x|) ≤
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ x : Tor d L, |(((cycleMat d L K hd pE T ω ^ m).transpose -
            (ordWalkMat d L hd pE 0 (m * nS d L K)).transpose).mulVec (deltaT d L y₀)) x|) +
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          ∑ x : Tor d L, |(((matRange d L K hd pE T ω 0 (nS d L K)).transpose -
            (ordWalkMat d L hd pE 0 (nS d L K)).transpose).mulVec
              (((ordWalkMat d L hd pE 0 (m * nS d L K)).transpose).mulVec (deltaT d L y₀))) x|) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ω _ => by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpt ω) (hcfg_nn ω)
    have hlast := expected_matRange_bwd_slices_l1_le d L K hd hL hK hp0 hp12 hq0 hq1 T hR1 hR2 y₀ m 0 (Nat.zero_le _)
    simp only [Nat.zero_mul] at hlast
    calc _ ≤ 4 * ((m : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
              (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) +
            4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
              (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := hsum_step.trans (add_le_add ih hlast)
      _ = 4 * (((m + 1 : ℕ) : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
            (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by push_cast; ring

/-- Multi-lap + half-lap forward L¹ coupling for any `j ≥ 1` and any starting vertex `x₀ : Tor d L`. -/
lemma expected_multilap_half_l1_le (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K)
    {pE q R : ℝ} (hp0 : 0 ≤ pE) (hp12 : pE ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (Tor d L))
    (hR1 : ∀ x : Tor d L, returnRate d L K hd pE q {x} ≤ R)
    (hR2 : ∀ e : TorEdge d L, returnRate d L K hd pE q {e.1, torTip e} ≤ R)
    (x₀ : Tor d L) (j : ℕ) (hj : 1 ≤ j) :
    let mk := (K / 2) * nE d L
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      ∑ x : Tor d L, |(((matRange d L K hd pE T ω 0 mk * cycleMat d L K hd pE T ω ^ (j - 1)) -
        ordWalkMat d L hd pE 0 ((j - 1) * nS d L K + mk)).mulVec (deltaT d L x₀)) x|) ≤
      4 * ((j : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
        (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
  intro mk
  have hp1 : pE ≤ 1 := by linarith
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  have hR_nn : 0 ≤ R := (returnRate_nonneg d L K hd hp0 hp1 hq0 hq1 {0}).trans (hR1 0)
  have hmk_le : mk ≤ nS d L K := Nat.mul_le_mul_right _ (Nat.div_le_self K 2)
  have hord_half : ordWalkMat d L hd pE 0 ((j - 1) * nS d L K + mk) =
      ordWalkMat d L hd pE 0 mk * ordWalkMat d L hd pE 0 ((j - 1) * nS d L K) := by
    have h1 : (j - 1) * nS d L K + mk = ((j - 1) * K + K / 2) * nE d L := by
      dsimp only [mk]; unfold nS; ring
    have h2 : (j - 1) * nS d L K = ((j - 1) * K) * nE d L := by unfold nS; ring
    rw [h1, h2]
    have heq1 := ordWalkMat_mul_nE d L hd pE 0 ((j - 1) * K + K / 2)
    have heq2 := ordWalkMat_mul_nE d L hd pE 0 (K / 2)
    have heq3 := ordWalkMat_mul_nE d L hd pE 0 ((j - 1) * K)
    simp only [Nat.zero_mul, Nat.zero_add] at heq1 heq2 heq3
    rw [heq1, show mk = (K / 2) * nE d L from rfl, heq2, heq3, add_comm, pow_add]
  have hpt_half : ∀ ω : Cfg d L K,
      (∑ x : Tor d L, |(((matRange d L K hd pE T ω 0 mk * cycleMat d L K hd pE T ω ^ (j - 1)) -
        ordWalkMat d L hd pE 0 ((j - 1) * nS d L K + mk)).mulVec (deltaT d L x₀)) x|) ≤
      (∑ x : Tor d L, |((cycleMat d L K hd pE T ω ^ (j - 1) -
        ordWalkMat d L hd pE 0 ((j - 1) * nS d L K)).mulVec (deltaT d L x₀)) x|) +
      (∑ x : Tor d L, |((matRange d L K hd pE T ω 0 mk - ordWalkMat d L hd pE 0 mk).mulVec
        ((ordWalkMat d L hd pE 0 ((j - 1) * nS d L K)).mulVec (deltaT d L x₀))) x|) := fun ω => by
    rw [hord_half, mat_mul_sub_mulVec]
    have htri : (∑ x : Tor d L, |((matRange d L K hd pE T ω 0 mk).mulVec ((cycleMat d L K hd pE T ω ^ (j - 1) -
          ordWalkMat d L hd pE 0 ((j - 1) * nS d L K)).mulVec (deltaT d L x₀)) +
        (matRange d L K hd pE T ω 0 mk - ordWalkMat d L hd pE 0 mk).mulVec
          ((ordWalkMat d L hd pE 0 ((j - 1) * nS d L K)).mulVec (deltaT d L x₀))) x|) ≤
        (∑ x : Tor d L, |((matRange d L K hd pE T ω 0 mk).mulVec ((cycleMat d L K hd pE T ω ^ (j - 1) -
          ordWalkMat d L hd pE 0 ((j - 1) * nS d L K)).mulVec (deltaT d L x₀))) x|) +
        (∑ x : Tor d L, |((matRange d L K hd pE T ω 0 mk - ordWalkMat d L hd pE 0 mk).mulVec
          ((ordWalkMat d L hd pE 0 ((j - 1) * nS d L K)).mulVec (deltaT d L x₀))) x|) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun x _ => abs_add_le _ _
    exact htri.trans (add_le_add (cycleMat_l1_contraction d L K hd hp0 hp1 T ω (Nat.zero_le _) hmk_le _) le_rfl)
  have hsum_final : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ∑ x : Tor d L, |(((matRange d L K hd pE T ω 0 mk * cycleMat d L K hd pE T ω ^ (j - 1)) -
          ordWalkMat d L hd pE 0 ((j - 1) * nS d L K + mk)).mulVec (deltaT d L x₀)) x|) ≤
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ∑ x : Tor d L, |((cycleMat d L K hd pE T ω ^ (j - 1) -
          ordWalkMat d L hd pE 0 ((j - 1) * nS d L K)).mulVec (deltaT d L x₀)) x|) +
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ∑ x : Tor d L, |((matRange d L K hd pE T ω 0 mk - ordWalkMat d L hd pE 0 mk).mulVec
          ((ordWalkMat d L hd pE 0 ((j - 1) * nS d L K)).mulVec (deltaT d L x₀))) x|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ω _ => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpt_half ω) (hcfg_nn ω)
  have hfull := expected_multilap_fwd_l1_le d L K hd hL hK hp0 hp12 hq0 hq1 T hR1 hR2 x₀ (j - 1)
  have hhalf := expected_matRange_slices_l1_le d L K hd hL hK hp0 hp12 hq0 hq1 T hR1 hR2 x₀ (j - 1) (K / 2)
    (Nat.div_le_self K 2)
  have hK2_le : ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.div_le_self K 2
  have hj_cast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj
  calc _ ≤ 4 * (((j - 1 : ℕ) : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
            (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) +
          4 * (((K / 2 : ℕ) : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
            (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) :=
        hsum_final.trans (add_le_add hfull hhalf)
    _ ≤ 4 * (((j - 1 : ℕ) : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
          (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) +
        4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
          (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hK2_le hp0) (by norm_num)) (by positivity)) (by positivity))
    _ = 4 * ((j : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * R) *
          (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) := by rw [← hj_cast]; ring

end DiscreteWalkCoupling

end TothCapstone

end
