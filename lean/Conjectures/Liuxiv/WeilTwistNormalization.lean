import Conjectures.Liuxiv.WeilGroupDegree
import Conjectures.Liuxiv.CyclicDegreeQuotient

open Liuxiv.WeilGroupDegree Liuxiv.CyclicDegreeQuotient

namespace Liuxiv.WeilTwistNormalization

variable {Γ J : Type*} [Group Γ] [Group J]
  (c : Γ →* Multiplicative ProfiniteInt) (ρ : weilSubgroup c →* J)
  (N : Subgroup J) [N.Normal]
  (hgeom : ∀ w : weilSubgroup c, c w.val = 1 → ρ w ∈ N)
  (φ : weilSubgroup c) (hφ : degInt c φ = 1)
  (s : J) (hs : ∀ w, Commute s (ρ w))

include hgeom in
theorem twist_kernel : (degHom c).ker ≤ (modRep N (degreeTwist c ρ s hs)).ker := by
  intro w hw
  rw [MonoidHom.mem_ker] at hw ⊢
  have hdeg : degInt c w = 0 := by
    have h := congrArg Multiplicative.toAdd hw
    simpa [degHom] using h
  have hc : c w.val = 1 := (degInt_eq_zero_iff c w).mp hdeg
  change (QuotientGroup.mk' N) (degreeTwist c ρ s hs w) = 1
  rw [degreeTwist_eq_on_ker c ρ s hs w hc, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hgeom w hc

include hgeom hφ

theorem power_mem_iff_card_dvd (w : weilSubgroup c) (m : ℕ) :
    degreeTwist c ρ s hs w ^ m ∈ N ↔
      (Nat.card (modRep N (degreeTwist c ρ s hs)).range : ℤ) ∣ degInt c w * (m : ℤ) := by
  let r := modRep N (degreeTwist c ρ s hs)
  let g := r φ
  have hker : (degHom c).ker ≤ r.ker := twist_kernel c ρ N hgeom s hs
  have hφ' : (degHom c φ).toAdd = 1 := by simpa [degHom] using hφ
  have horder : Nat.card r.range = orderOf g := by
    simpa [r, g] using range_card_eq_orderOf (δ := degHom c) (ρ := degreeTwist c ρ s hs)
      (N := N) hφ' hker
  have hmem : degreeTwist c ρ s hs w ^ m ∈ N ↔ r w ^ m = 1 := by
    change degreeTwist c ρ s hs w ^ m ∈ N ↔
      (QuotientGroup.mk' N (degreeTwist c ρ s hs w)) ^ m = 1
    rw [← map_pow (QuotientGroup.mk' N), QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  rw [hmem, show r w = g ^ degInt c w by
    simpa [r, g, degHom] using modRep_eq_zpow (δ := degHom c) (ρ := degreeTwist c ρ s hs)
      (N := N) hφ' hker w]
  rw [← zpow_natCast, ← zpow_mul]
  rw [← orderOf_dvd_iff_zpow_eq_one, horder]

theorem finite_iff_at_nonzero (w : weilSubgroup c) (hw : degInt c w ≠ 0) :
    Finite (modRep N (degreeTwist c ρ s hs)).range ↔
      ∃ m : ℕ, 0 < m ∧ degreeTwist c ρ s hs w ^ m ∈ N := by
  let r := modRep N (degreeTwist c ρ s hs)
  constructor
  · intro hfin
    have hpos : 0 < Nat.card r.range := by
      rw [Nat.card_pos_iff]
      exact ⟨⟨⟨1, r.range.one_mem⟩⟩, hfin⟩
    refine ⟨Nat.card r.range, hpos, ?_⟩
    rw [power_mem_iff_card_dvd c ρ N hgeom φ hφ s hs w (Nat.card r.range)]
    exact ⟨degInt c w, by ring⟩
  · rintro ⟨m, hm, hmem⟩
    have hdvd := (power_mem_iff_card_dvd c ρ N hgeom φ hφ s hs w m).mp hmem
    have hcardne : Nat.card r.range ≠ 0 := by
      intro hzero
      have hzero' : (Nat.card r.range : ℤ) = 0 := by exact_mod_cast hzero
      have hd := hdvd
      change (Nat.card r.range : ℤ) ∣ degInt c w * (m : ℤ) at hd
      rw [hzero'] at hd
      rcases hd with ⟨k, hk⟩
      have h0 : degInt c w * (m : ℤ) = 0 := by simpa using hk.symm
      exact (mul_ne_zero hw (Nat.cast_ne_zero.mpr hm.ne')) h0
    have hpos : 0 < Nat.card r.range := Nat.pos_of_ne_zero hcardne
    exact (Nat.card_pos_iff.mp hpos).2

theorem normalization_bound (m : ℕ) (hm : 0 < m)
    (hfactor : ∃ u ∈ N, ρ φ ^ m = s ^ m * u) :
    Finite (modRep N (degreeTwist c ρ s hs)).range ∧
      Nat.card (modRep N (degreeTwist c ρ s hs)).range ∣ m := by
  obtain ⟨u, huN, hfac⟩ := hfactor
  let r := modRep N (degreeTwist c ρ s hs)
  have hker : (degHom c).ker ≤ r.ker := twist_kernel c ρ N hgeom s hs
  have hφ' : (degHom c φ).toAdd = 1 := by simpa [degHom] using hφ
  have htw : degreeTwist c ρ s hs φ = s⁻¹ * ρ φ := by
    rw [degreeTwist_apply, hφ, zpow_neg_one]
  have htw_m : degreeTwist c ρ s hs φ ^ m = u := by
    rw [htw, (Commute.inv_left (hs φ)).mul_pow m, hfac]
    rw [inv_pow, ← mul_assoc, inv_mul_cancel, one_mul]
  have hmem : degreeTwist c ρ s hs φ ^ m ∈ N := by rw [htw_m]; exact huN
  have hfin : Finite r.range := by
    rw [finite_range_iff (δ := degHom c) (ρ := degreeTwist c ρ s hs) (N := N) hφ' hker]
    exact ⟨m, hm, hmem⟩
  refine ⟨hfin, ?_⟩
  simpa [r] using range_card_dvd (δ := degHom c) (ρ := degreeTwist c ρ s hs) (N := N)
    hφ' hker hmem

theorem finite_twist_iff_torsion (S : Subgroup J) (hfin : Finite ↥(S ⊓ N))
    (t : J) (ht : ∀ w, Commute t (ρ w)) (hst : Commute s t) (hS : t * s⁻¹ ∈ S)
    (w : weilSubgroup c) (hw : degInt c w ≠ 0)
    (hp : ∃ m : ℕ, 0 < m ∧ degreeTwist c ρ s hs w ^ m ∈ N) :
    Finite (modRep N (degreeTwist c ρ t ht)).range ↔ IsOfFinOrder (t * s⁻¹) := by
  rw [finite_iff_at_nonzero c ρ N hgeom φ hφ t ht w hw]
  rw [degreeTwist_finite_order_mod_iff (N := N) (s₁ := s) (s₂ := t) (hs₁ := hs) (hs₂ := ht)
    (h12 := hst) (w₀ := w) (hd0 := hw) (h₁ := hp)]
  exact (torsion_iff_power_mem hfin hS).symm

theorem exists_normalization (S : Subgroup J)
    (hcent : ∀ s ∈ S, ∀ w, Commute s (ρ w))
    (hcomm : ∀ s ∈ S, ∀ t ∈ S, Commute s t)
    (hfin : Finite ↥(S ⊓ N))
    (m : ℕ) (hm : 0 < m)
    (hfactor : ∃ s₀ ∈ S, ∃ u ∈ N, ρ φ ^ m = s₀ * u)
    (hroot : ∀ s₀ ∈ S, ∃ s ∈ S, s ^ m = s₀) :
    ∃ (s : J) (hS : s ∈ S),
      Finite (modRep N (degreeTwist c ρ s (hcent s hS))).range ∧
      Nat.card (modRep N (degreeTwist c ρ s (hcent s hS))).range ∣ m ∧
      ∀ (t : J) (ht : t ∈ S),
        Finite (modRep N (degreeTwist c ρ t (hcent t ht))).range ↔ IsOfFinOrder (t * s⁻¹) := by
  obtain ⟨s₀, hs₀S, u, huN, hfac⟩ := hfactor
  obtain ⟨s, hsS, hpow⟩ := hroot s₀ hs₀S
  have hfac' : ρ φ ^ m = s ^ m * u := by simpa [hpow] using hfac
  have hcent_s : ∀ w, Commute s (ρ w) := hcent s hsS
  have hbound := normalization_bound c ρ N hgeom φ hφ s hcent_s m hm ⟨u, huN, hfac'⟩
  refine ⟨s, hsS, hbound.1, hbound.2, ?_⟩
  intro t ht
  have htS : t * s⁻¹ ∈ S := S.mul_mem ht (S.inv_mem hsS)
  have hφne : degInt c φ ≠ 0 := by rw [hφ]; norm_num
  have hps : ∃ k : ℕ, 0 < k ∧ degreeTwist c ρ s hcent_s φ ^ k ∈ N := by
    exact (finite_iff_at_nonzero c ρ N hgeom φ hφ s hcent_s φ hφne).mp hbound.1
  exact finite_twist_iff_torsion c ρ N hgeom φ hφ s hcent_s S hfin t (hcent t ht)
    (hcomm s hsS t ht) htS φ hφne hps

end Liuxiv.WeilTwistNormalization
