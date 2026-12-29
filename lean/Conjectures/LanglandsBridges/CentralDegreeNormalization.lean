import Mathlib

theorem Conjectures.LanglandsBridges.CentralDegreeNormalization : (by
  classical
  exact
    ∀ (W J Q : Type*) [Group W] [Group J] [CommGroup Q]
      (d : W → ℤ) (φ : W) (ρ : W →* J) (q : J →* Q)
      (S : Subgroup J) (m : ℕ) (a : J),
      (∀ u v : W, d (u * v) = d u + d v) →
      d φ = 1 →
      (∀ w : W, d w = 0 → q (ρ w) = 1) →
      S.Normal →
      (∀ x ∈ S, ∀ y ∈ S, x * y = y * x) →
      (∀ n : ℕ, 0 < n → ∀ x ∈ S, ∃ y ∈ S, y ^ n = x) →
      Set.Finite {x : J | x ∈ S ∧ q x = 1} →
      0 < m → a ∈ S → q (ρ φ) ^ m = q a →
      (∀ x ∈ S, ∀ j : J, j * x = x * j) ∧
      ∃ s ∈ S, s ^ m = a ∧
        ∃ ψ : W →* J,
          (∀ w : W, ψ w = s ^ (-(d w)) * ρ w) ∧
          (∀ w : W, d w = 0 → ψ w = ρ w) ∧
          q (ψ φ) ^ m = 1 ∧
          (∀ w : W, q (ψ w) = q (ψ φ) ^ (d w)) ∧
          (∀ t ∈ S,
            (Set.Finite (Set.range (fun w : W => q (t ^ (-(d w)) * ρ w))) ↔
              (∃ n : ℕ, 0 < n ∧ (t * s⁻¹) ^ n = 1)))) := by
  classical
  intro W J Q _ _ _ d φ ρ q S m a hd hφ hk hn hc hr hf hm ha hq
  let H := S ⊓ q.ker
  haveI : Finite H := hf.to_subtype
  have Hpos : 0 < Nat.card H := Nat.card_pos
  have Hpow (x : J) (hx : x ∈ S) (hxq : q x = 1) : x ^ Nat.card H = 1 := by
    let y : H := ⟨x, hx, hxq⟩
    exact congrArg (fun z : H => (z : J)) (pow_card_eq_one' (x := y))
  have hcen : ∀ x ∈ S, ∀ j : J, j * x = x * j := by
    intro x hx j
    obtain ⟨y, hy, rfl⟩ := hr _ Hpos x hx
    have hyj := hn.conj_mem y hy j
    have hyi := S.inv_mem hy
    have he := Hpow _ (S.mul_mem hyj hyi) (by
      simp only [map_mul, map_inv]
      rw [mul_comm (q j) (q y), mul_assoc (q y) (q j), mul_inv_cancel, mul_one, mul_inv_cancel])
    have hcm : Commute (j * y * j⁻¹) y⁻¹ := hc _ hyj _ hyi
    rw [hcm.mul_pow, conj_pow, inv_pow, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at he
    exact he
  refine ⟨hcen, ?_⟩
  obtain ⟨s, hs, hsm⟩ := hr m hm a ha
  have hd1 : d 1 = 0 := by
    have h := hd 1 1
    rw [one_mul] at h
    omega
  let δ : W →* Multiplicative ℤ :=
    { toFun := fun w => Multiplicative.ofAdd (d w)
      map_one' := by simp [hd1]
      map_mul' := fun u v => by rw [hd]; rfl }
  have hp (n : ℤ) : d (φ ^ n) = n := by
    have h := congrArg Multiplicative.toAdd (map_zpow δ φ n)
    rw [Int.toAdd_zpow] at h
    change d (φ ^ n) = d φ * n at h
    simpa only [hφ, one_mul] using h
  have hρ (w : W) : q (ρ w) = q (ρ φ) ^ (d w) := by
    have h := hk (w * φ ^ (-d w)) (by rw [hd, hp, add_neg_cancel])
    rw [map_mul, map_mul, map_zpow, map_zpow, zpow_neg, mul_inv_eq_one] at h
    exact h
  let r : J → Q := fun t => (q t)⁻¹ * q (ρ φ)
  have htwi (t : J) (w : W) : q (t ^ (-d w) * ρ w) = r t ^ (d w) := by
    dsimp only [r]
    rw [map_mul, map_zpow, hρ, mul_zpow, inv_zpow']
  have hrm : r s ^ m = 1 := by
    dsimp only [r]
    rw [mul_pow, inv_pow, ← map_pow, hsm, hq, inv_mul_cancel]
  let ψ : W →* J :=
    { toFun := fun w => s ^ (-d w) * ρ w
      map_one' := by simp [hd1]
      map_mul' := by
        intro u v
        rw [hd, neg_add, zpow_add, map_mul, mul_assoc, mul_assoc, ← mul_assoc (ρ u),
          hcen _ (S.zpow_mem hs (-d v)), mul_assoc] }
  have hψ : q (ψ φ) = r s := by
    change q (s ^ (-d φ) * ρ φ) = r s
    rw [htwi, hφ, zpow_one]
  refine ⟨s, hs, hsm, ψ, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro w hw
    change s ^ (-d w) * ρ w = ρ w
    simp [hw]
  · rw [hψ, hrm]
  · intro w
    rw [hψ]
    exact htwi s w
  intro t ht
  have him : Set.range (fun w : W => q (t ^ (-d w) * ρ w)) =
      (Subgroup.zpowers (r t) : Set Q) := by
    ext y
    rw [Set.mem_range, SetLike.mem_coe, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨d w, (htwi t w).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨φ ^ n, by rw [htwi, hp]⟩
  rw [him, ← isOfFinOrder_iff_pow_eq_one]
  have hsord := isOfFinOrder_iff_pow_eq_one.mpr (show ∃ n : ℕ, 0 < n ∧ r s ^ n = 1 from ⟨m, hm, hrm⟩)
  have hrel : q (t * s⁻¹) = (r t)⁻¹ * r s := by
    dsimp only [r]
    rw [map_mul, map_inv, mul_inv_rev, inv_inv, mul_comm (q (ρ φ))⁻¹ (q t),
      mul_comm (q s)⁻¹ (q (ρ φ)), mul_assoc, ← mul_assoc (q (ρ φ))⁻¹, inv_mul_cancel, one_mul]
  constructor
  · intro h
    have htord : IsOfFinOrder (r t) := by
      apply finite_powers.mp
      refine h.subset ?_
      intro y hy
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
      exact Subgroup.mem_zpowers_iff.mpr ⟨(n : ℤ), zpow_natCast _ _⟩
    have ho : IsOfFinOrder (q (t * s⁻¹)) := by
      rw [hrel]
      exact htord.inv.mul hsord
    obtain ⟨n, hn', he⟩ := ho.exists_pow_eq_one
    rw [← map_pow] at he
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n * Nat.card H, mul_pos hn' Hpos,
      by rw [pow_mul]; exact Hpow _ (S.pow_mem (S.mul_mem ht (S.inv_mem hs)) n) he⟩
  · intro h
    have ho := q.isOfFinOrder h
    rw [hrel] at ho
    have htord : IsOfFinOrder (r t)⁻¹ := by
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using ho.mul hsord.inv
    rw [← htord.of_inv.powers_eq_zpowers]
    exact htord.of_inv.finite_powers

