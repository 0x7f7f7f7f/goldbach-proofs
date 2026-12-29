import Mathlib
import Conjectures.LanglandsBridges.DegreeLatticeCharacterExtension

theorem qict_natAbs_pow {G : Type} [Group G] (g : G) (t : ℤ) (hg : g ^ t = 1) :
    g ^ t.natAbs = 1 := by
  rcases Int.natAbs_eq t with h | h
  · rw [h, zpow_natCast] at hg
    exact hg
  · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at hg
    exact hg

theorem Conjectures.LanglandsBridges.QuadraticIdeleCharacterTameExtension : (by
  classical
  exact
    ∀ (A B X : Type) [CommGroup A] [CommGroup B] [TopologicalSpace B]
      [IsTopologicalGroup B] (P : Subgroup A) (Q V : Subgroup B)
      (embed : A →* B) (bar : B ≃* B) (d : B →* Multiplicative ℤ)
      (η : A →* ℂˣ) (S : Finset X) (v₀ : X)
      (units tame : X → Subgroup B),
      let J := Q ⊔ V
      (Function.Involutive bar → (∀ x, bar (embed x) = embed x) →
       (∀ y ∈ Q, bar y ∈ Q) → (∀ y ∈ V, bar y ∈ V) →
       (∀ y ∈ Q, (bar y = y → ∃ x ∈ P, embed x = y)) →
       Q ⊓ V = ⊥ → IsOpen (V : Set B) →
       (∀ v, (v ∉ S → (S.Nonempty ∨ v ≠ v₀) → units v ≤ V)) →
       (S = ∅ → tame v₀ ≤ V) →
       (∀ x : A, η x ^ 2 = 1) → P ≤ η.ker →
       (∀ x : A, (embed x ∈ V → η x = 1)) →
       J ≤ d.ker → Finite (d.ker ⧸ J.subgroupOf d.ker) →
       (∃ x : A, d (embed x) ≠ 1) →
       ∃ (Y : B →* ℂˣ) (n : ℕ), 0 < n ∧ Continuous Y ∧
         Q ≤ Y.ker ∧ V ≤ Y.ker ∧ (∀ y : B, Y y ^ n = 1) ∧
         (∀ x : A, Y (embed x) = η x) ∧
         (∀ v, (v ∉ S → (S.Nonempty ∨ v ≠ v₀) → units v ≤ Y.ker)) ∧
         (S = ∅ → tame v₀ ≤ Y.ker))) := by
  intro A B X _ _ _ _ P Q V embed bar d η S v₀ units tame J
    hinv hfix hQ hV hQfix hQV hVo hunits htame hη2 hPη hVη hJd hfin hx0
  have hker : ∀ x : A, (QuotientGroup.mk' J).comp embed x = 1 → η x = 1 := by
    intro x hx
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
    obtain ⟨q, hq, w, hw, hqw⟩ := Subgroup.mem_sup.mp hx
    have hbar : bar q * bar w = q * w := by rw [← map_mul, hqw, hfix]
    have hq1 : bar q * q⁻¹ ∈ Q := Q.mul_mem (hQ q hq) (Q.inv_mem hq)
    have heq : bar q * q⁻¹ = w * (bar w)⁻¹ := by
      calc bar q * q⁻¹ = bar q * bar w * (bar w)⁻¹ * q⁻¹ := by rw [mul_inv_cancel_right]
        _ = q * w * (bar w)⁻¹ * q⁻¹ := by rw [hbar]
        _ = q * w * q⁻¹ * (bar w)⁻¹ := by rw [mul_right_comm]
        _ = w * (bar w)⁻¹ := by rw [mul_inv_cancel_comm]
    have hw1 : bar q * q⁻¹ ∈ V := by
      rw [heq]
      exact V.mul_mem hw (V.inv_mem (hV w hw))
    have hbot : bar q * q⁻¹ ∈ Q ⊓ V := Subgroup.mem_inf.mpr ⟨hq1, hw1⟩
    rw [hQV, Subgroup.mem_bot, mul_inv_eq_one] at hbot
    obtain ⟨x', hx'P, hx'⟩ := hQfix q hq hbot
    have hwx : embed (x * x'⁻¹) = w := by
      rw [map_mul, map_inv, hx', ← hqw, mul_inv_cancel_comm]
    have h1 : η (x * x'⁻¹) = 1 := hVη _ (by rw [hwx]; exact hw)
    have h2 : η x' = 1 := MonoidHom.mem_ker.mp (hPη hx'P)
    calc η x = η (x * x'⁻¹) * η x' := by rw [← map_mul, inv_mul_cancel_right]
      _ = 1 := by rw [h1, h2, mul_one]
  obtain ⟨ρ, hρ⟩ := Latt.factor ((QuotientGroup.mk' J).comp embed) η hker
  obtain ⟨χ, hχ⟩ := Latt.extend (k := ℂ) ((QuotientGroup.mk' J).comp embed).range.subtype ρ
    (Subgroup.subtype_injective _)
  obtain ⟨Y, hYdef⟩ : ∃ Y : B →* ℂˣ, Y = χ.comp (QuotientGroup.mk' J) := ⟨_, rfl⟩
  have hYJ : ∀ y ∈ J, Y y = 1 := by
    intro y hy
    rw [hYdef, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff y).mpr hy, map_one]
  have hYe : ∀ x, Y (embed x) = η x := by
    intro x
    have h := hχ (((QuotientGroup.mk' J).comp embed).rangeRestrict x)
    rw [hρ x] at h
    rw [hYdef, MonoidHom.comp_apply, ← h]
    rfl
  have hQk : Q ≤ Y.ker := fun y hy =>
    MonoidHom.mem_ker.mpr (hYJ y ((le_sup_left : Q ≤ Q ⊔ V) hy))
  have hVk : V ≤ Y.ker := fun y hy =>
    MonoidHom.mem_ker.mpr (hYJ y ((le_sup_right : V ≤ Q ⊔ V) hy))
  have hcont : Continuous Y := by
    apply continuous_of_continuousAt_one Y
    have hV1 : (V : Set B) ∈ nhds (1 : B) := hVo.mem_nhds V.one_mem
    have hev : (fun _ : B => (1 : ℂˣ)) =ᶠ[nhds 1] (fun y => Y y) := by
      filter_upwards [hV1] with y hy
      exact (hYJ y ((le_sup_right : V ≤ Q ⊔ V) hy)).symm
    exact (continuousAt_const (x := (1 : B)) (y := (1 : ℂˣ))).congr hev
  obtain ⟨x₀, hx₀⟩ := hx0
  have hm0 : Multiplicative.toAdd (d (embed x₀)) ≠ 0 := by
    intro h
    exact hx₀ (toAdd_eq_zero.mp h)
  obtain ⟨c, hcdef⟩ : ∃ c, Nat.card (↥d.ker ⧸ J.subgroupOf d.ker) = c := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [← hcdef]
    exact Nat.card_pos
  have hz : ∀ b : B, Y b ^ (2 * Multiplicative.toAdd (d (embed x₀)) * (c : ℤ)) = 1 := by
    intro b
    have hy : b ^ Multiplicative.toAdd (d (embed x₀)) *
        ((embed x₀) ^ Multiplicative.toAdd (d b))⁻¹ ∈ d.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, map_zpow]
      refine toAdd_eq_zero.mp ?_
      rw [toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_zpow]
      simp only [smul_eq_mul]
      ring
    have hyc : (b ^ Multiplicative.toAdd (d (embed x₀)) *
        ((embed x₀) ^ Multiplicative.toAdd (d b))⁻¹) ^ c ∈ J := by
      have h1 : (QuotientGroup.mk (⟨_, hy⟩ : ↥d.ker) : ↥d.ker ⧸ J.subgroupOf d.ker) ^
          Nat.card (↥d.ker ⧸ J.subgroupOf d.ker) = 1 := pow_card_eq_one'
      rw [hcdef, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
        Subgroup.mem_subgroupOf] at h1
      simpa using h1
    have h3 := hYJ _ hyc
    rw [map_pow, map_mul, map_inv, map_zpow, map_zpow, hYe] at h3
    have h5 : Y b ^ (Multiplicative.toAdd (d (embed x₀)) * (c : ℤ)) =
        η x₀ ^ (Multiplicative.toAdd (d b) * (c : ℤ)) := by
      rw [← zpow_natCast, mul_zpow, inv_zpow, mul_inv_eq_one, ← zpow_mul, ← zpow_mul] at h3
      exact h3
    have h6 : η x₀ ^ (2 : ℤ) = 1 := by
      rw [zpow_two, ← sq]
      exact hη2 x₀
    calc Y b ^ (2 * Multiplicative.toAdd (d (embed x₀)) * (c : ℤ))
        = (Y b ^ (Multiplicative.toAdd (d (embed x₀)) * (c : ℤ))) ^ (2 : ℤ) := by
          rw [← zpow_mul]
          congr 1
          ring
      _ = (η x₀ ^ (Multiplicative.toAdd (d b) * (c : ℤ))) ^ (2 : ℤ) := by rw [h5]
      _ = (η x₀ ^ (2 : ℤ)) ^ (Multiplicative.toAdd (d b) * (c : ℤ)) := by
          rw [← zpow_mul, ← zpow_mul]
          congr 1
          ring
      _ = 1 := by rw [h6, one_zpow]
  have hnpos : 0 < (2 * Multiplicative.toAdd (d (embed x₀)) * (c : ℤ)).natAbs := by
    apply Int.natAbs_pos.mpr
    apply mul_ne_zero (mul_ne_zero two_ne_zero hm0)
    exact_mod_cast hcpos.ne'
  refine ⟨Y, (2 * Multiplicative.toAdd (d (embed x₀)) * (c : ℤ)).natAbs, hnpos, hcont, hQk, hVk,
    fun y => qict_natAbs_pow (Y y) _ (hz y), hYe, ?_, ?_⟩
  · intro v hv hS
    exact (hunits v hv hS).trans hVk
  · intro hS
    exact (htame hS).trans hVk
