import Mathlib

theorem Conjectures.LanglandsBridges.DanusTorusTorsionAmbiguity : (by
  classical
  exact
    ∀ (Γ W H : Type) [Group Γ] [Group W] [Group H]
      [TopologicalSpace Γ] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      (j : W →* Γ) (d : W →* Multiplicative ℤ) (φ : W)
      (a b : Γ →* H) (s t h : H),
      DenseRange j → d φ = Multiplicative.ofAdd 1 →
      Continuous a → Continuous b → (Set.range a).Finite → (Set.range b).Finite →
      Commute s t → Commute s h → Commute t h →
      (∀ w, s ^ (d w).toAdd * a (j w) = h * (t ^ (d w).toAdd * b (j w)) * h⁻¹) →
      let u := t * s⁻¹
      IsOfFinOrder u ∧
      ∀ c : Γ →* H, Continuous c → (∀ w, c (j w) = u ^ (d w).toAdd) →
        ∀ g, a g = h * (c g * b g) * h⁻¹) := by
  intro Γ W H _ _ _ _ _ _ _ j d φ a b s t h hj hφ ha hb hAfin hBfin hst hsh hth hrel u
  have hAfin' : Finite a.range := by
    have : (a.range : Set H).Finite := by simpa [MonoidHom.coe_range] using hAfin
    exact this.to_subtype
  have hBfin' : Finite b.range := by
    have : (b.range : Set H).Finite := by simpa [MonoidHom.coe_range] using hBfin
    exact this.to_subtype
  haveI := hAfin'
  haveI := hBfin'
  let α : a.range := ⟨a (j φ), ⟨j φ, rfl⟩⟩
  let β : b.range := ⟨b (j φ), ⟨j φ, rfl⟩⟩
  let m := orderOf α * orderOf β
  have hm : 0 < m := Nat.mul_pos (orderOf_pos α) (orderOf_pos β)
  have hα : a (j φ) ^ m = 1 := by
    have : α ^ m = 1 := by
      rw [pow_mul, pow_orderOf_eq_one, one_pow]
    exact congrArg Subtype.val this
  have hβ : b (j φ) ^ m = 1 := by
    have : β ^ m = 1 := by
      rw [show m = orderOf β * orderOf α from Nat.mul_comm _ _, pow_mul, pow_orderOf_eq_one, one_pow]
    exact congrArg Subtype.val this
  have hdφm : (d (φ ^ m)).toAdd = (m : ℤ) := by
    rw [map_pow, hφ, ← ofAdd_nsmul]
    simp
  have hrelm := hrel (φ ^ m)
  have hsm : s ^ (m : ℤ) = t ^ (m : ℤ) := by
    have haj : a (j (φ ^ m)) = 1 := by
      rw [map_pow, map_pow, hα]
    have hbj : b (j (φ ^ m)) = 1 := by
      rw [map_pow, map_pow, hβ]
    have := hrelm
    rw [hdφm, haj, hbj, mul_one, mul_one] at this
    have hconj : h * t ^ (m : ℤ) * h⁻¹ = t ^ (m : ℤ) := by
      have hc : Commute h (t ^ (m : ℤ)) := hth.symm.zpow_right _
      rw [hc.eq, mul_inv_cancel_right]
    rw [hconj] at this
    exact this
  have hu : u ^ m = 1 := by
    have hcomm : Commute t s⁻¹ := hst.symm.inv_right
    have hpow : (t * s⁻¹) ^ m = t ^ m * (s⁻¹) ^ m := hcomm.mul_pow m
    have hs' : s ^ m = t ^ m := by
      simpa [zpow_natCast] using hsm
    calc
      u ^ m = t ^ m * (s⁻¹) ^ m := hpow
      _ = t ^ m * (s ^ m)⁻¹ := by rw [inv_pow]
      _ = t ^ m * (t ^ m)⁻¹ := by rw [hs']
      _ = 1 := mul_inv_cancel _
  refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hu⟩, ?_⟩
  intro c hc hcj
  have hdense : (fun g => a g) ∘ j = (fun g => h * (c g * b g) * h⁻¹) ∘ j := by
    funext w
    let n : ℤ := (d w).toAdd
    have hrelw := hrel w
    have hcomm_ts : Commute t s⁻¹ := hst.symm.inv_right
    have hu_n : u ^ n = t ^ n * (s ^ n)⁻¹ := by
      calc
        u ^ n = (t * s⁻¹) ^ n := rfl
        _ = t ^ n * (s⁻¹) ^ n := hcomm_ts.mul_zpow n
        _ = t ^ n * (s ^ n)⁻¹ := by rw [inv_zpow]
    have hsn : Commute (s ^ n) h := hsh.zpow_left n
    have htn : Commute (t ^ n) h := hth.zpow_left n
    have hstn : Commute (s ^ n) (t ^ n) := hst.zpow_zpow n n
    -- a(jw) = s^{-n} * h * t^n * b * h^{-1}
    have haeq : a (j w) = (s ^ n)⁻¹ * (h * (t ^ n * b (j w)) * h⁻¹) := by
      have := hrelw
      -- s^n * a = ...
      calc
        a (j w) = (s ^ n)⁻¹ * (s ^ n * a (j w)) := by group
        _ = (s ^ n)⁻¹ * (h * (t ^ n * b (j w)) * h⁻¹) := by rw [this]
    -- rewrite right hand side
    have hrhs : h * (c (j w) * b (j w)) * h⁻¹ =
        h * (t ^ n * (s ^ n)⁻¹ * b (j w)) * h⁻¹ := by
      rw [hcj, hu_n]
    -- show equality by commuting
    have hmove : (s ^ n)⁻¹ * (h * (t ^ n * b (j w)) * h⁻¹) =
        h * (t ^ n * (s ^ n)⁻¹ * b (j w)) * h⁻¹ := by
      have hsinv_h : Commute (s ^ n)⁻¹ h := hsn.inv_left
      have hsinv_t : Commute (s ^ n)⁻¹ (t ^ n) := hstn.inv_left
      calc
        (s ^ n)⁻¹ * (h * (t ^ n * b (j w)) * h⁻¹)
            = (s ^ n)⁻¹ * h * (t ^ n * b (j w)) * h⁻¹ := by group
        _ = h * (s ^ n)⁻¹ * (t ^ n * b (j w)) * h⁻¹ := by rw [hsinv_h.eq]
        _ = h * ((s ^ n)⁻¹ * t ^ n) * b (j w) * h⁻¹ := by group
        _ = h * (t ^ n * (s ^ n)⁻¹) * b (j w) * h⁻¹ := by rw [hsinv_t.eq]
        _ = h * (t ^ n * (s ^ n)⁻¹ * b (j w)) * h⁻¹ := by group
    change a (j w) = h * (c (j w) * b (j w)) * h⁻¹
    rw [haeq, hmove, hrhs]
  have hfun : (fun g => a g) = fun g => h * (c g * b g) * h⁻¹ :=
    DenseRange.equalizer hj ha (by fun_prop) hdense
  intro g
  exact congrFun hfun g
