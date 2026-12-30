import Mathlib

set_option maxHeartbeats 2300000 in
theorem Conjectures.LanglandsBridges.DanusGradeTwoQuadraticCharacter : (by
  classical
  exact
    ∀ (Γ V : Type) [Group Γ] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ Γ V) (χ : Γ →* ℂˣ)
      (E L H : Module.End ℂ V) (v : V),
      E * L - L * E = H → H * L - L * H = (-2 : ℂ) • L →
      v ≠ 0 → E v = 0 → H v = (4 : ℂ) • v →
      (∀ g, Commute L (ρ g)) →
      (∀ g, ρ g v = (χ g).val • v) →
      (∀ g, ρ g ((L ^ 4) v) = (χ g).val⁻¹ • ((L ^ 4) v)) →
      (∀ x, H x = 0 → (∀ g, ρ g x = x) → (E ^ 2) x = 0) →
      (∀ n : ℕ, n ≤ 4 → (L ^ n) v ≠ 0) ∧ χ ≠ 1 ∧ χ ^ 2 = 1) := by
  classical
  intro Γ V _ _ _ ρ χ E L H v he hh hv ev hv4 hc hx hy hz
  let u (n : ℕ) := (L^n) v
  have su (n : ℕ) : u (n+1) = L (u n) := by simp [u,pow_succ']
  have v0 : u 0 = v := by simp [u]
  have wt (n : ℕ) : H (u n) = (4-2*n : ℂ) • u n := by
    induction n with
    | zero => simpa [v0] using hv4
    | succ n ih =>
      have h := congrArg (fun f : Module.End ℂ V => f (u n)) hh
      change H (L (u n)) - L (H (u n)) = (-2:ℂ) • L (u n) at h
      rw [su,sub_eq_iff_eq_add.mp h,ih,map_smul,Nat.cast_succ]
      module
  have step (n : ℕ) : E (u (n+1)) = ((n+1)*(4-n) : ℂ) • u n := by
    have he' (i : ℕ) : E (u (i+1)) = H (u i) + L (E (u i)) := by
      rw [su]
      exact sub_eq_iff_eq_add.mp (congrArg (fun f : Module.End ℂ V => f (u i)) he)
    induction n with
    | zero => rw [he',v0,ev,hv4];norm_num
    | succ n ih =>
      rw [he',wt,ih,map_smul,← su,Nat.cast_succ]
      module
  have hn (n : ℕ) (h : n ≤ 4) : u n ≠ 0 := by
    induction n with
    | zero => rwa [v0]
    | succ n ih =>
      intro hh
      have hh' := step n
      rw [hh,map_zero] at hh'
      have hn' : n ≤ 3 := by omega
      exact (smul_ne_zero (show ((n+1)*(4-n) : ℂ) ≠ 0 by interval_cases n <;> norm_num) (ih (by omega))) hh'.symm
  have chi (g : Γ) (n : ℕ) : ρ g (u n) = (χ g).val • u n := by
    change (ρ g * L^n) v = _
    rw [((hc g).symm.pow_right n).eq,mul_apply_eq_comp,hx,map_smul]
  refine ⟨hn,?_,?_⟩
  · intro h
    have hp := wt 2
    norm_num at hp
    have hf := hz (u 2) hp (fun g => by rw [chi,h];simp)
    rw [sq,mul_apply_eq_comp,step 1,map_smul,step 0] at hf
    norm_num [hv,v0,smul_eq_zero] at hf
  · ext g
    have h := (chi g 4).symm.trans (hy g)
    have hh := (smul_left_injective ℂ (hn 4 (by decide))) h
    change ((χ g).val)^2 = 1
    rw [sq];nth_rw 2 [hh];exact mul_inv_cancel₀ (χ g).ne_zero
