import Mathlib

theorem Conjectures.EdgePublic.HcAdjacentLatticeSandwichVanishing : (by
  classical
  exact ((∀ (F N:Type) [NontriviallyNormedField F] [Group N]
  (r:ℕ) (h:Fin r → ℕ) (π:Fˣ) (θ:N → Fin r → F)
  (d:Fˣ →* MulAut N) (N₀:ℕ → Subgroup N),
  (∀ a n i,θ (d a n) i=(a:F)^(2*h i)*θ n i) →
  (∀ s n,n∈N₀ s ↔ ∀ i,‖θ n i‖≤‖(π:F)‖^(s:ℤ)) →
  let Ns:=fun s => (N₀ s).map (d (π^(-(s:ℤ)))).toMonoidHom
  let A:=fun (s:ℕ) n i => (π:F)^(-(s:ℤ))*θ (d (π^(s:ℤ)) n) i
  (∀ s n,n∈Ns (s+1) ↔ ∀ i,‖θ (d (π^(s:ℤ)) n) i‖≤
      ‖(π:F)‖^((s:ℤ)+1-2*h i)) ∧
  (∀ s n,n∈Ns s ↔ ∀ i,‖A s n i‖≤1) ∧
  ∀ s n,n∈Ns (s+1) → ∀ i,‖A s n i‖≤‖(π:F)‖^(1-2*(h i:ℤ))) ∧
 (∀ (F:Type) [NontriviallyNormedField F]
  (r:ℕ) (ψ:F → ℂ),
  (∀ a,(∀ b,‖b‖≤1 → ψ (a*b)=1) ↔ ‖a‖≤1) →
  ∀ A:Fin r → F,(¬∀ i,‖A i‖≤1) →
    ∃ B:Fin r → F,(∀ i,‖B i‖≤1) ∧ ψ (∑ i,A i*B i)≠1) ∧
 ∀ (F G W:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [Group G] [AddCommGroup W] [Module ℂ W]
  (r m s c loss:ℕ) (π:Fˣ) (ψ:F → ℂ)
  (N₀ N₁ B V:Subgroup G) [DecidablePred (fun n:G => n∈N₀)] (χ:N₀ →* ℂˣ) (κ:V →* ℂˣ)
  (ρ:G →* Module.End ℂ W) (e:Module.End ℂ W)
  (A:G → Fin r → F) (k:(Fin r → F) → G)
  (coord:G → Fin m → F) (L:G → F),
  let comm:=fun n b => n*k b*n⁻¹*(k b)⁻¹
  ‖(π:F)‖<1 → s≥c+loss → N₀≤N₁ →
  (∀ x y,ψ (x+y)=ψ x*ψ y) →
  (∀ a,(∀ b,‖b‖≤1 → ψ (a*b)=1) ↔ ‖a‖≤1) →
  (∀ n∈N₁,n∈N₀ ↔ ∀ i,‖A n i‖≤1) →
  (∀ b,(∀ i,‖b i‖≤1) → k b∈B) →
  (∀ g,g∈V ↔ ‖coord g‖≤‖(π:F)‖^((s:ℤ)+c)) →
  (∀ g:V,(κ g:ℂ)=ψ ((π:F)^(-2*(s:ℤ))*L g.val)) →
  (∀ n∈N₁,∀ b,(∀ i,‖b i‖≤1) →
    ‖coord (comm n b)‖≤‖(π:F)‖^(2*(s:ℤ)-loss) ∧
    ∃ R:F,‖R‖≤‖(π:F)‖^(3*(s:ℤ)-loss) ∧
      L (comm n b)=(π:F)^(2*(s:ℤ))*(∑ i,A n i*b i)+R) →
  e*e=e → (∀ b∈B,ρ b*e=e ∧ e*ρ b=e) →
  (∀ g:V,e*ρ g.val=(κ g:ℂ) • e) →
  (∀ n:N₀,e*ρ n.val=(χ n:ℂ) • e) →
  (∀ n∈N₁,∀ b,(∀ i,‖b i‖≤1) →
    ∃ z:V,z.val=comm n b ∧ (κ z:ℂ)=ψ (∑ i,A n i*b i)) ∧
  (∀ n∈N₁,n∉N₀ → ∃ b:Fin r → F,(∀ i,‖b i‖≤1) ∧
    ψ (∑ i,A n i*b i)≠1 ∧ e*ρ n*e=0) ∧
  (∀ n:N₀,e*ρ n.val*e=(χ n:ℂ) • e) ∧
  ∀ n∈N₁,e*ρ n*e=if hn:n∈N₀ then (χ ⟨n,hn⟩:ℂ) • e else 0)) := by
  classical
  have sep : ∀ (F:Type) [NontriviallyNormedField F]
      (r:ℕ) (ψ:F → ℂ),
      (∀ a,(∀ b,‖b‖≤1 → ψ (a*b)=1) ↔ ‖a‖≤1) →
      ∀ A:Fin r → F,(¬∀ i,‖A i‖≤1) →
        ∃ B:Fin r → F,(∀ i,‖B i‖≤1) ∧ ψ (∑ i,A i*B i)≠1 := by
    intro F _ r ψ hψ A hA
    obtain ⟨i, hi⟩ := not_forall.mp hA
    obtain ⟨b, hb⟩ := not_forall.mp (mt (hψ (A i)).mp hi)
    obtain ⟨hle, hne⟩ := not_imp.mp hb
    refine ⟨fun j => if i = j then b else 0, ?_, ?_⟩
    · intro j
      by_cases h : i = j <;> simp [h, hle]
    · simpa [mul_ite] using hne
  refine ⟨?_, sep, ?_⟩
  · intro F N _ _ r h π θ d N₀ hd hN Ns A
    have hp := norm_pos_iff.mpr π.ne_zero
    have hinv (a : Fˣ) (n : N) : d a (d a⁻¹ n) = n := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    have mem (s : ℕ) (n : N) : n ∈ Ns s ↔
        ∀ i, ‖θ (d (π^(s:ℤ)) n) i‖ ≤ ‖(π:F)‖^(s:ℤ) := by
      rw [← hN]
      unfold Ns
      rw [zpow_neg]
      constructor
      · rintro ⟨t, ht, rfl⟩
        change d _ (d _ t) ∈ N₀ s
        rwa [hinv]
      · intro hn
        refine ⟨_, hn, ?_⟩
        change d _ (d _ n) = n
        simpa using hinv (π^(s:ℤ))⁻¹ n
    have nxt (s : ℕ) (n : N) : n ∈ Ns (s+1) ↔ ∀ i,
        ‖θ (d (π^(s:ℤ)) n) i‖ ≤ ‖(π:F)‖^((s:ℤ)+1-2*h i) := by
      rw [mem, Nat.cast_add, Nat.cast_one, add_comm (s:ℤ), zpow_add, zpow_one,
        map_mul, MulAut.mul_apply]
      apply forall_congr'
      intro i
      rw [hd, norm_mul, norm_pow, add_comm (1:ℤ), zpow_sub₀ hp.ne', le_div_iff₀ (by positivity),
        mul_comm]
      simp [← zpow_natCast]
    refine ⟨nxt, ?_, ?_⟩
    · intro s n
      rw [mem]
      apply forall_congr'
      intro i
      unfold A
      rw [norm_mul, norm_zpow, zpow_neg, inv_mul_le_iff₀ (by positivity), mul_one]
    · intro s n hn i
      unfold A
      rw [norm_mul, norm_zpow]
      refine le_trans (mul_le_mul_of_nonneg_left ((nxt s n).mp hn i) (by positivity)) ?_
      rw [← zpow_add₀ hp.ne']
      apply le_of_eq
      congr 1
      omega
  · intro F G W _ _ _ _ _ r m s c loss π ψ N₀ N₁ B V _ χ κ ρ e A k coord L comm hp hs
      _ hadd hψ hA hk hV hκ hc he hB hEV hEN
    have hpos := norm_pos_iff.mpr π.ne_zero
    have phase : ∀ n∈N₁,∀ b,(∀ i,‖b i‖≤1) →
        ∃ z:V,z.val=comm n b ∧ (κ z:ℂ)=ψ (∑ i,A n i*b i) := by
      intro n hn b hb
      obtain ⟨hz, R, hR, hL⟩ := hc n hn b hb
      have hv := (hV _).mpr (hz.trans (zpow_le_zpow_right_of_le_one₀ hpos hp.le (by omega)))
      refine ⟨⟨_, hv⟩, rfl, ?_⟩
      have herr : ‖(π:F)^(-2*(s:ℤ))*R‖ ≤ 1 := by
        rw [norm_mul, norm_zpow]
        refine le_trans (mul_le_mul_of_nonneg_left hR (by positivity)) ?_
        rw [← zpow_add₀ hpos.ne']
        exact zpow_le_one₀ hpos hp.le (by omega)
      have her := (hψ _).mpr herr 1 (by simp)
      rw [mul_one] at her
      rw [hκ]
      change ψ ((π:F)^(-2*(s:ℤ))*L (comm n b)) = _
      rw [hL, mul_add, ← mul_assoc, ← zpow_add₀ π.ne_zero,
        show -2*(s:ℤ) + 2*s = 0 by omega, zpow_zero, one_mul, hadd, her, mul_one]
    have van : ∀ n∈N₁,n∉N₀ → ∃ b:Fin r → F,(∀ i,‖b i‖≤1) ∧
        ψ (∑ i,A n i*b i)≠1 ∧ e*ρ n*e=0 := by
      intro n hn hno
      obtain ⟨b, hb, hne⟩ := sep F r ψ hψ (A n) (mt (hA n hn).mpr hno)
      obtain ⟨z, hz, hphase⟩ := phase n hn b hb
      obtain ⟨hleft, hright⟩ := hB _ (hk b hb)
      refine ⟨b, hb, hne, ?_⟩
      have hgrp : z.val * (k b * n) = n * k b := by
        rw [hz]
        unfold comm
        group
      have heq : (κ z:ℂ) • (e*ρ n*e) = e*ρ n*e := by
        calc
          _ = e*ρ z.val*ρ (k b*n)*e := by
            rw [hEV, map_mul, ← mul_assoc, smul_mul_assoc, hright, smul_mul_assoc,
              smul_mul_assoc]
          _ = _ := by
            rw [mul_assoc e, ← map_mul, hgrp, map_mul, ← mul_assoc e, mul_assoc, hleft]
      have hz0 : ((κ z:ℂ)-1) • (e*ρ n*e) = 0 := by
        rw [sub_smul, heq, one_smul, sub_self]
      exact (smul_eq_zero.mp hz0).resolve_left (sub_ne_zero.mpr (by rwa [hphase]))
    have inside (n : N₀) : e*ρ n.val*e=(χ n:ℂ) • e := by
      rw [hEN, smul_mul_assoc, he]
    refine ⟨phase, van, inside, ?_⟩
    intro n hn
    split
    · exact inside ⟨n, by assumption⟩
    · obtain ⟨_, _, _, hv⟩ := van n hn (by assumption)
      exact hv
