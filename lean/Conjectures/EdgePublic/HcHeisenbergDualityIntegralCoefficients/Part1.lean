import Mathlib

namespace Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients

section Part1Helpers

private lemma pi_norm_add_le_max {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] {n : ℕ}
    (x y : Fin n → F) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg x) (le_max_left _ _))]
  intro i
  calc ‖(x + y) i‖ = ‖x i + y i‖ := rfl
    _ ≤ max ‖x i‖ ‖y i‖ := IsUltrametricDist.norm_add_le_max (x i) (y i)
    _ ≤ max ‖x‖ ‖y‖ := max_le_max (norm_le_pi_norm x i) (norm_le_pi_norm y i)

private lemma pi_norm_sub_le_max {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] {n : ℕ}
    (x y : Fin n → F) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using pi_norm_add_le_max x (-y)

private lemma rpow_neg_le_one {q : ℝ} (hq : 1 < q) (k : ℕ) :
    q ^ (-(k : ℝ)) ≤ 1 := by
  rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ q), Real.rpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)

private lemma norm_pi_pow {F : Type*} [NontriviallyNormedField F] {q : ℝ} {π : F}
    (hq : 1 < q) (hπ_norm : ‖π‖ = q⁻¹) (k : ℕ) :
    ‖π ^ k‖ = q ^ (-(k : ℝ)) := by
  rw [norm_pow, hπ_norm, inv_pow, ← Real.rpow_natCast, Real.rpow_neg (by linarith : (0 : ℝ) ≤ q)]

private lemma norm_pi_zpow {F : Type*} [NontriviallyNormedField F] {q : ℝ} {π : F}
    (hq : 1 < q) (hπ_norm : ‖π‖ = q⁻¹) (k : ℤ) :
    ‖π ^ k‖ = q ^ (-(k : ℝ)) := by
  rw [norm_zpow, hπ_norm, inv_zpow, ← Real.rpow_intCast, Real.rpow_neg (by linarith : (0 : ℝ) ≤ q)]

private lemma rpow_mono_exp {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) :
    q ^ a ≤ q ^ b :=
  Real.rpow_le_rpow_of_exponent_le hq.le hab

end Part1Helpers

theorem part1 : (by
  classical
  exact (∀ (F G:Type) [NontriviallyNormedField F] [IsUltrametricDist F] [Group G]
 (n C s c:ℕ) (q:ℝ) (π:F)
 (γ:(Fin n → F) → G)
 (mul com:(Fin n → F) → (Fin n → F) → (Fin n → F))
 (inv:(Fin n → F) → (Fin n → F))
 (br:(Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F))
 (ell:(Fin n → F) →L[F] F) (ψ:F →+ Additive ℂˣ)
 (K V:Subgroup G) (χ:V →* ℂˣ),
 let ball:=fun j:ℕ => {x:Fin n → F | ‖x‖≤q^(-(j:ℝ))}
 let sc:=π^(s-c)
 1<q → π≠0 → ‖π‖=q⁻¹ → 3*c+3*C≤ s → γ 0=1 →
 Set.InjOn γ {x | ‖x‖≤1} →
 (K:Set G)=γ '' ball (s-c) → (V:Set G)=γ '' ball (s+c) →
 (∀ x y,‖x‖≤1 → ‖y‖≤1 → γ (mul x y)=γ x*γ y) →
 (∀ x,‖x‖≤1 → γ (inv x)=(γ x)⁻¹) →
 (∀ x y,‖x‖≤1 → ‖y‖≤1 →
   γ (com x y)=γ x*γ y*(γ x)⁻¹*(γ y)⁻¹) →
 (∀ x y,‖x‖≤1 → ‖y‖≤1 → ‖mul x y-x-y‖≤q^C*‖x‖*‖y‖) →
 (∀ x,‖x‖≤1 → ‖inv x+x‖≤q^C*‖x‖^2) →
 (∀ x y,‖x‖≤1 → ‖y‖≤1 →
   ‖com x y-br x y‖≤q^C*(max ‖x‖ ‖y‖)^3) →
 (∀ x,‖ell x‖≤q^C*‖x‖) →
 (∀ x y,‖ell (br x y)‖≤‖x‖*‖y‖) →
 (∀ t:F,‖t‖≤1 → ψ t=0) →
 (∀ x∈ball (s+c),∀ v:V,v.val=γ x →
   χ v=Additive.toMul (ψ (π^(-((2*s:ℕ):ℤ))*ell x))) →
 (∀ k:K,∀ v:V,k.val*v.val*k.val⁻¹∈V) ∧
 (∀ k:K,∀ v w:V,w.val=k.val*v.val*k.val⁻¹ → χ w=χ v) ∧
 (∀ a b:Fin n → F,‖a‖≤1 → ‖b‖≤1 →
   (γ (sc • (a+b)))⁻¹*γ (sc • a)*γ (sc • b)∈V) ∧
 (∀ a:Fin n → F,‖a‖≤1 → (γ (sc • a)∈V ↔ ‖a‖≤q^(-((2*c:ℕ):ℝ)))) ∧
 (∀ a b:Fin n → F,‖a‖≤1 → ‖b‖≤1 →
   γ (sc • a)*γ (sc • b)*(γ (sc • a))⁻¹*(γ (sc • b))⁻¹∈V ∧
   ∀ v:V,v.val=γ (sc • a)*γ (sc • b)*(γ (sc • a))⁻¹*(γ (sc • b))⁻¹ →
     χ v=Additive.toMul (ψ (π^(-((2*c:ℕ):ℤ))*ell (br a b)))) ∧
 ∀ (R:Type) [AddCommGroup R] [Module ℂ R] (ρ:G →* (R ≃ₗ[ℂ] R)),
 ∀ k:K,∀ u:R,(∀ v:V,ρ v.val u=(χ v:ℂ) • u) →
   ∀ v:V,ρ v.val (ρ k.val u)=(χ v:ℂ) • (ρ k.val u))) := by
  classical
  intro F G _ _ _ n C s c q π γ mul com inv br ell ψ K V χ ball sc
    hq hπ hπ_norm hsc _hγ0 hinj hK hV hmul_γ hinv_γ hcom_γ
    hmul_err hinv_err hcom_err hell_bound hell_br hψ hχ
  have hq0 : (0 : ℝ) < q := by linarith
  have hcs : c ≤ s := by omega
  have hsc_cast : ((s - c : ℕ) : ℝ) = (s : ℝ) - (c : ℝ) := Nat.cast_sub hcs
  have hqC_pos : (0 : ℝ) < q ^ C := pow_pos hq0 C
  have hq_exp_quad : q ^ C * q ^ (-((s - c : ℕ) : ℝ)) * q ^ (-((s - c : ℕ) : ℝ)) ≤
      q ^ (-((s + c : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast q C, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    refine rpow_mono_exp hq ?_
    rw [hsc_cast, Nat.cast_add]
    have hle : (3 : ℝ) * (c : ℝ) + (3 : ℝ) * (C : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsc
    linarith
  have hq_exp_cube : q ^ C * (q ^ (-((s - c : ℕ) : ℝ))) ^ 3 ≤ q ^ (-((s + c : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast q C, ← Real.rpow_natCast (q ^ (-((s - c : ℕ) : ℝ))) 3,
      ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
    refine rpow_mono_exp hq ?_
    rw [hsc_cast, Nat.cast_add]
    have hle : (3 : ℝ) * (c : ℝ) + (3 : ℝ) * (C : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsc
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    norm_num
    linarith
  have hball_sub : ∀ {x : Fin n → F}, x ∈ ball (s + c) → x ∈ ball (s - c) := by
    intro x hx
    exact hx.trans (rpow_mono_exp hq (by
      rw [hsc_cast, Nat.cast_add]
      have : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      linarith))
  have hball_le_one : ∀ {j : ℕ} {x : Fin n → F}, x ∈ ball j → ‖x‖ ≤ 1 := by
    intro j x hx
    exact hx.trans (rpow_neg_le_one hq j)
  have hmul_quad : ∀ {x y : Fin n → F}, x ∈ ball (s - c) → y ∈ ball (s - c) →
      ‖mul x y - x - y‖ ≤ q ^ (-((s + c : ℕ) : ℝ)) := by
    intro x y hx hy
    calc ‖mul x y - x - y‖
        ≤ q ^ C * ‖x‖ * ‖y‖ := hmul_err x y (hball_le_one hx) (hball_le_one hy)
      _ ≤ q ^ C * q ^ (-((s - c : ℕ) : ℝ)) * q ^ (-((s - c : ℕ) : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hx hqC_pos.le) hy (norm_nonneg y) ?_
          exact mul_nonneg hqC_pos.le (Real.rpow_nonneg hq0.le _)
      _ ≤ q ^ (-((s + c : ℕ) : ℝ)) := hq_exp_quad
  have hinv_quad : ∀ {x : Fin n → F}, x ∈ ball (s - c) →
      ‖inv x + x‖ ≤ q ^ (-((s + c : ℕ) : ℝ)) := by
    intro x hx
    calc ‖inv x + x‖
        ≤ q ^ C * ‖x‖ ^ 2 := hinv_err x (hball_le_one hx)
      _ = q ^ C * ‖x‖ * ‖x‖ := by ring
      _ ≤ q ^ C * q ^ (-((s - c : ℕ) : ℝ)) * q ^ (-((s - c : ℕ) : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hx hqC_pos.le) hx (norm_nonneg x) ?_
          exact mul_nonneg hqC_pos.le (Real.rpow_nonneg hq0.le _)
      _ ≤ q ^ (-((s + c : ℕ) : ℝ)) := hq_exp_quad
  have hmul_ball : ∀ {x y : Fin n → F}, x ∈ ball (s - c) → y ∈ ball (s - c) →
      mul x y ∈ ball (s - c) := by
    intro x y hx hy
    have heq : mul x y = (mul x y - x - y) + (x + y) := by abel
    rw [show mul x y ∈ ball (s - c) ↔ ‖mul x y‖ ≤ q ^ (-((s - c : ℕ) : ℝ)) from Iff.rfl, heq]
    have h1 : ‖mul x y - x - y‖ ≤ q ^ (-((s - c : ℕ) : ℝ)) := hball_sub (hmul_quad hx hy)
    have h2 : ‖x + y‖ ≤ q ^ (-((s - c : ℕ) : ℝ)) :=
      (pi_norm_add_le_max x y).trans (max_le hx hy)
    exact (pi_norm_add_le_max _ _).trans (max_le h1 h2)
  have hinv_ball : ∀ {x : Fin n → F}, x ∈ ball (s - c) → inv x ∈ ball (s - c) := by
    intro x hx
    have heq : inv x = (inv x + x) - x := by abel
    rw [show inv x ∈ ball (s - c) ↔ ‖inv x‖ ≤ q ^ (-((s - c : ℕ) : ℝ)) from Iff.rfl, heq]
    exact (pi_norm_sub_le_max _ _).trans (max_le (hball_sub (hinv_quad hx)) hx)
  -- Key scaling bound: ‖br x y‖ ≤ q^C * (max ‖x‖ ‖y‖)^2 on unit ball
  have hbr_bound : ∀ x y : Fin n → F, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖br x y‖ ≤ q ^ C * (max ‖x‖ ‖y‖) ^ 2 := by
    intro x y hx1 hy1
    set M := max ‖x‖ ‖y‖
    have hM0 : 0 ≤ M := le_trans (norm_nonneg x) (le_max_left _ _)
    have hM1 : M ≤ 1 := max_le hx1 hy1
    have hqsub : 0 < q - 1 := by linarith
    set N : ℕ := max C (Nat.ceil (‖br x y‖ / (q - 1)) + 1)
    have hCN : C ≤ N := le_max_left _ _
    have hqN_ge_br : ‖br x y‖ ≤ q ^ N := by
      have h1 : 1 + (N : ℝ) * (q - 1) ≤ (1 + (q - 1)) ^ N :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q - 1) N
      have h2 : (1 + (q - 1)) ^ N = q ^ N := by ring_nf
      rw [h2] at h1
      have hN_ge : ‖br x y‖ / (q - 1) ≤ (N : ℝ) := by
        have hceil : ‖br x y‖ / (q - 1) ≤ (Nat.ceil (‖br x y‖ / (q - 1)) : ℝ) := Nat.le_ceil _
        have hN2 : Nat.ceil (‖br x y‖ / (q - 1)) ≤ N :=
          le_trans (Nat.le_succ _) (le_max_right _ _)
        exact hceil.trans (by exact_mod_cast hN2)
      have hmul := mul_le_mul_of_nonneg_right hN_ge hqsub.le
      rw [div_mul_cancel₀ _ hqsub.ne'] at hmul
      linarith
    have hqCN : q ^ C * q ^ (-(N : ℝ)) ≤ 1 := by
      rw [← Real.rpow_natCast q C, ← Real.rpow_add hq0]
      have hle : (C : ℝ) + -(N : ℝ) ≤ 0 := by
        have : (C : ℝ) ≤ (N : ℝ) := by exact_mod_cast hCN
        linarith
      exact (rpow_mono_exp hq hle).trans_eq (Real.rpow_zero q)
    set t : F := π ^ N
    have ht_norm : ‖t‖ = q ^ (-(N : ℝ)) := norm_pi_pow hq hπ_norm N
    have ht_pos : 0 < q ^ (-(N : ℝ)) := Real.rpow_pos_of_pos hq0 _
    have ht_le1 : q ^ (-(N : ℝ)) ≤ 1 := rpow_neg_le_one hq N
    set a : Fin n → F := t • x
    set b : Fin n → F := t • y
    set r : ℝ := q ^ (-(N : ℝ)) * M
    have hr0 : 0 ≤ r := mul_nonneg ht_pos.le hM0
    have hr1 : r ≤ 1 := by
      calc r = q ^ (-(N : ℝ)) * M := rfl
        _ ≤ 1 * 1 := mul_le_mul ht_le1 hM1 hM0 zero_le_one
        _ = 1 := one_mul 1
    have ha_le : ‖a‖ ≤ r := by
      rw [norm_smul, ht_norm]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) ht_pos.le
    have hb_le : ‖b‖ ≤ r := by
      rw [norm_smul, ht_norm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) ht_pos.le
    have hqCr2_le_r : q ^ C * r ^ 2 ≤ r := by
      calc q ^ C * r ^ 2 = (q ^ C * q ^ (-(N : ℝ))) * (r * M) := by dsimp only [r]; ring
        _ ≤ 1 * (r * 1) := mul_le_mul hqCN (mul_le_mul_of_nonneg_left hM1 hr0) (mul_nonneg hr0 hM0) zero_le_one
        _ = r := by ring
    have ha1 : ‖a‖ ≤ 1 := ha_le.trans hr1
    have hb1 : ‖b‖ ≤ 1 := hb_le.trans hr1
    have he1 : ‖mul a b - a - b‖ ≤ q ^ C * r ^ 2 := by
      calc ‖mul a b - a - b‖ ≤ q ^ C * ‖a‖ * ‖b‖ := hmul_err a b ha1 hb1
        _ ≤ q ^ C * r * r := mul_le_mul (mul_le_mul_of_nonneg_left ha_le hqC_pos.le) hb_le (norm_nonneg b) (mul_nonneg hqC_pos.le hr0)
        _ = q ^ C * r ^ 2 := by ring
    have hmab_le : ‖mul a b‖ ≤ r := by
      have heq : mul a b = (mul a b - a - b) + (a + b) := by abel
      rw [heq]
      exact (pi_norm_add_le_max _ _).trans (max_le (he1.trans hqCr2_le_r)
        ((pi_norm_add_le_max a b).trans (max_le ha_le hb_le)))
    have he2 : ‖inv a + a‖ ≤ q ^ C * r ^ 2 := by
      calc ‖inv a + a‖ ≤ q ^ C * ‖a‖ ^ 2 := hinv_err a ha1
        _ ≤ q ^ C * r ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha_le 2) hqC_pos.le
    have he3 : ‖inv b + b‖ ≤ q ^ C * r ^ 2 := by
      calc ‖inv b + b‖ ≤ q ^ C * ‖b‖ ^ 2 := hinv_err b hb1
        _ ≤ q ^ C * r ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) hb_le 2) hqC_pos.le
    have hia_le : ‖inv a‖ ≤ r := by
      have heq : inv a = (inv a + a) - a := by abel
      rw [heq]
      exact (pi_norm_sub_le_max _ _).trans (max_le (he2.trans hqCr2_le_r) ha_le)
    have hib_le : ‖inv b‖ ≤ r := by
      have heq : inv b = (inv b + b) - b := by abel
      rw [heq]
      exact (pi_norm_sub_le_max _ _).trans (max_le (he3.trans hqCr2_le_r) hb_le)
    have he4 : ‖mul (inv a) (inv b) - inv a - inv b‖ ≤ q ^ C * r ^ 2 := by
      calc ‖mul (inv a) (inv b) - inv a - inv b‖
          ≤ q ^ C * ‖inv a‖ * ‖inv b‖ := hmul_err _ _ (hia_le.trans hr1) (hib_le.trans hr1)
        _ ≤ q ^ C * r * r := mul_le_mul (mul_le_mul_of_nonneg_left hia_le hqC_pos.le) hib_le (norm_nonneg _) (mul_nonneg hqC_pos.le hr0)
        _ = q ^ C * r ^ 2 := by ring
    have hmiab_le : ‖mul (inv a) (inv b)‖ ≤ r := by
      have heq : mul (inv a) (inv b) = (mul (inv a) (inv b) - inv a - inv b) + (inv a + inv b) := by abel
      rw [heq]
      exact (pi_norm_add_le_max _ _).trans (max_le (he4.trans hqCr2_le_r)
        ((pi_norm_add_le_max _ _).trans (max_le hia_le hib_le)))
    set u := mul (mul a b) (mul (inv a) (inv b))
    have he5 : ‖u - mul a b - mul (inv a) (inv b)‖ ≤ q ^ C * r ^ 2 := by
      calc ‖u - mul a b - mul (inv a) (inv b)‖
          ≤ q ^ C * ‖mul a b‖ * ‖mul (inv a) (inv b)‖ := hmul_err _ _ (hmab_le.trans hr1) (hmiab_le.trans hr1)
        _ ≤ q ^ C * r * r := mul_le_mul (mul_le_mul_of_nonneg_left hmab_le hqC_pos.le) hmiab_le (norm_nonneg _) (mul_nonneg hqC_pos.le hr0)
        _ = q ^ C * r ^ 2 := by ring
    have hu_le : ‖u‖ ≤ q ^ C * r ^ 2 := by
      have heq : u = (u - mul a b - mul (inv a) (inv b)) +
          ((mul a b - a - b) + ((mul (inv a) (inv b) - inv a - inv b) + ((inv a + a) + (inv b + b)))) := by abel
      rw [heq]
      exact (pi_norm_add_le_max _ _).trans (max_le he5
        ((pi_norm_add_le_max _ _).trans (max_le he1
          ((pi_norm_add_le_max _ _).trans (max_le he4
            ((pi_norm_add_le_max _ _).trans (max_le he2 he3)))))))
    have hγu : γ u = γ (com a b) := by
      rw [hmul_γ _ _ (hmab_le.trans hr1) (hmiab_le.trans hr1),
        hmul_γ a b ha1 hb1, hmul_γ _ _ (hia_le.trans hr1) (hib_le.trans hr1),
        hinv_γ a ha1, hinv_γ b hb1, hcom_γ a b ha1 hb1]
      group
    have hbr_ab : br a b = (t * t) • br x y := by
      change br (t • x) (t • y) = (t * t) • br x y
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
    have hbr_ab_norm : ‖br a b‖ = (q ^ (-(N : ℝ))) ^ 2 * ‖br x y‖ := by
      rw [hbr_ab, norm_smul, norm_mul, ht_norm, sq]
    have hbr_ab_le1 : ‖br a b‖ ≤ 1 := by
      rw [hbr_ab_norm]
      have hsq_inv : (q ^ (-(N : ℝ))) ^ 2 * q ^ N = q ^ (-(N : ℝ)) := by
        rw [Real.rpow_neg hq0.le, Real.rpow_natCast]
        field_simp [(pow_pos hq0 N).ne']
      calc (q ^ (-(N : ℝ))) ^ 2 * ‖br x y‖
          ≤ (q ^ (-(N : ℝ))) ^ 2 * q ^ N := mul_le_mul_of_nonneg_left hqN_ge_br (sq_nonneg _)
        _ = q ^ (-(N : ℝ)) := hsq_inv
        _ ≤ 1 := ht_le1
    have hcom_err_ab : ‖com a b - br a b‖ ≤ q ^ C * r ^ 2 := by
      calc ‖com a b - br a b‖
          ≤ q ^ C * (max ‖a‖ ‖b‖) ^ 3 := hcom_err a b ha1 hb1
        _ ≤ q ^ C * r ^ 3 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_trans (norm_nonneg a) (le_max_left _ _)) (max_le ha_le hb_le) 3) hqC_pos.le
        _ = (q ^ C * r ^ 2) * r := by ring
        _ ≤ (q ^ C * r ^ 2) * 1 := mul_le_mul_of_nonneg_left hr1 (mul_nonneg hqC_pos.le (sq_nonneg r))
        _ = q ^ C * r ^ 2 := mul_one _
    have hcom_le1 : ‖com a b‖ ≤ 1 := by
      have heq : com a b = (com a b - br a b) + br a b := by abel
      rw [heq]
      exact (pi_norm_add_le_max _ _).trans (max_le ((hcom_err_ab.trans hqCr2_le_r).trans hr1) hbr_ab_le1)
    have hcom_eq_u : com a b = u := hinj hcom_le1 ((hu_le.trans hqCr2_le_r).trans hr1) hγu.symm
    have hbr_le : ‖br a b‖ ≤ q ^ C * r ^ 2 := by
      have heq : br a b = u - (com a b - br a b) := by rw [← hcom_eq_u]; abel
      rw [heq]
      exact (pi_norm_sub_le_max _ _).trans (max_le hu_le hcom_err_ab)
    rw [hbr_ab_norm] at hbr_le
    have hr2_eq : q ^ C * r ^ 2 = (q ^ (-(N : ℝ))) ^ 2 * (q ^ C * M ^ 2) := by
      dsimp only [r]; ring
    rw [hr2_eq] at hbr_le
    exact le_of_mul_le_mul_left hbr_le (sq_pos_of_pos ht_pos)
  -- Commutator stays in ball(s+c) whenever both arguments are in ball(s-c)
  have hcom_ball : ∀ {x y : Fin n → F}, x ∈ ball (s - c) → y ∈ ball (s - c) →
      com x y ∈ ball (s + c) := by
    intro x y hx hy
    have h1 : ‖br x y‖ ≤ q ^ (-((s + c : ℕ) : ℝ)) := by
      calc ‖br x y‖ ≤ q ^ C * (max ‖x‖ ‖y‖) ^ 2 := hbr_bound x y (hball_le_one hx) (hball_le_one hy)
        _ ≤ q ^ C * (q ^ (-((s - c : ℕ) : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_trans (norm_nonneg x) (le_max_left _ _)) (max_le hx hy) 2) hqC_pos.le
        _ = q ^ C * q ^ (-((s - c : ℕ) : ℝ)) * q ^ (-((s - c : ℕ) : ℝ)) := by ring
        _ ≤ q ^ (-((s + c : ℕ) : ℝ)) := hq_exp_quad
    have h2 : ‖com x y - br x y‖ ≤ q ^ (-((s + c : ℕ) : ℝ)) := by
      calc ‖com x y - br x y‖ ≤ q ^ C * (max ‖x‖ ‖y‖) ^ 3 :=
            hcom_err x y (hball_le_one hx) (hball_le_one hy)
        _ ≤ q ^ C * (q ^ (-((s - c : ℕ) : ℝ))) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_trans (norm_nonneg x) (le_max_left _ _)) (max_le hx hy) 3) hqC_pos.le
        _ ≤ q ^ (-((s + c : ℕ) : ℝ)) := hq_exp_cube
    have heq : com x y = (com x y - br x y) + br x y := by abel
    rw [show com x y ∈ ball (s + c) ↔ ‖com x y‖ ≤ q ^ (-((s + c : ℕ) : ℝ)) from Iff.rfl, heq]
    exact (pi_norm_add_le_max _ _).trans (max_le h2 h1)
  -- Error term π^(-2s) * ell(com x y - br x y) has norm ≤ 1 for x,y ∈ ball(s-c)
  have hcom_ell_err : ∀ {x y : Fin n → F}, x ∈ ball (s - c) → y ∈ ball (s - c) →
      ‖π ^ (-((2 * s : ℕ) : ℤ)) * ell (com x y - br x y)‖ ≤ 1 := by
    intro x y hx hy
    rw [norm_mul, norm_pi_zpow hq hπ_norm, Int.cast_neg, Int.cast_natCast, neg_neg]
    have hcube : ‖com x y - br x y‖ ≤ q ^ C * (q ^ (-((s - c : ℕ) : ℝ))) ^ 3 := by
      calc ‖com x y - br x y‖ ≤ q ^ C * (max ‖x‖ ‖y‖) ^ 3 :=
            hcom_err x y (hball_le_one hx) (hball_le_one hy)
        _ ≤ q ^ C * (q ^ (-((s - c : ℕ) : ℝ))) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_trans (norm_nonneg x) (le_max_left _ _)) (max_le hx hy) 3) hqC_pos.le
    calc q ^ ((2 * s : ℕ) : ℝ) * ‖ell (com x y - br x y)‖
        ≤ q ^ ((2 * s : ℕ) : ℝ) * (q ^ C * ‖com x y - br x y‖) :=
          mul_le_mul_of_nonneg_left (hell_bound _) (Real.rpow_nonneg hq0.le _)
      _ ≤ q ^ ((2 * s : ℕ) : ℝ) * (q ^ C * (q ^ C * (q ^ (-((s - c : ℕ) : ℝ))) ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcube hqC_pos.le) (Real.rpow_nonneg hq0.le _)
      _ ≤ 1 := by
          rw [← Real.rpow_natCast q C, ← Real.rpow_natCast (q ^ (-((s - c : ℕ) : ℝ))) 3,
            ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
          refine (rpow_mono_exp hq ?_).trans_eq (Real.rpow_zero q)
          rw [hsc_cast, Nat.cast_mul]
          have hle : (3 : ℝ) * (c : ℝ) + (3 : ℝ) * (C : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsc
          have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
          norm_num
          linarith
  -- Goal 1: V is normalized by K
  have hnorm_V : ∀ k : K, ∀ v : V, k.val * v.val * k.val⁻¹ ∈ V := by
    intro k v
    have hk_mem : k.val ∈ (K : Set G) := k.property
    have hv_mem : v.val ∈ (V : Set G) := v.property
    rw [hK] at hk_mem; rw [hV] at hv_mem
    rcases hk_mem with ⟨x, hx, hkx⟩
    rcases hv_mem with ⟨y, hy, hvy⟩
    have hy' : y ∈ ball (s - c) := hball_sub hy
    have hxy : mul x y ∈ ball (s - c) := hmul_ball hx hy'
    have hix : inv x ∈ ball (s - c) := hinv_ball hx
    set w := mul (mul x y) (inv x)
    have hw_sub : ‖w - y‖ ≤ q ^ (-((s + c : ℕ) : ℝ)) := by
      have heq : w - y = (w - mul x y - inv x) + ((mul x y - x - y) + (inv x + x)) := by abel
      rw [heq]
      exact (pi_norm_add_le_max _ _).trans (max_le (hmul_quad hxy hix)
        ((pi_norm_add_le_max _ _).trans (max_le (hmul_quad hx hy') (hinv_quad hx))))
    have hw_ball : w ∈ ball (s + c) := by
      have heq : w = (w - y) + y := by abel
      rw [show w ∈ ball (s + c) ↔ ‖w‖ ≤ q ^ (-((s + c : ℕ) : ℝ)) from Iff.rfl, heq]
      exact (pi_norm_add_le_max _ _).trans (max_le hw_sub hy)
    have hγw : γ w = k.val * v.val * k.val⁻¹ := by
      rw [hmul_γ _ _ (hball_le_one hxy) (hball_le_one hix),
        hmul_γ x y (hball_le_one hx) (hball_le_one hy'),
        hinv_γ x (hball_le_one hx), hkx, hvy]
    change k.val * v.val * k.val⁻¹ ∈ (V : Set G)
    rw [hV]
    exact ⟨w, hw_ball, hγw⟩
  -- Goal 2: χ is K-invariant
  have hχ_inv : ∀ k : K, ∀ v w : V, w.val = k.val * v.val * k.val⁻¹ → χ w = χ v := by
    intro k v w hweq
    have hk_mem : k.val ∈ (K : Set G) := k.property
    have hv_mem : v.val ∈ (V : Set G) := v.property
    rw [hK] at hk_mem; rw [hV] at hv_mem
    rcases hk_mem with ⟨x, hx, hkx⟩
    rcases hv_mem with ⟨y, hy, hvy⟩
    have hy' : y ∈ ball (s - c) := hball_sub hy
    have hc_ball : com x y ∈ ball (s + c) := hcom_ball hx hy'
    have hγc : (w * v⁻¹).val = γ (com x y) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, hweq, hcom_γ x y (hball_le_one hx) (hball_le_one hy'),
        hkx, hvy]
    have hχc : χ (w * v⁻¹) = Additive.toMul (ψ (π ^ (-((2 * s : ℕ) : ℤ)) * ell (com x y))) :=
      hχ (com x y) hc_ball (w * v⁻¹) hγc
    have hnorm_tot : ‖π ^ (-((2 * s : ℕ) : ℤ)) * ell (com x y)‖ ≤ 1 := by
      have hsplit : π ^ (-((2 * s : ℕ) : ℤ)) * ell (com x y) =
          π ^ (-((2 * s : ℕ) : ℤ)) * ell (com x y - br x y) +
          π ^ (-((2 * s : ℕ) : ℤ)) * ell (br x y) := by
        rw [map_sub]; ring
      rw [hsplit]
      have hbr_term : ‖π ^ (-((2 * s : ℕ) : ℤ)) * ell (br x y)‖ ≤ 1 := by
        rw [norm_mul, norm_pi_zpow hq hπ_norm, Int.cast_neg, Int.cast_natCast, neg_neg]
        calc q ^ ((2 * s : ℕ) : ℝ) * ‖ell (br x y)‖
            ≤ q ^ ((2 * s : ℕ) : ℝ) * (‖x‖ * ‖y‖) :=
              mul_le_mul_of_nonneg_left (hell_br x y) (Real.rpow_nonneg hq0.le _)
          _ ≤ q ^ ((2 * s : ℕ) : ℝ) * (q ^ (-((s - c : ℕ) : ℝ)) * q ^ (-((s + c : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hx hy (norm_nonneg y) (Real.rpow_nonneg hq0.le _))
                (Real.rpow_nonneg hq0.le _)
          _ = 1 := by
              rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
              have hexp : ((2 * s : ℕ) : ℝ) + (-((s - c : ℕ) : ℝ) + -((s + c : ℕ) : ℝ)) = 0 := by
                rw [hsc_cast, Nat.cast_mul, Nat.cast_add]; norm_num; ring
              rw [hexp, Real.rpow_zero]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hcom_ell_err hx hy') hbr_term)
    have h1 : χ (w * v⁻¹) = 1 := by
      rw [hχc, hψ _ hnorm_tot]
      rfl
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  -- Goal 3: Additive quotient coordinates
  have hadd_V : ∀ a b : Fin n → F, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      (γ (sc • (a + b)))⁻¹ * γ (sc • a) * γ (sc • b) ∈ V := by
    intro a b ha hb
    have hsc_norm : ‖sc‖ = q ^ (-((s - c : ℕ) : ℝ)) := norm_pi_pow hq hπ_norm (s - c)
    have hx : sc • a ∈ ball (s - c) := by
      change ‖sc • a‖ ≤ q ^ (-((s - c : ℕ) : ℝ))
      rw [norm_smul, hsc_norm]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hq0.le _) ha
    have hy : sc • b ∈ ball (s - c) := by
      change ‖sc • b‖ ≤ q ^ (-((s - c : ℕ) : ℝ))
      rw [norm_smul, hsc_norm]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hq0.le _) hb
    have hz : sc • (a + b) ∈ ball (s - c) := by
      rw [smul_add]
      change ‖sc • a + sc • b‖ ≤ q ^ (-((s - c : ℕ) : ℝ))
      exact (pi_norm_add_le_max _ _).trans (max_le hx hy)
    have hiz : inv (sc • (a + b)) ∈ ball (s - c) := hinv_ball hz
    have hmxy : mul (sc • a) (sc • b) ∈ ball (s - c) := hmul_ball hx hy
    set w := mul (inv (sc • (a + b))) (mul (sc • a) (sc • b))
    have hw_ball : w ∈ ball (s + c) := by
      have heq : w = (w - inv (sc • (a + b)) - mul (sc • a) (sc • b)) +
          ((inv (sc • (a + b)) + sc • (a + b)) + (mul (sc • a) (sc • b) - sc • a - sc • b)) := by
        rw [smul_add]; abel
      rw [show w ∈ ball (s + c) ↔ ‖w‖ ≤ q ^ (-((s + c : ℕ) : ℝ)) from Iff.rfl, heq]
      exact (pi_norm_add_le_max _ _).trans (max_le (hmul_quad hiz hmxy)
        ((pi_norm_add_le_max _ _).trans (max_le (hinv_quad hz) (hmul_quad hx hy))))
    have hγw : γ w = (γ (sc • (a + b)))⁻¹ * γ (sc • a) * γ (sc • b) := by
      rw [hmul_γ _ _ (hball_le_one hiz) (hball_le_one hmxy),
        hinv_γ _ (hball_le_one hz), hmul_γ _ _ (hball_le_one hx) (hball_le_one hy), mul_assoc]
    change (γ (sc • (a + b)))⁻¹ * γ (sc • a) * γ (sc • b) ∈ (V : Set G)
    rw [hV]
    exact ⟨w, hw_ball, hγw⟩
  -- Goal 4: Exact kernel of additive quotient map
  have hker_V : ∀ a : Fin n → F, ‖a‖ ≤ 1 →
      (γ (sc • a) ∈ V ↔ ‖a‖ ≤ q ^ (-((2 * c : ℕ) : ℝ))) := by
    intro a ha
    have hsc_norm : ‖sc‖ = q ^ (-((s - c : ℕ) : ℝ)) := norm_pi_pow hq hπ_norm (s - c)
    have hx : sc • a ∈ ball (s - c) := by
      change ‖sc • a‖ ≤ q ^ (-((s - c : ℕ) : ℝ))
      rw [norm_smul, hsc_norm]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hq0.le _) ha
    have hprod_exp : q ^ (-((s - c : ℕ) : ℝ)) * q ^ (-((2 * c : ℕ) : ℝ)) =
        q ^ (-((s + c : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hq0]
      congr 1
      rw [hsc_cast, Nat.cast_mul, Nat.cast_add]; norm_num; ring
    change γ (sc • a) ∈ (V : Set G) ↔ _
    rw [hV]
    constructor
    · rintro ⟨y, hy, hyeq⟩
      have hxy : y = sc • a := hinj (hball_le_one hy) (hball_le_one hx) hyeq
      rw [hxy] at hy
      change ‖sc • a‖ ≤ q ^ (-((s + c : ℕ) : ℝ)) at hy
      rw [norm_smul, hsc_norm, ← hprod_exp] at hy
      exact le_of_mul_le_mul_left hy (Real.rpow_pos_of_pos hq0 _)
    · intro ha_le
      refine ⟨sc • a, ?_, rfl⟩
      change ‖sc • a‖ ≤ q ^ (-((s + c : ℕ) : ℝ))
      rw [norm_smul, hsc_norm, ← hprod_exp]
      exact mul_le_mul_of_nonneg_left ha_le (Real.rpow_nonneg hq0.le _)
  -- Goal 5: Commutator in V and exact scalar commutator ratio
  have hcom_ratio : ∀ a b : Fin n → F, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      γ (sc • a) * γ (sc • b) * (γ (sc • a))⁻¹ * (γ (sc • b))⁻¹ ∈ V ∧
      ∀ v : V, v.val = γ (sc • a) * γ (sc • b) * (γ (sc • a))⁻¹ * (γ (sc • b))⁻¹ →
        χ v = Additive.toMul (ψ (π ^ (-((2 * c : ℕ) : ℤ)) * ell (br a b))) := by
    intro a b ha hb
    have hsc_norm : ‖sc‖ = q ^ (-((s - c : ℕ) : ℝ)) := norm_pi_pow hq hπ_norm (s - c)
    have hx : sc • a ∈ ball (s - c) := by
      change ‖sc • a‖ ≤ q ^ (-((s - c : ℕ) : ℝ))
      rw [norm_smul, hsc_norm]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hq0.le _) ha
    have hy : sc • b ∈ ball (s - c) := by
      change ‖sc • b‖ ≤ q ^ (-((s - c : ℕ) : ℝ))
      rw [norm_smul, hsc_norm]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hq0.le _) hb
    have hc_ball : com (sc • a) (sc • b) ∈ ball (s + c) := hcom_ball hx hy
    have hγc : γ (com (sc • a) (sc • b)) =
        γ (sc • a) * γ (sc • b) * (γ (sc • a))⁻¹ * (γ (sc • b))⁻¹ :=
      hcom_γ _ _ (hball_le_one hx) (hball_le_one hy)
    refine ⟨?_, ?_⟩
    · change _ ∈ (V : Set G)
      rw [hV]
      exact ⟨com (sc • a) (sc • b), hc_ball, hγc⟩
    · intro v hv
      have hχv := hχ (com (sc • a) (sc • b)) hc_ball v (hv.trans hγc.symm)
      rw [hχv]
      have hsplit : π ^ (-((2 * s : ℕ) : ℤ)) * ell (com (sc • a) (sc • b)) =
          π ^ (-((2 * s : ℕ) : ℤ)) * ell (com (sc • a) (sc • b) - br (sc • a) (sc • b)) +
          π ^ (-((2 * s : ℕ) : ℤ)) * ell (br (sc • a) (sc • b)) := by
        rw [map_sub]; ring
      rw [hsplit, map_add, hψ _ (hcom_ell_err hx hy), zero_add]
      congr 2
      have hbr_sc : ell (br (sc • a) (sc • b)) = (sc * sc) * ell (br a b) := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hbr_sc, ← mul_assoc]
      congr 1
      dsimp only [sc]
      rw [← pow_add, ← zpow_natCast π (s - c + (s - c)), ← zpow_add₀ hπ]
      congr 1
      omega
  -- Goal 6: Isotypic space invariance
  have hiso : ∀ (R : Type) [AddCommGroup R] [Module ℂ R] (ρ : G →* (R ≃ₗ[ℂ] R)),
      ∀ k : K, ∀ u : R, (∀ v : V, ρ v.val u = (χ v : ℂ) • u) →
        ∀ v : V, ρ v.val (ρ k.val u) = (χ v : ℂ) • (ρ k.val u) := by
    intro R _ _ ρ k u hu v
    have hw_mem : k⁻¹.val * v.val * (k⁻¹).val⁻¹ ∈ V := hnorm_V k⁻¹ v
    let w : V := ⟨k⁻¹.val * v.val * (k⁻¹).val⁻¹, hw_mem⟩
    have hv_conj : v.val = k.val * w.val * k.val⁻¹ := by
      show v.val = k.val * (k.val⁻¹ * v.val * (k.val⁻¹)⁻¹) * k.val⁻¹
      group
    have hχ_eq : χ v = χ w := hχ_inv k w v hv_conj
    have hkw : v.val * k.val = k.val * w.val := by
      rw [hv_conj]; group
    calc ρ v.val (ρ k.val u)
        = (ρ v.val * ρ k.val) u := rfl
      _ = ρ (v.val * k.val) u := by rw [map_mul]
      _ = ρ (k.val * w.val) u := by rw [hkw]
      _ = (ρ k.val * ρ w.val) u := by rw [map_mul]
      _ = ρ k.val (ρ w.val u) := rfl
      _ = ρ k.val ((χ w : ℂ) • u) := by rw [hu w]
      _ = (χ w : ℂ) • ρ k.val u := map_smul (ρ k.val) _ _
      _ = (χ v : ℂ) • ρ k.val u := by rw [hχ_eq]
  exact ⟨hnorm_V, hχ_inv, hadd_V, hker_V, hcom_ratio, hiso⟩

end Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients
