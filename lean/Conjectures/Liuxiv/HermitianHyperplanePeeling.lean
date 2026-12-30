import Mathlib

theorem Conjectures.Liuxiv.HermitianHyperplanePeeling : (∀ (F K : Type) [Field F] [Field K] [DecidableEq K] [Fintype F] [Fintype K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (d : ℕ) (Q : (Fin d → K) → K),
  Module.finrank F K = 2 → Function.Involutive σ → (∃ a, σ a ≠ a) →
  Q 0 = 0 → (∀ x, σ (Q x) = Q x) →
  let q := Fintype.card F
  let X := Fin d → K
  let Y := K × X × K
  let H := fun v : Y => v.1 * σ v.2.2 + v.2.2 * σ v.1 + Q v.2.1
  let Z := Nat.card {x : X // x ≠ 0 ∧ Q x = 0}
  let A := Nat.card {v : Y // v ≠ 0 ∧ H v = 0 ∧ v.2.2 = 0}
  let N := Nat.card {v : Y // v ≠ 0 ∧ H v = 0}
  A + 1 = q^2 * (Z + 1) ∧ N = A + (q^2 - 1) * q * q^(2*d) ∧
  ∀ (w : X → ℕ) (t : ℂ),
    (∑ v : Y, if H v = 0 then t^(w v.2.1 + if v.2.2 = 0 then 0 else 1) else 0) =
      (q : ℂ)^2 * (∑ x : X, if Q x = 0 then t^(w x) else 0) +
      ((q : ℂ)^2 - 1) * q * t * ∑ x : X, t^(w x)) := by
  intro F K _ _ _ _ _ _ σ d Q hdim hinv hnontriv hQ0 hQσ
  intro q X Y H Z A N
  classical
  have hKcard : Fintype.card K = q ^ 2 := by
    have h := Module.card_eq_pow_finrank (K := F) (V := K)
    simpa [q, hdim] using h
  have hXcard : Fintype.card X = q ^ (2 * d) := by
    simp [X, hKcard, ← pow_mul]
  let tr : K →ₗ[F] K := LinearMap.id + σ.toLinearMap
  let fix : Submodule F K := LinearMap.ker (σ.toLinearMap - LinearMap.id)
  have htr_apply : ∀ x : K, tr x = x + σ x := fun _ => rfl
  have hmem_fix : ∀ y : K, y ∈ fix ↔ σ y = y := by
    intro y
    simp [fix, LinearMap.mem_ker, sub_eq_zero]
  have htr_le : LinearMap.range tr ≤ fix := by
    rintro _ ⟨x, rfl⟩
    rw [hmem_fix, htr_apply, map_add, hinv x, add_comm]
  have halg_le : LinearMap.range (Algebra.linearMap F K) ≤ fix := by
    rintro _ ⟨f, rfl⟩
    rw [hmem_fix]
    exact σ.commutes f
  have hfin_alg : Module.finrank F (LinearMap.range (Algebra.linearMap F K)) = 1 := by
    rw [LinearMap.finrank_range_of_inj (algebraMap F K).injective, Module.finrank_self]
  have hfix_lt : fix < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rcases hnontriv with ⟨a, ha⟩
    have : a ∈ fix := by rw [htop]; trivial
    exact ha ((hmem_fix a).mp this)
  have hfin_fix_lt : Module.finrank F fix < 2 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hfix_lt
    rw [finrank_top, hdim] at hlt
    exact hlt
  have hfin_fix : Module.finrank F fix = 1 := by
    have hle := Submodule.finrank_mono halg_le
    omega
  have htr_ne : LinearMap.range tr ≠ ⊥ := by
    intro hbot
    have htr0 : ∀ x : K, x + σ x = 0 := by
      intro x
      have hx : tr x ∈ (⊥ : Submodule F K) := hbot ▸ ⟨x, rfl⟩
      simpa [htr_apply] using hx
    have h2 : (1 : K) + 1 = 0 := by simpa [map_one] using htr0 1
    have hneg : ∀ x : K, -x = x := by
      intro x
      have hx : x + x = 0 := by
        calc x + x = (1 + 1) * x := by ring
        _ = 0 := by rw [h2, zero_mul]
      exact neg_eq_iff_add_eq_zero.mpr hx
    rcases hnontriv with ⟨a, ha⟩
    have : σ a = -a := eq_neg_of_add_eq_zero_right (htr0 a)
    exact ha (this.trans (hneg a))
  have htr_eq : LinearMap.range tr = fix := by
    have hpos : 0 < Module.finrank F (LinearMap.range tr) := by
      have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr htr_ne)
      simpa using hlt
    have hle : Module.finrank F (LinearMap.range tr) ≤ Module.finrank F fix :=
      Submodule.finrank_mono htr_le
    exact Submodule.eq_of_le_of_finrank_eq htr_le (by omega)
  have hfin_ker : Module.finrank F (LinearMap.ker tr) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker tr
    rw [htr_eq, hfin_fix, hdim] at hrn
    omega
  have hker_card : Fintype.card (LinearMap.ker tr) = q := by
    have h := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker tr)
    simpa [q, hfin_ker] using h
  have hfiber_card : ∀ (b y : K), b ≠ 0 → σ y = y →
      Fintype.card {a : K // a * σ b + b * σ a = y} = q := by
    intro b y hb hy
    have hσb : σ b ≠ 0 := by
      intro h0
      exact hb (σ.injective (by simpa using h0))
    have hy_range : y ∈ LinearMap.range tr := by
      rw [htr_eq, hmem_fix]
      exact hy
    rcases hy_range with ⟨c0, hc0⟩
    have heq : {a : K // a * σ b + b * σ a = y} ≃ LinearMap.ker tr :=
      { toFun := fun a =>
          ⟨a.1 * σ b - c0, by
            rw [LinearMap.mem_ker, map_sub, hc0, sub_eq_zero, htr_apply, map_mul, hinv b]
            simpa [mul_comm] using a.2⟩
        invFun := fun k =>
          ⟨(c0 + k.1) * (σ b)⁻¹, by
            have hk : tr k.1 = 0 := k.2
            have h1 : (c0 + k.1) * (σ b)⁻¹ * σ b = c0 + k.1 := by
              rw [mul_assoc, inv_mul_cancel₀ hσb, mul_one]
            calc (c0 + k.1) * (σ b)⁻¹ * σ b + b * σ ((c0 + k.1) * (σ b)⁻¹)
                = (c0 + k.1) * (σ b)⁻¹ * σ b + σ ((c0 + k.1) * (σ b)⁻¹) * σ (σ b) := by
                  rw [hinv b, mul_comm b]
              _ = (c0 + k.1) * (σ b)⁻¹ * σ b + σ ((c0 + k.1) * (σ b)⁻¹ * σ b) := by
                  rw [← map_mul]
              _ = tr ((c0 + k.1) * (σ b)⁻¹ * σ b) := rfl
              _ = tr (c0 + k.1) := by rw [h1]
              _ = tr c0 + tr k.1 := map_add tr c0 k.1
              _ = y := by rw [hc0, hk, add_zero]⟩
        left_inv := fun a => by
          ext
          simp [add_sub_cancel, hσb]
        right_inv := fun k => by
          ext
          simp [hσb] }
    rw [Fintype.card_congr heq, hker_card]
  have hfiber_sum : ∀ (b : K) (x : X), b ≠ 0 →
      (Finset.univ.filter (fun a : K => a * σ b + b * σ a + Q x = 0)).card = q := by
    intro b x hb
    have h1 : (Finset.univ.filter (fun a : K => a * σ b + b * σ a + Q x = 0)).card =
        Fintype.card {a : K // a * σ b + b * σ a = -Q x} := by
      rw [Fintype.card_subtype]
      congr 1
      ext a
      simp [eq_neg_iff_add_eq_zero]
    rw [h1]
    exact hfiber_card b (-Q x) hb (by rw [map_neg, hQσ x])
  have hA1 : A + 1 = q ^ 2 * (Z + 1) := by
    have h0H : H (0 : Y) = 0 := by simp [H, hQ0]
    have hA_eq : (Finset.univ.filter (fun v : Y => H v = 0 ∧ v.2.2 = 0)).card = A + 1 := by
      have hins : Finset.univ.filter (fun v : Y => H v = 0 ∧ v.2.2 = 0) =
          insert 0 (Finset.univ.filter (fun v : Y => v ≠ 0 ∧ H v = 0 ∧ v.2.2 = 0)) := by
        ext v
        by_cases hv : v = 0 <;> simp [hv, h0H]
      rw [hins, Finset.card_insert_of_notMem (by simp)]
      have hcardA : A = (Finset.univ.filter (fun v : Y => v ≠ 0 ∧ H v = 0 ∧ v.2.2 = 0)).card := by
        rw [show A = Nat.card {v : Y // v ≠ 0 ∧ H v = 0 ∧ v.2.2 = 0} from rfl,
          Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hcardA]
    have hZ_eq : (Finset.univ.filter (fun x : X => Q x = 0)).card = Z + 1 := by
      have hins : Finset.univ.filter (fun x : X => Q x = 0) =
          insert 0 (Finset.univ.filter (fun x : X => x ≠ 0 ∧ Q x = 0)) := by
        ext x
        by_cases hx : x = 0 <;> simp [hx, hQ0]
      rw [hins, Finset.card_insert_of_notMem (by simp)]
      have hcardZ : Z = (Finset.univ.filter (fun x : X => x ≠ 0 ∧ Q x = 0)).card := by
        rw [show Z = Nat.card {x : X // x ≠ 0 ∧ Q x = 0} from rfl,
          Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hcardZ]
    have heq : {v : Y // H v = 0 ∧ v.2.2 = 0} ≃ K × {x : X // Q x = 0} :=
      { toFun := fun v => (v.1.1, ⟨v.1.2.1, by simpa [H, v.2.2] using v.2.1⟩)
        invFun := fun p => ⟨(p.1, p.2.1, 0), by simp [H, p.2.2]⟩
        left_inv := fun v => by
          rcases v with ⟨⟨a, x, b⟩, hv1, hv2⟩
          simp at hv2
          subst hv2
          rfl
        right_inv := fun p => by rfl }
    rw [← hA_eq, ← Fintype.card_subtype, Fintype.card_congr heq,
      Fintype.card_prod, hKcard, Fintype.card_subtype, hZ_eq]
  have hN_eq : N = A + (q ^ 2 - 1) * q * q ^ (2 * d) := by
    have hcardN : N = (Finset.univ.filter (fun v : Y => v ≠ 0 ∧ H v = 0)).card := by
      rw [show N = Nat.card {v : Y // v ≠ 0 ∧ H v = 0} from rfl,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcardA : A = (Finset.univ.filter (fun v : Y => v ≠ 0 ∧ H v = 0 ∧ v.2.2 = 0)).card := by
      rw [show A = Nat.card {v : Y // v ≠ 0 ∧ H v = 0 ∧ v.2.2 = 0} from rfl,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsplit : Finset.univ.filter (fun v : Y => v ≠ 0 ∧ H v = 0) =
        Finset.univ.filter (fun v : Y => v ≠ 0 ∧ H v = 0 ∧ v.2.2 = 0) ∪
        Finset.univ.filter (fun v : Y => H v = 0 ∧ v.2.2 ≠ 0) := by
      ext v
      by_cases hb : v.2.2 = 0
      · simp [hb]
      · have hv0 : v ≠ 0 := by intro h; exact hb (by simp [h])
        simp [hb, hv0]
    have hdisj : Disjoint
        (Finset.univ.filter (fun v : Y => v ≠ 0 ∧ H v = 0 ∧ v.2.2 = 0))
        (Finset.univ.filter (fun v : Y => H v = 0 ∧ v.2.2 ≠ 0)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.2 h1.2.2
    have hB : (Finset.univ.filter (fun v : Y => H v = 0 ∧ v.2.2 ≠ 0)).card =
        (q ^ 2 - 1) * q * q ^ (2 * d) := by
      have hsum' : (Finset.univ.filter (fun v : Y => H v = 0 ∧ v.2.2 ≠ 0)).card =
          ∑ b ∈ Finset.univ.erase (0 : K), ∑ x : X, q := by
        rw [Finset.card_filter]
        have hreorder : (∑ v : Y, if H v = 0 ∧ v.2.2 ≠ 0 then 1 else 0) =
            ∑ b : K, ∑ x : X, ∑ a : K, if b ≠ 0 ∧ a * σ b + b * σ a + Q x = 0 then 1 else 0 := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          calc ∑ a : K, ∑ x : X, ∑ b : K, (if H (a, x, b) = 0 ∧ b ≠ 0 then 1 else 0)
              = ∑ a : K, ∑ b : K, ∑ x : X, (if H (a, x, b) = 0 ∧ b ≠ 0 then 1 else 0) := by
                apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
            _ = ∑ b : K, ∑ a : K, ∑ x : X, (if H (a, x, b) = 0 ∧ b ≠ 0 then 1 else 0) :=
                Finset.sum_comm
            _ = ∑ b : K, ∑ x : X, ∑ a : K, (if b ≠ 0 ∧ a * σ b + b * σ a + Q x = 0 then 1 else 0) := by
                apply Finset.sum_congr rfl; intro b _
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro x _
                apply Finset.sum_congr rfl; intro a _
                simp [H, and_comm]
        rw [hreorder, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero, zero_add]
        apply Finset.sum_congr rfl; intro b hb
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
        apply Finset.sum_congr rfl; intro x _
        simp only [hb0, not_false_eq_true, true_and]
        rw [← Finset.card_filter]
        exact hfiber_sum b x hb0
      rw [hsum']
      simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
        Finset.card_univ, hKcard, hXcard]
      ring
    rw [hcardN, hsplit, Finset.card_union_of_disjoint hdisj, ← hcardA, hB]
  refine ⟨hA1, hN_eq, ?_⟩
  intro w t
  have hreorder :
      (∑ v : Y, if H v = 0 then t ^ (w v.2.1 + if v.2.2 = 0 then 0 else 1) else 0) =
      ∑ b : K, ∑ x : X, ∑ a : K,
        if a * σ b + b * σ a + Q x = 0 then t ^ (w x + if b = 0 then 0 else 1) else 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    calc ∑ a : K, ∑ x : X, ∑ b : K, (if H (a, x, b) = 0 then t ^ (w x + if b = 0 then 0 else 1) else 0)
        = ∑ a : K, ∑ b : K, ∑ x : X, (if H (a, x, b) = 0 then t ^ (w x + if b = 0 then 0 else 1) else 0) := by
          apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ b : K, ∑ a : K, ∑ x : X, (if H (a, x, b) = 0 then t ^ (w x + if b = 0 then 0 else 1) else 0) :=
          Finset.sum_comm
      _ = ∑ b : K, ∑ x : X, ∑ a : K, (if a * σ b + b * σ a + Q x = 0 then t ^ (w x + if b = 0 then 0 else 1) else 0) := by
          apply Finset.sum_congr rfl; intro b _
          exact Finset.sum_comm
  rw [hreorder, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  have hzero :
      (∑ x : X, ∑ a : K,
        if a * σ (0 : K) + (0 : K) * σ a + Q x = 0 then t ^ (w x + if (0 : K) = 0 then 0 else 1) else 0) =
      (q : ℂ) ^ 2 * ∑ x : X, if Q x = 0 then t ^ w x else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    simp [hKcard]
  have hnz :
      (∑ b ∈ Finset.univ.erase (0 : K), ∑ x : X, ∑ a : K,
        if a * σ b + b * σ a + Q x = 0 then t ^ (w x + if b = 0 then 0 else 1) else 0) =
      ((q : ℂ) ^ 2 - 1) * q * t * ∑ x : X, t ^ w x := by
    have hinner : ∀ b ∈ Finset.univ.erase (0 : K),
        (∑ x : X, ∑ a : K,
          if a * σ b + b * σ a + Q x = 0 then t ^ (w x + if b = 0 then 0 else 1) else 0) =
        (q : ℂ) * t * ∑ x : X, t ^ w x := by
      intro b hb
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      simp only [hb0, ↓reduceIte, pow_add, pow_one]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfiber_sum b x hb0]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ, hKcard]
    have hq2 : 1 ≤ q ^ 2 := by
      rw [← hKcard]
      exact Fintype.card_pos
    rw [Nat.cast_sub hq2]
    push_cast
    ring
  rw [hzero, hnz]
