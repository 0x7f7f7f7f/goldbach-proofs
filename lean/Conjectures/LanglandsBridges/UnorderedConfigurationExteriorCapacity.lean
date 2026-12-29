import Mathlib
namespace UCECAux
open BigOperators Matrix
open scoped Classical
private lemma even_of_skew_det_ne_zero {K : Type} [Field K] [CharZero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hdet : A.det ≠ 0)
    (hskew : ∀ u v : Fin n, A u v = -A v u) : Even n := by
  have htr : Aᵀ = -A := by
    ext u v; simpa using hskew v u
  have heq : A.det = (-1 : K) ^ n * A.det := by
    calc A.det = Aᵀ.det := (Matrix.det_transpose A).symm
      _ = (-A).det := by rw [htr]
      _ = (-1 : K) ^ Fintype.card (Fin n) * A.det := Matrix.det_neg A
      _ = (-1 : K) ^ n * A.det := by simp
  have hpow : (-1 : K) ^ n = 1 :=
    mul_right_cancel₀ hdet (by simpa using heq.symm)
  by_contra hnot
  have hodd : Odd n := Nat.not_even_iff_odd.mp hnot
  rw [hodd.neg_one_pow] at hpow
  have : (2 : K) = 0 := by linear_combination -hpow
  exact (by norm_num : (2 : K) ≠ 0) this
private lemma cap_term_le (g : ℕ) (k : Fin 3) (r b c e : ℕ) (hb : 2 * r * (g - 1) ≤ b)
    (he : k ≠ 0 → e = 0) (heven : k = 1 → Even b) :
    (c + e) * r * (g - 1) ≤
      if k = 0 then b * max c e
      else if k = 1 then c * b / 2
      else if c = 1 then b else c * (b / 2) + b % 2 := by
  by_cases hk0 : k = 0
  · subst hk0; simp only [ite_true]
    have h1 : c + e ≤ 2 * max c e := by omega
    calc (c + e) * r * (g - 1)
        = (c + e) * (r * (g - 1)) := by ring
      _ ≤ (2 * max c e) * (r * (g - 1)) := Nat.mul_le_mul_right _ h1
      _ = (2 * r * (g - 1)) * max c e := by ring
      _ ≤ b * max c e := Nat.mul_le_mul_right _ hb
  · simp only [hk0, ite_false]
    have he0 : e = 0 := he hk0
    subst he0; simp only [add_zero]
    rw [mul_assoc] at hb
    by_cases hk1 : k = 1
    · subst hk1; simp only [ite_true]
      obtain ⟨m, hm⟩ := heven rfl
      have hrm : r * (g - 1) ≤ m := by omega
      have hdiv : c * b / 2 = c * m := by
        rw [hm, show c * (m + m) = 2 * (c * m) by ring]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [hdiv, mul_assoc]
      exact Nat.mul_le_mul_left c hrm
    · simp only [hk1, ite_false]
      by_cases hc1 : c = 1
      · subst hc1; simp only [ite_true, one_mul]; omega
      · simp only [hc1, ite_false]
        have hrm : r * (g - 1) ≤ b / 2 := by omega
        calc c * r * (g - 1) = c * (r * (g - 1)) := by ring
          _ ≤ c * (b / 2) := Nat.mul_le_mul_left c hrm
          _ ≤ c * (b / 2) + b % 2 := Nat.le_add_right _ _
private def symInv (n : ℕ) (u : Fin n) : Fin n :=
  if h0 : u.val % 2 = 0 then
    if h1 : u.val + 1 < n then ⟨u.val + 1, h1⟩ else u
  else
    ⟨u.val - 1, by omega⟩
private lemma symInv_involutive (n : ℕ) (u : Fin n) : symInv n (symInv n u) = u := by
  ext
  unfold symInv
  by_cases h0 : u.val % 2 = 0
  · by_cases h1 : u.val + 1 < n
    · have hne : (u.val + 1) % 2 ≠ 0 := by omega
      simp [h0, h1, hne]
    · simp [h0, h1]
  · have h1 : (u.val - 1) % 2 = 0 := by omega
    have h2 : u.val - 1 + 1 < n := by omega
    simp [h0, h1, h2]; omega
private lemma symInv_eq_self_iff (n : ℕ) (u : Fin n) :
    symInv n u = u ↔ u.val + 1 = n ∧ n % 2 = 1 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    unfold symInv at hv
    by_cases h0 : u.val % 2 = 0
    · by_cases h1 : u.val + 1 < n
      · simp [h0, h1] at hv
      · omega
    · simp [h0] at hv; omega
  · rintro ⟨hu, hn⟩
    ext
    unfold symInv
    have h0 : u.val % 2 = 0 := by omega
    have h1 : ¬ u.val + 1 < n := by omega
    simp [h0, h1]
private lemma symInv_mod_ne_of_lt {n : ℕ} {u : Fin n} (h : u.val + 1 < n ∨ n % 2 = 0) :
    (symInv n u).val % 2 ≠ u.val % 2 := by
  unfold symInv
  by_cases h0 : u.val % 2 = 0
  · have h1 : u.val + 1 < n := by omega
    simp [h0, h1]; omega
  · simp [h0]; omega
private def stdSymp (K : Type) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun u w =>
    if u.val % 2 = 0 ∧ w.val = u.val + 1 then 1
    else if u.val % 2 = 1 ∧ u.val = w.val + 1 then -1
    else 0
private def stdHyp (K : Type) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun u w => if symInv n u = w then 1 else 0
private lemma stdHyp_symm (K : Type) [Field K] (n : ℕ) (u w : Fin n) :
    stdHyp K n u w = stdHyp K n w u := by
  simp only [stdHyp, Matrix.of_apply]
  have hiff : symInv n u = w ↔ symInv n w = u := by
    constructor
    · rintro rfl; exact symInv_involutive n u
    · rintro rfl; exact symInv_involutive n w
  by_cases h : symInv n u = w
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]
private lemma dot_mulVec_eq {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (x y : Fin n → K) :
    dotProduct x (A *ᵥ y) = ∑ u : Fin n, ∑ w : Fin n, x u * A u w * y w := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
private lemma dot_mulVec_congr {K : Type} [Field K] {n : ℕ}
    (A S : Matrix (Fin n) (Fin n) K) (p q : Fin n) :
    (Sᵀ * A * S) p q = dotProduct (fun r => S r p) (A *ᵥ (fun s => S s q)) := by
  rw [dot_mulVec_eq]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
private lemma exists_skew_congruence {K : Type} [Field K] [CharZero K] :
    ∀ k : ℕ, ∀ A : Matrix (Fin (2 * k)) (Fin (2 * k)) K,
      A.det ≠ 0 → (∀ u v, A u v = -A v u) →
      ∃ S : Matrix (Fin (2 * k)) (Fin (2 * k)) K,
        IsUnit S.det ∧ Sᵀ * A * S = stdSymp K (2 * k) := by
  intro k
  induction k with
  | zero =>
    intro A _ _
    refine ⟨1, by simp, ?_⟩
    ext u; exact Fin.elim0 u
  | succ k ih =>
    intro A hdet hskew
    let n := 2 * (k + 1)
    let B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K :=
      LinearMap.mk₂ K (fun x y => dotProduct x (A *ᵥ y))
        (fun x₁ x₂ y => add_dotProduct x₁ x₂ _)
        (fun a x y => smul_dotProduct a x _)
        (fun x y₁ y₂ => by rw [Matrix.mulVec_add, dotProduct_add])
        (fun a x y => by rw [Matrix.mulVec_smul, dotProduct_smul])
    have hB_skew : ∀ x y, B x y = -B y x := by
      intro x y
      change dotProduct x (A *ᵥ y) = -dotProduct y (A *ᵥ x)
      rw [dot_mulVec_eq, dot_mulVec_eq, ← Finset.sum_neg_distrib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w _ => by rw [hskew u w]; ring
    have hB_self : ∀ x, B x x = 0 := by
      intro x; have h := hB_skew x x; have : (2 : K) * B x x = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hB_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0 := by
      intro x hx
      have hAT : Aᵀ *ᵥ x = 0 := by
        ext j
        have := hx (Pi.single j 1)
        change dotProduct x (A *ᵥ Pi.single j 1) = 0 at this
        rw [dot_mulVec_eq] at this
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_comm] using this
      have hinv : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hdet.isUnit
      have hmul : Aᵀ⁻¹ *ᵥ (Aᵀ *ᵥ x) = 0 := by rw [hAT, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec] at hmul
      exact hmul
    let v₀ : Fin n → K := Pi.single ⟨0, by omega⟩ 1
    have hv0_ne : v₀ ≠ 0 := fun h => by
      have := congrFun h ⟨0, by omega⟩; simp [v₀] at this
    have hex_v1 : ∃ w, B v₀ w ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0_ne (hB_nondeg v₀ hall)
    obtain ⟨w₁, hw₁⟩ := hex_v1
    let v₁ : Fin n → K := (B v₀ w₁)⁻¹ • w₁
    have h01 : B v₀ v₁ = 1 := by
      change B v₀ ((B v₀ w₁)⁻¹ • w₁) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw₁]
    have h10 : B v₁ v₀ = -1 := by rw [hB_skew, h01]
    have h00 : B v₀ v₀ = 0 := hB_self v₀
    have h11 : B v₁ v₁ = 0 := hB_self v₁
    let ψ : (Fin n → K) →ₗ[K] (Fin 2 → K) :=
      { toFun := fun y => ![B v₀ y, B v₁ y]
        map_add' := fun y₁ y₂ => by
          ext i; cases i using Fin.cases with
          | zero => simp [map_add]
          | succ j => have : j = 0 := Fin.eq_zero j; subst this; simp [map_add]
        map_smul' := fun a y => by
          ext i; cases i using Fin.cases with
          | zero => simp [map_smul]
          | succ j => have : j = 0 := Fin.eq_zero j; subst this; simp [map_smul] }
    have hsurj : Function.Surjective ψ := by
      intro a
      refine ⟨a 0 • v₁ - a 1 • v₀, ?_⟩
      ext i; cases i using Fin.cases with
      | zero => simp [ψ, map_sub, map_smul, h01, h10, h00, h11]
      | succ j => have : j = 0 := Fin.eq_zero j; subst this; simp [ψ, map_sub, map_smul, h01, h10, h00, h11]
    have hker_dim : Module.finrank K ↥(LinearMap.ker ψ) = 2 * k := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h1
      simp only [Module.finrank_fin_fun] at h1
      omega
    let eW : (Fin (2 * k) → K) ≃ₗ[K] ↥(LinearMap.ker ψ) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hker_dim, Module.finrank_fin_fun])
    have heW_mem : ∀ x, B v₀ (eW x).1 = 0 ∧ B v₁ (eW x).1 = 0 := by
      intro x
      have hk : ![B v₀ (eW x).1, B v₁ (eW x).1] = 0 := LinearMap.mem_ker.mp (eW x).2
      exact ⟨by simpa using congrFun hk 0, by simpa using congrFun hk 1⟩
    let A' : Matrix (Fin (2 * k)) (Fin (2 * k)) K :=
      Matrix.of fun p q => B (eW (Pi.single p 1)).1 (eW (Pi.single q 1)).1
    have hA'_eq : ∀ x y : Fin (2 * k) → K, dotProduct x (A' *ᵥ y) = B (eW x).1 (eW y).1 := by
      intro x y
      have hx : x = ∑ p : Fin (2 * k), x p • Pi.single p 1 := by
        ext p; simp [Finset.sum_apply, Pi.single_apply]
      have hy : y = ∑ q : Fin (2 * k), y q • Pi.single q 1 := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, hy]
      rw [map_sum, Submodule.coe_sum, map_sum, LinearMap.sum_apply, dot_mulVec_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply,
        map_sum, Submodule.coe_sum, map_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, Submodule.coe_smul_of_tower, map_smul, smul_eq_mul]
      simp only [A', Matrix.of_apply]; ring
    have hA'_skew : ∀ p q, A' p q = -A' q p := fun p q => hB_skew _ _
    have hA'_det : A'.det ≠ 0 := by
      intro h0
      obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      apply hy_ne
      have hzero : ∀ z : Fin n → K, B (eW y).1 z = 0 := by
        intro z
        let z0 : Fin n → K := B v₀ z • v₁ - B v₁ z • v₀
        let z' : Fin n → K := z - z0
        have hz'mem : z' ∈ LinearMap.ker ψ := by
          rw [LinearMap.mem_ker]; ext i
          cases i using Fin.cases with
          | zero => simp [ψ, z', z0, map_sub, map_smul, h01, h10, h00, h11]
          | succ j =>
            have : j = 0 := Fin.eq_zero j; subst this
            simp [ψ, z', z0, map_sub, map_smul, h01, h10, h00, h11]
        have hz_eq : z = (eW (eW.symm ⟨z', hz'mem⟩)).1 + z0 := by
          simp [z', eW.apply_symm_apply]
        have hBz' : B (eW y).1 (eW (eW.symm ⟨z', hz'mem⟩)).1 = 0 := by
          rw [← hA'_eq,
            show dotProduct y (A' *ᵥ eW.symm ⟨z', hz'mem⟩) =
              -dotProduct (eW.symm ⟨z', hz'mem⟩) (A' *ᵥ y) by
              rw [dot_mulVec_eq, dot_mulVec_eq, ← Finset.sum_neg_distrib, Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun w _ => by rw [hA'_skew u w]; ring,
            hy0]; simp
        have hBz0 : B (eW y).1 z0 = 0 := by
          simp only [z0, map_sub, map_smul, smul_eq_mul]
          rw [hB_skew (eW y).1 v₁, (heW_mem y).2, hB_skew (eW y).1 v₀, (heW_mem y).1]
          simp
        rw [hz_eq, map_add, hBz', hBz0, add_zero]
      exact eW.injective (Subtype.ext (by simpa using hB_nondeg (eW y).1 hzero))
    obtain ⟨S', hS'det, hS'eq⟩ := ih A' hA'_det hA'_skew
    let u : Fin n → Fin n → K := fun c =>
      if h : c.val = 0 then v₀
      else if h1 : c.val = 1 then v₁
      else (eW (fun q => S' q ⟨c.val - 2, by omega⟩)).1
    let S : Matrix (Fin n) (Fin n) K := Matrix.of fun r c => u c r
    have hu_eq0 : ∀ c : Fin n, c.val = 0 → u c = v₀ := fun c h => by simp only [u, dif_pos h]
    have hu_eq1 : ∀ c : Fin n, c.val = 1 → u c = v₁ := fun c h => by
      have h0 : c.val ≠ 0 := by omega
      simp only [u, dif_neg h0, dif_pos h]
    have hu_ge2 : ∀ (c : Fin n) (_ : c.val ≠ 0) (_ : c.val ≠ 1),
        u c = (eW (fun q => S' q ⟨c.val - 2, by have := c.isLt; dsimp only [n] at this; omega⟩)).1 :=
      fun c h0 h1 => by simp only [u, dif_neg h0, dif_neg h1]
    have hS_eq : Sᵀ * A * S = stdSymp K n := by
      ext c₁ c₂
      rw [dot_mulVec_congr]
      change B (u c₁) (u c₂) = stdSymp K n c₁ c₂
      by_cases h10' : c₁.val = 0
      · by_cases h20 : c₂.val = 0
        · rw [hu_eq0 c₁ h10', hu_eq0 c₂ h20, h00]; simp [stdSymp, h10', h20]
        · by_cases h21 : c₂.val = 1
          · rw [hu_eq0 c₁ h10', hu_eq1 c₂ h21, h01]; simp [stdSymp, h10', h21]
          · rw [hu_eq0 c₁ h10', hu_ge2 c₂ h20 h21, (heW_mem _).1]; simp [stdSymp, h10', h21]
      · by_cases h11' : c₁.val = 1
        · by_cases h20 : c₂.val = 0
          · rw [hu_eq1 c₁ h11', hu_eq0 c₂ h20, h10]; simp [stdSymp, h11', h20]
          · by_cases h21 : c₂.val = 1
            · rw [hu_eq1 c₁ h11', hu_eq1 c₂ h21, h11]; simp [stdSymp, h11', h21]
            · rw [hu_eq1 c₁ h11', hu_ge2 c₂ h20 h21, (heW_mem _).2]
              simp only [stdSymp, Matrix.of_apply, h11', show ¬ (1 : ℕ) % 2 = 0 by omega,
                show ¬ (1 : ℕ) = c₂.val + 1 by omega, false_and, and_false, ite_false]
        · by_cases h20 : c₂.val = 0
          · rw [hu_ge2 c₁ h10' h11', hu_eq0 c₂ h20, hB_skew, (heW_mem _).1, neg_zero]
            simp only [stdSymp, Matrix.of_apply, h20, show ¬ (0 : ℕ) = c₁.val + 1 by omega,
              show ¬ c₁.val = 0 + 1 by omega, and_false, ite_false]
          · by_cases h21 : c₂.val = 1
            · rw [hu_ge2 c₁ h10' h11', hu_eq1 c₂ h21, hB_skew, (heW_mem _).2, neg_zero]
              simp only [stdSymp, Matrix.of_apply, h21]; split_ifs <;> first | rfl | omega
            · rw [hu_ge2 c₁ h10' h11', hu_ge2 c₂ h20 h21, ← hA'_eq, ← dot_mulVec_congr, hS'eq]
              simp only [stdSymp, Matrix.of_apply]; split_ifs <;> first | rfl | omega
    have hS_det : IsUnit S.det := by
      have hinj : ∀ x, S *ᵥ x = 0 → x = 0 := by
        intro x hx
        have hsum : S *ᵥ x = x ⟨0, by omega⟩ • v₀ + x ⟨1, by omega⟩ • v₁ +
            (eW (S' *ᵥ (fun q : Fin (2 * k) => x ⟨q.val + 2, by omega⟩))).1 := by
          ext r
          simp only [Matrix.mulVec, dotProduct, S, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro h; simp at h
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0.symm, Finset.mem_univ _⟩)]
          have hu0 : u ⟨0, by omega⟩ r = v₀ r := congrFun (hu_eq0 ⟨0, by omega⟩ rfl) r
          have hu1 : u ⟨1, by omega⟩ r = v₁ r := congrFun (hu_eq1 ⟨1, by omega⟩ rfl) r
          rw [hu0, hu1, ← add_assoc]
          rw [show v₀ r * x ⟨0, by omega⟩ + v₁ r * x ⟨1, by omega⟩ =
              x ⟨0, by omega⟩ * v₀ r + x ⟨1, by omega⟩ * v₁ r by ring]
          congr 1
          have htail : ∑ c ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, u c r * x c =
              ∑ q : Fin (2 * k), (eW (fun s => S' s q)).1 r * x ⟨q.val + 2, by omega⟩ := by
            refine (Finset.sum_bij (fun (q : Fin (2 * k)) _ => (⟨q.val + 2, by omega⟩ : Fin n))
              ?_ ?_ ?_ ?_).symm
            · intro q _
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
              · intro h; have := congrArg Fin.val h; dsimp only at this; omega
              · intro h; have := congrArg Fin.val h; dsimp only at this; omega
            · intro q₁ _ q₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
            · intro c hc
              have hc1 := Finset.mem_erase.mp hc
              have hc0 := Finset.mem_erase.mp hc1.2
              have hne1 : c.val ≠ 1 := fun h => hc1.1 (Fin.ext h)
              have hne0 : c.val ≠ 0 := fun h => hc0.1 (Fin.ext h)
              exact ⟨⟨c.val - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
            · intro q _; simp [u]
          rw [htail]
          have hlin : S' *ᵥ (fun q : Fin (2 * k) => x ⟨q.val + 2, by omega⟩) =
              ∑ q : Fin (2 * k), x ⟨q.val + 2, by omega⟩ • (fun s => S' s q) := by
            ext s; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
          rw [hlin, map_sum, Submodule.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [hsum] at hx
        have hx1 : x ⟨1, by omega⟩ = 0 := by
          have h := congrArg (B v₀) hx
          rw [map_add, map_add, map_smul, map_smul, h00, h01, (heW_mem _).1, map_zero] at h
          simpa using h
        have hx0 : x ⟨0, by omega⟩ = 0 := by
          have h := congrArg (B v₁) hx
          rw [(B v₁).map_add, (B v₁).map_add, (B v₁).map_smul, (B v₁).map_smul,
            h10, h11, (heW_mem _).2, (B v₁).map_zero] at h
          simpa using h
        rw [hx0, hx1, zero_smul, zero_smul, add_zero, zero_add] at hx
        have hS'x : S' *ᵥ (fun q : Fin (2 * k) => x ⟨q.val + 2, by omega⟩) = 0 :=
          eW.injective (Subtype.ext (by simpa using hx))
        have htail0 : (fun q : Fin (2 * k) => x ⟨q.val + 2, by omega⟩) = 0 := by
          have h := congrArg (S'⁻¹ *ᵥ ·) hS'x
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS'det, Matrix.one_mulVec,
            Matrix.mulVec_zero] at h
          exact h
        ext c
        by_cases h0 : c.val = 0
        · have : c = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hx0]; rfl
        · by_cases h1 : c.val = 1
          · have : c = ⟨1, by omega⟩ := Fin.ext h1; rw [this, hx1]; rfl
          · have := congrFun htail0 ⟨c.val - 2, by omega⟩
            have hc_eq : (⟨c.val - 2 + 2, by omega⟩ : Fin n) = c := Fin.ext (by dsimp only; omega)
            simpa [hc_eq] using this
      have hne : S.det ≠ 0 := fun h0 => by
        obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        exact hx_ne (hinj x hx0)
      exact hne.isUnit
    exact ⟨S, hS_det, hS_eq⟩
private lemma exists_sym_diag_one {K : Type} [Field K] [CharZero K] [IsAlgClosed K] :
    ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) K,
      A.det ≠ 0 → (∀ u v, A u v = A v u) →
      ∃ S : Matrix (Fin n) (Fin n) K,
        IsUnit S.det ∧ Sᵀ * A * S = (1 : Matrix (Fin n) (Fin n) K) := by
  intro n
  induction n with
  | zero =>
    intro A _ _
    refine ⟨1, by simp, ?_⟩
    ext u; exact Fin.elim0 u
  | succ n ih =>
    intro A hdet hsym
    let B : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K) →ₗ[K] K :=
      LinearMap.mk₂ K (fun x y => dotProduct x (A *ᵥ y))
        (fun x₁ x₂ y => add_dotProduct x₁ x₂ _)
        (fun a x y => smul_dotProduct a x _)
        (fun x y₁ y₂ => by rw [Matrix.mulVec_add, dotProduct_add])
        (fun a x y => by rw [Matrix.mulVec_smul, dotProduct_smul])
    have hB_sym : ∀ x y, B x y = B y x := by
      intro x y
      change dotProduct x (A *ᵥ y) = dotProduct y (A *ᵥ x)
      rw [dot_mulVec_eq, dot_mulVec_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
        rw [hsym u w]; ring
    have hB_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0 := by
      intro x hx
      have hAT : Aᵀ *ᵥ x = 0 := by
        ext j
        have := hx (Pi.single j 1)
        change dotProduct x (A *ᵥ Pi.single j 1) = 0 at this
        rw [dot_mulVec_eq] at this
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_comm] using this
      have hinv : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hdet.isUnit
      have hmul : Aᵀ⁻¹ *ᵥ (Aᵀ *ᵥ x) = 0 := by rw [hAT, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec] at hmul
      exact hmul
    have hex_q : ∃ w, B w w ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∀ y : Fin (n + 1) → K, B (Pi.single 0 1) y = 0 := by
        intro y
        let e0 : Fin (n + 1) → K := Pi.single 0 1
        have hpol : B (e0 + y) (e0 + y) = 0 := hall _
        rw [B.map_add, LinearMap.add_apply, (B e0).map_add, (B y).map_add,
          hall _, hall _, hB_sym y e0] at hpol
        have h2 : (2 : K) * B e0 y = 0 := by linear_combination hpol
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have := hB_nondeg (Pi.single 0 1) h0
      have h1 := congrFun this 0; simp at h1
    obtain ⟨w₀, hw₀⟩ := hex_q
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (B w₀ w₀) (by norm_num : 0 < 2)
    have hα_ne : α ≠ 0 := fun h => by rw [h] at hα; simp at hα; exact hw₀ hα.symm
    let v₀ : Fin (n + 1) → K := α⁻¹ • w₀
    have h00 : B v₀ v₀ = 1 := by
      change B (α⁻¹ • w₀) (α⁻¹ • w₀) = 1
      rw [B.map_smul, LinearMap.smul_apply, (B w₀).map_smul, ← hα]; simp only [smul_eq_mul]
      field_simp [hα_ne]
    let φ : (Fin (n + 1) → K) →ₗ[K] K := B v₀
    have hsurj : Function.Surjective φ := fun a => ⟨a • v₀, by simp [φ, map_smul, h00]⟩
    have hker_dim : Module.finrank K ↥(LinearMap.ker φ) = n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h1
      simp only [Module.finrank_fin_fun, Module.finrank_self] at h1
      omega
    let eW : (Fin n → K) ≃ₗ[K] ↥(LinearMap.ker φ) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hker_dim, Module.finrank_fin_fun])
    have heW_mem : ∀ x, B v₀ (eW x).1 = 0 := fun x => LinearMap.mem_ker.mp (eW x).2
    let A' : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun p q => B (eW (Pi.single p 1)).1 (eW (Pi.single q 1)).1
    have hA'_eq : ∀ x y : Fin n → K, dotProduct x (A' *ᵥ y) = B (eW x).1 (eW y).1 := by
      intro x y
      have hx : x = ∑ p : Fin n, x p • Pi.single p 1 := by
        ext p; simp [Finset.sum_apply, Pi.single_apply]
      have hy : y = ∑ q : Fin n, y q • Pi.single q 1 := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, hy]
      rw [map_sum, Submodule.coe_sum, map_sum, LinearMap.sum_apply, dot_mulVec_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply,
        map_sum, Submodule.coe_sum, map_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, Submodule.coe_smul_of_tower, map_smul, smul_eq_mul]
      simp only [A', Matrix.of_apply]; ring
    have hA'_sym : ∀ p q, A' p q = A' q p := fun p q => hB_sym _ _
    have hA'_det : A'.det ≠ 0 := by
      intro h0
      obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hall : ∀ z : Fin (n + 1) → K, B (eW y).1 z = 0 := by
        intro z
        let z' : Fin (n + 1) → K := z - B v₀ z • v₀
        have hz'mem : z' ∈ LinearMap.ker φ := by
          rw [LinearMap.mem_ker]; simp [φ, z', map_sub, map_smul, h00]
        have hzeq : z = (eW (eW.symm ⟨z', hz'mem⟩)).1 + B v₀ z • v₀ := by
          simp [z', eW.apply_symm_apply]
        rw [hzeq, map_add, map_smul, ← hA'_eq, hB_sym (eW y).1 v₀, heW_mem y]
        rw [show dotProduct y (A' *ᵥ eW.symm ⟨z', hz'mem⟩) = dotProduct (eW.symm ⟨z', hz'mem⟩) (A' *ᵥ y) by
          rw [dot_mulVec_eq, dot_mulVec_eq, Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
            rw [hA'_sym u w]; ring]
        rw [hy0]; simp
      exact hy_ne (eW.injective (Subtype.ext (by simpa using hB_nondeg (eW y).1 hall)))
    obtain ⟨S', _, hS'eq⟩ := ih A' hA'_det hA'_sym
    let u : Fin (n + 1) → Fin (n + 1) → K := fun c =>
      Fin.cases v₀ (fun p => (eW (fun q => S' q p)).1) c
    let S : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun r c => u c r
    have hS_eq : Sᵀ * A * S = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
      ext c₁ c₂
      rw [dot_mulVec_congr]
      change B (u c₁) (u c₂) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) c₁ c₂
      cases c₁ using Fin.cases with
      | zero =>
        cases c₂ using Fin.cases with
        | zero => simp [u, h00]
        | succ q => simp [u, heW_mem]; rfl
      | succ p =>
        cases c₂ using Fin.cases with
        | zero => simp [u]; rw [hB_sym, heW_mem]
        | succ q =>
          simp only [u, Fin.cases_succ, Matrix.one_apply, Fin.succ_inj]
          rw [← hA'_eq, ← dot_mulVec_congr, hS'eq]
          simp [Matrix.one_apply]
    have hS_det : IsUnit S.det := by
      have hd := congrArg Matrix.det hS_eq
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
      exact IsUnit.of_mul_eq_one (A.det * S.det) (by rw [← mul_assoc, hd])
    exact ⟨S, hS_det, hS_eq⟩
private lemma exists_one_to_hyp {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ) :
    ∃ S : Matrix (Fin n) (Fin n) K,
      IsUnit S.det ∧ Sᵀ * (1 : Matrix (Fin n) (Fin n) K) * S = stdHyp K n := by
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 2)
  have hι2 : ι * ι = -1 := by simpa [pow_two] using hι
  let S : Matrix (Fin n) (Fin n) K := Matrix.of fun r c =>
    if r.val / 2 = c.val / 2 then
      if r.val % 2 = 0 ∧ r.val + 1 < n then
        if c.val % 2 = 0 then 1 else (2 : K)⁻¹
      else if r.val % 2 = 1 then
        if c.val % 2 = 0 then ι else -((2 : K)⁻¹ * ι)
      else 1
    else 0
  have hS_eq : Sᵀ * (1 : Matrix (Fin n) (Fin n) K) * S = stdHyp K n := by
    rw [Matrix.mul_one]
    ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, stdHyp, Matrix.of_apply]
    by_cases hblk : c₁.val / 2 = c₂.val / 2
    · by_cases hpair : c₁.val / 2 * 2 + 1 < n
      · let r0 : Fin n := ⟨c₁.val / 2 * 2, by omega⟩
        let r1 : Fin n := ⟨c₁.val / 2 * 2 + 1, hpair⟩
        have hr_ne : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp only [r0, r1] at this; omega
        have hsum_eq : ∑ r : Fin n, S r c₁ * S r c₂ = S r0 c₁ * S r0 c₂ + S r1 c₁ * S r1 c₂ := by
          rw [← Finset.sum_pair hr_ne (f := fun r => S r c₁ * S r c₂)]
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro r _ hr
          have hr' : r ≠ r0 ∧ r ≠ r1 := by
            simpa [Finset.mem_insert, Finset.mem_singleton] using hr
          have hdiv : r.val / 2 ≠ c₁.val / 2 := by
            intro hd; have : r.val = c₁.val / 2 * 2 ∨ r.val = c₁.val / 2 * 2 + 1 := by omega
            rcases this with h | h
            · exact hr'.1 (Fin.ext h)
            · exact hr'.2 (Fin.ext h)
          simp [S, hdiv]
        rw [hsum_eq]
        have hr0_div : r0.val / 2 = c₁.val / 2 := by change c₁.val / 2 * 2 / 2 = c₁.val / 2; exact Nat.mul_div_cancel _ (by norm_num)
        have hr1_div : r1.val / 2 = c₁.val / 2 := by change (c₁.val / 2 * 2 + 1) / 2 = c₁.val / 2; omega
        have hr0_m : r0.val % 2 = 0 := by change c₁.val / 2 * 2 % 2 = 0; omega
        have hr1_m : r1.val % 2 = 1 := by change (c₁.val / 2 * 2 + 1) % 2 = 1; omega
        have hr0_lt : r0.val + 1 < n := hpair
        by_cases h1 : c₁.val % 2 = 0 <;> by_cases h2 : c₂.val % 2 = 0
        · have hne : symInv n c₁ ≠ c₂ := by
            intro h; have := symInv_mod_ne_of_lt (u := c₁) (Or.inl (by omega))
            rw [h] at this; omega
          simp [S, hr0_div, hr1_div, hblk, hr0_m, hr1_m, hr0_lt, h1, h2, hne]
          linear_combination hι2
        · have heq : symInv n c₁ = c₂ := by
            ext; unfold symInv; simp only [h1, dite_true, show c₁.val + 1 < n by omega]; omega
          simp [S, hr0_div, hr1_div, hblk, hr0_m, hr1_m, hr0_lt, h1, h2, heq]
          linear_combination -(2 : K)⁻¹ * hι2
        · have heq : symInv n c₁ = c₂ := by
            ext; unfold symInv; simp [h1]; omega
          simp [S, hr0_div, hr1_div, hblk, hr0_m, hr1_m, hr0_lt, h1, h2, heq]
          linear_combination -(2 : K)⁻¹ * hι2
        · have hne : symInv n c₁ ≠ c₂ := by
            intro h; have hv := congrArg Fin.val h; unfold symInv at hv; simp [h1] at hv; omega
          simp [S, hr0_div, hr1_div, hblk, hr0_m, hr1_m, hr0_lt, h1, h2, hne]
          linear_combination ((2 : K)⁻¹ * (2 : K)⁻¹) * hι2
      · have h1 : c₁.val = n - 1 := by omega
        have h2 : c₂.val = n - 1 := by omega
        have hc12 : c₁ = c₂ := Fin.ext (by omega)
        subst hc12
        have hfix : symInv n c₁ = c₁ := (symInv_eq_self_iff n c₁).mpr ⟨by omega, by omega⟩
        have hsum_eq : ∑ r : Fin n, S r c₁ * S r c₁ = S c₁ c₁ * S c₁ c₁ := by
          refine Finset.sum_eq_single c₁ ?_ (fun h => absurd (Finset.mem_univ _) h)
          intro r _ hr
          have hdiv : r.val / 2 ≠ c₁.val / 2 := by
            intro hd; apply hr; ext; omega
          simp [S, hdiv]
        rw [hsum_eq, if_pos hfix]
        simp [S, show ¬ (c₁.val + 1 < n) by omega, show c₁.val % 2 = 0 by omega]
    · have hne : symInv n c₁ ≠ c₂ := by
        intro h
        have hv := congrArg Fin.val h
        unfold symInv at hv
        by_cases h0 : c₁.val % 2 = 0
        · by_cases h1 : c₁.val + 1 < n
          · simp [h0, h1] at hv; omega
          · simp [h0, h1] at hv; exact hblk (by rw [hv])
        · simp [h0] at hv; omega
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r.val / 2 = c₁.val / 2
      · simp [S, hr, hblk]
      · simp [S, hr]
  have hS_det : IsUnit S.det := by
    have hhyp_sq : stdHyp K n * stdHyp K n = 1 := by
      ext u w
      simp only [Matrix.mul_apply, stdHyp, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (symInv n u)]
      · simp [symInv_involutive]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hhyp_det : IsUnit (stdHyp K n).det := by
      have h := congrArg Matrix.det hhyp_sq
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact IsUnit.of_mul_eq_one _ h
    have hd := congrArg Matrix.det hS_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, mul_one] at hd
    rw [← hd] at hhyp_det
    exact (IsUnit.mul_iff.mp hhyp_det).1
  exact ⟨S, hS_det, hS_eq⟩
private lemma exists_sym_congruence {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (hdet : A.det ≠ 0)
    (hsym : ∀ u v, A u v = A v u) :
    ∃ S : Matrix (Fin n) (Fin n) K, IsUnit S.det ∧ Sᵀ * A * S = stdHyp K n := by
  obtain ⟨S₁, h1, heq1⟩ := exists_sym_diag_one n A hdet hsym
  obtain ⟨S₂, h2, heq2⟩ := exists_one_to_hyp (K := K) n
  refine ⟨S₁ * S₂, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact h1.mul h2
  · rw [Matrix.transpose_mul]
    calc (S₂ᵀ * S₁ᵀ) * A * (S₁ * S₂)
        = S₂ᵀ * (S₁ᵀ * A * S₁) * S₂ := by simp [Matrix.mul_assoc]
      _ = S₂ᵀ * 1 * S₂ := by rw [heq1]
      _ = stdHyp K n := heq2
private lemma alt_eq_zero_of_eq {K : Type} [Field K] [CharZero K] {J : Type} {m : ℕ}
    {f : (Fin m → J) → K}
    (halt : ∀ (v : Fin m → J) (a z : Fin m), a ≠ z → f (v ∘ Equiv.swap a z) = -f v)
    {v : Fin m → J} {a z : Fin m} (hne : a ≠ z) (heq : v a = v z) : f v = 0 := by
  have hfix : v ∘ Equiv.swap a z = v := by
    ext p
    by_cases ha : p = a
    · subst ha; simpa using heq.symm
    · by_cases hz : p = z
      · subst hz; simpa using heq
      · simp [Equiv.swap_apply_of_ne_of_ne ha hz]
  have h := halt v a z hne
  rw [hfix] at h
  have h2 : (2 : K) * f v = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
private lemma alt_eq_zero_of_not_inj {K : Type} [Field K] [CharZero K] {J : Type} {m : ℕ}
    {f : (Fin m → J) → K}
    (halt : ∀ (v : Fin m → J) (a z : Fin m), a ≠ z → f (v ∘ Equiv.swap a z) = -f v)
    {v : Fin m → J} (hni : ¬ Function.Injective v) : f v = 0 := by
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨a, z, heq, hne⟩ := hni
  exact alt_eq_zero_of_eq halt hne heq
private def Psub {K : Type} [Field K] {m o : ℕ} (kind : Fin o → Fin 3) (b c e : Fin o → ℕ)
    (B : ∀ i : Fin o, Matrix (Fin (b i)) (Fin (b i)) K) :
    Submodule K ((Fin m → Σ i : Fin o, Fin (c i + e i) × Fin (b i)) → K) :=
  ⟨⟨⟨{f |
    (∀ (v : Fin m → Σ i : Fin o, Fin (c i + e i) × Fin (b i)) (a z : Fin m), a ≠ z →
      f (v ∘ Equiv.swap a z) = -f v) ∧
    (∀ (i : Fin o) (x y : Fin (c i + e i)),
      (kind i ≠ 0 ∨ (x.val < c i ∧ c i ≤ y.val)) →
      ∀ (a z : Fin m), a ≠ z → ∀ v : Fin m → Σ i : Fin o, Fin (c i + e i) × Fin (b i),
      (∑ u : Fin (b i), ∑ w : Fin (b i), B i u w *
        f (Function.update (Function.update v a ⟨i, x, u⟩) z ⟨i, y, w⟩)) = 0)},
    fun {f g} hf hg =>
      ⟨fun v a z hne => by simp [hf.1 v a z hne, hg.1 v a z hne]; ring,
       fun i x y hv a z hne v => by
         simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
         rw [hf.2 i x y hv a z hne v, hg.2 i x y hv a z hne v, add_zero]⟩⟩,
    ⟨fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ => by simp⟩⟩,
   fun s {f} hf =>
    ⟨fun v a z hne => by simp [hf.1 v a z hne],
     fun i x y hv a z hne v => by
       have hpull : ∑ u : Fin (b i), ∑ w : Fin (b i), B i u w *
           (s * f (Function.update (Function.update v a ⟨i, x, u⟩) z ⟨i, y, w⟩)) =
           s * ∑ u : Fin (b i), ∑ w : Fin (b i), B i u w *
             f (Function.update (Function.update v a ⟨i, x, u⟩) z ⟨i, y, w⟩) := by
         rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
         rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
       change ∑ u, ∑ w, B i u w * (s * f _) = 0
       rw [hpull, hf.2 i x y hv a z hne v, mul_zero]⟩⟩
private noncomputable def basisAction {K : Type} [Field K] {m o : ℕ}
    (b c e : Fin o → ℕ)
    (M : ∀ i : Fin o, Fin (c i + e i) → Matrix (Fin (b i)) (Fin (b i)) K) :
    ((Fin m → Σ i : Fin o, Fin (c i + e i) × Fin (b i)) → K) →ₗ[K]
    ((Fin m → Σ i : Fin o, Fin (c i + e i) × Fin (b i)) → K) where
  toFun f v :=
    ∑ u' : (k : Fin m) → Fin (b (v k).1),
      (∏ k : Fin m, M (v k).1 (v k).2.1 (v k).2.2 (u' k)) *
        f (fun k => (⟨(v k).1, (v k).2.1, u' k⟩ : Σ i : Fin o, Fin (c i + e i) × Fin (b i)))
  map_add' f g := by
    ext v; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' s f := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => by ring
private lemma basisAction_comp {K : Type} [Field K] {m o : ℕ}
    (b c e : Fin o → ℕ)
    (M₁ M₂ : ∀ i : Fin o, Fin (c i + e i) → Matrix (Fin (b i)) (Fin (b i)) K)
    (hinv : ∀ i x, M₁ i x * M₂ i x = 1) :
    (basisAction (m := m) b c e M₁).comp (basisAction b c e M₂) = LinearMap.id := by
  classical
  apply LinearMap.ext; intro f; funext v
  change ∑ u' : (k : Fin m) → Fin (b (v k).1),
      (∏ k : Fin m, M₁ (v k).1 (v k).2.1 (v k).2.2 (u' k)) *
        (∑ u'' : (k : Fin m) → Fin (b (v k).1),
          (∏ k : Fin m, M₂ (v k).1 (v k).2.1 (u' k) (u'' k)) *
            f (fun k => ⟨(v k).1, (v k).2.1, u'' k⟩)) = f v
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ u'' : (k : Fin m) → Fin (b (v k).1),
      (∑ u' : (k : Fin m) → Fin (b (v k).1),
        (∏ k : Fin m, M₁ (v k).1 (v k).2.1 (v k).2.2 (u' k)) *
          ((∏ k : Fin m, M₂ (v k).1 (v k).2.1 (u' k) (u'' k)) *
            f (fun k => ⟨(v k).1, (v k).2.1, u'' k⟩))) =
      (∏ k : Fin m, (M₁ (v k).1 (v k).2.1 * M₂ (v k).1 (v k).2.1) (v k).2.2 (u'' k)) *
        f (fun k => ⟨(v k).1, (v k).2.1, u'' k⟩) := by
    intro u''
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.prod_mul_distrib]
    congr 1
    exact (Fintype.prod_sum (fun (k : Fin m) (t : Fin (b (v k).1)) =>
      M₁ (v k).1 (v k).2.1 (v k).2.2 t * M₂ (v k).1 (v k).2.1 t (u'' k))).symm
  rw [Finset.sum_congr rfl fun u'' _ => hinner u'']
  rw [Finset.sum_eq_single (fun k => (v k).2.2)]
  · simp [hinv]
  · intro u'' _ hne
    have hex : ∃ k : Fin m, (v k).2.2 ≠ u'' k := by
      by_contra h; push Not at h; exact hne (funext fun k => (h k).symm)
    obtain ⟨k, hk⟩ := hex
    have h0 : ∏ j : Fin m, (M₁ (v j).1 (v j).2.1 * M₂ (v j).1 (v j).2.1) (v j).2.2 (u'' j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hinv]; simp [Matrix.one_apply, hk])
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
private lemma basisAction_preserves_Psub {K : Type} [Field K] {m o : ℕ}
    (kind : Fin o → Fin 3) (b c e : Fin o → ℕ)
    (M : ∀ i : Fin o, Fin (c i + e i) → Matrix (Fin (b i)) (Fin (b i)) K)
    (B₁ B₂ : ∀ i : Fin o, Matrix (Fin (b i)) (Fin (b i)) K)
    (hcong : ∀ i x y, (kind i ≠ 0 ∨ (x.val < c i ∧ c i ≤ y.val)) →
      (M i x)ᵀ * B₂ i * M i y = B₁ i)
    {f : (Fin m → Σ i : Fin o, Fin (c i + e i) × Fin (b i)) → K}
    (hf : f ∈ Psub kind b c e B₁) :
    basisAction b c e M f ∈ Psub kind b c e B₂ := by
  classical
  refine ⟨?_, ?_⟩
  · intro v a z hne
    let σ := Equiv.swap a z
    change ∑ u' : (k : Fin m) → Fin (b ((v ∘ σ) k).1),
        (∏ k : Fin m, M ((v ∘ σ) k).1 ((v ∘ σ) k).2.1 ((v ∘ σ) k).2.2 (u' k)) *
          f (fun k => ⟨((v ∘ σ) k).1, ((v ∘ σ) k).2.1, u' k⟩) =
      -∑ u' : (k : Fin m) → Fin (b (v k).1),
        (∏ k : Fin m, M (v k).1 (v k).2.1 (v k).2.2 (u' k)) *
          f (fun k => (⟨(v k).1, (v k).2.1, u' k⟩ : Σ i : Fin o, Fin (c i + e i) × Fin (b i)))
    rw [← Finset.sum_neg_distrib]
    have hcast : ∀ {α : Type} {F : α → Type} (g : ∀ x, F x) {x y : α} (h : x = y) (hF : F x = F y),
        cast hF (g x) = g y := by rintro _ _ _ _ _ rfl _; exact cast_eq _ _
    let eqv : ((k : Fin m) → Fin (b (v k).1)) ≃ ((k : Fin m) → Fin (b ((v ∘ σ) k).1)) :=
      { toFun := fun u' k => u' (σ k)
        invFun := fun u' k => cast (by simp [σ]) (u' (σ k))
        left_inv := fun u' => funext fun k => hcast u' (by simp [σ]) _
        right_inv := fun u' => funext fun k => hcast (F := fun j => Fin (b ((v ∘ σ) j).1)) u' (by simp [σ]) _ }
    rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have hprod : ∏ k : Fin m, M (v (σ k)).1 (v (σ k)).2.1 (v (σ k)).2.2 (u' (σ k)) =
        ∏ k : Fin m, M (v k).1 (v k).2.1 (v k).2.2 (u' k) :=
      Equiv.prod_comp σ (fun k => M (v k).1 (v k).2.1 (v k).2.2 (u' k))
    have hfswap := hf.1 (fun k => ⟨(v k).1, (v k).2.1, u' k⟩) a z hne
    change (∏ k : Fin m, M (v (σ k)).1 (v (σ k)).2.1 (v (σ k)).2.2 (u' (σ k))) *
        f ((fun k => ⟨(v k).1, (v k).2.1, u' k⟩) ∘ σ) = _
    rw [hprod, hfswap, mul_neg]
  · intro i x y hval a z hne v
    by_cases hbi : b i = 0
    · refine Finset.sum_eq_zero fun u _ => False.elim (by have := u.isLt; omega)
    let rest := {k : Fin m // k ≠ a ∧ k ≠ z}
    let P_rest := (k : rest) → Fin (b (v k.1).1)
    let mkV (u₀ w₀ : Fin (b i)) (r : P_rest) : Fin m → Σ j : Fin o, Fin (c j + e j) × Fin (b j) :=
      fun k =>
        if hk : k = z then ⟨i, y, w₀⟩
        else if hk' : k = a then ⟨i, x, u₀⟩
        else ⟨(v k).1, (v k).2.1, r ⟨k, hk', hk⟩⟩
    have hsplit_eq : ∀ (u w : Fin (b i)),
        (basisAction b c e M f) (Function.update (Function.update v a ⟨i, x, u⟩) z ⟨i, y, w⟩) =
        ∑ r : P_rest, ∑ u₀ : Fin (b i), ∑ w₀ : Fin (b i),
          (∏ k : rest, M (v k.1).1 (v k.1).2.1 (v k.1).2.2 (r k)) *
            (M i x u u₀ * M i y w w₀ * f (mkV u₀ w₀ r)) := by
      intro u w
      let vw := Function.update (Function.update v a ⟨i, x, u⟩) z ⟨i, y, w⟩
      have hvw_z : vw z = ⟨i, y, w⟩ := by simp [vw]
      have hvw_a : vw a = ⟨i, x, u⟩ := by simp [vw, hne]
      have hvw_r : ∀ k : rest, vw k.1 = v k.1 := fun k => by simp [vw, k.2.1, k.2.2]
      let eqv : (P_rest × Fin (b i) × Fin (b i)) ≃ ((k : Fin m) → Fin (b (vw k).1)) :=
        { toFun := fun ⟨r, u₀, w₀⟩ k =>
            if hk : k = z then cast (by rw [hk, hvw_z]) w₀
            else if hk' : k = a then cast (by rw [hk', hvw_a]) u₀
            else cast (by rw [hvw_r ⟨k, hk', hk⟩]) (r ⟨k, hk', hk⟩)
          invFun := fun u' =>
            ⟨fun k => cast (by rw [hvw_r k]) (u' k.1),
             cast (by rw [hvw_a]) (u' a),
             cast (by rw [hvw_z]) (u' z)⟩
          left_inv := fun ⟨r, u₀, w₀⟩ => by
            refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ ?_)
            · simp [k.2.1, k.2.2]; rfl
            · simp [hne]
            · simp
          right_inv := fun u' => by
            funext k
            by_cases hk : k = z
            · subst hk; simp
            · by_cases hk' : k = a
              · subst hk'; simp [hne]
              · simp [hk, hk'] }
      change ∑ u' : (k : Fin m) → Fin (b (vw k).1),
          (∏ k : Fin m, M (vw k).1 (vw k).2.1 (vw k).2.2 (u' k)) *
            f (fun k => ⟨(vw k).1, (vw k).2.1, u' k⟩) = _
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun w₀ _ => ?_
      have hSig : ∀ {p q : Σ j : Fin o, Fin (c j + e j) × Fin (b j)} (h : p = q)
          (u₁ : Fin (b p.1)) (u₂ : Fin (b q.1)), HEq u₁ u₂ →
          (⟨p.1, p.2.1, u₁⟩ : Σ j : Fin o, Fin (c j + e j) × Fin (b j)) = ⟨q.1, q.2.1, u₂⟩ := by
        intro p q h u₁ u₂ hu; subst h; cases hu; rfl
      have hM_eq : ∀ {p q : Σ j : Fin o, Fin (c j + e j) × Fin (b j)} (h : p = q)
          {u₁ : Fin (b p.1)} {u₂ : Fin (b q.1)}, HEq u₁ u₂ →
          M p.1 p.2.1 p.2.2 u₁ = M q.1 q.2.1 q.2.2 u₂ := by
        intro p q h _ _ hu; subst h; cases hu; rfl
      have harg : (fun k => (⟨(vw k).1, (vw k).2.1, eqv ⟨r, u₀, w₀⟩ k⟩ :
          Σ j : Fin o, Fin (c j + e j) × Fin (b j))) = mkV u₀ w₀ r := by
        funext k
        by_cases hk : k = z
        · rw [hk]; dsimp only [eqv, mkV, Equiv.coe_fn_mk]; rw [dif_pos rfl, dif_pos rfl]
          exact hSig hvw_z _ _ (cast_heq _ _)
        · by_cases hk' : k = a
          · rw [hk']; dsimp only [eqv, mkV, Equiv.coe_fn_mk]; rw [dif_neg hne, dif_pos rfl, dif_neg hne, dif_pos rfl]
            exact hSig hvw_a _ _ (cast_heq _ _)
          · dsimp only [eqv, mkV, Equiv.coe_fn_mk]; rw [dif_neg hk, dif_neg hk', dif_neg hk, dif_neg hk']
            exact hSig (hvw_r ⟨k, hk', hk⟩) _ _ (cast_heq _ _)
      have hprod : ∏ k : Fin m, M (vw k).1 (vw k).2.1 (vw k).2.2 (eqv ⟨r, u₀, w₀⟩ k) =
          (∏ k : rest, M (v k.1).1 (v k.1).2.1 (v k.1).2.2 (r k)) * (M i x u u₀ * M i y w w₀) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩)]
        have htz : M (vw z).1 (vw z).2.1 (vw z).2.2 (eqv ⟨r, u₀, w₀⟩ z) = M i y w w₀ := by
          dsimp only [eqv, Equiv.coe_fn_mk]; rw [dif_pos rfl]
          exact hM_eq hvw_z (cast_heq _ _)
        have hta : M (vw a).1 (vw a).2.1 (vw a).2.2 (eqv ⟨r, u₀, w₀⟩ a) = M i x u u₀ := by
          dsimp only [eqv, Equiv.coe_fn_mk]; rw [dif_neg hne, dif_pos rfl]
          exact hM_eq hvw_a (cast_heq _ _)
        have htr : ∏ k ∈ (Finset.univ.erase z).erase a,
            M (vw k).1 (vw k).2.1 (vw k).2.2 (eqv ⟨r, u₀, w₀⟩ k) =
            ∏ k : rest, M (v k.1).1 (v k.1).2.1 (v k.1).2.2 (r k) := by
          refine (Finset.prod_bij (fun (k : rest) _ => k.1) ?_ ?_ ?_ ?_).symm
          · intro k _; exact Finset.mem_erase.mpr ⟨k.2.1, Finset.mem_erase.mpr ⟨k.2.2, Finset.mem_univ _⟩⟩
          · intro k₁ _ k₂ _ h; exact Subtype.ext h
          · intro k hk
            have hk1 := Finset.mem_erase.mp hk
            have hk2 := Finset.mem_erase.mp hk1.2
            exact ⟨⟨k, hk1.1, hk2.1⟩, Finset.mem_univ _, rfl⟩
          · intro k _
            dsimp only [eqv, Equiv.coe_fn_mk]; rw [dif_neg k.2.2, dif_neg k.2.1]
            exact (hM_eq (hvw_r k) (cast_heq _ _)).symm
        rw [htz, hta, htr]; ring
      rw [harg, hprod]; ring
    simp_rw [hsplit_eq, Finset.mul_sum]
    calc ∑ u : Fin (b i), ∑ w : Fin (b i), ∑ r : P_rest, ∑ u₀ : Fin (b i), ∑ w₀ : Fin (b i),
            B₂ i u w * ((∏ k : rest, M (v k.1).1 (v k.1).2.1 (v k.1).2.2 (r k)) *
              (M i x u u₀ * M i y w w₀ * f (mkV u₀ w₀ r)))
        = ∑ r : P_rest, (∏ k : rest, M (v k.1).1 (v k.1).2.1 (v k.1).2.2 (r k)) *
            (∑ u₀ : Fin (b i), ∑ w₀ : Fin (b i),
              ((M i x)ᵀ * B₂ i * M i y) u₀ w₀ * f (mkV u₀ w₀ r)) := by
          conv_lhs =>
            arg 2; ext u; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          conv_lhs =>
            arg 2; ext u; rw [Finset.sum_comm]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u₀ _ => ?_
          conv_lhs =>
            arg 2; ext u; rw [Finset.sum_comm]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₀ _ => ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [hcong i x y hval]
          have hmk : ∀ u₀ w₀ : Fin (b i),
              mkV u₀ w₀ r = Function.update (Function.update (mkV ⟨0, by omega⟩ ⟨0, by omega⟩ r)
                a ⟨i, x, u₀⟩) z ⟨i, y, w₀⟩ := by
            intro u₀ w₀; funext k
            by_cases hk : k = z
            · subst hk; simp [mkV]
            · by_cases hk' : k = a
              · subst hk'; simp [mkV, hne]
              · simp [mkV, hk, hk']
          have heq_sum : ∑ u₀ : Fin (b i), ∑ w₀ : Fin (b i), B₁ i u₀ w₀ * f (mkV u₀ w₀ r) =
              ∑ u₀ : Fin (b i), ∑ w₀ : Fin (b i), B₁ i u₀ w₀ *
                f (Function.update (Function.update (mkV ⟨0, by omega⟩ ⟨0, by omega⟩ r)
                  a ⟨i, x, u₀⟩) z ⟨i, y, w₀⟩) :=
            Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun w₀ _ => by rw [hmk u₀ w₀]
          rw [heq_sum, hf.2 i x y hval a z hne, mul_zero]
private def inJplus {o : ℕ} (kind : Fin o → Fin 3) (b c e : Fin o → ℕ)
    (j : Σ i : Fin o, Fin (c i + e i) × Fin (b i)) : Prop :=
  if kind j.1 = 0 then (e j.1 ≤ c j.1 ∧ j.2.1.val < c j.1) ∨ (c j.1 < e j.1 ∧ c j.1 ≤ j.2.1.val)
  else if kind j.1 = 1 then j.2.2.val % 2 = 0
  else c j.1 = 1 ∨ (j.2.2.val % 2 = 0 ∧ j.2.2.val + 1 < b j.1) ∨
    (j.2.1.val = 0 ∧ j.2.2.val + 1 = b j.1 ∧ b j.1 % 2 = 1)
private lemma card_even_lt (b : ℕ) (he : Even b) :
    ((Finset.univ : Finset (Fin b)).filter (fun u => u.val % 2 = 0)).card = b / 2 := by
  obtain ⟨k, rfl⟩ := he
  have : (k + k) / 2 = k := by omega
  rw [this]
  have hbij : ((Finset.univ : Finset (Fin (k + k))).filter (fun u => u.val % 2 = 0)).card =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun u _ => (⟨u.val / 2, by omega⟩ : Fin k)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ h
      have h1' := (Finset.mem_filter.mp hu₁).2
      have h2' := (Finset.mem_filter.mp hu₂).2
      have hv := congrArg Fin.val h; dsimp only at hv; ext; omega
    · intro t _
      exact ⟨⟨2 * t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        by ext; dsimp only; omega⟩
  rw [hbij, Finset.card_fin]
private lemma card_even_lt_pred (b : ℕ) :
    ((Finset.univ : Finset (Fin b)).filter (fun u => u.val % 2 = 0 ∧ u.val + 1 < b)).card = b / 2 := by
  have hbij : ((Finset.univ : Finset (Fin b)).filter (fun u => u.val % 2 = 0 ∧ u.val + 1 < b)).card =
      (Finset.univ : Finset (Fin (b / 2))).card := by
    refine Finset.card_bij (fun u hu => (⟨u.val / 2, by
      have := (Finset.mem_filter.mp hu).2; have := u.isLt; omega⟩ : Fin (b / 2))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ h
      have h1' := (Finset.mem_filter.mp hu₁).2
      have h2' := (Finset.mem_filter.mp hu₂).2
      have hv := congrArg Fin.val h; dsimp only at hv; ext; omega
    · intro t _
      exact ⟨⟨2 * t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        by ext; dsimp only; omega⟩
  rw [hbij, Finset.card_fin]
private lemma card_Jplus {o : ℕ} (kind : Fin o → Fin 3) (b c e : Fin o → ℕ)
    (hc : ∀ i, 0 < c i) (he : ∀ i, kind i ≠ 0 → e i = 0)
    (heven : ∀ i, kind i = 1 → Even (b i)) :
    let J := Σ i : Fin o, Fin (c i + e i) × Fin (b i)
    letI : DecidablePred (inJplus kind b c e) := Classical.decPred _
    ((Finset.univ : Finset J).filter (inJplus kind b c e)).card =
      ∑ i : Fin o,
        if kind i = 0 then b i * max (c i) (e i)
        else if kind i = 1 then c i * b i / 2
        else if c i = 1 then b i else c i * (b i / 2) + b i % 2 := by
  classical
  dsimp only
  let J := Σ i : Fin o, Fin (c i + e i) × Fin (b i)
  have hpart : ((Finset.univ : Finset J).filter (inJplus kind b c e)).card =
      ∑ i : Fin o, ((Finset.univ : Finset (Fin (c i + e i) × Fin (b i))).filter
        (fun p => inJplus kind b c e ⟨i, p⟩)).card := by
    rw [show (Finset.univ : Finset J) = Finset.univ.sigma (fun i : Fin o =>
        (Finset.univ : Finset (Fin (c i + e i) × Fin (b i)))) by ext ⟨i, p⟩; simp]
    rw [Finset.filter_sigma, Finset.card_sigma]
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hk0 : kind i = 0
  · simp only [hk0, ite_true, inJplus]
    by_cases hle : e i ≤ c i
    · have hset : (Finset.univ : Finset (Fin (c i + e i) × Fin (b i))).filter
          (fun p => (e i ≤ c i ∧ p.1.val < c i) ∨ (c i < e i ∧ c i ≤ p.1.val)) =
          ((Finset.univ : Finset (Fin (c i + e i))).filter (fun x => x.val < c i)) ×ˢ
            (Finset.univ : Finset (Fin (b i))) := by
        ext ⟨x, u⟩; simp [hle, show ¬ c i < e i by omega]
      rw [hset, Finset.card_product, Finset.card_fin]
      have hxc : ((Finset.univ : Finset (Fin (c i + e i))).filter (fun x => x.val < c i)).card = c i := by
        have hbij : ((Finset.univ : Finset (Fin (c i + e i))).filter (fun x => x.val < c i)).card =
            (Finset.univ : Finset (Fin (c i))).card := by
          refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
        rw [hbij, Finset.card_fin]
      rw [hxc, max_eq_left hle, mul_comm]
    · have hlt : c i < e i := by omega
      have hset : (Finset.univ : Finset (Fin (c i + e i) × Fin (b i))).filter
          (fun p => (e i ≤ c i ∧ p.1.val < c i) ∨ (c i < e i ∧ c i ≤ p.1.val)) =
          ((Finset.univ : Finset (Fin (c i + e i))).filter (fun x => c i ≤ x.val)) ×ˢ
            (Finset.univ : Finset (Fin (b i))) := by
        ext ⟨x, u⟩; simp [hle, hlt]
      rw [hset, Finset.card_product, Finset.card_fin]
      have hxc : ((Finset.univ : Finset (Fin (c i + e i))).filter (fun x => c i ≤ x.val)).card = e i := by
        have hbij : ((Finset.univ : Finset (Fin (c i + e i))).filter (fun x => c i ≤ x.val)).card =
            (Finset.univ : Finset (Fin (e i))).card := by
          refine Finset.card_bij (fun x hx => ⟨x.val - c i, by
            have := (Finset.mem_filter.mp hx).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun x₁ hx₁ x₂ hx₂ h => by
              have h1 := (Finset.mem_filter.mp hx₁).2
              have h2 := (Finset.mem_filter.mp hx₂).2
              have hv := congrArg Fin.val h; dsimp only at hv; ext; omega)
            (fun t _ => ⟨⟨c i + t.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by ext; dsimp only; omega⟩)
        rw [hbij, Finset.card_fin]
      rw [hxc, max_eq_right hlt.le, mul_comm]
  · simp only [hk0, ite_false]
    have he0 : e i = 0 := he i hk0
    by_cases hk1 : kind i = 1
    · simp only [inJplus, hk0, ite_false]; simp only [hk1, ite_true]
      have hset : (Finset.univ : Finset (Fin (c i + e i) × Fin (b i))).filter
          (fun p => p.2.val % 2 = 0) =
          (Finset.univ : Finset (Fin (c i + e i))) ×ˢ
            ((Finset.univ : Finset (Fin (b i))).filter (fun u => u.val % 2 = 0)) := by
        ext ⟨x, u⟩; simp
      rw [hset, Finset.card_product, Finset.card_fin, card_even_lt (b i) (heven i hk1), he0, add_zero]
      obtain ⟨k, hk⟩ := heven i hk1
      rw [hk, show (k + k) / 2 = k by omega, show c i * (k + k) = 2 * (c i * k) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    · simp only [hk1, ite_false, inJplus, hk0]
      by_cases hc1 : c i = 1
      · simp only [hc1, ite_true, true_or, Finset.filter_true, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, he0, add_zero, one_mul]
      · simp only [hc1, ite_false, false_or]
        let s1 : Finset (Fin (c i + e i) × Fin (b i)) :=
          (Finset.univ : Finset (Fin (c i + e i))) ×ˢ
            ((Finset.univ : Finset (Fin (b i))).filter (fun u => u.val % 2 = 0 ∧ u.val + 1 < b i))
        let s2 : Finset (Fin (c i + e i) × Fin (b i)) :=
          (Finset.univ : Finset (Fin (c i + e i) × Fin (b i))).filter
            (fun p => p.1.val = 0 ∧ p.2.val + 1 = b i ∧ b i % 2 = 1)
        have hunion : (Finset.univ : Finset (Fin (c i + e i) × Fin (b i))).filter
            (fun p => (p.2.val % 2 = 0 ∧ p.2.val + 1 < b i) ∨
              (p.1.val = 0 ∧ p.2.val + 1 = b i ∧ b i % 2 = 1)) = s1 ∪ s2 := by
          ext ⟨x, u⟩; simp [s1, s2]
        have hdisj : Disjoint s1 s2 := by
          rw [Finset.disjoint_left]; intro ⟨x, u⟩ h1 h2
          have := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2.2
          have := (Finset.mem_filter.mp h2).2.2.1; omega
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        have hc_s1 : s1.card = c i * (b i / 2) := by
          rw [Finset.card_product, Finset.card_fin, card_even_lt_pred (b i), he0, add_zero]
        have hc_s2 : s2.card = b i % 2 := by
          by_cases hodd : b i % 2 = 1
          · rw [hodd]
            have hbi_pos : 0 < b i := by omega
            have hci_pos : 0 < c i := hc i
            have hs2_eq : s2 = {(⟨0, by omega⟩, ⟨b i - 1, by omega⟩)} := by
              ext ⟨x, u⟩; simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Prod.mk.injEq, hodd, and_true]
              constructor
              · rintro ⟨hx, hu⟩; exact ⟨Fin.ext hx, Fin.ext (by dsimp only; omega)⟩
              · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by dsimp only; omega⟩
            rw [hs2_eq, Finset.card_singleton]
          · have hmod0 : b i % 2 = 0 := by omega
            rw [hmod0]
            have hs2_eq : s2 = ∅ := by
              ext ⟨x, u⟩; simp [s2, hmod0]
            rw [hs2_eq, Finset.card_empty]
        rw [hc_s1, hc_s2]
private noncomputable def slater {K : Type} [Field K] {J : Type} {m : ℕ}
    (S : Finset J) (ord : Fin m ≃ {j // j ∈ S}) : (Fin m → J) → K :=
  fun v => (Matrix.of fun p q : Fin m => if v p = (ord q).1 then (1 : K) else 0).det
private lemma slater_alt {K : Type} [Field K] {J : Type} {m : ℕ}
    (S : Finset J) (ord : Fin m ≃ {j // j ∈ S})
    (v : Fin m → J) (a z : Fin m) (hne : a ≠ z) :
    slater (K := K) S ord (v ∘ Equiv.swap a z) = -slater S ord v := by
  unfold slater
  have hsub : (Matrix.of fun p q : Fin m => if (v ∘ Equiv.swap a z) p = (ord q).1 then (1 : K) else 0) =
      (Matrix.of fun p q : Fin m => if v p = (ord q).1 then (1 : K) else 0).submatrix (Equiv.swap a z) id := by
    ext p q; rfl
  rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap hne]
  simp
private lemma slater_eq_zero_of_not_mem {K : Type} [Field K] {J : Type} {m : ℕ}
    (S : Finset J) (ord : Fin m ≃ {j // j ∈ S})
    {v : Fin m → J} {a : Fin m} (hnot : v a ∉ S) :
    slater (K := K) S ord v = 0 := by
  unfold slater
  refine Matrix.det_eq_zero_of_row_eq_zero a fun q => ?_
  simp only [Matrix.of_apply]
  split_ifs with h
  · exact absurd (h ▸ (ord q).2) hnot
  · rfl
private lemma slater_mem_Psub' {K : Type} [Field K] [CharZero K] {m o : ℕ}
    (kind : Fin o → Fin 3) (b c e : Fin o → ℕ)
    (he : ∀ i, kind i ≠ 0 → e i = 0)
    (canonB : ∀ i : Fin o, Matrix (Fin (b i)) (Fin (b i)) K)
    (hB0 : ∀ i, kind i = 0 → canonB i = 1)
    (hB1 : ∀ i, kind i = 1 → canonB i = stdSymp K (b i))
    (hB2 : ∀ i, kind i = 2 → canonB i = stdHyp K (b i))
    (S : Finset (Σ i : Fin o, Fin (c i + e i) × Fin (b i)))
    (hS : ∀ j ∈ S, inJplus kind b c e j)
    (ord : Fin m ≃ {j // j ∈ S}) :
    slater (K := K) S ord ∈ Psub kind b c e canonB := by
  refine ⟨slater_alt S ord, ?_⟩
  intro i x y hval a z hne v
  by_cases hk0 : kind i = 0
  · rw [hB0 i hk0]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
    by_cases huw : u = w
    · subst huw
      have ⟨hx, hy⟩ := hval.resolve_left (by simp [hk0])
      by_cases hec : e i ≤ c i
      · have hnot : ¬ inJplus kind b c e ⟨i, y, u⟩ := by simp [inJplus, hk0, hec]; omega
        rw [slater_eq_zero_of_not_mem S ord (a := z) (by simp; intro hm; exact hnot (hS _ hm)), mul_zero]
      · have hnot : ¬ inJplus kind b c e ⟨i, x, u⟩ := by simp [inJplus, hk0, hec]; omega
        rw [slater_eq_zero_of_not_mem S ord (a := a) (by simp [hne]; intro hm; exact hnot (hS _ hm)), mul_zero]
    · simp [Matrix.one_apply, huw]
  · by_cases hk1 : kind i = 1
    · rw [hB1 i hk1]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
      by_cases h1 : u.val % 2 = 0 ∧ w.val = u.val + 1
      · have hnot : ¬ inJplus kind b c e ⟨i, y, w⟩ := by simp [inJplus, hk0, hk1]; omega
        rw [slater_eq_zero_of_not_mem S ord (a := z) (by simp; intro hm; exact hnot (hS _ hm)), mul_zero]
      · by_cases h2 : u.val % 2 = 1 ∧ u.val = w.val + 1
        · have hnot : ¬ inJplus kind b c e ⟨i, x, u⟩ := by simp [inJplus, hk0, hk1]; omega
          rw [slater_eq_zero_of_not_mem S ord (a := a) (by simp [hne]; intro hm; exact hnot (hS _ hm)), mul_zero]
        · simp [stdSymp, h1, h2]
    · have hk2 : kind i = 2 := by omega
      rw [hB2 i hk2]
      by_cases hc1 : c i = 1
      · have hxy : x = y := by have := he i hk0; ext; omega
        subst hxy
        let Tsum := ∑ u : Fin (b i), ∑ w : Fin (b i), stdHyp K (b i) u w *
          slater (K := K) S ord (Function.update (Function.update v a ⟨i, x, u⟩) z ⟨i, x, w⟩)
        have hneg : Tsum = -Tsum := by
          calc Tsum
              = ∑ w : Fin (b i), ∑ u : Fin (b i), stdHyp K (b i) u w *
                  slater (K := K) S ord (Function.update (Function.update v a ⟨i, x, u⟩) z ⟨i, x, w⟩) :=
                Finset.sum_comm
            _ = ∑ u : Fin (b i), ∑ w : Fin (b i), -(stdHyp K (b i) u w *
                  slater (K := K) S ord (Function.update (Function.update v a ⟨i, x, u⟩) z ⟨i, x, w⟩)) := by
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
                rw [stdHyp_symm]
                have hsw : Function.update (Function.update v a ⟨i, x, w⟩) z ⟨i, x, u⟩ =
                    (Function.update (Function.update v a ⟨i, x, u⟩) z ⟨i, x, w⟩) ∘ Equiv.swap a z := by
                  funext p
                  by_cases hpz : p = z
                  · subst hpz; simp [hne]
                  · by_cases hpa : p = a
                    · subst hpa; simp [hne]
                    · simp [Equiv.swap_apply_of_ne_of_ne hpa hpz, hpa, hpz]
                rw [hsw, slater_alt S ord _ a z hne, mul_neg]
            _ = -Tsum := by simp [Tsum, Finset.sum_neg_distrib]
        have h2 : (2 : K) * Tsum = 0 := by linear_combination hneg
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      · refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
        by_cases huw : symInv (b i) u = w
        · subst huw
          by_cases hlt : u.val + 1 < b i ∨ b i % 2 = 0
          · have hmne := symInv_mod_ne_of_lt (u := u) hlt
            by_cases hu0 : u.val % 2 = 0
            · have hnot : ¬ inJplus kind b c e ⟨i, y, symInv (b i) u⟩ := by
                simp [inJplus, hk0, hk1, hc1]; omega
              rw [slater_eq_zero_of_not_mem S ord (a := z) (by simp; intro hm; exact hnot (hS _ hm)), mul_zero]
            · have hnot : ¬ inJplus kind b c e ⟨i, x, u⟩ := by
                simp [inJplus, hk0, hk1, hc1]; omega
              rw [slater_eq_zero_of_not_mem S ord (a := a) (by simp [hne]; intro hm; exact hnot (hS _ hm)), mul_zero]
          · have hfix : symInv (b i) u = u := (symInv_eq_self_iff (b i) u).mpr ⟨by omega, by omega⟩
            rw [hfix]
            by_cases hxy : x = y
            · subst hxy
              rw [alt_eq_zero_of_eq (slater_alt S ord) hne (by simp [hne]), mul_zero]
            · by_cases hx0 : x.val = 0
              · have hy0 : y.val ≠ 0 := fun h => hxy (Fin.ext (by omega))
                have hnot : ¬ inJplus kind b c e ⟨i, y, u⟩ := by
                  simp [inJplus, hk0, hk1, hc1, hy0]; omega
                rw [slater_eq_zero_of_not_mem S ord (a := z) (by simp; intro hm; exact hnot (hS _ hm)), mul_zero]
              · have hnot : ¬ inJplus kind b c e ⟨i, x, u⟩ := by
                  simp [inJplus, hk0, hk1, hc1, hx0]; omega
                rw [slater_eq_zero_of_not_mem S ord (a := a) (by simp [hne]; intro hm; exact hnot (hS _ hm)), mul_zero]
        · simp [stdHyp, huw]
private lemma choose_le_finrank_Psub {K : Type} [Field K] [CharZero K] {m o : ℕ}
    (kind : Fin o → Fin 3) (b c e : Fin o → ℕ)
    (hc : ∀ i, 0 < c i) (he : ∀ i, kind i ≠ 0 → e i = 0)
    (heven : ∀ i, kind i = 1 → Even (b i))
    (canonB : ∀ i : Fin o, Matrix (Fin (b i)) (Fin (b i)) K)
    (hB0 : ∀ i, kind i = 0 → canonB i = 1)
    (hB1 : ∀ i, kind i = 1 → canonB i = stdSymp K (b i))
    (hB2 : ∀ i, kind i = 2 → canonB i = stdHyp K (b i)) :
    let R := ∑ i : Fin o,
      if kind i = 0 then b i * max (c i) (e i)
      else if kind i = 1 then c i * b i / 2
      else if c i = 1 then b i else c i * (b i / 2) + b i % 2
    R.choose m ≤ Module.finrank K ↥(Psub (m := m) kind b c e canonB) := by
  classical
  dsimp only
  let J := Σ i : Fin o, Fin (c i + e i) × Fin (b i)
  let Jplus : Finset J := Finset.univ.filter (inJplus kind b c e)
  let Idx := {S : Finset J // S ∈ Jplus.powersetCard m}
  let ordOf : ∀ S : Idx, Fin m ≃ {j // j ∈ S.1} := fun S =>
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, (Finset.mem_powersetCard.mp S.2).2])).symm
  let vec : Idx → ↥(Psub (m := m) kind b c e canonB) := fun S =>
    ⟨slater S.1 (ordOf S),
      slater_mem_Psub' kind b c e he canonB hB0 hB1 hB2 S.1
        (fun j hj => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp S.2).1 hj)).2)
        (ordOf S)⟩
  have hli : LinearIndependent K vec := by
    rw [Fintype.linearIndependent_iff]
    intro coef hsum S'
    have hev := congrArg (fun x : ↥(Psub (m := m) kind b c e canonB) =>
      x.1 (fun p => (ordOf S' p).1)) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single S'] at hev
    · have hone : (vec S').1 (fun p => (ordOf S' p).1) = 1 := by
        dsimp only [vec, slater]
        trans (1 : Matrix (Fin m) (Fin m) K).det; swap; exact Matrix.det_one
        congr 1
        ext p q; simp only [Matrix.of_apply, Matrix.one_apply]
        have : (ordOf S' p).1 = (ordOf S' q).1 ↔ p = q :=
          ⟨fun h => (ordOf S').injective (Subtype.ext h), fun h => h ▸ rfl⟩
        by_cases h1 : (ordOf S' p).1 = (ordOf S' q).1
        · simp [h1, this.mp h1]
        · simp [h1, mt this.mpr h1]
      rw [hone, mul_one] at hev; exact hev
    · intro S _ hne
      have hnsub : ¬ S'.1 ⊆ S.1 := by
        intro hsub
        apply hne; apply Subtype.ext
        exact (Finset.eq_of_subset_of_card_le hsub (by
          rw [(Finset.mem_powersetCard.mp S.2).2, (Finset.mem_powersetCard.mp S'.2).2])).symm
      obtain ⟨j, hjS', hjS⟩ := Finset.not_subset.mp hnsub
      let p := (ordOf S').symm ⟨j, hjS'⟩
      have hp : (ordOf S' p).1 ∉ S.1 := by
        simpa [p, (ordOf S').apply_symm_apply] using hjS
      rw [show (vec S).1 (fun q => (ordOf S' q).1) = 0 from
        slater_eq_zero_of_not_mem S.1 (ordOf S) (v := fun q => (ordOf S' q).1) (a := p) hp, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcard : Fintype.card Idx = (∑ i : Fin o,
      if kind i = 0 then b i * max (c i) (e i)
      else if kind i = 1 then c i * b i / 2
      else if c i = 1 then b i else c i * (b i / 2) + b i % 2).choose m := by
    rw [Fintype.card_coe, Finset.card_powersetCard,
      show Jplus.card = _ from card_Jplus kind b c e hc he heven]
  rw [← hcard]
  exact hli.fintype_card_le_finrank
private lemma boolean_down_inj {K : Type} [Field K] [CharZero K] {U : Type} [DecidableEq U]
    (S : Finset U) (k : ℕ) (hcard : S.card < 2 * k) (g : Finset U → K)
    (hdown : ∀ T' ∈ S.powersetCard (k - 1), ∑ u ∈ S \ T', g (insert u T') = 0) :
    ∀ T ∈ S.powersetCard k, g T = 0 := by
  let D : (Finset U → K) → (Finset U → K) := fun h T' => ∑ u ∈ S \ T', h (insert u T')
  let Uop : (Finset U → K) → (Finset U → K) := fun h T => ∑ v ∈ T, h (T.erase v)
  have hcomm : ∀ (h : Finset U → K) (T : Finset U), T ⊆ S →
      D (Uop h) T - Uop (D h) T = ((S.card : K) - 2 * (T.card : K)) * h T := by
    intro h T hTS
    have hDU : D (Uop h) T =
        ((S \ T).card : K) * h T + ∑ u ∈ S \ T, ∑ v ∈ T, h (insert u (T.erase v)) := by
      change ∑ u ∈ S \ T, ∑ v ∈ insert u T, h ((insert u T).erase v) = _
      have hterm : ∀ u ∈ S \ T, ∑ v ∈ insert u T, h ((insert u T).erase v) =
          h T + ∑ v ∈ T, h (insert u (T.erase v)) := by
        intro u hu
        have hnot : u ∉ T := (Finset.mem_sdiff.mp hu).2
        rw [Finset.sum_insert hnot, Finset.erase_insert hnot]
        congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : u ≠ v := fun heq => hnot (heq ▸ hv)
        rw [Finset.erase_insert_of_ne hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hUD : Uop (D h) T =
        (T.card : K) * h T + ∑ u ∈ S \ T, ∑ v ∈ T, h (insert u (T.erase v)) := by
      change ∑ v ∈ T, ∑ u ∈ S \ (T.erase v), h (insert u (T.erase v)) = _
      have hterm : ∀ v ∈ T, ∑ u ∈ S \ (T.erase v), h (insert u (T.erase v)) =
          h T + ∑ u ∈ S \ T, h (insert u (T.erase v)) := by
        intro v hv
        have hset : S \ (T.erase v) = insert v (S \ T) := by
          ext u; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          constructor
          · intro ⟨huS, h⟩
            by_cases huv : u = v
            · exact Or.inl huv
            · exact Or.inr ⟨huS, fun huT => h ⟨huv, huT⟩⟩
          · rintro (rfl | ⟨huS, huT⟩)
            · exact ⟨hTS hv, fun h => h.1 rfl⟩
            · exact ⟨huS, fun h => huT h.2⟩
        have hnot : v ∉ S \ T := fun h => (Finset.mem_sdiff.mp h).2 hv
        rw [hset, Finset.sum_insert hnot, Finset.insert_erase hv]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_comm]
    rw [hDU, hUD]
    have hsdiff : ((S \ T).card : K) = (S.card : K) - (T.card : K) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS, Nat.cast_sub (Finset.card_le_card hTS)]
    rw [hsdiff]; ring
  have hiter : ∀ r : ℕ, 1 ≤ r → ∀ T ∈ S.powersetCard (k + r - 1),
      D (Uop^[r] g) T =
        ((r : K) * ((S.card : K) - 2 * (k : K) - (r : K) + 1)) * (Uop^[r - 1] g) T := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      intro T hT
      obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
      have hc := hcomm (Uop^[r] g) T hTS
      have hU_eq : Uop^[r + 1] g = Uop (Uop^[r] g) := Function.iterate_succ_apply' Uop r g
      rw [hU_eq]
      by_cases hr0 : r = 0
      · subst hr0
        have hUD0 : Uop (D g) T = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          apply hdown
          exact Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset v T).trans hTS, by
            rw [Finset.card_erase_of_mem hv]; omega⟩
        simp only [Function.iterate_zero, id_eq, Nat.sub_self, Nat.cast_one, one_mul, hUD0,
          sub_zero] at hc ⊢
        rw [hc, show (T.card : K) = (k : K) by exact_mod_cast (by omega : T.card = k)]
        ring
      · have hr1 : 1 ≤ r := by omega
        have hUD : Uop (D (Uop^[r] g)) T =
            ((r : K) * ((S.card : K) - 2 * (k : K) - (r : K) + 1)) * (Uop^[r] g) T := by
          change ∑ v ∈ T, D (Uop^[r] g) (T.erase v) = _
          have hterm : ∀ v ∈ T, D (Uop^[r] g) (T.erase v) =
              ((r : K) * ((S.card : K) - 2 * (k : K) - (r : K) + 1)) * (Uop^[r - 1] g) (T.erase v) := by
            intro v hv
            exact ih hr1 (T.erase v) (Finset.mem_powersetCard.mpr
              ⟨(Finset.erase_subset v T).trans hTS, by rw [Finset.card_erase_of_mem hv]; omega⟩)
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          congr 1
          have hprev : Uop^[r] g = Uop (Uop^[r - 1] g) := by
            obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
            exact Function.iterate_succ_apply' Uop r' g
          conv_rhs => rw [hprev]
        have hstep : D (Uop (Uop^[r] g)) T =
            Uop (D (Uop^[r] g)) T + ((S.card : K) - 2 * (T.card : K)) * (Uop^[r] g) T := by
          linear_combination hc
        rw [hstep, hUD, show (T.card : K) = (k : K) + (r : K) by
          exact_mod_cast (by omega : T.card = k + r)]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
  have hvan : ∀ t : ℕ, t ≤ S.card + 1 →
      ∀ T ∈ S.powersetCard (k + (S.card + 1 - t)), (Uop^[S.card + 1 - t] g) T = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ T hT
      have h1 := Finset.card_le_card (Finset.mem_powersetCard.mp hT).1
      have h2 := (Finset.mem_powersetCard.mp hT).2
      omega
    | succ t ih =>
      intro ht T hT
      let r := S.card + 1 - t
      have hr1 : 1 ≤ r := by omega
      have hrm1 : S.card + 1 - (t + 1) = r - 1 := by omega
      rw [hrm1] at hT ⊢
      have hDT : D (Uop^[r] g) T = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        apply ih (by omega)
        obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
        have huS := (Finset.mem_sdiff.mp hu).1
        have hunot := (Finset.mem_sdiff.mp hu).2
        exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset huS hTS, by
          rw [Finset.card_insert_of_notMem hunot]; omega⟩
      have heq := hiter r hr1 T (by
        obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
        exact Finset.mem_powersetCard.mpr ⟨hTS, by omega⟩)
      rw [hDT] at heq
      have hcoef_ne : ((r : K) * ((S.card : K) - 2 * (k : K) - (r : K) + 1)) ≠ 0 := by
        have hz : ((r : ℤ) * ((S.card : ℤ) - 2 * (k : ℤ) - (r : ℤ) + 1)) ≠ 0 := by
          have h1 : (r : ℤ) ≠ 0 := by omega
          have h2 : (S.card : ℤ) - 2 * (k : ℤ) - (r : ℤ) + 1 ≠ 0 := by omega
          exact mul_ne_zero h1 h2
        exact_mod_cast hz
      exact (mul_eq_zero.mp heq.symm).resolve_left hcoef_ne
  intro T hT
  have h := hvan (S.card + 1) le_rfl T (by simpa using hT)
  simpa using h
private lemma vanish_of_matched_pairs {K : Type} [Field K] [CharZero K] {J U : Type}
    [Fintype U] [DecidableEq J] [DecidableEq U] {m : ℕ}
    {f : (Fin m → J) → K}
    (halt : ∀ (v : Fin m → J) (a z : Fin m), a ≠ z → f (v ∘ Equiv.swap a z) = -f v)
    (α β : U → J) (hα : Function.Injective α) (hβ : Function.Injective β)
    (hdisj : ∀ u₁ u₂ : U, α u₁ ≠ β u₂)
    (hcontr : ∀ (a z : Fin m), a ≠ z → ∀ v : Fin m → J,
      ∑ u : U, f (Function.update (Function.update v a (α u)) z (β u)) = 0)
    (v : Fin m → J) (hvinj : Function.Injective v)
    (hgt : ((Finset.univ : Finset U).filter (fun u => α u ∉ Set.range v ∧ β u ∉ Set.range v)).card <
      ((Finset.univ : Finset U).filter (fun u => α u ∈ Set.range v ∧ β u ∈ Set.range v)).card) :
    f v = 0 := by
  let A : Finset U := Finset.univ.filter (fun u => α u ∈ Set.range v ∧ β u ∈ Set.range v)
  let B : Finset U := Finset.univ.filter (fun u => α u ∉ Set.range v ∧ β u ∉ Set.range v)
  let S : Finset U := A ∪ B
  let k := A.card
  have hBA : B.card < A.card := hgt
  have hk_def : k = A.card := rfl
  have hkpos : 1 ≤ k := by omega
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro u hA hB
    exact (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hA).2.1
  have hScard : S.card < 2 * k := by
    change (A ∪ B).card < 2 * k; rw [Finset.card_union_of_disjoint hAB_disj]; omega
  let eA : Fin k ≃ {u // u ∈ A} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let posA : Fin k → Fin m := fun j =>
    ((Finset.mem_filter.mp (eA j).2).2.1).choose
  let posB : Fin k → Fin m := fun j =>
    ((Finset.mem_filter.mp (eA j).2).2.2).choose
  have hposA : ∀ j : Fin k, v (posA j) = α (eA j).1 :=
    fun j => ((Finset.mem_filter.mp (eA j).2).2.1).choose_spec
  have hposB : ∀ j : Fin k, v (posB j) = β (eA j).1 :=
    fun j => ((Finset.mem_filter.mp (eA j).2).2.2).choose_spec
  have hposA_inj : Function.Injective posA := fun i j h =>
    eA.injective (Subtype.ext (hα (by rw [← hposA i, ← hposA j, h])))
  have hposB_inj : Function.Injective posB := fun i j h =>
    eA.injective (Subtype.ext (hβ (by rw [← hposB i, ← hposB j, h])))
  have hposAB_ne : ∀ i j : Fin k, posA i ≠ posB j := fun i j h =>
    hdisj (eA i).1 (eA j).1 (by rw [← hposA i, ← hposB j, h])
  let putPairs (pair : Fin k → U) : Fin m → J := fun p =>
    if h : ∃ j : Fin k, posA j = p then α (pair h.choose)
    else if h' : ∃ j : Fin k, posB j = p then β (pair h'.choose)
    else v p
  have hput_A : ∀ pair j, putPairs pair (posA j) = α (pair j) := by
    intro pair j
    have h : ∃ i, posA i = posA j := ⟨j, rfl⟩
    simp only [putPairs, dif_pos h, hposA_inj h.choose_spec]
  have hput_B : ∀ pair j, putPairs pair (posB j) = β (pair j) := by
    intro pair j
    have h : ¬ ∃ i, posA i = posB j := fun ⟨i, hi⟩ => hposAB_ne i j hi
    have h' : ∃ i, posB i = posB j := ⟨j, rfl⟩
    simp only [putPairs, dif_neg h, dif_pos h', hposB_inj h'.choose_spec]
  have hput_other : ∀ pair p, (∀ j, posA j ≠ p) → (∀ j, posB j ≠ p) → putPairs pair p = v p := by
    intro pair p ha hb
    have h1 : ¬ ∃ j, posA j = p := fun ⟨j, hj⟩ => ha j hj
    have h2 : ¬ ∃ j, posB j = p := fun ⟨j, hj⟩ => hb j hj
    simp [putPairs, dif_neg h1, dif_neg h2]
  have hput_swap : ∀ (pair : Fin k → U) (i j : Fin k),
      f (putPairs (pair ∘ Equiv.swap i j)) = f (putPairs pair) := by
    intro pair i j
    by_cases hij : i = j
    · subst hij; simp
    · have hsw : putPairs (pair ∘ Equiv.swap i j) =
          (putPairs pair ∘ Equiv.swap (posA i) (posA j)) ∘ Equiv.swap (posB i) (posB j) := by
        funext p
        by_cases ha : ∃ t, posA t = p
        · obtain ⟨t, rfl⟩ := ha
          have hnb : posA t ≠ posB i ∧ posA t ≠ posB j := ⟨hposAB_ne t i, hposAB_ne t j⟩
          simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hnb.1 hnb.2]
          by_cases hti : t = i
          · subst hti; simp [hput_A]
          · by_cases htj : t = j
            · subst htj; simp [hput_A]
            · simp [Equiv.swap_apply_of_ne_of_ne hti htj,
                Equiv.swap_apply_of_ne_of_ne (fun h => hti (hposA_inj h))
                  (fun h => htj (hposA_inj h)), hput_A]
        · by_cases hb : ∃ t, posB t = p
          · obtain ⟨t, rfl⟩ := hb
            by_cases hti : t = i
            · subst hti
              have hna : posB j ≠ posA t ∧ posB j ≠ posA j :=
                ⟨(hposAB_ne t j).symm, (hposAB_ne j j).symm⟩
              simp [hput_B, Equiv.swap_apply_of_ne_of_ne hna.1 hna.2]
            · by_cases htj : t = j
              · subst htj
                have hna : posB i ≠ posA i ∧ posB i ≠ posA t :=
                  ⟨(hposAB_ne i i).symm, (hposAB_ne t i).symm⟩
                simp [hput_B, Equiv.swap_apply_of_ne_of_ne hna.1 hna.2]
              · have hnb : posB t ≠ posA i ∧ posB t ≠ posA j :=
                  ⟨(hposAB_ne i t).symm, (hposAB_ne j t).symm⟩
                simp [Equiv.swap_apply_of_ne_of_ne hti htj,
                  Equiv.swap_apply_of_ne_of_ne (fun h => hti (hposB_inj h))
                    (fun h => htj (hposB_inj h)),
                  Equiv.swap_apply_of_ne_of_ne hnb.1 hnb.2, hput_B]
          · push Not at ha hb
            have h1 := Equiv.swap_apply_of_ne_of_ne (hb i).symm (hb j).symm
            have h2 := Equiv.swap_apply_of_ne_of_ne (ha i).symm (ha j).symm
            simp only [Function.comp_apply, h1, h2]
            rw [hput_other _ p ha hb, hput_other _ p ha hb]
      rw [hsw, halt _ (posB i) (posB j) (fun h => hij (hposB_inj h)),
        halt _ (posA i) (posA j) (fun h => hij (hposA_inj h)), neg_neg]
  have hput_perm : ∀ (pair : Fin k → U) (σ : Equiv.Perm (Fin k)),
      f (putPairs (pair ∘ σ)) = f (putPairs pair) := by
    intro pair σ
    induction σ using Equiv.Perm.swap_induction_on generalizing pair with
    | one => simp
    | swap_mul σ i j _ ih =>
      have hc : (pair ∘ (Equiv.swap i j * σ)) = (pair ∘ Equiv.swap i j) ∘ σ := by
        funext t; rfl
      rw [hc, ih _, hput_swap pair i j]
  let g : Finset U → K := fun T =>
    if hT : T.card = k then
      f (putPairs (fun j => (((Fintype.equivFinOfCardEq (α := {u // u ∈ T}) (by rw [Fintype.card_coe, hT])).symm) j).1))
    else 0
  have hg_eval : ∀ (T : Finset U) (eT : Fin k ≃ {u // u ∈ T}),
      g T = f (putPairs (fun j => (eT j).1)) := by
    intro T eT
    have hT : T.card = k := by
      rw [← Fintype.card_coe, Fintype.card_congr eT.symm, Fintype.card_fin]
    simp only [g, dif_pos hT]
    let e₀ : Fin k ≃ {u // u ∈ T} := (Fintype.equivFinOfCardEq (α := {u // u ∈ T}) (by rw [Fintype.card_coe, hT])).symm
    let σ : Equiv.Perm (Fin k) := eT.trans e₀.symm
    have hcomp : (fun j => (e₀ j).1) = (fun j => (eT j).1) ∘ σ.symm := by
      funext j; simp [σ]
    rw [hcomp, hput_perm]
  have hgA : g A = f v := by
    rw [hg_eval A eA]
    congr 1; funext p
    by_cases ha : ∃ j, posA j = p
    · obtain ⟨j, rfl⟩ := ha; rw [hput_A (fun j => (eA j).1) j, hposA]
    · by_cases hb : ∃ j, posB j = p
      · obtain ⟨j, rfl⟩ := hb; rw [hput_B (fun j => (eA j).1) j, hposB]
      · push Not at ha hb; exact hput_other (fun j => (eA j).1) p ha hb
  have hdown : ∀ T' ∈ S.powersetCard (k - 1), ∑ u ∈ S \ T', g (insert u T') = 0 := by
    intro T' hT'
    obtain ⟨hT'S, hT'c⟩ := Finset.mem_powersetCard.mp hT'
    let eT' : Fin (k - 1) ≃ {u // u ∈ T'} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT'c])).symm
    let last : Fin k := ⟨k - 1, by omega⟩
    let base : Fin k → U := fun j =>
      if h : j.val < k - 1 then (eT' ⟨j.val, h⟩).1 else (eA last).1
    let w : Fin m → J := putPairs base
    have hstep : ∀ u ∈ S \ T', g (insert u T') =
        f (Function.update (Function.update w (posA last) (α u)) (posB last) (β u)) := by
      intro u hu
      have hunot : u ∉ T' := (Finset.mem_sdiff.mp hu).2
      let eT : Fin k ≃ {x // x ∈ insert u T'} :=
        { toFun := fun j =>
            if h : j.val < k - 1 then ⟨(eT' ⟨j.val, h⟩).1, Finset.mem_insert_of_mem (eT' ⟨j.val, h⟩).2⟩
            else ⟨u, Finset.mem_insert_self u T'⟩
          invFun := fun ⟨x, hx⟩ =>
            if h : x = u then last
            else ⟨(eT'.symm ⟨x, (Finset.mem_insert.mp hx).resolve_left h⟩).val, by omega⟩
          left_inv := fun j => by
            by_cases h : j.val < k - 1
            · have hne : (eT' ⟨j.val, h⟩).1 ≠ u := fun heq => hunot (heq ▸ (eT' ⟨j.val, h⟩).2)
              simp [h, hne]
            · have hj : j = last := Fin.ext (by dsimp only [last]; omega)
              subst hj; simp [last]
          right_inv := fun ⟨x, hx⟩ => by
            by_cases h : x = u
            · subst h; simp [last]
            · have hxT' : x ∈ T' := (Finset.mem_insert.mp hx).resolve_left h
              simp [h, (eT'.symm ⟨x, hxT'⟩).isLt] }
      rw [hg_eval (insert u T') eT]
      congr 1; funext p
      by_cases hpz : p = posB last
      · subst hpz; simp [hput_B, eT, last]
      · by_cases hpa : p = posA last
        · subst hpa; simp [hput_A, eT, last, hposAB_ne last last]
        · simp only [Function.update_of_ne hpz, Function.update_of_ne hpa]
          by_cases ha : ∃ j, posA j = p
          · obtain ⟨j, rfl⟩ := ha
            have hj : j.val < k - 1 := by
              by_contra hge; exact hpa (congrArg posA (Fin.ext (by dsimp only [last]; omega)))
            simp [w, hput_A, eT, base, hj]
          · by_cases hb : ∃ j, posB j = p
            · obtain ⟨j, rfl⟩ := hb
              have hj : j.val < k - 1 := by
                by_contra hge; exact hpz (congrArg posB (Fin.ext (by dsimp only [last]; omega)))
              simp [w, hput_B, eT, base, hj]
            · push Not at ha hb; simp [w, hput_other _ p ha hb]
    rw [Finset.sum_congr rfl hstep]
    have hrest_zero : ∀ u : U, u ∉ S \ T' →
        f (Function.update (Function.update w (posA last) (α u)) (posB last) (β u)) = 0 := by
      intro u hu
      by_cases huT' : u ∈ T'
      · let j0 := eT'.symm ⟨u, huT'⟩
        let j : Fin k := ⟨j0.val, by omega⟩
        have hja : posA j ≠ posA last := fun h => by
          have hj0 := j0.isLt; have := congrArg Fin.val (hposA_inj h); dsimp only [j, last] at this; omega
        have hjb : posA j ≠ posB last := hposAB_ne j last
        refine alt_eq_zero_of_eq halt hja ?_
        simp only [Function.update_of_ne hjb, Function.update_of_ne hja,
          Function.update_of_ne (hposAB_ne last last), Function.update_self]
        change putPairs base (posA j) = α u
        rw [hput_A base j]
        simp [base, j0.isLt, j]
        exact congrArg (fun x : {y // y ∈ T'} => α x.1) (eT'.apply_symm_apply ⟨u, huT'⟩)
      · have huS : u ∉ S := fun h => hu (Finset.mem_sdiff.mpr ⟨h, huT'⟩)
        have hnotA : u ∉ A := fun h => huS (Finset.mem_union_left B h)
        have hnotB : u ∉ B := fun h => huS (Finset.mem_union_right A h)
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnotA hnotB
        by_cases hαv : α u ∈ Set.range v
        · have hβv : β u ∉ Set.range v := hnotA hαv
          obtain ⟨p, hp⟩ := hαv
          have hpa : p ≠ posA last := by
            intro heq; rw [heq, hposA] at hp
            exact hnotA (by rw [← hα hp]; exact (Finset.mem_filter.mp (eA last).2).2.1)
              (by rw [← hα hp]; exact (Finset.mem_filter.mp (eA last).2).2.2)
          have hpb : p ≠ posB last := fun heq => by
            rw [heq, hposB] at hp; exact hdisj u (eA last).1 hp.symm
          have hpa_all : ∀ j, posA j ≠ p := fun j heq => by
            rw [← heq, hposA] at hp
            exact hnotA (by rw [← hα hp]; exact (Finset.mem_filter.mp (eA j).2).2.1)
              (by rw [← hα hp]; exact (Finset.mem_filter.mp (eA j).2).2.2)
          have hpb_all : ∀ j, posB j ≠ p := fun j heq => by
            rw [← heq, hposB] at hp; exact hdisj u (eA j).1 hp.symm
          refine alt_eq_zero_of_eq halt hpa ?_
          simp only [Function.update_of_ne hpb, Function.update_of_ne hpa,
            Function.update_of_ne (hposAB_ne last last), Function.update_self]
          change putPairs base p = α u; rw [hput_other base p hpa_all hpb_all, hp]
        · have hβv : β u ∈ Set.range v := by
            by_contra hnb; exact hnotB hαv hnb
          obtain ⟨p, hp⟩ := hβv
          have hpa_all : ∀ j, posA j ≠ p := fun j heq => by
            rw [← heq, hposA] at hp; exact hdisj (eA j).1 u hp
          have hpb_all : ∀ j, posB j ≠ p := fun j heq => by
            rw [← heq, hposB] at hp
            exact hαv (by rw [← hβ hp]; exact (Finset.mem_filter.mp (eA j).2).2.1)
          refine alt_eq_zero_of_eq halt (hpb_all last).symm ?_
          simp only [Function.update_of_ne (hpb_all last).symm,
            Function.update_of_ne (hpa_all last).symm, Function.update_self]
          change putPairs base p = β u; rw [hput_other base p hpa_all hpb_all, hp]
    rw [show ∑ u ∈ S \ T',
        f (Function.update (Function.update w (posA last) (α u)) (posB last) (β u)) =
        ∑ u : U, f (Function.update (Function.update w (posA last) (α u)) (posB last) (β u)) from
      Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hrest_zero u hu)]
    exact hcontr (posA last) (posB last) (hposAB_ne last last) w
  rw [← hgA]
  exact boolean_down_inj S k hScard g hdown A (Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, rfl⟩)
private lemma Psub_eq_bot_of_lt {K : Type} [Field K] [CharZero K] {m o : ℕ}
    (kind : Fin o → Fin 3) (b c e : Fin o → ℕ)
    (hc : ∀ i, 0 < c i) (he : ∀ i, kind i ≠ 0 → e i = 0)
    (heven : ∀ i, kind i = 1 → Even (b i))
    (canonB : ∀ i : Fin o, Matrix (Fin (b i)) (Fin (b i)) K)
    (hB0 : ∀ i, kind i = 0 → canonB i = 1)
    (hB1 : ∀ i, kind i = 1 → canonB i = stdSymp K (b i))
    (hB2 : ∀ i, kind i = 2 → canonB i = stdHyp K (b i))
    (hR : (∑ i : Fin o,
      if kind i = 0 then b i * max (c i) (e i)
      else if kind i = 1 then c i * b i / 2
      else if c i = 1 then b i else c i * (b i / 2) + b i % 2) < m) :
    Psub (m := m) kind b c e canonB = ⊥ := by
  classical
  let J := Σ i : Fin o, Fin (c i + e i) × Fin (b i)
  let cap : Fin o → ℕ := fun i =>
    if kind i = 0 then b i * max (c i) (e i)
    else if kind i = 1 then c i * b i / 2
    else if c i = 1 then b i else c i * (b i / 2) + b i % 2
  rw [eq_bot_iff]
  intro f hf
  ext v
  change f v = 0
  by_cases hvinj : Function.Injective v
  · let cnt : Fin o → ℕ := fun i => (Finset.univ.filter (fun p : Fin m => (v p).1 = i)).card
    have hsum_cnt : ∑ i : Fin o, cnt i = m := by
      rw [← Finset.card_biUnion]
      · have hunion : Finset.univ.biUnion (fun i : Fin o =>
            Finset.univ.filter (fun p : Fin m => (v p).1 = i)) = Finset.univ := by
          ext p; simp
        rw [hunion, Finset.card_fin]
      · intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun p hi hj =>
          hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    have hlt_sum : ∑ i : Fin o, cap i < ∑ i : Fin o, cnt i := by rwa [hsum_cnt]
    obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hlt_sum
    let slotCnt : Fin (c i + e i) → ℕ := fun x =>
      ((Finset.univ : Finset (Fin (b i))).filter (fun u => (⟨i, x, u⟩ : J) ∈ Set.range v)).card
    have hcnt_eq : cnt i = ∑ x : Fin (c i + e i), slotCnt x := by
      change (Finset.univ.filter (fun p : Fin m => (v p).1 = i)).card = _
      have hcard_rhs : ∑ x : Fin (c i + e i), slotCnt x =
          ((Finset.univ : Finset (Fin (c i + e i) × Fin (b i))).filter
            (fun xu => (⟨i, xu⟩ : J) ∈ Set.range v)).card := by
        rw [show (Finset.univ : Finset (Fin (c i + e i) × Fin (b i))).filter
            (fun xu : Fin (c i + e i) × Fin (b i) => (⟨i, xu⟩ : J) ∈ Set.range v) =
            Finset.univ.biUnion (fun x : Fin (c i + e i) =>
              ((Finset.univ : Finset (Fin (b i))).filter
                (fun u => (⟨i, x, u⟩ : J) ∈ Set.range v)).map
                (⟨fun u => (x, u), fun _ _ h => (Prod.mk.inj h).2⟩ : Fin (b i) ↪ Fin (c i + e i) × Fin (b i))) by
          ext ⟨x, u⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
          constructor
          · intro h; exact ⟨x, u, h, rfl⟩
          · rintro ⟨x', u', h, heq⟩
            change (x', u') = (x, u) at heq
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact h]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun x _ => (Finset.card_map _).symm
        · intro x₁ _ x₂ _ hne
          exact Finset.disjoint_left.mpr fun ⟨x, u⟩ h1 h2 => by
            obtain ⟨u₁, _, h1'⟩ := Finset.mem_map.mp h1
            obtain ⟨u₂, _, h2'⟩ := Finset.mem_map.mp h2
            change (x₁, u₁) = (x, u) at h1'
            change (x₂, u₂) = (x, u) at h2'
            exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
      rw [hcard_rhs]
      refine Finset.card_bij (fun p hp => cast (by rw [(Finset.mem_filter.mp hp).2]) (v p).2)
        ?_ ?_ ?_
      · intro p hp
        have hpi := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, ?_⟩⟩
        exact Sigma.ext hpi (by simp)
      · intro p₁ hp₁ p₂ hp₂ h
        apply hvinj
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have heq1 : (⟨i, cast (by rw [h1]) (v p₁).2⟩ : J) = v p₁ := by
          cases h1; cases v p₁; rfl
        have heq2 : (⟨i, cast (by rw [h2]) (v p₂).2⟩ : J) = v p₂ := by
          cases h2; cases v p₂; rfl
        rw [← heq1, ← heq2, h]
      · intro ⟨x, u⟩ hxu
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hxu).2
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Sigma.fst hp⟩, ?_⟩
        have h1 : (v p).1 = i := congrArg Sigma.fst hp
        have h2 : HEq (v p).2 (x, u) := (Sigma.mk.inj hp).2
        exact eq_of_heq ((cast_heq _ _).trans h2)
    have hcnt_gt : cap i < ∑ x : Fin (c i + e i), slotCnt x := by rwa [← hcnt_eq]
    by_cases hk0 : kind i = 0
    · simp only [cap, hk0, ite_true] at hcnt_gt
      have hpair_contr : ∀ (x y : Fin (c i + e i)), x.val < c i → c i ≤ y.val →
          ∀ a z : Fin m, a ≠ z → ∀ w : Fin m → J,
            ∑ u : Fin (b i), f (Function.update (Function.update w a ⟨i, x, u⟩) z ⟨i, y, u⟩) = 0 := by
        intro x y hx hy a z hne w
        have h := hf.2 i x y (Or.inr ⟨hx, hy⟩) a z hne w
        rw [hB0 i hk0] at h
        simpa [Matrix.one_apply] using h
      have hAB_of_gt : ∀ (x y : Fin (c i + e i)), x.val < c i → c i ≤ y.val →
          b i < slotCnt x + slotCnt y → f v = 0 := by
        intro x y hx hy hgt
        refine vanish_of_matched_pairs hf.1
          (fun u : Fin (b i) => (⟨i, x, u⟩ : J))
          (fun u : Fin (b i) => (⟨i, y, u⟩ : J))
          (fun _ _ h => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
          (fun _ _ h => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
          (fun _ _ h => by
            have := congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).1; omega)
          (hpair_contr x y hx hy) v hvinj ?_
        let Sx := (Finset.univ : Finset (Fin (b i))).filter (fun u => (⟨i, x, u⟩ : J) ∈ Set.range v)
        let Sy := (Finset.univ : Finset (Fin (b i))).filter (fun u => (⟨i, y, u⟩ : J) ∈ Set.range v)
        have hA : (Finset.univ.filter fun u : Fin (b i) =>
            (⟨i, x, u⟩ : J) ∈ Set.range v ∧ (⟨i, y, u⟩ : J) ∈ Set.range v) = Sx ∩ Sy := by
          ext u; simp [Sx, Sy]
        have hB : (Finset.univ.filter fun u : Fin (b i) =>
            (⟨i, x, u⟩ : J) ∉ Set.range v ∧ (⟨i, y, u⟩ : J) ∉ Set.range v) =
            Finset.univ \ (Sx ∪ Sy) := by
          ext u; simp [Sx, Sy]
        rw [hA, hB, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_fin]
        have hui := Finset.card_union_add_card_inter Sx Sy
        have hule : (Sx ∪ Sy).card ≤ b i := le_trans (Finset.card_le_univ _) (by simp)
        change b i < Sx.card + Sy.card at hgt
        omega
      by_cases hle : e i ≤ c i
      · rw [max_eq_left hle] at hcnt_gt
        have hsplit : ∑ x : Fin (c i + e i), slotCnt x =
            (∑ x : Fin (c i), slotCnt ⟨x.val, by omega⟩) +
            (∑ y : Fin (e i), slotCnt ⟨c i + y.val, by omega⟩) := by
          rw [← Equiv.sum_comp finSumFinEquiv slotCnt, Fintype.sum_sum_type]
          rfl
        have hslot_le : ∀ x : Fin (c i + e i), slotCnt x ≤ b i := fun x =>
          le_trans (Finset.card_filter_le _ _) (by simp)
        have hcmp : ∑ y : Fin (e i), (b i - slotCnt ⟨y.val, by omega⟩) <
            ∑ y : Fin (e i), slotCnt ⟨c i + y.val, by omega⟩ := by
          have h1 : ∑ y : Fin (e i), (b i - slotCnt ⟨y.val, by omega⟩) ≤
              ∑ x : Fin (c i), (b i - slotCnt ⟨x.val, by omega⟩) := by
            calc ∑ y : Fin (e i), (b i - slotCnt ⟨y.val, by omega⟩)
                = ∑ x ∈ (Finset.univ : Finset (Fin (c i))).filter (fun x => x.val < e i),
                    (b i - slotCnt ⟨x.val, by omega⟩) := by
                  refine Finset.sum_bij (fun y _ => ⟨y.val, by omega⟩)
                    (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩)
                    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                    (fun x hx => ⟨⟨x.val, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
                    (fun _ _ => rfl)
              _ ≤ ∑ x : Fin (c i), (b i - slotCnt ⟨x.val, by omega⟩) :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          have h2 : (∑ x : Fin (c i), (b i - slotCnt ⟨x.val, by omega⟩)) +
              (∑ x : Fin (c i), slotCnt ⟨x.val, by omega⟩) = b i * c i := by
            rw [← Finset.sum_add_distrib]
            calc ∑ x : Fin (c i), (b i - slotCnt ⟨x.val, by omega⟩ + slotCnt ⟨x.val, by omega⟩)
                = ∑ _x : Fin (c i), b i :=
                  Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hslot_le _)
              _ = b i * c i := by simp [mul_comm]
          rw [hsplit] at hcnt_gt; omega
        obtain ⟨y, _, hy⟩ := Finset.exists_lt_of_sum_lt hcmp
        have hsl := hslot_le ⟨y.val, by omega⟩
        exact hAB_of_gt ⟨y.val, by omega⟩ ⟨c i + y.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by omega)
      · have hlt : c i < e i := by omega
        rw [max_eq_right hlt.le] at hcnt_gt
        have hsplit : ∑ x : Fin (c i + e i), slotCnt x =
            (∑ x : Fin (c i), slotCnt ⟨x.val, by omega⟩) +
            (∑ y : Fin (e i), slotCnt ⟨c i + y.val, by omega⟩) := by
          rw [← Equiv.sum_comp finSumFinEquiv slotCnt, Fintype.sum_sum_type]
          rfl
        have hslot_le : ∀ x : Fin (c i + e i), slotCnt x ≤ b i := fun x =>
          le_trans (Finset.card_filter_le _ _) (by simp)
        have hcmp : ∑ x : Fin (c i), (b i - slotCnt ⟨c i + x.val, by omega⟩) <
            ∑ x : Fin (c i), slotCnt ⟨x.val, by omega⟩ := by
          have h1 : ∑ x : Fin (c i), (b i - slotCnt ⟨c i + x.val, by omega⟩) ≤
              ∑ y : Fin (e i), (b i - slotCnt ⟨c i + y.val, by omega⟩) := by
            calc ∑ x : Fin (c i), (b i - slotCnt ⟨c i + x.val, by omega⟩)
                = ∑ y ∈ (Finset.univ : Finset (Fin (e i))).filter (fun y => y.val < c i),
                    (b i - slotCnt ⟨c i + y.val, by omega⟩) := by
                  refine Finset.sum_bij (fun x _ => ⟨x.val, by omega⟩)
                    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩)
                    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                    (fun y hy => ⟨⟨y.val, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
                    (fun _ _ => rfl)
              _ ≤ ∑ y : Fin (e i), (b i - slotCnt ⟨c i + y.val, by omega⟩) :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          have h2 : (∑ y : Fin (e i), (b i - slotCnt ⟨c i + y.val, by omega⟩)) +
              (∑ y : Fin (e i), slotCnt ⟨c i + y.val, by omega⟩) = b i * e i := by
            rw [← Finset.sum_add_distrib]
            calc ∑ y : Fin (e i),
                    (b i - slotCnt ⟨c i + y.val, by omega⟩ + slotCnt ⟨c i + y.val, by omega⟩)
                = ∑ _y : Fin (e i), b i :=
                  Finset.sum_congr rfl fun y _ => Nat.sub_add_cancel (hslot_le _)
              _ = b i * e i := by simp [mul_comm]
          rw [hsplit] at hcnt_gt; omega
        obtain ⟨x, _, hx⟩ := Finset.exists_lt_of_sum_lt hcmp
        have hsl := hslot_le ⟨c i + x.val, by omega⟩
        exact hAB_of_gt ⟨x.val, by omega⟩ ⟨c i + x.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by omega)
    · have he0 : e i = 0 := he i hk0
      by_cases hk1 : kind i = 1
      · simp only [cap, hk0, ite_false] at hcnt_gt
        simp only [hk1, ite_true] at hcnt_gt
        obtain ⟨k, hbk⟩ := heven i hk1
        have hcap_eq : c i * b i / 2 = ∑ _x : Fin (c i + e i), k := by
          rw [hbk, he0, add_zero, Finset.sum_const, Finset.card_fin, smul_eq_mul,
            show c i * (k + k) = 2 * (c i * k) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
        rw [hcap_eq] at hcnt_gt
        obtain ⟨x, _, hx⟩ := Finset.exists_lt_of_sum_lt hcnt_gt
        let α : Fin k → J := fun t => ⟨i, x, ⟨2 * t.val, by omega⟩⟩
        let β : Fin k → J := fun t => ⟨i, x, ⟨2 * t.val + 1, by omega⟩⟩
        refine vanish_of_matched_pairs hf.1 α β
          (fun _ _ h => Fin.ext (by have := congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2; dsimp only [α] at this; omega))
          (fun _ _ h => Fin.ext (by have := congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2; dsimp only [β] at this; omega))
          (fun _ _ h => by have := congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2; dsimp only [α, β] at this; omega)
          ?_ v hvinj ?_
        · intro a z hne w
          have h := hf.2 i x x (Or.inl hk0) a z hne w
          rw [hB1 i hk1] at h
          have hpair_eq : (∑ u : Fin (b i), ∑ u' : Fin (b i), stdSymp K (b i) u u' *
              f (Function.update (Function.update w a ⟨i, x, u⟩) z ⟨i, x, u'⟩)) =
              2 * ∑ t : Fin k, f (Function.update (Function.update w a (α t)) z (β t)) := by
            have h1 : ∀ u : Fin (b i),
                ∑ u' : Fin (b i), stdSymp K (b i) u u' *
                  f (Function.update (Function.update w a ⟨i, x, u⟩) z ⟨i, x, u'⟩) =
                if h0 : u.val % 2 = 0 then
                  f (Function.update (Function.update w a ⟨i, x, u⟩) z ⟨i, x, ⟨u.val + 1, by omega⟩⟩)
                else
                  -f (Function.update (Function.update w a ⟨i, x, u⟩) z ⟨i, x, ⟨u.val - 1, by omega⟩⟩) := by
              intro u
              by_cases h0 : u.val % 2 = 0
              · rw [dif_pos h0]
                rw [Finset.sum_eq_single ⟨u.val + 1, by omega⟩]
                · simp [stdSymp, h0]
                · intro u' _ hne'
                  have hne_v : u'.val ≠ u.val + 1 := fun hv => hne' (Fin.ext hv)
                  simp [stdSymp, h0, hne_v]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · rw [dif_neg h0]
                rw [Finset.sum_eq_single ⟨u.val - 1, by omega⟩]
                · have h1' : u.val % 2 = 1 ∧ u.val = u.val - 1 + 1 := by omega
                  simp only [stdSymp, Matrix.of_apply, h0, false_and, ite_false]
                  change (if u.val % 2 = 1 ∧ u.val = u.val - 1 + 1 then (-1 : K) else 0) * _ = _
                  rw [ite_eq_left_iff.mpr fun h => absurd h1' h]; ring
                · intro u' _ hne'
                  have hne_v : u.val ≠ u'.val + 1 := fun hv => hne' (Fin.ext (by dsimp only; omega))
                  simp [stdSymp, h0, hne_v]
                · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [Finset.sum_congr rfl fun u _ => h1 u]
            let s0 := (Finset.univ : Finset (Fin (b i))).filter (fun u => u.val % 2 = 0)
            let s1 := (Finset.univ : Finset (Fin (b i))).filter (fun u => u.val % 2 ≠ 0)
            have hdisj : Disjoint s0 s1 := by
              rw [Finset.disjoint_left]; intro u h0 h1'
              exact (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h0).2
            have hun : s0 ∪ s1 = Finset.univ := by ext u; simp [s0, s1]; omega
            rw [← hun, Finset.sum_union hdisj]
            have hs0_eq : ∑ u ∈ s0, (if h0 : u.val % 2 = 0 then
                f (Function.update (Function.update w a ⟨i, x, u⟩) z ⟨i, x, ⟨u.val + 1, by omega⟩⟩)
                else -f (Function.update (Function.update w a ⟨i, x, u⟩) z ⟨i, x, ⟨u.val - 1, by omega⟩⟩)) =
                ∑ t : Fin k, f (Function.update (Function.update w a (α t)) z (β t)) := by
              refine (Finset.sum_bij (fun t _ => (⟨2 * t.val, by omega⟩ : Fin (b i)))
                (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
                (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
                (fun u hu => ⟨⟨u.val / 2, by omega⟩, Finset.mem_univ _,
                  Fin.ext (by have := (Finset.mem_filter.mp hu).2; dsimp only; omega)⟩)
                (fun t _ => by simp [α, β, show (2 * t.val) % 2 = 0 by omega])).symm
            have hs1_eq : ∑ u ∈ s1, (if h0 : u.val % 2 = 0 then
                f (Function.update (Function.update w a ⟨i, x, u⟩) z ⟨i, x, ⟨u.val + 1, by omega⟩⟩)
                else -f (Function.update (Function.update w a ⟨i, x, u⟩) z ⟨i, x, ⟨u.val - 1, by omega⟩⟩)) =
                ∑ t : Fin k, f (Function.update (Function.update w a (α t)) z (β t)) := by
              refine (Finset.sum_bij (fun t _ => (⟨2 * t.val + 1, by omega⟩ : Fin (b i)))
                (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
                (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
                (fun u hu => ⟨⟨u.val / 2, by omega⟩, Finset.mem_univ _,
                  Fin.ext (by have := (Finset.mem_filter.mp hu).2; dsimp only; omega)⟩)
                (fun t _ => by
                  dsimp only
                  rw [dite_eq_right (show ¬ (2 * t.val + 1) % 2 = 0 by omega)]
                  simp only [show 2 * t.val + 1 - 1 = 2 * t.val by omega]
                  have hsw : Function.update (Function.update w a (β t)) z (α t) =
                      (Function.update (Function.update w a (α t)) z (β t)) ∘ Equiv.swap a z := by
                    funext p
                    by_cases hpz : p = z
                    · subst hpz; simp [hne]
                    · by_cases hpa : p = a
                      · subst hpa; simp [hne]
                      · simp [Equiv.swap_apply_of_ne_of_ne hpa hpz, hpa, hpz]
                  change f (Function.update (Function.update w a (α t)) z (β t)) =
                    -f (Function.update (Function.update w a (β t)) z (α t))
                  rw [hsw, hf.1 _ a z hne, neg_neg])).symm
            rw [hs0_eq, hs1_eq, two_mul]
          rw [hpair_eq] at h
          exact (mul_eq_zero.mp h).resolve_left (by norm_num)
        · -- Count A, B, C over Fin k
          let Aset := (Finset.univ : Finset (Fin k)).filter (fun t => α t ∈ Set.range v ∧ β t ∈ Set.range v)
          let Bset := (Finset.univ : Finset (Fin k)).filter (fun t => α t ∉ Set.range v ∧ β t ∉ Set.range v)
          let Cset := (Finset.univ : Finset (Fin k)).filter (fun t =>
            (α t ∈ Set.range v ∧ β t ∉ Set.range v) ∨ (α t ∉ Set.range v ∧ β t ∈ Set.range v))
          have hpart_k : Aset.card + Bset.card + Cset.card = k := by
            have hd1 : Disjoint Aset Bset := by
              rw [Finset.disjoint_left]; intro t hA hB
              exact (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hA).2.1
            have hd2 : Disjoint (Aset ∪ Bset) Cset := by
              rw [Finset.disjoint_left]; intro t hAB hC
              rcases Finset.mem_union.mp hAB with hA | hB
              · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hA).2
                rcases (Finset.mem_filter.mp hC).2 with ⟨_, h⟩ | ⟨h, _⟩
                · exact h hb
                · exact h ha
              · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hB).2
                rcases (Finset.mem_filter.mp hC).2 with ⟨h, _⟩ | ⟨_, h⟩
                · exact ha h
                · exact hb h
            have hun : Aset ∪ Bset ∪ Cset = Finset.univ := by
              ext t; simp only [Finset.mem_union, Aset, Bset, Cset, Finset.mem_filter,
                Finset.mem_univ, true_and, iff_true]
              by_cases ha : α t ∈ Set.range v <;> by_cases hb : β t ∈ Set.range v <;> tauto
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
              hun, Finset.card_fin]
          have hslot_eq : slotCnt x =
              ∑ t : Fin k, ((if α t ∈ Set.range v then 1 else 0) +
                (if β t ∈ Set.range v then 1 else 0)) := by
            change ((Finset.univ : Finset (Fin (b i))).filter
              (fun u => (⟨i, x, u⟩ : J) ∈ Set.range v)).card = _
            have hsum_ind : ((Finset.univ : Finset (Fin (b i))).filter
                (fun u => (⟨i, x, u⟩ : J) ∈ Set.range v)).card =
                ∑ u : Fin (b i), if (⟨i, x, u⟩ : J) ∈ Set.range v then 1 else 0 := by
              rw [Finset.sum_boole]; simp
            rw [hsum_ind]
            let eqv : Fin k × Fin 2 ≃ Fin (b i) :=
              { toFun := fun ⟨t, s⟩ => ⟨2 * t.val + s.val, by omega⟩
                invFun := fun u => ⟨⟨u.val / 2, by omega⟩, ⟨u.val % 2, by omega⟩⟩
                left_inv := fun ⟨t, s⟩ => Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
                right_inv := fun u => Fin.ext (by dsimp only; omega) }
            rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Fin.sum_univ_two]; simp [eqv, α, β]
          have hslot_le : slotCnt x ≤ 2 * Aset.card + Cset.card := by
            rw [hslot_eq]
            have hbound : ∑ t : Fin k, ((if α t ∈ Set.range v then 1 else 0) +
                (if β t ∈ Set.range v then 1 else 0)) =
                ∑ t ∈ Aset, 2 + ∑ t ∈ Cset, 1 := by
              have h1 : ∀ t : Fin k,
                  (if α t ∈ Set.range v then 1 else 0) + (if β t ∈ Set.range v then 1 else 0) =
                  (if t ∈ Aset then 2 else 0) + (if t ∈ Cset then 1 else 0) := by
                intro t; simp only [Aset, Cset, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases ha : α t ∈ Set.range v <;> by_cases hb : β t ∈ Set.range v <;> simp [ha, hb]
              rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_add_distrib]
              simp
            rw [hbound]; simp [mul_comm]
          have hBA : Bset.card < Aset.card := by omega
          exact lt_of_eq_of_lt (congrArg Finset.card (show _ = Bset by ext t; simp [Bset]))
            (lt_of_lt_of_eq hBA (congrArg Finset.card (show Aset = _ by ext t; simp [Aset])))
      · have hk2 : kind i = 2 := by omega
        simp only [cap, hk0, hk1, ite_false] at hcnt_gt
        have hslot_le : ∀ x : Fin (c i + e i), slotCnt x ≤ b i := fun x =>
          le_trans (Finset.card_filter_le _ _) (by simp)
        by_cases hc1 : c i = 1
        · simp only [hc1, ite_true] at hcnt_gt
          have hsum_le : ∑ x : Fin (c i + e i), slotCnt x ≤ b i := by
            calc ∑ x : Fin (c i + e i), slotCnt x
                ≤ ∑ _x : Fin (c i + e i), b i := Finset.sum_le_sum fun x _ => hslot_le x
              _ = b i := by simp [hc1, he0]
          omega
        · simp only [hc1, ite_false] at hcnt_gt
          have hc2 : 2 ≤ c i := by have := hc i; omega
          have hne_u : (Finset.univ : Finset (Fin (c i + e i))).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          obtain ⟨x₁, _, hx₁⟩ := Finset.exists_max_image Finset.univ slotCnt hne_u
          have hne_e : (Finset.univ.erase x₁ : Finset (Fin (c i + e i))).Nonempty :=
            ⟨if x₁.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩,
              Finset.mem_erase.mpr ⟨by split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp only at this <;> omega,
                Finset.mem_univ _⟩⟩
          obtain ⟨x₂, hx₂m, hx₂⟩ := Finset.exists_max_image (Finset.univ.erase x₁) slotCnt hne_e
          have hx12 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂m).1.symm
          have hsum_gt : b i < slotCnt x₁ + slotCnt x₂ := by
            by_contra hle; push Not at hle
            have hx2_le : slotCnt x₂ ≤ b i / 2 := by
              have := hx₁ x₂ (Finset.mem_univ _); omega
            have htot : ∑ x : Fin (c i + e i), slotCnt x ≤ c i * (b i / 2) + b i % 2 := by
              rw [← Finset.add_sum_erase Finset.univ slotCnt (Finset.mem_univ x₁)]
              rw [← Finset.add_sum_erase _ slotCnt hx₂m]
              have hrest : ∑ x ∈ (Finset.univ.erase x₁).erase x₂, slotCnt x ≤
                  (c i - 2) * (b i / 2) := by
                calc ∑ x ∈ (Finset.univ.erase x₁).erase x₂, slotCnt x
                    ≤ ∑ _x ∈ (Finset.univ.erase x₁).erase x₂, (b i / 2) :=
                      Finset.sum_le_sum fun x hx =>
                        le_trans (hx₂ x (Finset.mem_erase.mp hx).2) hx2_le
                  _ = ((Finset.univ.erase x₁).erase x₂).card * (b i / 2) := by
                      rw [Finset.sum_const, smul_eq_mul]
                  _ = (c i - 2) * (b i / 2) := by
                      rw [Finset.card_erase_of_mem hx₂m, Finset.card_erase_of_mem (Finset.mem_univ _),
                        Finset.card_fin]; congr 1; omega
              have hdiv_eq : c i * (b i / 2) + b i % 2 = 2 * (b i / 2) + b i % 2 + (c i - 2) * (b i / 2) := by
                conv_lhs => rw [show c i = 2 + (c i - 2) by omega]
                rw [add_mul]; ring
              omega
            omega
          let α : Fin (b i) → J := fun u => ⟨i, x₁, u⟩
          let β : Fin (b i) → J := fun u => ⟨i, x₂, symInv (b i) u⟩
          refine vanish_of_matched_pairs hf.1 α β
            (fun _ _ h => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
            (fun u₁ u₂ h => by
              have hs := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
              have := congrArg (symInv (b i)) hs
              simpa [symInv_involutive] using this)
            (fun _ _ h => hx12 (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).1)
            ?_ v hvinj ?_
          · intro a z hne w
            have h := hf.2 i x₁ x₂ (Or.inl hk0) a z hne w
            rw [hB2 i hk2] at h
            have heq : (∑ u : Fin (b i), ∑ u' : Fin (b i), stdHyp K (b i) u u' *
                f (Function.update (Function.update w a ⟨i, x₁, u⟩) z ⟨i, x₂, u'⟩)) =
                ∑ u : Fin (b i), f (Function.update (Function.update w a (α u)) z (β u)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_eq_single (symInv (b i) u)]
              · simp [stdHyp, α, β]
              · intro u' _ hne'; simp [stdHyp, Ne.symm hne']
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rwa [heq] at h
          · let S1 := (Finset.univ : Finset (Fin (b i))).filter (fun u => α u ∈ Set.range v)
            let S2 := (Finset.univ : Finset (Fin (b i))).filter (fun u => β u ∈ Set.range v)
            have hS1 : S1.card = slotCnt x₁ := rfl
            have hS2 : S2.card = slotCnt x₂ := by
              refine Finset.card_bij (fun u _ => symInv (b i) u)
                (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
                (fun u₁ _ u₂ _ h => by
                  have := congrArg (symInv (b i)) h; simpa [symInv_involutive] using this)
                (fun u' hu' => ⟨symInv (b i) u',
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simpa [β, symInv_involutive] using (Finset.mem_filter.mp hu').2⟩,
                  symInv_involutive (b i) u'⟩)
            have hA : (Finset.univ.filter fun u : Fin (b i) =>
                α u ∈ Set.range v ∧ β u ∈ Set.range v) = S1 ∩ S2 := by
              ext u; simp [S1, S2]
            have hB : (Finset.univ.filter fun u : Fin (b i) =>
                α u ∉ Set.range v ∧ β u ∉ Set.range v) = Finset.univ \ (S1 ∪ S2) := by
              ext u; simp [S1, S2]
            rw [hA, hB, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_fin]
            have hui := Finset.card_union_add_card_inter S1 S2
            have hule : (S1 ∪ S2).card ≤ b i := le_trans (Finset.card_le_univ _) (by simp)
            rw [← hS1, ← hS2] at hsum_gt
            omega
  · exact alt_eq_zero_of_not_inj hf.1 hvinj
private lemma main_theorem :
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      (g m o : ℕ) (kind : Fin o → Fin 3) (r b c e : Fin o → ℕ)
      (A : ∀ i : Fin o, Matrix (Fin (b i)) (Fin (b i)) K),
      1 ≤ m →
      (∀ i, 0 < r i ∧ 0 < c i ∧ 2 * r i * (g - 1) ≤ b i ∧
        (kind i ≠ 0 → e i = 0) ∧ (A i).det ≠ 0 ∧
        (kind i = 1 → ∀ u v, A i u v = -A i v u) ∧
        (kind i = 2 → ∀ u v, A i u v = A i v u)) →
      let d := ∑ i, (c i + e i) * r i
      0 < d →
      let cap := fun i =>
        if kind i = 0 then b i * max (c i) (e i)
        else if kind i = 1 then c i * b i / 2
        else if c i = 1 then b i else c i * (b i / 2) + b i % 2
      let R := ∑ i, cap i
      let J := Σ i : Fin o, Fin (c i + e i) × Fin (b i)
      let W := (Fin m → J) → K
      let P : Submodule K W := Submodule.span K {f : W |
        (∀ (v : Fin m → J) (a z : Fin m), a ≠ z →
          f (v ∘ Equiv.swap a z) = -f v) ∧
        (∀ (i : Fin o) (x y : Fin (c i + e i)),
          (kind i ≠ 0 ∨ (x.val < c i ∧ c i ≤ y.val)) →
          ∀ (a z : Fin m), a ≠ z → ∀ v : Fin m → J,
          (∑ u : Fin (b i), ∑ w : Fin (b i), A i u w *
            f (Function.update (Function.update v a ⟨i, x, u⟩) z ⟨i, y, w⟩)) = 0)}
      (∀ i, kind i = 1 → Even (b i)) ∧ d * (g - 1) ≤ R ∧
      ∀ (X : Type) (h j : Finset X → ℕ)
        (C : ∀ S : Finset X, (Fin (h S) → K) →ₗ[K] (Fin (j S) → K)),
        (∀ S, Nonempty (LinearMap.range (C S) ≃ₗ[K] ↥P)) →
        ∀ S : Finset X,
          let rank := Module.finrank K ↥(LinearMap.range (C S))
          (m ≤ R → R.choose m ≤ rank) ∧ (R < m → rank = 0) ∧
          (1 < g → m ≤ d * (g - 1) → (d * (g - 1)).choose m ≤ rank) ∧
          (m ≤ R → ∀ (t a z : ℕ)
            (Q : (Fin a → K) →ₗ[K] (Fin z → K))
            (inc : (Fin t → Fin (h S) → K) →ₗ[K] (Fin a → K))
            (pr : (Fin z → K) →ₗ[K] (Fin t → Fin (j S) → K)),
            (∀ x, pr (Q (inc x)) = fun i => C S (x i)) →
            t * R.choose m ≤ Module.finrank K ↥(LinearMap.range Q)) := by
  intro K _ _ _ g m o kind r b c e A _ hhyp _ _
  have hc : ∀ i, 0 < c i := fun i => (hhyp i).2.1
  have he : ∀ i, kind i ≠ 0 → e i = 0 := fun i => (hhyp i).2.2.2.1
  have hdet : ∀ i, (A i).det ≠ 0 := fun i => (hhyp i).2.2.2.2.1
  have hskew : ∀ i, kind i = 1 → ∀ u v, A i u v = -A i v u := fun i => (hhyp i).2.2.2.2.2.1
  have hsym : ∀ i, kind i = 2 → ∀ u v, A i u v = A i v u := fun i => (hhyp i).2.2.2.2.2.2
  have heven : ∀ i, kind i = 1 → Even (b i) :=
    fun i hi => even_of_skew_det_ne_zero (A i) (hdet i) (hskew i hi)
  have hd_le_R : (∑ i : Fin o, (c i + e i) * r i) * (g - 1) ≤
      ∑ i : Fin o,
        if kind i = 0 then b i * max (c i) (e i)
        else if kind i = 1 then c i * b i / 2
        else if c i = 1 then b i else c i * (b i / 2) + b i % 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      cap_term_le g (kind i) (r i) (b i) (c i) (e i) (hhyp i).2.2.1 (he i) (heven i)
  let canonB : ∀ i : Fin o, Matrix (Fin (b i)) (Fin (b i)) K := fun i =>
    if kind i = 0 then 1
    else if kind i = 1 then stdSymp K (b i)
    else stdHyp K (b i)
  have hB0 : ∀ i, kind i = 0 → canonB i = 1 := fun i h => by simp [canonB, h]
  have hB1 : ∀ i, kind i = 1 → canonB i = stdSymp K (b i) := fun i h => by simp [canonB, h]
  have hB2 : ∀ i, kind i = 2 → canonB i = stdHyp K (b i) := fun i h => by simp [canonB, h]
  have hcongr_ex : ∀ i : Fin o, ∃ S : Matrix (Fin (b i)) (Fin (b i)) K,
      IsUnit S.det ∧ (kind i ≠ 0 → Sᵀ * A i * S = canonB i) := by
    intro i
    by_cases hk0 : kind i = 0
    · exact ⟨1, by simp, fun h => absurd hk0 h⟩
    · by_cases hk1 : kind i = 1
      · obtain ⟨k, hk⟩ := heven i hk1
        let A' : Matrix (Fin (2 * k)) (Fin (2 * k)) K :=
          Matrix.reindex (finCongr (by omega : b i = 2 * k)) (finCongr (by omega : b i = 2 * k)) (A i)
        have hA'det : A'.det ≠ 0 := by
          rw [Matrix.det_reindex_self]; exact hdet i
        have hA'sk : ∀ u v, A' u v = -A' v u := fun u v => hskew i hk1 _ _
        obtain ⟨S', hS'det, hS'eq⟩ := exists_skew_congruence k A' hA'det hA'sk
        let S : Matrix (Fin (b i)) (Fin (b i)) K :=
          Matrix.reindex (finCongr (by omega : 2 * k = b i)) (finCongr (by omega : 2 * k = b i)) S'
        refine ⟨S, by rw [Matrix.det_reindex_self]; exact hS'det, fun _ => ?_⟩
        rw [hB1 i hk1]
        ext u v
        have h := congrFun (congrFun hS'eq ⟨u.val, by omega⟩) ⟨v.val, by omega⟩
        simp only [Matrix.mul_apply, Matrix.transpose_apply, stdSymp, Matrix.of_apply, Finset.sum_mul] at h ⊢
        calc ∑ r₁ : Fin (b i), ∑ r₂ : Fin (b i), S r₂ u * A i r₂ r₁ * S r₁ v
            = ∑ r₁ : Fin (2 * k), ∑ r₂ : Fin (2 * k),
                S' r₂ ⟨u.val, by omega⟩ * A' r₂ r₁ * S' r₁ ⟨v.val, by omega⟩ := by
              refine Finset.sum_bij (fun r₁ _ => ⟨r₁.val, by omega⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun r₁ _ => ⟨⟨r₁.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun r₁ _ => ?_)
              refine Finset.sum_bij (fun r₂ _ => ⟨r₂.val, by omega⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun r₂ _ => ⟨⟨r₂.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun r₂ _ => rfl)
          _ = _ := h
      · have hk2 : kind i = 2 := by omega
        obtain ⟨S, hSdet, hSeq⟩ := exists_sym_congruence (b i) (A i) (hdet i) (hsym i hk2)
        exact ⟨S, hSdet, fun _ => by rw [hB2 i hk2]; exact hSeq⟩
  let Smat : ∀ i : Fin o, Fin (c i + e i) → Matrix (Fin (b i)) (Fin (b i)) K := fun i x =>
    if kind i = 0 then (if x.val < c i then 1 else (A i)⁻¹)
    else (hcongr_ex i).choose
  let Tmat : ∀ i : Fin o, Fin (c i + e i) → Matrix (Fin (b i)) (Fin (b i)) K := fun i x =>
    if kind i = 0 then (if x.val < c i then 1 else A i)
    else ((hcongr_ex i).choose)⁻¹
  have hST : ∀ i x, Smat i x * Tmat i x = 1 := fun i x => by
    dsimp only [Smat, Tmat]
    by_cases hk0 : kind i = 0
    · simp only [hk0, ite_true]
      by_cases hx : x.val < c i
      · simp [hx]
      · simp [hx, Matrix.nonsing_inv_mul _ (hdet i).isUnit]
    · simp only [hk0, ite_false]
      exact Matrix.mul_nonsing_inv _ (hcongr_ex i).choose_spec.1
  have hTS : ∀ i x, Tmat i x * Smat i x = 1 := fun i x => by
    dsimp only [Smat, Tmat]
    by_cases hk0 : kind i = 0
    · simp only [hk0, ite_true]
      by_cases hx : x.val < c i
      · simp [hx]
      · simp [hx, Matrix.mul_nonsing_inv _ (hdet i).isUnit]
    · simp only [hk0, ite_false]
      exact Matrix.nonsing_inv_mul _ (hcongr_ex i).choose_spec.1
  have hScong : ∀ i x y, (kind i ≠ 0 ∨ (x.val < c i ∧ c i ≤ y.val)) →
      (Smat i x)ᵀ * A i * Smat i y = canonB i := fun i x y hv => by
    dsimp only [Smat]
    by_cases hk0 : kind i = 0
    · have ⟨hx, hy⟩ := hv.resolve_left (by simp [hk0])
      simp [hk0, hx, show ¬ y.val < c i by omega, hB0 i hk0,
        Matrix.mul_nonsing_inv _ (hdet i).isUnit]
    · simp only [hk0, ite_false]
      exact (hcongr_ex i).choose_spec.2 hk0
  have hTcong : ∀ i x y, (kind i ≠ 0 ∨ (x.val < c i ∧ c i ≤ y.val)) →
      (Tmat i x)ᵀ * canonB i * Tmat i y = A i := fun i x y hv => by
    rw [← hScong i x y hv]
    calc (Tmat i x)ᵀ * ((Smat i x)ᵀ * A i * Smat i y) * Tmat i y
        = ((Tmat i x)ᵀ * (Smat i x)ᵀ) * A i * (Smat i y * Tmat i y) := by simp [Matrix.mul_assoc]
      _ = (Smat i x * Tmat i x)ᵀ * A i * (Smat i y * Tmat i y) := by rw [Matrix.transpose_mul]
      _ = A i := by rw [hST i x, hST i y, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hP_eq : Submodule.span K {f : (Fin m → Σ i : Fin o, Fin (c i + e i) × Fin (b i)) → K |
      (∀ (v : Fin m → Σ i : Fin o, Fin (c i + e i) × Fin (b i)) (a z : Fin m), a ≠ z →
        f (v ∘ Equiv.swap a z) = -f v) ∧
      (∀ (i : Fin o) (x y : Fin (c i + e i)),
        (kind i ≠ 0 ∨ (x.val < c i ∧ c i ≤ y.val)) →
        ∀ (a z : Fin m), a ≠ z → ∀ v : Fin m → Σ i : Fin o, Fin (c i + e i) × Fin (b i),
        (∑ u : Fin (b i), ∑ w : Fin (b i), A i u w *
          f (Function.update (Function.update v a ⟨i, x, u⟩) z ⟨i, y, w⟩)) = 0)} =
      Psub kind b c e A :=
    Submodule.span_eq (Psub kind b c e A)
  let Φ := basisAction (m := m) b c e Tmat
  let Ψ := basisAction (m := m) b c e Smat
  have hΦΨ : ∀ f, Φ (Ψ f) = f := fun f =>
    congrFun (congrArg DFunLike.coe (basisAction_comp b c e Tmat Smat hTS)) f
  have hΨΦ : ∀ f, Ψ (Φ f) = f := fun f =>
    congrFun (congrArg DFunLike.coe (basisAction_comp b c e Smat Tmat hST)) f
  let eP : ↥(Psub (m := m) kind b c e A) ≃ₗ[K] ↥(Psub (m := m) kind b c e canonB) :=
    { toFun := fun x => ⟨Φ x.1, basisAction_preserves_Psub kind b c e Tmat A canonB hTcong x.2⟩
      invFun := fun y => ⟨Ψ y.1, basisAction_preserves_Psub kind b c e Smat canonB A hScong y.2⟩
      map_add' := fun x y => Subtype.ext (Φ.map_add x.1 y.1)
      map_smul' := fun s x => Subtype.ext (Φ.map_smul s x.1)
      left_inv := fun x => Subtype.ext (hΨΦ x.1)
      right_inv := fun y => Subtype.ext (hΦΨ y.1) }
  have hfin_eq : Module.finrank K ↥(Psub (m := m) kind b c e A) =
      Module.finrank K ↥(Psub (m := m) kind b c e canonB) := eP.finrank_eq
  refine ⟨heven, hd_le_R, ?_⟩
  intro X h j C hC S
  have hrank_eq : Module.finrank K ↥(LinearMap.range (C S)) =
      Module.finrank K ↥(Psub (m := m) kind b c e canonB) := by
    obtain ⟨eqv⟩ := hC S
    calc Module.finrank K ↥(LinearMap.range (C S))
        = _ := eqv.finrank_eq
      _ = Module.finrank K ↥(Psub (m := m) kind b c e A) :=
          congrArg (fun M : Submodule K _ => Module.finrank K ↥M) hP_eq
      _ = Module.finrank K ↥(Psub (m := m) kind b c e canonB) := hfin_eq
  have hlb : (∑ i : Fin o,
      if kind i = 0 then b i * max (c i) (e i)
      else if kind i = 1 then c i * b i / 2
      else if c i = 1 then b i else c i * (b i / 2) + b i % 2).choose m ≤
      Module.finrank K ↥(LinearMap.range (C S)) := by
    rw [hrank_eq]
    exact choose_le_finrank_Psub kind b c e hc he heven canonB hB0 hB1 hB2
  refine ⟨fun _ => hlb, ?_, ?_, ?_⟩
  · intro hRlt
    rw [hrank_eq, Psub_eq_bot_of_lt kind b c e hc he heven canonB hB0 hB1 hB2 hRlt, finrank_bot]
  · intro _ hmd
    exact le_trans (Nat.choose_le_choose m hd_le_R) hlb
  · intro _ t a z Q inc pr hret
    let F : (Fin t → Fin (h S) → K) →ₗ[K] (Fin t → Fin (j S) → K) :=
      { toFun := fun x i => C S (x i)
        map_add' := fun x y => funext fun i => (C S).map_add _ _
        map_smul' := fun s x => funext fun i => (C S).map_smul _ _ }
    have hF_eq : F = pr.comp (Q.comp inc) := LinearMap.ext fun x => (hret x).symm
    have hle_Q : Module.finrank K ↥(LinearMap.range F) ≤ Module.finrank K ↥(LinearMap.range Q) := by
      have hsub : LinearMap.range F ≤ (LinearMap.range Q).map pr := by
        rw [hF_eq]
        rintro _ ⟨x, rfl⟩
        exact ⟨Q (inc x), ⟨inc x, rfl⟩, rfl⟩
      exact le_trans (Submodule.finrank_mono hsub) (Submodule.finrank_map_le pr (LinearMap.range Q))
    have hF_rank : Module.finrank K ↥(LinearMap.range F) =
        t * Module.finrank K ↥(LinearMap.range (C S)) := by
      let eF : ↥(LinearMap.range F) ≃ₗ[K] (Fin t → ↥(LinearMap.range (C S))) :=
        { toFun := fun ⟨y, hy⟩ i => ⟨y i, by
            obtain ⟨x, hx⟩ := hy; exact ⟨x i, congrFun hx i⟩⟩
          invFun := fun y => ⟨fun i => (y i).1,
            ⟨fun i => (y i).2.choose, funext fun i => (y i).2.choose_spec⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [eF.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [hF_rank] at hle_Q
    exact le_trans (Nat.mul_le_mul_left t hlb) hle_Q

end UCECAux

theorem Conjectures.LanglandsBridges.UnorderedConfigurationExteriorCapacity : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      (g m o : ℕ) (kind : Fin o → Fin 3) (r b c e : Fin o → ℕ)
      (A : ∀ i : Fin o, Matrix (Fin (b i)) (Fin (b i)) K),
      1 ≤ m →
      (∀ i, 0 < r i ∧ 0 < c i ∧ 2 * r i * (g - 1) ≤ b i ∧
        (kind i ≠ 0 → e i = 0) ∧ (A i).det ≠ 0 ∧
        (kind i = 1 → ∀ u v, A i u v = -A i v u) ∧
        (kind i = 2 → ∀ u v, A i u v = A i v u)) →
      let d := ∑ i, (c i + e i) * r i
      0 < d →
      let cap := fun i =>
        if kind i = 0 then b i * max (c i) (e i)
        else if kind i = 1 then c i * b i / 2
        else if c i = 1 then b i else c i * (b i / 2) + b i % 2
      let R := ∑ i, cap i
      let J := Σ i : Fin o, Fin (c i + e i) × Fin (b i)
      let W := (Fin m → J) → K
      let P : Submodule K W := Submodule.span K {f : W |
        (∀ (v : Fin m → J) (a z : Fin m), a ≠ z →
          f (v ∘ Equiv.swap a z) = -f v) ∧
        (∀ (i : Fin o) (x y : Fin (c i + e i)),
          (kind i ≠ 0 ∨ (x.val < c i ∧ c i ≤ y.val)) →
          ∀ (a z : Fin m), a ≠ z → ∀ v : Fin m → J,
          (∑ u : Fin (b i), ∑ w : Fin (b i), A i u w *
            f (Function.update (Function.update v a ⟨i, x, u⟩) z ⟨i, y, w⟩)) = 0)}
      (∀ i, kind i = 1 → Even (b i)) ∧ d * (g - 1) ≤ R ∧
      ∀ (X : Type) (h j : Finset X → ℕ)
        (C : ∀ S : Finset X, (Fin (h S) → K) →ₗ[K] (Fin (j S) → K)),
        (∀ S, Nonempty (LinearMap.range (C S) ≃ₗ[K] ↥P)) →
        ∀ S : Finset X,
          let rank := Module.finrank K ↥(LinearMap.range (C S))
          (m ≤ R → R.choose m ≤ rank) ∧ (R < m → rank = 0) ∧
          (1 < g → m ≤ d * (g - 1) → (d * (g - 1)).choose m ≤ rank) ∧
          (m ≤ R → ∀ (t a z : ℕ)
            (Q : (Fin a → K) →ₗ[K] (Fin z → K))
            (inc : (Fin t → Fin (h S) → K) →ₗ[K] (Fin a → K))
            (pr : (Fin z → K) →ₗ[K] (Fin t → Fin (j S) → K)),
            (∀ x, pr (Q (inc x)) = fun i => C S (x i)) →
            t * R.choose m ≤ Module.finrank K ↥(LinearMap.range Q))) := by
  exact UCECAux.main_theorem
