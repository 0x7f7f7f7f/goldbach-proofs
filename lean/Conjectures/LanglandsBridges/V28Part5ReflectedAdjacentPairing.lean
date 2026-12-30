import Mathlib

theorem Conjectures.LanglandsBridges.V28Part5ReflectedAdjacentPairing : (by
  classical
  exact
    ∀ (F E : Type) [Field F] [Field E] [Algebra F E]
      (τ : E ≃ₐ[F] E) (ε : F) (n : ℕ), ε^2 = 1 → τ ≠ 1 →
      (∀ x, τ (τ x) = x) →
      (∀ x, τ x = x ↔ ∃ y : F, algebraMap F E y = x) →
      let X := fun (m : ℕ) (x : Fin m → E) =>
        ∀ j, τ (x j.rev) = -algebraMap F E ε * x j
      let D := fun (x : Fin (n+1) → E) (j : Fin n) => x j.castSucc + x j.succ
      (∀ x, X (n+1) x → X n (D x)) ∧
      (∀ y, X n y → ∃ x, X (n+1) x ∧ D x = y) ∧
      (∀ y z, X n y → X n z → τ (∑ j, y j * z j) = ∑ j, y j * z j) ∧
      (∀ L : (Fin n → E) →ₗ[F] F, ∃ x, X (n+1) x ∧
        ∀ y, X n y → (∑ j, D x j * y j) = algebraMap F E (L y))) := by
  classical
  intro F E _ _ _ τ ε n hε hτ hττ hfix X D
  let e : E := algebraMap F E ε
  have hee : e * e = 1 := by
    change algebraMap F E ε * algebraMap F E ε = 1
    rw [← map_mul, ← pow_two, hε, map_one]
  have hτe : τ e = e := τ.commutes ε
  have hXd : ∀ m (x : Fin m → E), X m x ↔ ∀ j, τ (x j.rev) = -e * x j := fun m x => Iff.rfl
  have hDd : ∀ x j, D x j = x j.castSucc + x j.succ := fun x j => rfl
  obtain ⟨θ, hθ⟩ : ∃ θ, τ θ ≠ θ := by
    by_contra hcon
    push_neg at hcon
    exact hτ (AlgEquiv.ext hcon)
  have hθ' : θ - τ θ ≠ 0 := sub_ne_zero.2 (Ne.symm hθ)
  have hθ'' : τ θ - θ ≠ 0 := sub_ne_zero.2 hθ
  have h1 : ∀ x, X (n+1) x → X n (D x) := by
    intro x hx j
    rw [hDd, hDd, map_add]
    have e1 : (j.rev).castSucc = (j.succ).rev := by rw [Fin.rev_succ]
    have e2 : (j.rev).succ = (j.castSucc).rev := by rw [Fin.rev_castSucc]
    rw [e1, e2, hx, hx]
    ring
  have h2 : ∀ y, X n y → ∃ x, X (n+1) x ∧ D x = y := by
    intro y hy
    let Y : ℕ → E := fun m => if h : m < n then y ⟨m, h⟩ else 0
    let p : ℕ → E := fun m => Nat.rec (0 : E) (fun m r => Y m - r) m
    have hp : ∀ m, p (m + 1) = Y m - p m := fun m => rfl
    let x0 : Fin (n+1) → E := fun j => p j.val
    have hx0 : ∀ j : Fin n, x0 j.castSucc + x0 j.succ = y j := by
      intro j
      change p j.val + p (j.val + 1) = y j
      rw [hp, add_sub_cancel]
      exact dif_pos j.2
    let u : Fin (n+1) → E := fun j => -e * τ (x0 j.rev) - x0 j
    have hu : ∀ j : Fin n, u j.castSucc + u j.succ = 0 := by
      intro j
      have e1 : (j.rev).castSucc = (j.succ).rev := by rw [Fin.rev_succ]
      have e2 : (j.rev).succ = (j.castSucc).rev := by rw [Fin.rev_castSucc]
      have h3 := congrArg τ (hx0 j.rev)
      rw [map_add, e1, e2, hy] at h3
      change -e * τ (x0 j.castSucc.rev) - x0 j.castSucc + (-e * τ (x0 j.succ.rev) - x0 j.succ) = 0
      linear_combination (-e) * h3 - hx0 j + y j * hee
    obtain ⟨c, hcu⟩ : ∃ c, c = u 0 := ⟨_, rfl⟩
    have huc : ∀ m (h : m < n + 1), u ⟨m, h⟩ = (-1) ^ m * c := by
      intro m
      induction m with
      | zero =>
        intro h
        rw [pow_zero, one_mul]
        exact hcu.symm
      | succ m ih =>
        intro h
        have h3 := hu ⟨m, by omega⟩
        have h4 : u ⟨m, by omega⟩ + u ⟨m + 1, h⟩ = 0 := h3
        rw [ih] at h4
        rw [pow_succ]
        linear_combination h4
    have hrv : ∀ j : Fin (n+1), ((-1 : E)) ^ (j.rev).val = (-1) ^ n * (-1) ^ j.val := by
      intro j
      have h3 : (j.rev).val + j.val = n := by
        rw [Fin.val_rev]
        have := j.2
        omega
      have h4 : ((-1 : E)) ^ j.val * (-1) ^ j.val = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have h5 : ((-1 : E)) ^ (j.rev).val * (-1) ^ j.val = (-1) ^ n := by rw [← pow_add, h3]
      rw [← h5, mul_assoc, h4, mul_one]
    have hτ1 : ∀ m : ℕ, τ ((-1) ^ m) = (-1) ^ m := fun m => by rw [map_pow, map_neg, map_one]
    have hc : e * (-1) ^ n * τ c = c := by
      have h3 : u (Fin.rev 0) = (-1) ^ (Fin.rev (0 : Fin (n+1))).val * c := huc _ (Fin.rev (0 : Fin (n+1))).2
      rw [hrv] at h3
      have h4 : u (Fin.rev 0) = -e * τ (x0 0) - x0 (Fin.rev 0) := by
        change -e * τ (x0 (Fin.rev (Fin.rev 0))) - _ = _
        rw [Fin.rev_rev]
      have h5 : c = -e * τ (x0 (Fin.rev 0)) - x0 0 := hcu
      have h6 := congrArg τ (h3.symm.trans h4)
      rw [map_mul, map_mul, hτ1, hτ1, map_sub, map_mul, map_neg, hτe, hττ] at h6
      have h7 : (-1 : E) ^ (0 : Fin (n+1)).val = 1 := pow_zero _
      rw [h7, mul_one] at h6
      linear_combination e * h6 - h5 - x0 0 * hee
    let t : E := θ / (θ - τ θ)
    have ht : t + τ t = 1 := by
      change θ / (θ - τ θ) + τ (θ / (θ - τ θ)) = 1
      rw [map_div₀, map_sub, hττ]
      field_simp
      ring
    refine ⟨fun j => x0 j + (-1) ^ j.val * (c * t), fun j => ?_, funext fun j => ?_⟩
    · change τ (x0 j.rev + (-1) ^ (j.rev).val * (c * t)) = -e * (x0 j + (-1) ^ j.val * (c * t))
      have h3 : -e * τ (x0 j.rev) - x0 j = (-1) ^ j.val * c := huc j.val j.2
      rw [map_add, map_mul, hτ1, hrv, map_mul]
      linear_combination (-e) * h3 - τ (x0 j.rev) * hee + (-1) ^ j.val * e * τ t * hc - (-1) ^ j.val * (-1) ^ n * τ c * τ t * hee + (-1) ^ j.val * e * c * ht
    · change x0 j.castSucc + (-1) ^ j.val * (c * t) + (x0 j.succ + (-1) ^ (j.val + 1) * (c * t)) = y j
      rw [← hx0 j, pow_succ]
      ring
  refine ⟨h1, h2, ?_, ?_⟩
  · intro y z hy hz
    rw [map_sum, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.revPerm_apply, map_mul, hy, hz]
    change -e * y j * (-e * z j) = _
    linear_combination y j * z j * hee
  · intro L
    have hw : ∀ l : E →ₗ[F] F, ∃ w : E, ∀ x, algebraMap F E (l x) = w * x + τ (w * x) := by
      intro l
      let w : E := (algebraMap F E (l θ) - algebraMap F E (l 1) * τ θ) / (θ - τ θ)
      have hτw : τ w = (algebraMap F E (l θ) - algebraMap F E (l 1) * θ) / (τ θ - θ) := by
        change τ (_ / _) = _
        rw [map_div₀, map_sub, map_sub, map_mul, τ.commutes, τ.commutes, hττ]
      refine ⟨w, fun x => ?_⟩
      obtain ⟨q, hq⟩ := (hfix ((x - τ x) / (θ - τ θ))).1 (by
        rw [map_div₀, map_sub, map_sub, hττ, hττ, ← neg_sub x, ← neg_sub θ, neg_div_neg_eq])
      obtain ⟨r, hr⟩ := (hfix (x - algebraMap F E q * θ)).1 (by
        have h3 : algebraMap F E q * (θ - τ θ) = x - τ x := by rw [hq, div_mul_cancel₀ _ hθ']
        rw [map_sub, map_mul, τ.commutes]
        linear_combination h3)
      have hx : x = algebraMap F E r + algebraMap F E q * θ := by rw [hr, sub_add_cancel]
      have hlx : l x = r * l 1 + q * l θ := by
        have h3 : x = r • (1 : E) + q • θ := by rw [Algebra.smul_def, Algebra.smul_def, mul_one, ← hx]
        rw [h3, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hlx, map_mul τ, hτw, hx, map_add τ, map_mul τ, τ.commutes, τ.commutes, map_add, map_mul, map_mul]
      change _ = (algebraMap F E (l θ) - algebraMap F E (l 1) * τ θ) / (θ - τ θ) * _ + _
      have h4 : (τ θ - θ) = -(θ - τ θ) := by ring
      rw [h4]
      field_simp
      ring
    choose w hw using fun j : Fin n => hw (L.comp (LinearMap.single F (fun _ : Fin n => E) j))
    have hLy : ∀ y : Fin n → E, algebraMap F E (L y) = ∑ j, (w j * y j + τ (w j * y j)) := by
      intro y
      have h3 : L y = ∑ j, L (Pi.single j (y j)) := by
        rw [← map_sum, Finset.univ_sum_single]
      rw [h3, map_sum]
      exact Finset.sum_congr rfl fun j _ => hw j (y j)
    let z : Fin n → E := fun j => w j - e * τ (w j.rev)
    have hz : X n z := by
      intro j
      change τ (w j.rev - e * τ (w (j.rev).rev)) = -e * (w j - e * τ (w j.rev))
      rw [map_sub, map_mul, hτe, hττ, Fin.rev_rev]
      linear_combination (-τ (w j.rev)) * hee
    obtain ⟨x, hx, hDx⟩ := h2 z hz
    refine ⟨x, hx, fun y hy => ?_⟩
    rw [hDx, hLy, Finset.sum_add_distrib, ← Equiv.sum_comp Fin.revPerm (fun j => τ (w j * y j)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.revPerm_apply, map_mul, hy]
    change (w j - e * τ (w j.rev)) * y j = w j * y j + τ (w j.rev) * (-e * y j)
    ring
