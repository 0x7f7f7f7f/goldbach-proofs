import Mathlib

theorem Conjectures.LanglandsBridges.DanusMiddleStringInjectivity : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      (D L R : Module.End k V) (n : ℕ),
      D*L - L*D = (2:k) • L → D*R - R*D = (-2:k) • R →
      L*R - R*L = D → IsNilpotent L →
      ∀ m ≤ n, Set.InjOn (fun v => (R^m) v) {v | D v = (n:k) • v}) := by
  intro k V _ _ _ _ D L R n h1 h2 h3 hL m hm
  have e1 : ∀ v, D (L v) = L (D v) + (2:k) • L v := by
    intro v
    have h : D (L v) - L (D v) = (2:k) • L v := LinearMap.congr_fun h1 v
    rw [← h]
    abel
  have e2 : ∀ v, D (R v) = R (D v) + (-2:k) • R v := by
    intro v
    have h : D (R v) - R (D v) = (-2:k) • R v := LinearMap.congr_fun h2 v
    rw [← h]
    abel
  have e3 : ∀ v, L (R v) = R (L v) + D v := by
    intro v
    have h : L (R v) - R (L v) = D v := LinearMap.congr_fun h3 v
    rw [← h]
    abel
  have hR : ∀ (j : ℕ) v, (R^(j+1)) v = R ((R^j) v) := by
    intro j v
    rw [pow_succ']
    rfl
  have hD : ∀ (j : ℕ) (μ : k) v, D v = μ • v → D ((R^j) v) = (μ - 2*j) • (R^j) v := by
    intro j
    induction j with
    | zero => intro μ v h; simpa using h
    | succ j ih =>
      intro μ v h
      rw [hR, e2, ih μ v h, map_smul]
      push_cast
      module
  have hG : ∀ (j : ℕ) (μ : k) v, D v = μ • v →
      L ((R^(j+1)) v) = (R^(j+1)) (L v) + ((j+1) * (μ - j)) • (R^j) v := by
    intro j
    induction j with
    | zero =>
      intro μ v h
      simp [e3, h]
    | succ j ih =>
      intro μ v h
      rw [hR (j+1) v, e3, ih μ v h, hD (j+1) μ v h, hR (j+1) (L v), map_add, map_smul, ← hR j v]
      push_cast
      module
  have hprim : ∀ (m n : ℕ) v, m ≤ n → D v = (n:k) • v → L v = 0 → (R^m) v = 0 → v = 0 := by
    intro m
    induction m with
    | zero => intro n v _ _ _ h; simpa using h
    | succ m ih =>
      intro n v hmn hDv hLv h
      refine ih n v (by omega) hDv hLv ?_
      have h4 := hG m n v hDv
      rw [h, map_zero, hLv, map_zero, zero_add] at h4
      refine (smul_eq_zero.mp h4.symm).resolve_left (mul_ne_zero ?_ ?_)
      · exact_mod_cast Nat.succ_ne_zero m
      · rw [sub_ne_zero]
        intro h5
        have : n = m := by exact_mod_cast h5
        omega
  have key : ∀ (a m n : ℕ) v, m ≤ n → D v = (n:k) • v → (L^a) v = 0 → (R^m) v = 0 → v = 0 := by
    intro a
    induction a with
    | zero => intro m n v _ _ h _; simpa using h
    | succ a ih =>
      intro m n v hmn hDv hLa h
      have hLv : L v = 0 := by
        refine ih (m+1) (n+2) (L v) (by omega) ?_ ?_ ?_
        · rw [e1, hDv, map_smul]
          push_cast
          module
        · rw [pow_succ] at hLa
          exact hLa
        · have h4 := hG m n v hDv
          rw [hR m v, h, map_zero, map_zero, smul_zero, add_zero] at h4
          exact h4.symm
      exact hprim m n v hmn hDv hLv h
  obtain ⟨a, ha⟩ := hL
  intro v hv w hw hvw
  have hv' : D v = (n:k) • v := hv
  have hw' : D w = (n:k) • w := hw
  have hvw' : (R^m) v = (R^m) w := hvw
  refine sub_eq_zero.mp (key a m n (v - w) hm ?_ ?_ ?_)
  · rw [map_sub, hv', hw', smul_sub]
  · rw [ha]
    rfl
  · rw [map_sub, hvw', sub_self]
