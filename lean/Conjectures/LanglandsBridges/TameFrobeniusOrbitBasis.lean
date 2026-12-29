import Mathlib

set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.TameFrobeniusOrbitBasis : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (k V : Type) [Field k] [CharP k p] [IsAlgClosed k]
      [AddCommGroup V] [Module k V] [Nontrivial V] [FiniteDimensional k V]
      (e d q : ℕ) (T F : V ≃ₗ[k] V),
      0 < e → 0 < d → 0 < q → Nat.Coprime p e → Nat.Coprime q e →
      T ^ e = 1 → F ^ d = 1 →
      (∀ x : V, F (T x) = (T ^ q) (F x)) →
      (∀ U : Submodule k V, (∀ x ∈ U, T x ∈ U) →
        (∀ x ∈ U, F x ∈ U) → U = ⊥ ∨ U = ⊤) →
      let f := Module.finrank k V
      f ∣ d ∧
        ∃ (v : V) (a : Fin f → k) (μ : k),
          v ≠ 0 ∧ (F ^ f) v = μ • v ∧ μ ≠ 0 ∧
          orderOf μ ∣ d / f ∧ Nat.Coprime p (orderOf μ) ∧
          Function.Injective a ∧
          (∀ i : Fin f, a i ^ e = 1 ∧ T ((F ^ i.val) v) = a i • ((F ^ i.val) v)) ∧
          LinearIndependent k (fun i : Fin f => (F ^ i.val) v)) := by
  classical
  intro p hp k V _ _ _ _ _ _ _ e d q T F he hd _ _ hqe hT hF rel irr f
  have eigenPow (A : V ≃ₗ[k] V) (x : V) (c : k) (hx : A x = c • x) (n : ℕ) :
      (A ^ n) x = c ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, pow_succ]
  have root (x : V) (c : k) (hx : x ≠ 0) (hc : T x = c • x) : c ^ e = 1 := by
    apply smul_left_injective k hx
    change c ^ e • x = (1 : k) • x
    rw [← eigenPow T x c hc, hT, one_smul] <;> rfl
  -- Undo the q-th power on T using its period e.
  obtain ⟨r, -, hr⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hqe he.ne'
  have red (n : ℕ) : T ^ (n % e) = T ^ n := by
    calc
      _ = T ^ (n % e) * (T ^ e) ^ (n / e) := by rw [hT, one_pow, mul_one]
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have inv : (T ^ q) ^ r = T := by
    rw [← pow_mul, ← red (q * r), hr, red, pow_one]
  let g : k → k := fun c => c ^ r
  have step (x : V) (c : k) (hx : T x = c • x) : T (F x) = g c • F x := by
    have h : (T ^ q) (F x) = c • F x := by rw [← rel, hx, map_smul]
    exact inv ▸ eigenPow (T ^ q) (F x) c h r
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue T.toLinearMap
  obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
  have orbit (x : V) (hx : T x = a • x) (n : ℕ) :
      T ((F ^ n) x) = g^[n] a • (F ^ n) x := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply']
      exact step _ _ ih
  have per : Function.IsPeriodicPt g d a := by
    have h := orbit w hw.apply_eq_smul d
    rw [hF] at h
    change T w = g^[d] a • w at h
    exact smul_left_injective k hw.2 (h.symm.trans hw.apply_eq_smul)
  let m := Function.minimalPeriod g a
  have hm : 0 < m := per.minimalPeriod_pos hd
  have md : m ∣ d := per.minimalPeriod_dvd
  let E := Module.End.eigenspace T.toLinearMap a
  have : Nontrivial E := ⟨⟨⟨w, hw.1⟩, 0, fun h => hw.2 (congrArg Subtype.val h)⟩⟩
  have stable : ∀ x ∈ E, (F ^ m).toLinearMap x ∈ E := by
    intro x hx
    apply Module.End.mem_eigenspace_iff.mpr
    have h := orbit x (Module.End.mem_eigenspace_iff.mp hx) m
    have hma : g^[m] a = a := Function.isPeriodicPt_minimalPeriod g a
    rw [hma] at h
    exact h
  let B : Module.End k E := (F ^ m).toLinearMap.restrict stable
  obtain ⟨μ, hμ⟩ := B.exists_eigenvalue
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  let v : V := u.val
  have vn : v ≠ 0 := fun h => hu.2 (Subtype.ext h)
  have cycle : (F ^ m) v = μ • v := congrArg Subtype.val hu.apply_eq_smul
  have nz (n : ℕ) : (F ^ n) v ≠ 0 := (F ^ n).map_ne_zero_iff.mpr vn
  have mn : μ ≠ 0 := by
    intro h
    exact nz m (by rw [cycle, h, zero_smul])
  have ev := orbit v (Module.End.mem_eigenspace_iff.mp u.property)
  let b : Fin m → V := fun i => (F ^ i.val) v
  let c : Fin m → k := fun i => g^[i.val] a
  have ci : Function.Injective c := by
    intro i j hij
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
      (f := g) (x := a) i.isLt j.isLt hij)
  have li : LinearIndependent k b := by
    apply Module.End.eigenvectors_linearIndependent' T.toLinearMap c ci
    intro i
    exact ⟨Module.End.mem_eigenspace_iff.mpr (ev i.val), nz i.val⟩
  let U := Submodule.span k (Set.range b)
  have mem (i : Fin m) : b i ∈ U := Submodule.subset_span (Set.mem_range_self i)
  have vm : v ∈ U := by simpa [b] using mem ⟨0, hm⟩
  have invariant (A : V ≃ₗ[k] V) (h : ∀ i, A (b i) ∈ U) :
      ∀ x ∈ U, A x ∈ U := by
    have sub : U ≤ U.comap A.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact h i
    exact fun _ hx => sub hx
  have top : U = ⊤ := by
    have ht : ∀ x ∈ U, T x ∈ U := by
      apply invariant
      intro i
      change T ((F ^ i.val) v) ∈ U
      rw [ev]
      exact U.smul_mem _ (mem i)
    have hf : ∀ x ∈ U, F x ∈ U := by
      apply invariant
      intro i
      change F ((F ^ i.val) v) ∈ U
      rw [← mul_apply_eq_comp F (F ^ i.val), ← pow_succ']
      by_cases hi : i.val + 1 < m
      · exact mem ⟨i.val + 1, hi⟩
      · rw [show i.val + 1 = m by omega, cycle]
        exact U.smul_mem _ vm
    exact (irr U ht hf).resolve_left fun h => vn (by simpa [h] using vm)
  have dim : f = m := by
    have h : Module.finrank k U = Fintype.card (Fin m) := finrank_span_eq_card li
    rw [top, finrank_top, Fintype.card_fin] at h
    exact h
  have power : μ ^ (d / m) = 1 := by
    apply smul_left_injective k vn
    change μ ^ (d / m) • v = (1 : k) • v
    rw [← eigenPow (F ^ m) v μ cycle, ← pow_mul, Nat.mul_div_cancel' md, hF, one_smul] <;> rfl
  have od : orderOf μ ∣ d / m := orderOf_dvd_of_pow_eq_one power
  have cop : Nat.Coprime p (orderOf μ) := by
    apply (Nat.Prime.coprime_iff_not_dvd hp.out).mpr
    rintro ⟨s, hs⟩
    have hz : (μ ^ s - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, ← pow_mul, mul_comm s p, ← hs, pow_orderOf_eq_one, sub_self]
    have h1 : μ ^ s = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
    have hpos : 0 < orderOf μ := Nat.pos_of_dvd_of_pos od (Nat.div_pos (Nat.le_of_dvd hd md) hm)
    have sp : 0 < s := Nat.pos_of_ne_zero fun h => hpos.ne' (by rw [hs, h, mul_zero])
    have le := Nat.le_of_dvd sp (orderOf_dvd_of_pow_eq_one h1)
    rw [hs] at le
    exact (Nat.mul_lt_mul_of_pos_right hp.out.one_lt sp).not_ge (by rwa [one_mul])
  rw [dim]
  exact ⟨md, v, c, μ, vn, cycle, mn, od, cop, ci,
    fun i => ⟨root _ _ (nz i.val) (ev i.val), ev i.val⟩, li⟩
