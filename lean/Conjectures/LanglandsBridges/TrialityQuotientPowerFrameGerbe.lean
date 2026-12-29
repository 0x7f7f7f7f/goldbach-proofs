import Mathlib

namespace TrialityQuotientAux

theorem exists_pow_root_unit (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
    [Module.Finite k B] (m : ℕ) (hm : 0 < m) (hmk : (m : k) ≠ 0) (x : Bˣ) :
    ∃ y : Bˣ, y ^ m = x := by
  classical
  have hint : IsIntegral k (x : B) := Algebra.IsIntegral.isIntegral _
  have hq0 : minpoly k (x : B) ≠ 0 := minpoly.ne_zero hint
  choose ρ hρ using fun c : k => IsAlgClosed.exists_pow_nat_eq c hm
  set Λ := (minpoly k (x : B)).roots.toFinset with hΛ
  set g := Lagrange.interpolate Λ (fun c => c) ρ with hg
  have hgev : ∀ c ∈ Λ, g.eval c = ρ c := by
    intro c hc
    exact Lagrange.eval_interpolate_at_node (v := fun c : k => c) ρ (fun _ _ _ _ h => h) hc
  set s := ∏ c ∈ Λ, (Polynomial.X - Polynomial.C c) with hs
  have hsdvd : s ∣ g ^ m - Polynomial.X := by
    rw [hs]
    apply Finset.prod_dvd_of_coprime
    · exact (Polynomial.pairwise_coprime_X_sub_C (s := fun c : k => c)
        Function.injective_id).set_pairwise _
    · intro c hc
      rw [Polynomial.dvd_iff_isRoot]
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, hgev c hc, hρ c, sub_self]
  set N := (minpoly k (x : B)).natDegree with hN
  have hqs : minpoly k (x : B) ∣ s ^ N := by
    apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hq0
    rw [Polynomial.roots_pow, hs, Polynomial.roots_prod_X_sub_C, Multiset.le_iff_count]
    intro c
    rw [Multiset.count_nsmul]
    by_cases hc : c ∈ (minpoly k (x : B)).roots
    · have h1 : Multiset.count c Λ.val = 1 :=
        Multiset.count_eq_one_of_mem Λ.nodup (Multiset.mem_toFinset.mpr hc)
      rw [h1, mul_one]
      have h2 := Multiset.count_le_card c (minpoly k (x : B)).roots
      rw [IsAlgClosed.card_roots_eq_natDegree] at h2
      exact h2
    · rw [Multiset.count_eq_zero.mpr hc]
      exact Nat.zero_le _
  have hsnil : IsNilpotent (Polynomial.aeval (x : B) s) := by
    refine ⟨N, ?_⟩
    obtain ⟨h, hh⟩ := hqs
    rw [← map_pow, hh, map_mul, minpoly.aeval, zero_mul]
  set y0 := Polynomial.aeval (x : B) g with hy0
  have hy0m : IsNilpotent (y0 ^ m - (x : B)) := by
    obtain ⟨h, hh⟩ := hsdvd
    have heq : y0 ^ m - (x : B) = Polynomial.aeval (x : B) s * Polynomial.aeval (x : B) h := by
      rw [← map_mul, ← hh, map_sub, map_pow, Polynomial.aeval_X]
    rw [heq]
    exact (Commute.all _ _).isNilpotent_mul_right hsnil
  have hy0unit : IsUnit y0 := by
    have h1 : IsUnit (y0 ^ m) := by
      have heq : y0 ^ m = (y0 ^ m - (x : B)) + (x : B) := by ring
      rw [heq]
      exact hy0m.isUnit_add_right_of_commute x.isUnit (Commute.all _ _)
    exact (isUnit_pow_iff (Nat.pos_iff_ne_zero.mp hm)).mp h1
  have hPev : Polynomial.aeval y0 (Polynomial.X ^ m - Polynomial.C (x : B)) =
      y0 ^ m - (x : B) := by
    simp
  have hPder : IsUnit (Polynomial.aeval y0
      (Polynomial.derivative (Polynomial.X ^ m - Polynomial.C (x : B)))) := by
    have heq : Polynomial.aeval y0
        (Polynomial.derivative (Polynomial.X ^ m - Polynomial.C (x : B))) =
        (m : B) * y0 ^ (m - 1) := by
      simp [Polynomial.derivative_X_pow]
    rw [heq]
    refine IsUnit.mul ?_ (hy0unit.pow _)
    have hmB : (m : B) = algebraMap k B (m : k) := by simp
    rw [hmB]
    exact (isUnit_iff_ne_zero.mpr hmk).map _
  obtain ⟨r, ⟨_, hr⟩, _⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero
    (by rw [hPev]; exact hy0m) hPder
  have hrm : r ^ m = (x : B) := by
    have h := hr
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h
    rw [sub_eq_zero] at h
    simpa using h
  have hru : IsUnit r :=
    (isUnit_pow_iff (Nat.pos_iff_ne_zero.mp hm)).mp (by rw [hrm]; exact x.isUnit)
  refine ⟨hru.unit, ?_⟩
  ext
  simp [hrm]

theorem nonunit_line_finite (k B : Type) [Field k] [CommRing B] [Algebra k B]
    [Module.Finite k B] (x y : Bˣ) :
    {t : k | ¬ IsUnit (((1 : k) - t) • (x : B) + t • (y : B))}.Finite := by
  classical
  set b := Module.finBasis k B
  set Mx := LinearMap.toMatrix b b (Algebra.lmul k B (x : B)) with hMx
  set My := LinearMap.toMatrix b b (Algebra.lmul k B ((y : B) - (x : B))) with hMy
  set Pd : Polynomial k := ((Polynomial.X : Polynomial k) • My.map Polynomial.C +
    Mx.map Polynomial.C).det with hPd
  have hdetx : Mx.det ≠ 0 := by
    rw [hMx, LinearMap.det_toMatrix]
    exact ((LinearMap.isUnit_iff_isUnit_det _).mp (x.isUnit.map (Algebra.lmul k B))).ne_zero
  have hPne : Pd ≠ 0 := by
    intro h
    apply hdetx
    rw [← Polynomial.coeff_det_X_add_C_zero My Mx, ← hPd, h, Polynomial.coeff_zero]
  apply (Pd.roots.toFinset.finite_toSet).subset
  intro t ht
  rw [Set.mem_ofPred_eq] at ht
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
  have hB : ((1 : k) - t) • (x : B) + t • (y : B) = (x : B) + t • ((y : B) - (x : B)) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have heval : Pd.eval t = (LinearMap.toMatrix b b
      (Algebra.lmul k B (((1 : k) - t) • (x : B) + t • (y : B)))).det := by
    change Polynomial.evalRingHom t Pd = _
    rw [hPd, RingHom.map_det]
    congr 1
    ext i j
    rw [hB, hMx, hMy]
    simp [LinearMap.toMatrix_apply, add_mul, smul_mul_assoc] <;> ring
  rw [heval, LinearMap.det_toMatrix]
  by_contra hne
  apply ht
  have hu := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
  exact Algebra.lmul_isUnit_iff.mp hu

end TrialityQuotientAux

theorem Conjectures.LanglandsBridges.TrialityQuotientPowerFrameGerbe : (by
  classical
  exact
    ∀ m : ℕ, 0 < m →
      (∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
        [Module.Finite k B] (S : Subgroup Bˣ), (m : k) ≠ 0 →
        let q := QuotientGroup.mk' S
        (∀ x : Bˣ, ∃ y : Bˣ, y ^ m = x) ∧
        (∀ x y : Bˣ,
          {t : k | ¬ IsUnit (((1 : k)-t) • (x : B) + t • (y : B))}.Finite) ∧
        (∀ x : Bˣ, ∃ y : Bˣ ⧸ S, y ^ m = q x) ∧
        (∀ (x : Bˣ) (y : Bˣ ⧸ S), (y ^ m = q x →
          ∃ (z : Bˣ) (s : ↥S), x = z ^ m * s.val ∧ y = q z)) ∧
        (∀ (x : Bˣ) (u v : Bˣ ⧸ S), (u ^ m = q x → v ^ m = q x →
          ∃! a : Bˣ ⧸ S, a ^ m = 1 ∧ u * a = v))) ∧
      (∀ (A B : Type) [CommRing A] [CommRing B] (π : A →+* B)
        (S : Subgroup Aˣ) (j : Aˣ →* Bˣ),
        Function.Surjective π →
        (∀ x y, (π x = 0 → π y = 0 → x * y = 0)) →
        (∀ x, (j x : B) = π (x : A)) →
        (∃ a : A, (m : A) * a = 1 ∧
          ∀ u ∈ S, (j u = 1 → ∃ v ∈ S, (v : A) = 1 + a * ((u : A)-1))) →
        let rel := fun x y : Aˣ => x * y⁻¹ ∈ S
        let res := fun (x : Aˣ) (y : Bˣ) => j x * y⁻¹ ∈ S.map j
        Function.Surjective j ∧
        (∀ (x : Aˣ) (y : Bˣ), (j x * (y ^ m)⁻¹ ∈ S.map j →
          ∃ z : Aˣ, res z y ∧ rel x (z ^ m) ∧
            ∀ w : Aˣ, (res w y → rel x (w ^ m) → rel w z)))) ∧
      (∀ (T : Type) [CommGroup T] (φ : T →* T) (S : Subgroup T),
        (∀ x ∈ S, φ x ∈ S) →
        (∀ x : T, ∃ y : T, φ y = x * y) →
        (∀ x ∈ S, ∃ y ∈ S, φ y = x * y) →
        let q := QuotientGroup.mk' S
        ∀ x y : T, (q (y ^ m) = q x →
          ∃ a b : T, q (b ^ m) = q a ∧ φ a = x * a ∧ q (φ b) = q (y * b)))) := by
  intro m hm
  refine ⟨?_, ?_, ?_⟩
  · intro k B ik1 ik2 iB1 iB2 iB3 S hmk
    dsimp only
    refine ⟨fun x => TrialityQuotientAux.exists_pow_root_unit k B m hm hmk x,
      fun x y => TrialityQuotientAux.nonunit_line_finite k B x y, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨y, hy⟩ := TrialityQuotientAux.exists_pow_root_unit k B m hm hmk x
      exact ⟨QuotientGroup.mk' S y, by rw [← map_pow, hy]⟩
    · intro x y hy
      obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective S y
      have hmem : (z ^ m)⁻¹ * x ∈ S := by
        rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply] at hy
        exact QuotientGroup.eq.mp hy
      exact ⟨z, ⟨(z ^ m)⁻¹ * x, hmem⟩, (mul_inv_cancel_left _ _).symm, rfl⟩
    · intro x u v hu hv
      obtain ⟨u0, rfl⟩ := QuotientGroup.mk'_surjective S u
      obtain ⟨v0, rfl⟩ := QuotientGroup.mk'_surjective S v
      rw [← map_pow] at hu hv
      have h1 : (u0 ^ m)⁻¹ * x ∈ S := QuotientGroup.eq.mp hu
      have h2 : (v0 ^ m)⁻¹ * x ∈ S := QuotientGroup.eq.mp hv
      refine ⟨(QuotientGroup.mk' S u0)⁻¹ * QuotientGroup.mk' S v0, ⟨?_, ?_⟩, ?_⟩
      · have hred : (QuotientGroup.mk' S u0)⁻¹ * QuotientGroup.mk' S v0 =
            QuotientGroup.mk' S (u0⁻¹ * v0) := rfl
        rw [hred, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        have heq : (u0⁻¹ * v0) ^ m = ((u0 ^ m)⁻¹ * x) * ((v0 ^ m)⁻¹ * x)⁻¹ := by
          rw [mul_pow, inv_pow]
          group
        rw [heq]
        exact S.mul_mem h1 (S.inv_mem h2)
      · rw [mul_inv_cancel_left]
      · rintro c ⟨_, hc⟩
        exact eq_inv_mul_of_mul_eq hc
  · intro A B iA iB π S j hπ hsq hj ha
    dsimp only
    obtain ⟨a, hma, hS⟩ := ha
    have hbinom : ∀ n : A, n * n = 0 → ∀ k : ℕ, (1 + n) ^ k = 1 + (k : A) * n := by
      intro n hn k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        push_cast
        linear_combination (k : A) * hn
    have hker : ∀ u : Aˣ, j u = 1 → π ((u : A) - 1) = 0 := by
      intro u hu
      rw [map_sub, map_one, ← hj, hu, Units.val_one, sub_self]
    have hsurj : Function.Surjective j := by
      intro yb
      obtain ⟨a1, ha1⟩ := hπ (yb : B)
      obtain ⟨a2, ha2⟩ := hπ ((yb⁻¹ : Bˣ) : B)
      have hn : π (a1 * a2 - 1) = 0 := by
        rw [map_sub, map_mul, ha1, ha2, Units.mul_inv, map_one, sub_self]
      have hnn := hsq _ _ hn hn
      have hmul : a1 * (a2 * (1 - (a1 * a2 - 1))) = 1 := by
        linear_combination (-1 : A) * hnn
      refine ⟨(IsUnit.of_mul_eq_one _ hmul).unit, ?_⟩
      ext
      rw [hj, IsUnit.unit_spec, ha1]
    refine ⟨hsurj, ?_⟩
    intro x y hxy
    obtain ⟨s0, hs0S, hs0⟩ := Subgroup.mem_map.mp hxy
    obtain ⟨z0, hz0⟩ := hsurj y
    set u : Aˣ := s0⁻¹ * x * (z0 ^ m)⁻¹ with hu_def
    have hju : j u = 1 := by
      simp only [hu_def, map_mul, map_inv, map_pow, hs0, hz0]
      group
    have hπn : π ((u : A) - 1) = 0 := hker u hju
    have hnn : ((u : A) - 1) * ((u : A) - 1) = 0 := hsq _ _ hπn hπn
    let vU : Aˣ := ⟨1 + a * ((u : A) - 1), 1 - a * ((u : A) - 1),
      by linear_combination (-a ^ 2) * hnn, by linear_combination (-a ^ 2) * hnn⟩
    have hvU : (vU : A) = 1 + a * ((u : A) - 1) := rfl
    have hvpow : vU ^ m = u := by
      ext
      rw [Units.val_pow_eq_pow_val, hvU,
        hbinom (a * ((u : A) - 1)) (by linear_combination a ^ 2 * hnn) m]
      linear_combination ((u : A) - 1) * hma
    have hjv : j vU = 1 := by
      ext
      rw [hj, hvU, map_add, map_one, map_mul, hπn, mul_zero, add_zero, Units.val_one]
    set z : Aˣ := z0 * vU with hz_def
    have hjz : j z = y := by rw [hz_def, map_mul, hz0, hjv, mul_one]
    have hzm : z ^ m = z0 ^ m * u := by rw [hz_def, mul_pow, hvpow]
    have hxzS : x * (z ^ m)⁻¹ ∈ S := by
      have heq : x * (z ^ m)⁻¹ = s0 := by
        rw [hzm, mul_comm (z0 ^ m) u, hu_def, inv_mul_cancel_right, mul_inv_rev, inv_inv,
          mul_inv_cancel_left]
      rw [heq]
      exact hs0S
    refine ⟨z, ?_, hxzS, ?_⟩
    · rw [hjz, mul_inv_cancel]
      exact one_mem _
    · intro w hw hxw
      obtain ⟨s1, hs1S, hs1⟩ := Subgroup.mem_map.mp hw
      set u' : Aˣ := s1⁻¹ * w * z⁻¹ with hu'_def
      have hju' : j u' = 1 := by
        simp only [hu'_def, map_mul, map_inv, hs1, hjz]
        group
      have hwz : w ^ m * (z ^ m)⁻¹ ∈ S := by
        have h := S.mul_mem (S.inv_mem hxw) hxzS
        have heq : (x * (w ^ m)⁻¹)⁻¹ * (x * (z ^ m)⁻¹) = w ^ m * (z ^ m)⁻¹ := by group
        rwa [heq] at h
      have hu'm : u' ^ m ∈ S := by
        have heq : u' ^ m = (s1 ^ m)⁻¹ * (w ^ m * (z ^ m)⁻¹) := by
          rw [hu'_def, mul_pow, mul_pow, inv_pow, inv_pow, mul_assoc]
        rw [heq]
        exact S.mul_mem (S.inv_mem (S.pow_mem hs1S m)) hwz
      have hju'm : j (u' ^ m) = 1 := by rw [map_pow, hju', one_pow]
      obtain ⟨v', hv'S, hv'⟩ := hS (u' ^ m) hu'm hju'm
      have hπn' : π ((u' : A) - 1) = 0 := hker u' hju'
      have hnn' := hsq _ _ hπn' hπn'
      have hpow' : ((u' ^ m : Aˣ) : A) = 1 + (m : A) * ((u' : A) - 1) := by
        rw [Units.val_pow_eq_pow_val]
        have h1 := hbinom ((u' : A) - 1) hnn' m
        have h2 : (1 : A) + ((u' : A) - 1) = u' := by ring
        rw [h2] at h1
        exact h1
      have hv'u' : v' = u' := by
        ext
        rw [hv', hpow']
        linear_combination ((u' : A) - 1) * hma
      have hu'S : u' ∈ S := by
        rw [← hv'u']
        exact hv'S
      have heq : w * z⁻¹ = s1 * u' := by
        rw [hu'_def]
        group
      rw [heq]
      exact S.mul_mem hs1S hu'S
  · intro T iT φ S hφS hsurj hSsurj
    dsimp only
    intro x y hxy
    have hσ : (y ^ m)⁻¹ * x ∈ S := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply] at hxy
      exact QuotientGroup.eq.mp hxy
    obtain ⟨s', hs'S, hs'⟩ := hSsurj _ hσ
    obtain ⟨b, hb⟩ := hsurj y
    refine ⟨b ^ m * s', b, ?_, ?_, ?_⟩
    · rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
      simpa using hs'S
    · rw [map_mul, map_pow, hb, hs', mul_pow, mul_comm (y ^ m) (b ^ m), mul_assoc, mul_assoc,
        mul_inv_cancel_left, mul_left_comm]
    · rw [hb]
