import Mathlib

section
namespace NodeTame

theorem root_card {R G : Type} [CommRing R] [IsDomain R] [CommGroup G] [Fintype G]
    (p n m r : ℕ) (χ : G →* Rˣ) (hn : n=m*p^r) (hcard : Fintype.card G=n)
    (hi : Function.Injective χ) (f : G →* G) (hf : ∀ g, f g = g^(p^r)) :
    Nat.card ↥f.range = m := by
  have hcyc : IsCyclic G :=
    isCyclic_of_injective_ringHom ((Units.coeHom R).comp χ) (Units.val_injective.comp hi)
  have hp : 0 < p^r := by
    have h := Fintype.card_pos (α := G)
    rw [hcard, hn] at h
    exact (Nat.mul_pos_iff_of_pos_left (Nat.pos_of_mul_pos_right h)).mp h
  have he : f = powMonoidHom (p^r) := MonoidHom.ext hf
  rw [he, IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, hcard, hn,
    Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ hp]

end NodeTame
end

section
namespace NodeTame

theorem apart {p : ℕ} [Fact p.Prime] {R k G : Type} [CommRing R] [IsDomain R]
    [CharZero R] [Field k] [CharP k p] [CommGroup G] (m r : ℕ)
    (π : R →+* k) (χ : G →* Rˣ) (hi : Function.Injective χ)
    (hu : ∀ x, π x ≠ 0 → IsUnit x) (hm : Nat.Coprime p m)
    (hp : ∀ g : G, g ^ (m*p^r) = 1) (a b : G) :
    π (χ a : R) = π (χ b : R) ↔ a ^ (p^r) = b ^ (p^r) := by
  have hpow (g : G) : π (χ (g^(p^r)) : R) = (π (χ g : R))^(p^r) := by
    rw [map_pow, Units.val_pow_eq_pow_val, map_pow]
  constructor
  · intro he
    let u := a * b⁻¹
    have hub : π (χ u : R) = 1 := by
      have hb : π (χ b : R) ≠ 0 := ((χ b).isUnit.map π).ne_zero
      rw [show u = a * b⁻¹ by rfl, map_mul, map_inv, Units.val_mul, map_mul, map_units_inv,
        he, mul_inv_cancel₀ hb]
    let x : R := χ (u^(p^r))
    have hx : π x = 1 := by rw [show x = (χ (u^(p^r)) : R) by rfl, hpow, hub, one_pow]
    have hxm : x ^ m = 1 := by
      unfold x
      rw [← Units.val_pow_eq_pow_val, ← map_pow, ← pow_mul, Nat.mul_comm, hp, map_one,
        Units.val_one]
    have hm' : (m : k) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff k p]
      exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hm
    have hs : IsUnit (∑ i ∈ Finset.range m, x ^ i) := by
      apply hu
      simpa only [map_sum,map_pow,hx,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
        mul_one] using hm'
    have hx1 : x = 1 := by
      have hg := geom_sum_mul x m
      rw [hxm,sub_self] at hg
      exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left hs.ne_zero)
    have hu1 : u^(p^r) = 1 := hi (by rw [map_one]; exact Units.ext hx1)
    rw [show u = a * b⁻¹ by rfl, mul_pow,inv_pow,mul_inv_eq_one] at hu1
    exact hu1
  · intro he
    apply iterateFrobenius_inj k p r
    rw [iterateFrobenius_def,iterateFrobenius_def,← hpow,← hpow,he]

end NodeTame
end

section
namespace NodeTame

theorem interpolate {R X : Type} [CommRing R] [Finite X] (x y : X → R)
    (h : ∀ i j, i ≠ j → IsUnit (x i - x j)) :
    ∃ P : Polynomial R, ∀ i, P.eval (x i) = y i := by
  classical
  let _ := Fintype.ofFinite X
  let L (i j : X) := (Polynomial.X - Polynomial.C (x j)) *
    Polynomial.C (Ring.inverse (x i - x j))
  refine ⟨∑ i, Polynomial.C (y i) * ∏ j ∈ Finset.univ.erase i, L i j, ?_⟩
  intro i
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Finset.prod_eq_one, mul_one]
    intro j hj
    simp only [L, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Ring.mul_inverse_cancel _ (h i j (Finset.mem_erase.mp hj).1.symm)
  · intro j _ hji
    rw [Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩), mul_zero]
    simp [L]

end NodeTame
end

section
namespace NodeTame

theorem descended {G I : Type} [CommGroup G] (f : G →* G) (ρ : G →* Equiv.Perm I)
    (h : ∀ g : G, f g = 1 → ρ g = 1) :
    ∃! τ : ↥f.range →* Equiv.Perm I, ∀ g, τ (f.rangeRestrict g) = ρ g := by
  have hk : f.rangeRestrict.ker ≤ ρ.ker := fun g hg => h g (congrArg Subtype.val hg)
  have sur : Function.Surjective f.rangeRestrict := f.rangeRestrict_surjective
  let τ := f.rangeRestrict.liftOfSurjective sur ⟨ρ,hk⟩
  have hh (g) : τ (f.rangeRestrict g) = ρ g :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨ρ,hk⟩ g
  refine ⟨τ,hh,?_⟩
  intro τ' h'
  ext a
  obtain ⟨g,rfl⟩ := sur a
  rw [h',hh]

theorem orbit_size {G I : Type} [Group G] [Finite G] [Fintype I]
    (τ : G →* Equiv.Perm I) (i : I) :
    0 < (Set.range (fun g => τ g i)).ncard ∧
    (Set.range (fun g => τ g i)).ncard ∣ Nat.card G := by
  classical
  let : MulAction G I := MulAction.compHom I τ
  have eq : Set.range (fun g => τ g i) = MulAction.orbit G i := rfl
  refine ⟨(Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _),?_⟩
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G i)
  rw [Nat.card_prod,Nat.card_coe_set_eq,← eq] at h
  exact ⟨_,h.symm⟩

open Polynomial in
theorem deriv {k : Type} [Field k] {p : ℕ} [CharP k p] [Fact p.Prime]
    (e : ℕ) (he : 0 < e) (hcop : Nat.Coprime p e) (a : k) (ha : a ≠ 0) :
    let d := derivative (C a * X ^ e)
    X ^ (e-1) ∣ d ∧ ¬ X ^ e ∣ d := by
  intro d
  have hne : (e : k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k p]
    exact fun h => (Fact.out : p.Prime).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)
  unfold d
  rw [derivative_C_mul,derivative_X_pow,← mul_assoc,← map_mul]
  refine ⟨dvd_mul_left _ _,fun h => ?_⟩
  have heq := X_pow_dvd_iff.mp h (e-1) (by omega)
  rw [coeff_C_mul,coeff_X_pow_self,mul_one] at heq
  exact (mul_ne_zero ha hne) heq

end NodeTame
end

section
namespace NodeTame

theorem trace_det {B : Type} [CommRing B] (e : ℕ) (he : 0 < e) (c : B)
    (hc : IsUnit c) (hu : IsUnit (e : B)) :
    let A : Matrix (Fin e) (Fin e) B := Matrix.of fun j l : Fin e =>
      if j.val = l.val + 1 then 1 else
        if l.val + 1 = e ∧ j.val = 0 then c else 0
    let D : Matrix (Fin e) (Fin e) B := Matrix.of fun j l : Fin e =>
      (A ^ (j.val + l.val)).trace
    IsUnit D.det := by
  intro A D
  let : NeZero e := ⟨he.ne'⟩
  -- Up to exponent e, each column can wrap around at most once.
  have power (n : ℕ) (hn : n ≤ e) (i j : Fin e) :
      (A^n) i j = if i.val = j.val+n then 1 else
        if i.val + e = j.val+n then c else 0 := by
    induction n generalizing i j with
    | zero =>
      simp only [pow_zero, Matrix.one_apply, Fin.ext_iff, Nat.add_zero]
      split_ifs <;> first | rfl | omega
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      by_cases hj : j.val + 1 = e
      · rw [Finset.sum_eq_single (0 : Fin e)]
        · rw [ih (by omega)]
          have h0 : A 0 j = c := by simp [A, hj, he.ne]
          rw [h0, Fin.val_zero, zero_add]
          split_ifs <;> first | omega | simp
        · intro k _ hk
          have hk'' : k.val ≠ j.val + 1 := by omega
          simp [A, hk, hk'']
        · simp
      · let l : Fin e := ⟨j.val+1, by omega⟩
        rw [Finset.sum_eq_single l]
        · rw [ih (by omega)]
          have hl : A l j = 1 := by simp [A, l]
          rw [hl, mul_one, show l.val + n = j.val + n.succ by dsimp [l]; omega]
        · intro k _ hk
          have hk' : k.val ≠ j.val + 1 := fun h => hk (Fin.ext h)
          simp [A, hk', hj]
        · simp
  have cycle : A^e = c • (1 : Matrix (Fin e) (Fin e) B) := by
    ext i j
    simp only [power e le_rfl, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul]
    split_ifs <;> first | omega | simp
  have trace_small (n : ℕ) (hn : 0 < n) (hne : n < e) : (A^n).trace = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.diag_apply, power n hne.le]
    split_ifs <;> first | rfl | omega
  have trace_other (n : ℕ) (hn : 0 < n) (hne : n ≠ e) (h2 : n < e + e) :
      (A^n).trace = 0 := by
    by_cases h : n < e
    · exact trace_small n hn h
    rw [show n = e + (n-e) by omega, pow_add, cycle, Matrix.smul_mul, one_mul,
      Matrix.trace_smul, trace_small (n-e) (by omega) (by omega), smul_zero]
  let σ := Equiv.neg (Fin e)
  let d := fun i : Fin e => if i = 0 then (e : B) else c * (e : B)
  have hd : D.submatrix id σ = Matrix.diagonal d := by
    ext i j
    rw [Matrix.diagonal_apply]
    change (A ^ (i.val + (-j).val)).trace = if i = j then d i else 0
    rw [Fin.val_neg]
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0
      · simp [hi, d]
      · rw [ite_eq_right hi, Nat.add_sub_of_le i.isLt.le, cycle,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
        simp [d,hi]
    · rw [ite_eq_right hij]
      have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hj : j = 0
      · subst j
        rw [ite_eq_left rfl, add_zero]
        exact trace_small _ (Nat.pos_of_ne_zero (fun h => hij (Fin.ext h))) i.isLt
      · have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
        rw [ite_eq_right hj]
        exact trace_other _ (by omega) (by omega) (by omega)
  have hdet : IsUnit (D.submatrix id σ).det := by
    rw [hd, Matrix.det_diagonal, IsUnit.prod_univ_iff]
    intro i
    unfold d
    split
    · exact hu
    · exact hc.mul hu
  rw [Matrix.det_permute'] at hdet
  exact isUnit_of_mul_isUnit_right hdet

end NodeTame
end

theorem Conjectures.LanglandsBridges.SmoothedNodeTameDescentDiscriminant : (by
  classical
  exact
    ∀ (p n m r : ℕ) [Fact p.Prime], 0 < m → Nat.Coprime p m → n = m * p ^ r →
      ∀ (R k G I : Type) [CommRing R] [IsDomain R] [CharZero R]
        [Field k] [CharP k p] [IsAlgClosed k] [CommGroup G] [Fintype G] [Fintype I]
        (π : R →+* k) (χ : G →* Rˣ) (ρ : G →* Equiv.Perm I),
        Fintype.card G = n → Function.Injective χ →
        (∀ x, (π x ≠ 0 → IsUnit x)) →
        (∀ g : G, g ^ n = 1) →
        let f : G →* G := { toFun := fun g => g ^ (p ^ r),
                              map_one' := one_pow _,
                              map_mul' := fun g h => mul_pow g h _ }
        let root := f.range
        let pp := fun (a : G) => (⟨f a, a, rfl⟩ : ↥root)
        let degree := fun i : I => (Set.range (fun g => ρ g i)).ncard
        ((∃ M : I → I → Polynomial R,
          ∀ i j a, (M i j).eval ((χ a : Rˣ) : R) =
            if ρ a i = j then 1 else 0) ↔
         (∃! τ : ↥root →* Equiv.Perm I, ∀ a, τ (pp a) = ρ a)) ∧
        Nat.card ↥root = m ∧
        ((∃ M : I → I → Polynomial R,
          ∀ i j a, (M i j).eval ((χ a : Rˣ) : R) =
            if ρ a i = j then 1 else 0) →
          ∀ i : I,
            let e := degree i
            0 < e ∧ e ∣ m ∧
            (∀ g : G, (f g = 1 → ρ g i = i)) ∧
            (∀ (B : ℚ → Type) [∀ t, CommRing (B t)] (c : ∀ t, B t) (v : ∀ t, B t → ℝ),
              let inside := fun t : ℚ => 0 < t ∧ t < (n : ℚ)
              let A (t : ℚ) : Matrix (Fin e) (Fin e) (B t) := Matrix.of fun j l : Fin e =>
                if j.val = l.val + 1 then 1 else
                  if l.val + 1 = e ∧ j.val = 0 then c t else 0
              let D (t : ℚ) : Matrix (Fin e) (Fin e) (B t) := Matrix.of fun j l : Fin e =>
                ((A t) ^ (j.val + l.val)).trace
              let disc := fun t => v t (D t).det
              (∀ t, (inside t → IsUnit (c t) ∧ IsUnit (e : B t) ∧
                ∀ x, (IsUnit x → v t x = 0))) →
              (∀ t, (inside t → IsUnit (D t).det ∧ disc t = 0)) ∧
              (∀ t u, (inside t → inside u → t ≠ u →
                (disc u - disc t) / ((u : ℝ) - t) = 0))) ∧
            (∀ (a : k), a ≠ 0 →
              let X := (Polynomial.X : Polynomial k)
              let d := Polynomial.derivative (Polynomial.C a * X ^ e)
              X ^ (e-1) ∣ d ∧ ¬ X ^ e ∣ d))) := by
  classical
  intro p n m r _ _hm hcop hn R k G I _ _ _ _ _ _ _ _ _ π χ ρ hcard hi hu hg
    f root pp degree
  have hpow (g : G) : g ^ (m*p^r) = 1 := hn ▸ hg g
  have hr : Nat.card ↥root = m :=
    NodeTame.root_card p n m r χ hn hcard hi f (fun _ => rfl)
  have hc : (Nat.card ↥root).Coprime (p^r) := by rw [hr]; exact hcop.symm.pow_right r
  have hap (a b : G) := NodeTame.apart m r π χ hi hu hcop hpow a b
  have hk {M : I → I → Polynomial R}
      (hm : ∀ i j a, (M i j).eval ((χ a : Rˣ) : R) = if ρ a i = j then 1 else 0)
      (g : G) (h : f g = 1) : ρ g = 1 := by
    have hπ := (hap g 1).mpr (by rw [one_pow]; exact h)
    ext i
    change ρ g i = i
    by_contra he
    have heval : π ((M i i).eval (χ g : R)) = π ((M i i).eval (χ 1 : R)) := by
      rw [← Polynomial.eval_map_apply,← Polynomial.eval_map_apply,hπ]
    rw [hm i i g,hm i i 1] at heval
    simp [he] at heval
  refine ⟨⟨?_,?_⟩,hr,?_⟩
  · rintro ⟨M,hM⟩
    exact NodeTame.descended f ρ (hk hM)
  · rintro ⟨τ,ht,_⟩
    let x := fun u : ↥root => (χ u.val : R)
    have hx (u w : ↥root) (h : u ≠ w) : IsUnit (x u - x w) := by
      apply hu
      rw [map_sub, sub_ne_zero]
      exact fun e => h ((powCoprime hc).injective (Subtype.ext ((hap _ _).mp e)))
    have interp (i j : I) := NodeTame.interpolate x
      (fun u => if τ u i = j then (1 : R) else 0) hx
    choose P hP using interp
    refine ⟨fun i j => (P i j).comp (Polynomial.X ^ (p^r)),?_⟩
    intro i j a
    rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    have hv : (χ a : R) ^ (p^r) = x (pp a) := by
      change _ = (χ (a ^ (p^r)) : R)
      rw [map_pow,Units.val_pow_eq_pow_val]
    rw [hv,hP,ht]
  · rintro ⟨M,hM⟩ i e
    obtain ⟨τ,ht,_⟩ := NodeTame.descended f ρ (hk hM)
    have ho : Set.range (fun g => ρ g i) = Set.range (fun u => τ u i) := by
      ext j
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨f.rangeRestrict g,congrArg (fun v : Equiv.Perm I => v i) (ht g)⟩
      · rintro ⟨u,rfl⟩
        obtain ⟨g,rfl⟩ := f.rangeRestrict_surjective u
        exact ⟨g,congrArg (fun v : Equiv.Perm I => v i) (ht g).symm⟩
    have he : 0 < e ∧ e ∣ m := by
      unfold e degree
      rw [ho,← hr]
      exact NodeTame.orbit_size τ i
    refine ⟨he.1,he.2,fun g h => by rw [hk hM g h]; rfl,?_,
      NodeTame.deriv e he.1 (hcop.of_dvd_right he.2)⟩
    intro B _ c v inside A D disc h
    have hu' (t : ℚ) (ht : inside t) : IsUnit (D t).det ∧ disc t = 0 := by
      obtain ⟨hc',he',hv⟩ := h t ht
      have hdet : IsUnit (D t).det := NodeTame.trace_det e he.1 (c t) hc' he'
      exact ⟨hdet,hv _ hdet⟩
    refine ⟨hu',fun t u ht hu _ => ?_⟩
    rw [(hu' u hu).2,(hu' t ht).2,sub_zero,zero_div]
