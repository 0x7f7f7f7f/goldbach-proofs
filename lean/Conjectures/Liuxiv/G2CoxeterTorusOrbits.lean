import Mathlib

theorem Conjectures.Liuxiv.G2CoxeterTorusOrbits : (∀ (E : Type) [Field E] [Fintype E] (q : ℕ), 2 ≤ q → Fintype.card E = q ^ 6 →
  let N := q ^ 2 + 1 - q
  let T := {p : Eˣ × Eˣ // p.1 ^ q = p.2 ∧ p.2 ^ q = p.2 / p.1}
  Nat.card T = N ∧
  (∃ z : Eˣ, orderOf z = N ∧ ∀ p : T, ∃ i : ℕ, i < N ∧ p.val = (z ^ i, z ^ (i * q))) ∧
  ∀ ζ : ℂ, IsPrimitiveRoot ζ N →
    let S := fun a : ℕ => ∑ i ∈ Finset.range 6, ζ ^ (a * q ^ i)
    (∑ a ∈ Finset.range N, S a * star (S a)) =
      (N : ℂ) * (if q = 2 then 18 else 6)) := by
  classical
  intro E _ _ q hq he
  dsimp only
  let N := q ^ 2 + 1 - q
  let T := {p : Eˣ × Eˣ // p.1 ^ q = p.2 ∧ p.2 ^ q = p.2 / p.1}
  have hq2 : q + q ≤ q^2 := by nlinarith
  have heq : N + q = q^2 + 1 := by dsimp [N]; omega
  have hn : q < N := by omega
  have : NeZero N := ⟨by omega⟩
  have h3 : N*(q+1) = q^3 + 1 := by
    nlinarith [congrArg (fun t : ℕ => t*(q+1)) heq]
  have hd : N ∣ Nat.card Eˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, he]
    refine ⟨(q+1)*(q^3-1), ?_⟩
    rw [← mul_assoc, h3]
    have hh : 1 ≤ q^3 := Nat.one_le_pow _ _ (by omega)
    rw [Nat.mul_sub, mul_one]
    have : (q^3+1)*q^3 = q^6 + q^3 := by ring
    omega
  obtain ⟨c,hc⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Eˣ)
  let z := c ^ (orderOf c / N)
  have hz : orderOf z = N := orderOf_pow_orderOf_div (orderOf_pos c).ne' (hc.symm ▸ hd)
  have hp := IsPrimitiveRoot.iff_orderOf.mpr hz
  have fwd (p : T) : p.val.1 ^ N = 1 := by
    apply mul_right_cancel (b := p.val.1 ^ q)
    rw [one_mul, ← pow_add, heq, pow_add, pow_one, pow_two q, pow_mul, p.property.1,
      p.property.2,div_mul_cancel]
  have back (u : Eˣ) (hu : u ^ N = 1) : (u ^ q)^q = u^q/u := by
    apply mul_right_cancel (b := u)
    rw [div_mul_cancel]
    rw [← pow_mul, ← pow_succ, ← pow_two, ← heq, pow_add, hu, one_mul]
  have par (p : T) : ∃ i : ℕ, i < N ∧ p.val = (z ^ i, z ^ (i*q)) := by
    have hp' : IsPrimitiveRoot (z : E) N := IsPrimitiveRoot.coe_units_iff.mpr hp
    obtain ⟨i,hi,hi'⟩ := hp'.eq_pow_of_pow_eq_one
      (ξ := (p.val.1 : E)) (by rw [← Units.val_pow_eq_pow_val, fwd p, Units.val_one])
    have hiu : z^i = p.val.1 := Units.ext (by simpa using hi')
    exact ⟨i, hi, Prod.ext hiu.symm (by simp only [pow_mul,hiu,p.property.1])⟩
  let f (i : Fin N) : T := ⟨(z ^ (i : ℕ), (z ^ (i : ℕ)) ^ q), rfl,
    back _ (by rw [← pow_mul,mul_comm,pow_mul,hp.pow_eq_one,one_pow])⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      exact Fin.ext (hp.pow_inj i.isLt j.isLt (congrArg (fun t : T => t.val.1) h))
    · intro p
      obtain ⟨i,hi,e⟩ := par p
      refine ⟨⟨i,hi⟩,Subtype.ext ?_⟩
      rw [e,pow_mul]
  refine ⟨(Nat.card_congr (Equiv.ofBijective f bij).symm).trans (by simp [N]), ⟨z,hz,par⟩, ?_⟩
  intro ζ hζ
  have root : IsPrimitiveRoot ζ N := hζ
  have one : ζ^N = 1 := root.pow_eq_one
  have nz : ζ ≠ 0 := root.ne_zero (by omega)
  have cnj : ζ * star ζ = 1 := by
    change ζ * (starRingEnd ℂ) ζ = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, root.norm'_eq_one (by omega)]
    simp
  have inv (t : ℕ) : ζ^t * star (ζ^t) = 1 := by rw [star_pow,← mul_pow,cnj,one_pow]
  have orth (x y : ℕ) :
      (∑ a ∈ Finset.range N, ζ ^ (a*x) * star (ζ ^ (a*y))) =
        if ζ^x = ζ^y then (N : ℂ) else 0 := by
    have cv (a : ℕ) : ζ ^ (a*x) * star (ζ ^ (a*y)) = (ζ^x * star (ζ^y))^a := by
      rw [mul_comm a x, mul_comm a y, pow_mul, pow_mul,star_pow,mul_pow]
    simp_rw [cv]
    split_ifs with e
    · rw [e,inv]; simp
    · have hn1 : ζ^x * star (ζ^y) ≠ 1 := by
        intro hh
        apply e
        exact mul_right_cancel₀ (by simp [nz] : star (ζ^y) ≠ 0) (hh.trans (inv y).symm)
      have hn2 : (ζ^x * star (ζ^y))^N = 1 := by
        rw [mul_pow, ← star_pow, ← pow_mul, mul_comm x N, pow_mul, one,
          ← pow_mul, mul_comm y N, pow_mul, one]
        simp
      rw [geom_sum_eq hn1,hn2,sub_self,zero_div]
  let m : ℕ → ℕ := fun i =>
    if i = 0 then 1 else if i = 1 then q else if i = 2 then q-1 else
    if i = 3 then N-1 else if i = 4 then N-q else N-(q-1)
  have small (i : ℕ) : m i < N := by unfold m; split_ifs <;> omega
  have he2 : ζ^(q^2) = ζ^(q-1) := by
    rw [show q^2 = N+(q-1) by omega,pow_add,one,one_mul]
  have he3 : ζ^(q^3)*ζ = 1 := by
    rw [← pow_succ, ← h3, pow_mul, one,one_pow]
  have he4 (r : ℕ) : ζ^(q^(3+r)) * ζ^(q^r) = 1 := by
    rw [pow_add, pow_mul, ← mul_pow, he3, one_pow]
  have sub (i t : ℕ) (ht : t ≤ N) (hi : ζ^(q^i) * ζ^t = 1) :
      ζ^(q^i) = ζ^(N-t) := by
    apply mul_right_cancel₀ (pow_ne_zero t nz)
    rw [hi, ← pow_add, Nat.sub_add_cancel ht, one]
  have red (i : ℕ) (hi : i < 6) : ζ^(q^i) = ζ^(m i) := by
    interval_cases i
    · simp [m]
    · simp [m]
    · simpa [m] using he2
    · exact sub 3 1 (by omega) (by simpa using he3)
    · exact sub 4 q hn.le (by simpa using he4 1)
    · exact sub 5 (q-1) (by omega) (by rw [← he2]; exact he4 2)
  change (∑ a ∈ Finset.range N, (∑ i ∈ Finset.range 6, ζ ^ (a * q ^ i)) *
    star (∑ i ∈ Finset.range 6, ζ ^ (a * q ^ i))) =
      (N : ℂ) * (if q = 2 then 18 else 6)
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ i ∈ Finset.range 6, ∑ j ∈ Finset.range 6, if m i = m j then (N : ℂ) else 0
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [orth, red i (Finset.mem_range.mp hi),red j (Finset.mem_range.mp hj)]
    have he : ζ^(m i) = ζ^(m j) ↔ m i = m j :=
      ⟨root.pow_inj (small _) (small _), fun h => by rw [h]⟩
    exact if_congr (eq_comm.trans he) rfl rfl
  by_cases e : q = 2
  · have hN : N = 3 := by dsimp [N]; rw [e]; decide
    norm_num [m,e,hN,Finset.sum_range_succ]
  · have h3q : 3 ≤ q := by omega
    have hnq : 2*q < N := by nlinarith
    have hi : ∀ i ∈ Finset.range 6, ∀ j ∈ Finset.range 6, m i = m j ↔ i = j := by
      intro i h j h'
      have := Finset.mem_range.mp h
      have := Finset.mem_range.mp h'
      interval_cases i <;> interval_cases j <;> norm_num [m] <;> omega
    trans ∑ _i ∈ Finset.range 6, (N : ℂ)
    · apply Finset.sum_congr rfl
      intro i h
      rw [Finset.sum_eq_single_of_mem i h (fun j hj hne =>
        ite_eq_right (fun eq => hne ((hi i h j hj).mp eq).symm))]
      simp
    · simp [e,mul_comm]
