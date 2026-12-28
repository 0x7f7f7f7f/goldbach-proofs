import Mathlib

/- Counterexample to Conjecture 3.1 of T. Do Duc, arXiv:1903.07334.
   Seven disjoint signed arrays on C16 × C7 are lifted to C784.
   Translation by 112 separates their seven characters. -/

namespace Butson784

open scoped ComplexConjugate

-- The signed set of weight four in C7.
private def D (x : Fin 7) : ℤ :=
  if x.val = 0 then -1 else if x.val = 1 ∨ x.val = 2 ∨ x.val = 4 then 1 else 0

-- Each array has two terms, one negated and one fixed by translation by 8.
private def U (k : Fin 7) (t : Fin 16) : ℤ :=
  if t.val = k.val then 1 else if t.val = k.val + 8 then -1 else 0

private def V (k : Fin 7) (t : Fin 16) : ℤ :=
  if k.val = 6 then (if t.val % 8 = 7 then 1 else 0)
  else if t.val % 2 = k.val % 2 then (if t.val % 8 < 6 then 1 else -1)
  else 0

private def E (k x : Fin 7) : ℤ :=
  if k.val = 6 then D x
  else if x.val = (if k.val < 2 then 3 else if k.val < 4 then 5 else 6) then 1
  else 0

private def W (k : Fin 7) (t : Fin 16) (x : Fin 7) : ℤ :=
  U k t * D x + V k t * E k x

set_option maxHeartbeats 4000000 in
private theorem partition :
    ∀ (t : Fin 16) (x : Fin 7), ∃ k : Fin 7,
      (W k t x = 1 ∨ W k t x = -1) ∧ ∀ l : Fin 7, l ≠ k → W l t x = 0 := by
  decide +kernel

private def corr {n : ℕ} (f g : Fin n → ℤ) (a : Fin n) : ℤ :=
  ∑ t : Fin n, f (t + a) * g t

set_option maxHeartbeats 4000000 in
private theorem small16 :
    ∀ (k : Fin 7) (a : Fin 16),
      corr (U k) (V k) a = 0 ∧ corr (V k) (U k) a = 0 ∧
      corr (U k) (U k) a = (if a = 0 then 2 else if a = 8 then -2 else 0) ∧
      corr (V k) (V k) a =
        (if a = 0 ∨ a = 8 then (if k = 6 then 2 else 8) else 0) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem small7 :
    ∀ (k b : Fin 7), corr D D b = (if b = 0 then 4 else 0) ∧
      corr (E k) (E k) b = (if b = 0 then (if k = 6 then 4 else 1) else 0) := by
  decide +kernel

private theorem separate (f g : Fin 16 → ℤ) (r s : Fin 7 → ℤ) (a : Fin 16) (b : Fin 7) :
    (∑ t, ∑ x, (f (t + a) * r (x + b)) * (g t * s x)) =
      corr f g a * corr r s b := by
  unfold corr
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => mul_mul_mul_comm _ _ _ _)

private theorem array_corr (k : Fin 7) (a : Fin 16) (b : Fin 7) :
    (∑ t, ∑ x, W k (t + a) (x + b) * W k t x) = if a = 0 ∧ b = 0 then 16 else 0 := by
  simp only [W, add_mul, mul_add, Finset.sum_add_distrib]
  rw [separate, separate, separate, separate]
  obtain ⟨h1, h2, h3, h4⟩ := small16 k a
  obtain ⟨h5, h6⟩ := small7 k b
  rw [h1, h2, h3, h4, h5, h6]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0 <;> by_cases hk : k = 6 <;> norm_num [hb, hk]
  by_cases ha8 : a = 8 <;> by_cases hb : b = 0 <;> by_cases hk : k = 6 <;>
    norm_num [ha, ha8, hb, hk]

private def row (i : Fin 784) : Fin 16 := ⟨i.val % 16, by omega⟩
private def col (i : Fin 784) : Fin 7 := ⟨i.val % 7, by omega⟩

private theorem row_add (i j : Fin 784) : row (i + j) = row i + row j := by
  apply Fin.ext
  simp only [row, Fin.val_add]
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 784), ← Nat.add_mod]

private theorem col_add (i j : Fin 784) : col (i + j) = col i + col j := by
  apply Fin.ext
  simp only [col, Fin.val_add]
  rw [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 784), ← Nat.add_mod]

private def coords : Fin 784 ≃ Fin 16 × Fin 7 × Fin 7 where
  toFun i := (row i, col i, ⟨i.val / 112, by omega⟩)
  invFun p := ⟨(49 * p.1.val + 64 * p.2.1.val) % 112 + 112 * p.2.2.val, by omega⟩
  left_inv := by
    have h : ∀ i : Fin 784,
        (49 * (i.val % 16) + 64 * (i.val % 7)) % 112 + 112 * (i.val / 112) = i.val := by
      decide +kernel
    exact fun i => Fin.ext (h i)
  right_inv := by
    intro p
    have h : ∀ (t : Fin 16) (x y : Fin 7),
        let i := (49 * t.val + 64 * x.val) % 112 + 112 * y.val
        i % 16 = t.val ∧ i % 7 = x.val ∧ i / 112 = y.val := by decide +kernel
    obtain ⟨h1, h2, h3⟩ := h p.1 p.2.1 p.2.2
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))

private theorem sum_coords (f : Fin 16 → Fin 7 → ℤ) :
    (∑ i : Fin 784, f (row i) (col i)) = 7 * ∑ t, ∑ x, f t x := by
  rw [Fintype.sum_equiv coords (fun i => f (row i) (col i))
    (fun p => f p.1 p.2.1) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]

-- The frequency attached to array k is the character i ↦ z^(i k).
private noncomputable def wave (z : ℂ) (k : Fin 7) (i : Fin 784) : ℂ :=
  (z ^ i.val) ^ k.val

private noncomputable def term (z : ℂ) (k : Fin 7) (i : Fin 784) : ℂ :=
  wave z k i * (W k (row i) (col i) : ℂ)

private noncomputable def seq (z : ℂ) (i : Fin 784) : ℂ :=
  ∑ k, term z k i

variable {z : ℂ}

private theorem wave_add (hz : IsPrimitiveRoot z 49) (k : Fin 7) (i j : Fin 784) :
    wave z k (i + j) = wave z k i * wave z k j := by
  have hp : Function.Periodic (fun a : ℕ => z ^ a) 784 := by
    intro a
    change z ^ (a + 784) = z ^ a
    rw [pow_add, (hz.pow_eq_one_iff_dvd 784).mpr (by decide), mul_one]
  have hm (a : ℕ) : z ^ (a % 784) = z ^ a := hp.map_mod_nat a
  unfold wave
  rw [Fin.val_add, hm, pow_add, mul_pow]

private theorem wave_unit (hz : IsPrimitiveRoot z 49) (k : Fin 7) (i : Fin 784) :
    wave z k i * conj (wave z k i) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [wave, norm_pow, hz.norm'_eq_one (by decide)]

private theorem roots (hz : IsPrimitiveRoot z 49) (i : Fin 784) :
    seq z i ^ 98 = 1 := by
  obtain ⟨k, hk, hu⟩ := partition (row i) (col i)
  have he : seq z i = term z k i := by
    apply Fintype.sum_eq_single k
    intro l hl
    simp [term, hu l hl]
  have hw : wave z k i ^ 98 = 1 := by
    unfold wave
    rw [← pow_mul, ← pow_mul, hz.pow_eq_one_iff_dvd]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by decide : 49 ∣ 98) _) _
  rw [he, term, mul_pow, hw, one_mul]
  rcases hk with h | h <;> norm_num [h]

private theorem step (hz : IsPrimitiveRoot z 49) (k : Fin 7) (i : Fin 784) :
    term z k (i + 112) = wave z k 112 * term z k i := by
  unfold term
  rw [wave_add hz, row_add, col_add, show row 112 = 0 by decide,
    show col 112 = 0 by decide, add_zero, add_zero]
  ring

-- A translation by 112 leaves the arrays fixed and acts by distinct seventh roots.
private theorem cross (hz : IsPrimitiveRoot z 49) (s : Fin 784) {k l : Fin 7}
    (hkl : k ≠ l) : (∑ i, term z k (i + s) * conj (term z l i)) = 0 := by
  let g := fun i : Fin 784 => term z k (i + s) * conj (term z l i)
  have he : (wave z k 112 * conj (wave z l 112)) * ∑ i, g i = ∑ i, g i := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (112 : Fin 784)) _ _ ?_
    intro i
    rw [show (Equiv.addRight (112 : Fin 784)) i = i + 112 by rfl]
    unfold g
    rw [add_right_comm i (112 : Fin 784) s, step hz, step hz, map_mul]
    ring
  have hn : wave z k 112 * conj (wave z l 112) ≠ 1 := by
    intro h
    have hu := wave_unit hz l 112
    have hw : wave z k 112 = wave z l 112 := by
      calc
        _ = wave z k 112 * (wave z l 112 * conj (wave z l 112)) := by rw [hu, mul_one]
        _ = (wave z k 112 * conj (wave z l 112)) * wave z l 112 := by ring
        _ = _ := by rw [h, one_mul]
    have hp : IsPrimitiveRoot (z ^ 112) 7 := hz.pow_div_gcd 112 (by decide)
    exact hkl (Fin.ext (hp.pow_inj k.isLt l.isLt hw))
  exact (mul_eq_zero.mp (show (wave z k 112 * conj (wave z l 112) - 1) *
    (∑ i, g i) = 0 by rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hn)

private theorem same (hz : IsPrimitiveRoot z 49) (s : Fin 784) (k : Fin 7) :
    (∑ i, term z k (i + s) * conj (term z k i)) =
      wave z k s * (if row s = 0 ∧ col s = 0 then 112 else 0) := by
  let f := fun (t : Fin 16) (x : Fin 7) =>
    W k (t + row s) (x + col s) * W k t x
  calc
    _ = wave z k s * (↑(∑ i : Fin 784, f (row i) (col i)) : ℂ) := by
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold term f
      rw [row_add, col_add, wave_add hz, map_mul, map_intCast, Int.cast_mul]
      calc
        _ = wave z k s * (↑(W k (row i + row s) (col i + col s)) *
            (↑(W k (row i) (col i)) : ℂ)) * (wave z k i * conj (wave z k i)) := by ring
        _ = _ := by rw [wave_unit hz, mul_one]
    _ = _ := by
      rw [sum_coords]
      unfold f
      rw [array_corr]
      split <;> norm_num

private theorem leftover (hz : IsPrimitiveRoot z 49) (s : Fin 784)
    (hr : row s = 0) (hc : col s = 0) (hs : s ≠ 0) : ∑ k, wave z k s = 0 := by
  have h7 : 7 ∣ s.val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val hc)
  have hn : z ^ s.val ≠ 1 := by
    rw [Ne, hz.pow_eq_one_iff_dvd]
    intro hd
    have h16 : 16 ∣ s.val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val hr)
    have h784 : 784 ∣ s.val :=
      (show Nat.Coprime 16 49 by decide).mul_dvd_of_dvd_of_dvd h16 hd
    exact hs (Fin.ext (Nat.eq_zero_of_dvd_of_lt h784 s.isLt))
  have hp : (z ^ s.val) ^ 7 = 1 := by
    rw [← pow_mul, hz.pow_eq_one_iff_dvd]
    exact Nat.mul_dvd_mul h7 (dvd_refl 7)
  have h := geom_sum_mul (z ^ s.val) 7
  rw [Finset.sum_range, hp, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)

private theorem autocorr (hz : IsPrimitiveRoot z 49) (s : Fin 784) :
    (∑ i, seq z (i + s) * conj (seq z i)) = if s = 0 then 784 else 0 := by
  calc
    _ = ∑ k, ∑ l, ∑ i, term z k (i + s) * conj (term z l i) := by
      simp only [seq, map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k, wave z k s * (if row s = 0 ∧ col s = 0 then 112 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [Fintype.sum_eq_single k, same hz]
      exact fun l hl => cross hz s (Ne.symm hl)
    _ = _ := by
      rw [← Finset.sum_mul]
      by_cases hs : s = 0
      · subst s
        norm_num [wave, row, col]
      by_cases hc : row s = 0 ∧ col s = 0
      · rw [leftover hz s hc.1 hc.2 hs, zero_mul]
        simp [hs]
      · simp [hs, hc]

theorem witness :
    ∃ v : Fin 784 → ℂ, let A := Matrix.circulant v
      (∀ i j, A i j ^ 98 = 1) ∧ A * A.conjTranspose = ((784 : ℕ) : ℂ) • 1 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (↑(49 : ℕ) : ℂ))
  have hz : IsPrimitiveRoot z 49 := Complex.isPrimitiveRoot_exp 49 (by decide)
  refine ⟨seq z, fun i j => roots hz (i - j), ?_⟩
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.circulant_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  calc
    _ = ∑ t, seq z (t + (i - j)) * conj (seq z t) := by
      refine Fintype.sum_equiv (Equiv.subLeft j) _ _ ?_
      intro t
      rw [Equiv.subLeft_apply, show j - t + (i - j) = i - t by abel]
    _ = _ := by
      rw [autocorr hz]
      simp only [sub_eq_zero]
      split <;> norm_num

end Butson784

theorem Conjectures.Cuts.Refuteeeb29928a1766709808b03c0 : ¬ (by
  classical
  exact
    ∀ n h : ℕ, 0 < n → 0 < h → ((∃ v : Fin n → ℂ, let A := Matrix.circulant v
    (∀ i j, A i j ^ h = 1) ∧ A * A.conjTranspose = (n : ℂ) • 1) ↔ (n ∣ h^2 ∧ (n % 4=2 → 4 ∣ h)))) := by
  intro h
  have hd := ((h 784 98 (by decide) (by decide)).mp Butson784.witness).1
  exact (by decide : ¬ 784 ∣ (98 : ℕ) ^ 2) hd
