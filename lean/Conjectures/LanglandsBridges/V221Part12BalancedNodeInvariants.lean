import Mathlib

private lemma coeff_comp_C_mul_X {k : Type*} [CommRing k] (f : Polynomial k) (ω : k) (d : ℕ) :
    (f.comp (Polynomial.C ω * Polynomial.X)).coeff d = ω ^ d * f.coeff d := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial m a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [Polynomial.coeff_monomial]
    by_cases h : d = m
    · subst h; simp [mul_comm]
    · have h' : m ≠ d := Ne.symm h
      simp [h, h']

private lemma coeff_comp_X_pow {k : Type*} [CommRing k] {n : ℕ} (hn : 0 < n)
    (g : Polynomial k) (d : ℕ) :
    (g.comp (Polynomial.X ^ n)).coeff d = if n ∣ d then g.coeff (d / n) else 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial m a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [Polynomial.coeff_monomial]
    by_cases h : n ∣ d
    · rcases h with ⟨q, rfl⟩
      rw [if_pos (dvd_mul_right n q), Nat.mul_div_cancel_left q hn]
      by_cases hmq : m = q
      · subst hmq; simp [mul_comm]
      · have hne : n * q ≠ n * m := fun heq => hmq (Nat.eq_of_mul_eq_mul_left hn heq.symm)
        simp [hmq, hne]
    · rw [if_neg h]
      have hne : d ≠ n * m := fun heq => h ⟨m, heq⟩
      simp [hne]

private lemma comp_X_pow_injective {k : Type*} [CommRing k] {n : ℕ} (hn : 0 < n)
    {g₁ g₂ : Polynomial k} (h : g₁.comp (Polynomial.X ^ n) = g₂.comp (Polynomial.X ^ n)) :
    g₁ = g₂ := by
  ext m
  have hm := congr_arg (fun p : Polynomial k => p.coeff (n * m)) h
  simpa [coeff_comp_X_pow hn, dvd_mul_right, Nat.mul_div_cancel_left m hn] using hm

private lemma exists_preimage_of_scale {k : Type*} [Field k] {n : ℕ} {ω : k}
    (hn : 0 < n) (hω : IsPrimitiveRoot ω n) {f : Polynomial k}
    (hf : f.comp (Polynomial.C ω * Polynomial.X) = f) :
    ∃ g : Polynomial k, g.comp (Polynomial.X ^ n) = f := by
  let s : Finset ℕ := f.support.image (· / n)
  let g : Polynomial k := ∑ i ∈ s, Polynomial.monomial i (f.coeff (n * i))
  have hg : ∀ j : ℕ, g.coeff j = f.coeff (n * j) := by
    intro j
    change (∑ i ∈ s, Polynomial.monomial i (f.coeff (n * i))).coeff j = f.coeff (n * j)
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hj
    · rfl
    · by_contra hne
      have hmem : n * j ∈ f.support := Polynomial.mem_support_iff.mpr (Ne.symm hne)
      exact hj (Finset.mem_image.mpr ⟨n * j, hmem, Nat.mul_div_cancel_left j hn⟩)
  refine ⟨g, ?_⟩
  ext d
  rw [coeff_comp_X_pow hn]
  by_cases hd : n ∣ d
  · rw [if_pos hd, hg, Nat.mul_div_cancel' hd]
  · rw [if_neg hd]
    have hcoeff := congr_arg (fun p : Polynomial k => p.coeff d) hf
    rw [coeff_comp_C_mul_X] at hcoeff
    have hsub : (ω ^ d - 1) * f.coeff d = 0 := by
      calc (ω ^ d - 1) * f.coeff d = ω ^ d * f.coeff d - f.coeff d := by ring
        _ = 0 := sub_eq_zero.mpr hcoeff
    have hpow : ω ^ d ≠ 1 := by
      intro heq
      exact hd ((hω.pow_eq_one_iff_dvd d).mp heq)
    exact ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hpow)).symm

private lemma scale_comp_X_pow {k : Type*} [CommRing k] {n : ℕ} {ω : k}
    (hω : ω ^ n = 1) (g : Polynomial k) :
    (g.comp (Polynomial.X ^ n)).comp (Polynomial.C ω * Polynomial.X) =
      g.comp (Polynomial.X ^ n) := by
  rw [Polynomial.comp_assoc]
  congr 1
  rw [Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, hω, map_one, one_mul]

theorem Conjectures.LanglandsBridges.V221Part12BalancedNodeInvariants : (by
  classical
  exact
    ∀ (k : Type) [Field k] (n : ℕ) (ζ : k), 0 < n → IsPrimitiveRoot ζ n →
      let R := Polynomial k
      let node := fun p : R × R => p.1.eval 0 = p.2.eval 0
      let scale := fun p : R × R =>
        (p.1.comp (Polynomial.C ζ * Polynomial.X), p.2.comp (Polynomial.C ζ⁻¹ * Polynomial.X))
      let down := fun p : R × R =>
        (p.1.comp (Polynomial.X ^ n), p.2.comp (Polynomial.X ^ n))
      ∀ p : R × R, (node p ∧ scale p = p ↔ ∃! q : R × R, node q ∧ down q = p)) := by
  classical
  intro k _ n ζ hn hζ R node scale down p
  constructor
  · rintro ⟨hnode, hscale⟩
    have h1 : p.1.comp (Polynomial.C ζ * Polynomial.X) = p.1 := congr_arg Prod.fst hscale
    have h2 : p.2.comp (Polynomial.C ζ⁻¹ * Polynomial.X) = p.2 := congr_arg Prod.snd hscale
    obtain ⟨g1, hg1⟩ := exists_preimage_of_scale hn hζ h1
    obtain ⟨g2, hg2⟩ := exists_preimage_of_scale hn hζ.inv h2
    refine ⟨(g1, g2), ⟨?_, Prod.ext hg1 hg2⟩, ?_⟩
    · have e1 : g1.eval 0 = p.1.eval 0 := by
        rw [← hg1, Polynomial.eval_comp]
        simp [zero_pow hn.ne']
      have e2 : g2.eval 0 = p.2.eval 0 := by
        rw [← hg2, Polynomial.eval_comp]
        simp [zero_pow hn.ne']
      exact e1.trans (hnode.trans e2.symm)
    · rintro ⟨q1, q2⟩ ⟨_, hq⟩
      have hq1 : q1.comp (Polynomial.X ^ n) = g1.comp (Polynomial.X ^ n) :=
        (congr_arg Prod.fst hq).trans hg1.symm
      have hq2 : q2.comp (Polynomial.X ^ n) = g2.comp (Polynomial.X ^ n) :=
        (congr_arg Prod.snd hq).trans hg2.symm
      exact Prod.ext (comp_X_pow_injective hn hq1) (comp_X_pow_injective hn hq2)
  · rintro ⟨⟨q1, q2⟩, ⟨hqnode, hqdown⟩, _⟩
    have hq1 : q1.comp (Polynomial.X ^ n) = p.1 := congr_arg Prod.fst hqdown
    have hq2 : q2.comp (Polynomial.X ^ n) = p.2 := congr_arg Prod.snd hqdown
    constructor
    · have e1 : p.1.eval 0 = q1.eval 0 := by
        rw [← hq1, Polynomial.eval_comp]
        simp [zero_pow hn.ne']
      have e2 : p.2.eval 0 = q2.eval 0 := by
        rw [← hq2, Polynomial.eval_comp]
        simp [zero_pow hn.ne']
      exact e1.trans (hqnode.trans e2.symm)
    · exact Prod.ext
        (by dsimp only [scale]; rw [← hq1]; exact scale_comp_X_pow hζ.pow_eq_one q1)
        (by dsimp only [scale]; rw [← hq2]; exact scale_comp_X_pow hζ.inv.pow_eq_one q2)
