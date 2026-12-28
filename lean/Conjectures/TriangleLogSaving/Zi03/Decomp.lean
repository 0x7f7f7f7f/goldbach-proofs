import Conjectures.TriangleLogSaving.SM12.EllipseBody

/- Adapted from Mesh12.EllipseBody (SM12, b327aa10).
   We split off precisely the primes selected in P. -/

open Complex Finset Mesh12
open scoped ComplexConjugate

noncomputable section
namespace AntiThree

private def angle (G : ℂ → ℂ) (z : ℂ) (p : ℕ) : ℝ := (SM23.th G z).re - z.re*Real.log p

private def spectral (G : ℂ → ℂ) (z : ℂ) (p : ℕ) (u : ℝ) : ℂ :=
  exp (I * SM23.th G z) * (e (2*Real.pi*u) * (p:ℂ)^(-1/2-I*z)) +
  exp (-I * SM23.th G z) * star (e (2*Real.pi*u) * (p:ℂ)^(-1/2-I*(star z)))

private theorem spectral_eq (G : ℂ → ℂ) (z : ℂ) {p : ℕ} (hp : 0 < p) (u : ℝ) :
    spectral G z p u =
      ((ellipseA G z p * Real.cos (2*Real.pi*u + angle G z p):ℝ):ℂ) +
      ((ellipseB G z p * Real.sin (2*Real.pi*u + angle G z p):ℝ):ℂ)*I := by
  let L := Real.log p
  let V := drift G z p
  let f := 2*Real.pi*u + angle G z p
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hL : Complex.log (p:ℂ) = (L:ℂ) := Complex.natCast_log.symm
  have h₁ : I * SM23.th G z + (I * ((2*Real.pi*u:ℝ):ℂ) + (L:ℂ)*(-1/2-I*z)) =
      ((-L/2+V:ℝ):ℂ) + (f:ℂ)*I := by
    apply Complex.ext <;> simp [V, f, L, drift, angle] <;> ring
  have h₂ : -I * SM23.th G z + (starRingEnd ℂ)
      (I * ((2*Real.pi*u:ℝ):ℂ) + (L:ℂ)*(-1/2-I*(star z))) =
      ((-L/2-V:ℝ):ℂ) - (f:ℂ)*I := by
    have hm : (starRingEnd ℂ) ((L:ℂ) * (-1/2-I*(star z))) = (L:ℂ)*(-1/2+I*z) := by
      change (starRingEnd ℂ) ((L:ℂ) * (-1/2-I*((starRingEnd ℂ) z))) = _
      simp [map_div₀, map_ofNat]
    rw [map_add, hm]
    have hi : (starRingEnd ℂ) (I * ((2*Real.pi*u:ℝ):ℂ)) = -I * ((2*Real.pi*u:ℝ):ℂ) := by simp [map_ofNat]
    rw [hi]
    apply Complex.ext <;> simp [V, f, L, drift, angle] <;> ring
  unfold spectral e
  rw [Complex.cpow_def_of_ne_zero hp', Complex.cpow_def_of_ne_zero hp', hL]
  simp only [← Complex.exp_add]
  change exp _ + exp (-I * SM23.th G z) * (starRingEnd ℂ) (exp _) = _
  rw [← Complex.exp_conj, ← Complex.exp_add, h₁, h₂]
  rw [show ((-L/2-V:ℝ):ℂ) - (f:ℂ)*I = ((-L/2-V:ℝ):ℂ) + ((-f:ℝ):ℂ)*I by push_cast; ring]
  rw [Complex.exp_add_mul_I, Complex.exp_add_mul_I]
  rw [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  simp only [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hE₁ : Real.exp (-L/2+V) = Real.exp (-L/2) * Real.exp V := Real.exp_add _ _
  have hE₂ : Real.exp (-L/2-V) = Real.exp (-L/2) * Real.exp (-V) := by rw [sub_eq_add_neg, Real.exp_add]
  rw [hE₁, hE₂]
  unfold ellipseA ellipseB amp
  change _ = (((2*Real.exp (-L/2))*Real.cosh V * Real.cos f:ℝ):ℂ) +
    (((2*Real.exp (-L/2))*Real.sinh V * Real.sin f:ℝ):ℂ)*I
  rw [Real.cosh_eq, Real.sinh_eq]
  push_cast
  ring

private theorem prime_phase (K : ℕ) (p : Fin (K+1)) (hp : p.val.Prime)
    (hK : K < p.val^2) (x : Fin (K+1) → ℝ) :
    (∑ q : Fin (K+1),
      (p.val.factorization q.val:ℝ)*(if K < q.val^2 then 2*Real.pi*x q else 0)) =
    2*Real.pi*x p := by
  classical
  rw [Finset.sum_eq_single p]
  · simp [hp.factorization_self,hK]
  · intro q hq hne
    have hne' : q.val ≠ p.val := fun h => hne (Fin.ext h)
    have hz : p.val.factorization q.val = 0 := by rw [hp.factorization, Finsupp.single_eq_of_ne hne']
    simp [hz]
  · simp

private def Dterm (K n : ℕ) (x : Fin (K+1) → ℝ) (z : ℂ) : ℂ :=
  e (∑ p : Fin (K+1), (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)) *
    (n:ℂ)^(-1/2-I*z)

private def sumTerm (G : ℂ → ℂ) (K n : ℕ) (z : ℂ) (x : Fin (K+1) → ℝ) : ℂ :=
  exp (I * SM23.th G z) * Dterm K n x z +
  exp (-I * SM23.th G z) * star (Dterm K n x (star z))

private theorem Y_group (G : ℂ → ℂ) (K : ℕ) (z : ℂ) (x : Fin (K+1) → ℝ) :
    Y G K x z = SM23.Rr K z + ∑ n ∈ Icc 1 K, sumTerm G K n z x := by
  simp only [Y, F, sumTerm, Dterm, star_sum, Finset.sum_add_distrib, Finset.mul_sum]
  ring

private theorem amp_bound (G : ℂ → ℂ) (z : ℂ) (K p : ℕ) (hK : 100 ≤ K)
    (hp : 0 < p) (hpk : p ≤ K) : 1 ≤ (K : ℝ) * (ellipseA G z p)^2 := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have ha : amp K ≤ ellipseA G z p := by
    calc
      amp K ≤ amp p := amp_anti hp hpk
      _ ≤ 2 * amp p := by linarith [amp_pos p]
      _ ≤ ellipseA G z p :=
        le_mul_of_one_le_right (by have := amp_pos p; positivity) (Real.one_le_cosh _)
  have hid : (K : ℝ) * (amp K)^2 = 1 := by
    unfold amp
    rw [sq, ← Real.exp_add, show -Real.log K / 2 + -Real.log K / 2 = -Real.log K by ring,
      Real.exp_neg, Real.exp_log hk, mul_inv_cancel₀ hk.ne']
  exact hid.ge.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (amp_pos K).le ha 2) hk.le)

private theorem unchanged {K n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ K)
    (P : Finset (Fin (K+1))) (hp : ∀ p ∈ P, p.val.Prime ∧ K < 2*p.val)
    (hne : ∀ p ∈ P, n ≠ p.val) (x y : Fin (K+1) → ℝ) (z : ℂ) :
    Dterm K n (fun p => if p ∈ P then y p else x p) z = Dterm K n x z := by
  unfold Dterm
  apply congrArg (· * _)
  apply congrArg e
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p ∈ P
  · have hd : ¬ p.val ∣ n := by
      rintro ⟨m, hm⟩
      have hbig := (hp p h).2
      have h0 : m ≠ 0 := by rintro rfl; simp at hm; omega
      have h1 : m ≠ 1 := by rintro rfl; exact hne p h (by simpa using hm)
      have hmn : 2*p.val ≤ n := by
        rw [hm, mul_comm 2]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · simp only [ite_eq_right h]

theorem decomp (K : ℕ) (hK : 100 ≤ K) (P : Finset (Fin (K+1)))
    (hp : ∀ p ∈ P, p.val.Prime ∧ K < 2*p.val)
    (G : ℂ → ℂ) (x : Fin (K+1) → ℝ) (z : ℂ) :
    ∃ (u : ℝ) (A φ : Fin (K+1) → ℝ),
      (∀ p ∈ P, 1 ≤ (K:ℝ)*(A p)^2) ∧
      ∀ y : Fin (K+1) → ℝ,
        (Mesh12.Y G K (fun p => if p ∈ P then y p else x p) z).re =
          u + ∑ p ∈ P, A p * Real.cos (2*Real.pi*y p + φ p) := by
  classical
  let v : Fin (K+1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  let S := P.map v
  let J := (Icc 1 K).filter (· ∉ S)
  have hS : S ⊆ Icc 1 K := by
    intro n hn
    obtain ⟨p, h, rfl⟩ := mem_map.mp hn
    exact mem_Icc.mpr ⟨(hp p h).1.pos, Nat.le_of_lt_succ p.isLt⟩
  have hfilter : (Icc 1 K).filter (· ∈ S) = S := by
    ext n
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hS h, h⟩⟩
  refine ⟨(SM23.Rr K z + ∑ n ∈ J, sumTerm G K n z x).re, fun p => ellipseA G z p.val,
    fun p => angle G z p.val, fun p h =>
      amp_bound G z K p.val hK (hp p h).1.pos (Nat.le_of_lt_succ p.isLt), ?_⟩
  intro y
  let w := fun p => if p ∈ P then y p else x p
  have hrest : (∑ n ∈ J, sumTerm G K n z w) = ∑ n ∈ J, sumTerm G K n z x := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn, hn'⟩ := mem_filter.mp hn
    have hne : ∀ p ∈ P, n ≠ p.val := by
      rintro p h rfl
      exact hn' (mem_map.mpr ⟨p, h, rfl⟩)
    have he := unchanged (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 P hp hne x y
    simp only [sumTerm, w, he]
  have hmain : (∑ n ∈ S, sumTerm G K n z w).re =
      ∑ p ∈ P, ellipseA G z p.val * Real.cos (2*Real.pi*y p + angle G z p.val) := by
    rw [show S = P.map v from rfl, sum_map, Complex.re_sum]
    refine sum_congr rfl fun p h => ?_
    have hp2 : K < p.val^2 := by
      have hm := Nat.mul_le_mul_left p.val (hp p h).1.two_le
      rw [mul_comm, ← sq] at hm
      exact (hp p h).2.trans_le hm
    unfold sumTerm Dterm
    rw [show v p = p.val from rfl, prime_phase K p (hp p h).1 hp2 w]
    change (spectral G z p.val (w p)).re = _
    rw [spectral_eq G z (hp p h).1.pos, show w p = y p by simp [w,h]]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Icc 1 K) (p := (· ∈ S))
    (f := fun n => sumTerm G K n z w)
  rw [hfilter] at hsplit
  rw [Y_group, ← hsplit, hrest, Complex.add_re, Complex.add_re, hmain, Complex.add_re]
  ring

end AntiThree
